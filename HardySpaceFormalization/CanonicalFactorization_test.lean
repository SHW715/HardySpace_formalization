import HardySpaceFormalization.Nevanlinna_properties
import HardySpaceFormalization.OuterFunction
import HardySpaceFormalization.SingularFunction
import Mathlib.Analysis.Complex.AbsMax

/-!
# Canonical factorization

A reformulation of Garnett II.5.5. Instead of asserting that *some* factorization
`f = B * F * S₁ / S₂` exists, each factor is defined as an explicit function of `f`, following the
construction in Garnett's proof:

* `majorantMeasure f`: the representing measure `μ` of `log |f / B|`, where `f / B` is
  `blaschkeQuotient f` (II.5.2); `P[μ]` is the least harmonic majorant of `log |f|`, so this is
  the measure of II.5.1;
* `singularMeasure f`: its singular part `μ_s` with respect to arclength, (5.3);
* `singularMeasure₁ f`, `singularMeasure₂ f`: the negative and positive parts of `μ_s`, (5.7);
* `outerFactor f`: the outer function with boundary modulus `|f*|`, normalized positive at `0`;
* `unimodularConstant f`: the phase of the first nonzero Taylor coefficient of `f` at `0`.

The main result writes `f` as the product of these factors on the disc. The uniqueness theorem
says that any factorization `f = B * F * S_{ν₁} / S_{ν₂}` with `F` outer and `ν₁, ν₂` admissible
has exactly these factors. `canonicalData` bundles the factors into a single decomposition map.

The definitions are total, with junk values when `f ∉ N` or `f ≡ 0` on the disc.
-/

open MeasureTheory Complex
open scoped PoissonIntegral

namespace Nevanlinna

/-! ### The factors as functions of `f` -/

/-- **Garnett II.5.1–II.5.2.** The representing measure of `log |f / B|` on the unit circle, where
`f / B = blaschkeQuotient f`. By II.5.2, `log |f / B|` is the least harmonic majorant of `log |f|`,
so this is the measure `μ` of II.5.1. -/
noncomputable def majorantMeasure (f : ℂ → ℂ) : SignedMeasure ℂ :=
  poissonMeasure 0 1 fun z => Real.log ‖blaschkeQuotient f z‖

/-- **Garnett II, (5.3).** The singular part `μ_s` of `majorantMeasure f` with respect to
arclength. -/
noncomputable def singularMeasure (f : ℂ → ℂ) : SignedMeasure ℂ :=
  (majorantMeasure f).singularPart (circleMeasure 0 1)

/-- **Garnett II, (5.7).** The negative part `μ₁ = μ_s⁻` of the singular measure; its singular
function appears in the numerator of the factorization. -/
noncomputable def singularMeasure₁ (f : ℂ → ℂ) : Measure ℂ :=
  (singularMeasure f).toJordanDecomposition.negPart

/-- **Garnett II, (5.7).** The positive part `μ₂ = μ_s⁺` of the singular measure; its singular
function appears in the denominator of the factorization. -/
noncomputable def singularMeasure₂ (f : ℂ → ℂ) : Measure ℂ :=
  (singularMeasure f).toJordanDecomposition.posPart

/-- The outer factor of `f`: the outer function with boundary modulus `|f*|`, normalized to be
positive at `0`. -/
noncomputable def outerFactor (f : ℂ → ℂ) : ℂ → ℂ :=
  outerFunction fun ζ => Real.log ‖boundaryValue f ζ‖

/-- The unimodular constant of `f`: the phase of the first nonzero Taylor coefficient of `f` at
`0`. The Blaschke product, the outer factor and the singular functions all have positive leading
coefficient at `0`, so this is Garnett's constant `C` in (5.10). -/
noncomputable def unimodularConstant (f : ℂ → ℂ) : ℂ :=
  meromorphicTrailingCoeffAt f 0 / (‖meromorphicTrailingCoeffAt f 0‖ : ℂ)

/-! ### Properties of the factors -/

section Properties

variable {f : ℂ → ℂ}

/-- The defining property of `majorantMeasure`: `log |f / B| = P[μ]` on the disc. The measure
exists by Garnett II.5.1, since by II.5.2 `log |f / B|` is the least harmonic majorant of
`log |f|`. -/
theorem MemNevanlinnaDisc.majorantMeasure_spec (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) :
    (majorantMeasure f).totalVariation (Metric.sphere 0 1)ᶜ = 0 ∧
      Set.EqOn (fun z => Real.log ‖blaschkeQuotient f z‖) P[0; majorantMeasure f] unitDisc := by
  obtain ⟨μ, hμ, hμmaj⟩ :=
    (memNevanlinnaDisc_iff_exists_signedMeasure_isLeastHarmonicMajorant hf.1 hf.2.2 hf_ne).mp hf
  exact poissonMeasure_spec
    ⟨μ, hμ, (hf.isLeastHarmonicMajorant_log_norm_blaschkeQuotient hf_ne).unique hμmaj⟩

/-- **Garnett II.5.1.** `P[majorantMeasure f]` is the least harmonic majorant of `log |f|`. -/
theorem MemNevanlinnaDisc.isLeastHarmonicMajorant_majorantMeasure (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) :
    Subharmonic.IsLeastHarmonicMajorant P[0; majorantMeasure f] (logNormBot ∘ f) unitDisc :=
  (hf.isLeastHarmonicMajorant_log_norm_blaschkeQuotient hf_ne).congr Metric.isOpen_ball
    (hf.majorantMeasure_spec hf_ne).2

/-- **Garnett II, (5.3).** `majorantMeasure f = log |f*| dσ + μ_s`. -/
theorem MemNevanlinnaDisc.majorantMeasure_eq (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) :
    (fun ζ => Real.log ‖boundaryValue f ζ‖) ∂ᵥ circleMeasure 0 1 + singularMeasure f =
      majorantMeasure f :=
  hf.log_boundaryValue_add_singularPart_eq hf_ne (hf.majorantMeasure_spec hf_ne).1
    (hf.isLeastHarmonicMajorant_majorantMeasure hf_ne)

/-- The singular measure is carried by the unit circle, since `|μ_s| ≤ |μ|`. -/
theorem MemNevanlinnaDisc.totalVariation_singularMeasure (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) :
    (singularMeasure f).totalVariation (Metric.sphere 0 1)ᶜ = 0 := by
  have hle : (singularMeasure f).totalVariation ≤ (majorantMeasure f).totalVariation := by
    rw [singularMeasure, SignedMeasure.singularPart_totalVariation, SignedMeasure.totalVariation]
    exact add_le_add (Measure.singularPart_le _ _) (Measure.singularPart_le _ _)
  exact hle.absolutelyContinuous (hf.majorantMeasure_spec hf_ne).1

/-- The singular measure is singular to arclength. -/
theorem singularMeasure_mutuallySingular (f : ℂ → ℂ) :
    singularMeasure f ⟂ᵥ (circleMeasure 0 1).toENNRealVectorMeasure :=
  SignedMeasure.mutuallySingular_singularPart _ _

instance (f : ℂ → ℂ) : IsFiniteMeasure (singularMeasure₁ f) :=
  (singularMeasure f).toJordanDecomposition.negPart_finite

instance (f : ℂ → ℂ) : IsFiniteMeasure (singularMeasure₂ f) :=
  (singularMeasure f).toJordanDecomposition.posPart_finite

theorem MemNevanlinnaDisc.singularMeasure₁_compl_sphere (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) : singularMeasure₁ f (Metric.sphere 0 1)ᶜ = 0 :=
  (SignedMeasure.totalVariation_apply_eq_zero_iff.mp
    (hf.totalVariation_singularMeasure hf_ne)).2

theorem MemNevanlinnaDisc.singularMeasure₂_compl_sphere (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) : singularMeasure₂ f (Metric.sphere 0 1)ᶜ = 0 :=
  (SignedMeasure.totalVariation_apply_eq_zero_iff.mp
    (hf.totalVariation_singularMeasure hf_ne)).1

theorem singularMeasure₁_mutuallySingular_circleMeasure (f : ℂ → ℂ) :
    singularMeasure₁ f ⟂ₘ circleMeasure 0 1 :=
  (SignedMeasure.mutuallySingular_toENNRealVectorMeasure_iff.mp
    (singularMeasure_mutuallySingular f)).2

theorem singularMeasure₂_mutuallySingular_circleMeasure (f : ℂ → ℂ) :
    singularMeasure₂ f ⟂ₘ circleMeasure 0 1 :=
  (SignedMeasure.mutuallySingular_toENNRealVectorMeasure_iff.mp
    (singularMeasure_mutuallySingular f)).1

theorem singularMeasure₁_mutuallySingular_singularMeasure₂ (f : ℂ → ℂ) :
    singularMeasure₁ f ⟂ₘ singularMeasure₂ f :=
  (singularMeasure f).toJordanDecomposition.mutuallySingular.symm

/-- The unimodular constant is unimodular. -/
theorem MemNevanlinnaDisc.norm_unimodularConstant (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) : ‖unimodularConstant f‖ = 1 := by
  have h0 : (0 : ℂ) ∈ unitDisc := Metric.mem_ball_self one_pos
  have han : AnalyticAt ℂ f 0 := (Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp hf.1) 0 h0
  -- The zero of `f` at `0` has finite order, so the leading coefficient is nonzero.
  have hord : meromorphicOrderAt f 0 ≠ ⊤ := by
    rw [han.meromorphicOrderAt_eq]
    simpa using (hf.blaschkeCondition hf_ne).ne_top h0
  have hc := han.meromorphicAt.meromorphicTrailingCoeffAt_ne_zero hord
  rw [unimodularConstant, norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.mpr hc)

/-- The outer factor is an outer function. -/
theorem MemNevanlinnaDisc.isOuterFunction_outerFactor (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) : IsOuterFunction (outerFactor f) :=
  ⟨_, hf.integrable_log_norm_boundaryValue hf_ne, 1, norm_one, fun _ _ => (one_mul _).symm⟩

end Properties

/-! ### Garnett II.5.5 with explicit factors -/

section Factorization

variable {f : ℂ → ℂ}

/-- **Garnett II.5.5 (existence).** A nonzero Nevanlinna function is the product of its canonical
factors on the disc: `f = C * B * O * S₁ / S₂`.

The argument follows Garnett: `f = B g` (II.5.2), `log |g| = P[log |f*| dσ + μ_s]` by (5.3), so
`|g| = |O S₁ / S₂|`. Garnett takes a single-valued `log g`; here instead `g / (O S₁ / S₂)` has
modulus one, hence is a unimodular constant by the maximum modulus principle. Comparing leading
coefficients at `0` identifies that constant with `unimodularConstant f`. -/
theorem MemNevanlinnaDisc.eq_canonicalFactorization (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) :
    ∀ z ∈ unitDisc, f z = unimodularConstant f * BlaschkeProduct (analyticOrderAt f) z *
      outerFactor f z * singularFunction (singularMeasure₁ f) z /
        singularFunction (singularMeasure₂ f) z := by
  set σ := circleMeasure 0 1
  set k : ℂ → ℝ := fun ζ => Real.log ‖boundaryValue f ζ‖ with hk_def
  set B := BlaschkeProduct (analyticOrderAt f) with hB_def
  have hk : Integrable k σ := hf.integrable_log_norm_boundaryValue hf_ne
  have hB := hf.blaschkeCondition hf_ne
  have h0 : (0 : ℂ) ∈ unitDisc := Metric.mem_ball_self one_pos
  have hσ : σ (Metric.sphere 0 1)ᶜ = 0 := circleMeasure_compl_sphere zero_le_one
  -- II.5.2: `f = B g` with `g` zero-free and `log |g|` the least harmonic majorant of `log |f|`.
  have hgN := hf.memNevanlinnaDisc_blaschkeQuotient hf_ne
  have hg_ne := hf.blaschkeQuotient_ne_zero hf_ne
  have hfg := hf.eq_blaschkeProduct_mul_blaschkeQuotient hf_ne
  set g := blaschkeQuotient f
  -- (5.3): that majorant is `P[k dσ + μ_s]` with `k = log |f*|` and `μ_s = singularMeasure f`.
  set μs := singularMeasure f with hμs
  have hμs_circ : μs.totalVariation (Metric.sphere 0 1)ᶜ = 0 :=
    hf.totalVariation_singularMeasure hf_ne
  have hmaj : k ∂ᵥ σ + μs = majorantMeasure f := hf.majorantMeasure_eq hf_ne
  have hlog : ∀ z ∈ unitDisc, Real.log ‖g z‖ = P[0; k ∂ᵥ σ + μs] z := fun z hz => by
    rw [hmaj]
    exact (hf.majorantMeasure_spec hf_ne).2 hz
  -- (5.7): `μ_s = μ₂ - μ₁` with `μ₂ = μ_s⁺` and `μ₁ = μ_s⁻`.
  set μ₁ := μs.toJordanDecomposition.negPart with hμ₁
  set μ₂ := μs.toJordanDecomposition.posPart with hμ₂
  have hcirc₁ : μ₁ (Metric.sphere 0 1)ᶜ = 0 := hf.singularMeasure₁_compl_sphere hf_ne
  have hcirc₂ : μ₂ (Metric.sphere 0 1)ᶜ = 0 := hf.singularMeasure₂_compl_sphere hf_ne
  have : IsFiniteMeasure μ₁ := μs.toJordanDecomposition.negPart_finite
  have : IsFiniteMeasure μ₂ := μs.toJordanDecomposition.posPart_finite
  -- `|g| = |O_k S₁ / S₂|` on the disc, by comparing `log |g| = P[k] + P[μ₂] - P[μ₁]`.
  set Q : ℂ → ℂ := fun z => outerFunction k z * singularFunction μ₁ z / singularFunction μ₂ z
    with hQ_def
  have hQ_ne : ∀ z, Q z ≠ 0 :=
    fun z => div_ne_zero (mul_ne_zero (outerFunction_ne_zero k z)
      (singularFunction_ne_zero μ₁ z)) (singularFunction_ne_zero μ₂ z)
  have hQ_an : AnalyticOn ℂ Q unitDisc :=
    ((analyticOn_outerFunction hk).mul (analyticOn_singularFunction hcirc₁)).div
      (analyticOn_singularFunction hcirc₂) fun z _ => singularFunction_ne_zero μ₂ z
  have hnorm : ∀ z ∈ unitDisc, ‖g z‖ = ‖Q z‖ := by
    intro z hz
    have hsplit : P[0; k ∂ᵥ σ + μs] z = P[0; k ∂ᵥ σ] z +
        (P[0; μ₂.toSignedMeasure] z - P[0; μ₁.toSignedMeasure] z) := by
      rw [poissonIntegral_add (integrable_poissonKernel_withDensityᵥ hσ hz hk)
          (integrable_poissonKernel_totalVariation hμs_circ hz),
        poissonIntegral_eq_posPart_sub_negPart
          (integrable_poissonKernel_totalVariation hμs_circ hz),
        poissonIntegral_toSignedMeasure_apply, poissonIntegral_toSignedMeasure_apply]
    rw [← Real.exp_log (norm_pos_iff.mpr (hg_ne z hz)), hlog z hz, hsplit, hQ_def, norm_div,
      norm_mul, norm_outerFunction hk hz, norm_singularFunction hcirc₁ hz,
      norm_singularFunction hcirc₂ hz, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  -- `g / Q` is analytic on the disc with modulus one, hence a unimodular constant `c`.
  set u : ℂ → ℂ := fun z => g z / Q z with hu
  have hu_an : AnalyticOn ℂ u unitDisc := hgN.1.div hQ_an fun z _ => hQ_ne z
  have hu_norm : ∀ z ∈ unitDisc, ‖u z‖ = 1 := fun z hz => by
    rw [hu, norm_div, hnorm z hz, div_self (norm_ne_zero_iff.mpr (hQ_ne z))]
  have hconst : Set.EqOn u (Function.const ℂ (u 0)) unitDisc :=
    eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      Metric.isOpen_ball hu_an.differentiableOn h0
      (isMaxOn_iff.mpr fun z hz => by simp [hu_norm z hz, hu_norm 0 h0])
  set c := u 0 with hc
  have hfac : ∀ z ∈ unitDisc, f z = B z * (c * Q z) := fun z hz => by
    rw [hfg z hz, (div_eq_iff (hQ_ne z)).mp (hconst hz)]
    rfl
  -- The leading coefficient of `f` at `0` is `c` times that of `B` times `Q 0`, both positive.
  obtain ⟨r, hr, hBr⟩ :=
    BlaschkeCondition.exists_pos_meromorphicTrailingCoeffAt_blaschkeProduct hB
  have hQ0 : Q 0 = (Real.exp (∫ ζ, k ζ ∂σ) * Real.exp (-μ₁.real Set.univ) /
      Real.exp (-μ₂.real Set.univ) : ℝ) := by
    rw [hQ_def]
    simp only
    rw [outerFunction_zero, singularFunction_zero hcirc₁, singularFunction_zero hcirc₂]
    push_cast
    rfl
  set t : ℝ := Real.exp (∫ ζ, k ζ ∂σ) * Real.exp (-μ₁.real Set.univ) /
      Real.exp (-μ₂.real Set.univ) with ht_def
  have ht : 0 < t := by positivity
  have hcQ_an : AnalyticAt ℂ (fun z => c * Q z) 0 :=
    analyticAt_const.mul ((Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp hQ_an) 0 h0)
  have hlead : meromorphicTrailingCoeffAt f 0 = r * (c * t) := by
    have hev : f =ᶠ[nhdsWithin 0 {0}ᶜ] fun z => B z * (c * Q z) :=
      Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h0))
        fun z hz => hfac z hz
    rw [meromorphicTrailingCoeffAt_congr_nhdsNE hev,
      ((analyticOnNhd_blaschkeProduct hB) 0 h0).meromorphicAt.meromorphicTrailingCoeffAt_fun_mul
        hcQ_an.meromorphicAt,
      hcQ_an.meromorphicTrailingCoeffAt_of_ne_zero (mul_ne_zero ?_ (hQ_ne 0)), hBr, hQ0]
    rw [← norm_ne_zero_iff, hc, hu_norm 0 h0]
    exact one_ne_zero
  have hc_norm : ‖c‖ = 1 := hu_norm 0 h0
  have hC : unimodularConstant f = c := by
    rw [unimodularConstant, hlead, norm_mul, norm_mul, hc_norm, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ht.le]
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
  intro z hz
  rw [hC, hfac z hz]
  simp only [hQ_def, outerFactor, singularMeasure₁, singularMeasure₂]
  ring

/-- **Garnett II.5.5 (uniqueness).** In any factorization `f = B * F * S_{ν₁} / S_{ν₂}` on the
disc, with `B` the Blaschke product of the zeros of `f`, `F` outer, and `ν₁, ν₂` finite positive
measures carried by the unit circle, singular to arclength and to each other, the factors are the
canonical ones. -/
theorem MemNevanlinnaDisc.canonicalFactorization_unique (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) {F : ℂ → ℂ} {ν₁ ν₂ : Measure ℂ}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (hF : IsOuterFunction F)
    (hν₁ : ν₁ (Metric.sphere 0 1)ᶜ = 0) (hν₂ : ν₂ (Metric.sphere 0 1)ᶜ = 0)
    (hν₁σ : ν₁ ⟂ₘ circleMeasure 0 1) (hν₂σ : ν₂ ⟂ₘ circleMeasure 0 1) (hν : ν₁ ⟂ₘ ν₂)
    (heq : ∀ z ∈ unitDisc, f z = BlaschkeProduct (analyticOrderAt f) z * F z *
      singularFunction ν₁ z / singularFunction ν₂ z) :
    ν₁ = singularMeasure₁ f ∧ ν₂ = singularMeasure₂ f ∧
      ∀ z ∈ unitDisc, F z = unimodularConstant f * outerFactor f z := by
  -- The canonical factorization `f = B * F' * S_{μ₁} / S_{μ₂}`, with `F' = C * O`.
  have heq' : ∀ z ∈ unitDisc, f z = BlaschkeProduct (analyticOrderAt f) z *
      (fun z => unimodularConstant f * outerFactor f z) z *
        singularFunction (singularMeasure₁ f) z / singularFunction (singularMeasure₂ f) z :=
    fun z hz => by
      rw [hf.eq_canonicalFactorization hf_ne z hz]
      ring
  have hB := hf.blaschkeCondition hf_ne
  set B := BlaschkeProduct (analyticOrderAt f) with hB_def
  set F' : ℂ → ℂ := fun z => unimodularConstant f * outerFactor f z with hF'_def
  set μ₁ := singularMeasure₁ f with hμ₁_def
  set μ₂ := singularMeasure₂ f with hμ₂_def
  have hF' : IsOuterFunction F' :=
    ⟨_, hf.integrable_log_norm_boundaryValue hf_ne, _, hf.norm_unimodularConstant hf_ne,
      fun _ _ => rfl⟩
  have hμ₁ : μ₁ (Metric.sphere 0 1)ᶜ = 0 := hf.singularMeasure₁_compl_sphere hf_ne
  have hμ₂ : μ₂ (Metric.sphere 0 1)ᶜ = 0 := hf.singularMeasure₂_compl_sphere hf_ne
  have hμ₁σ : μ₁ ⟂ₘ circleMeasure 0 1 := singularMeasure₁_mutuallySingular_circleMeasure f
  have hμ₂σ : μ₂ ⟂ₘ circleMeasure 0 1 := singularMeasure₂_mutuallySingular_circleMeasure f
  have hμ : μ₁ ⟂ₘ μ₂ := singularMeasure₁_mutuallySingular_singularMeasure₂ f
  have h0 : (0 : ℂ) ∈ unitDisc := Metric.mem_ball_self one_pos
  have hS : MeasurableSet (Metric.sphere (0 : ℂ) 1)ᶜ := Metric.isClosed_sphere.measurableSet.compl
  have hσ : circleMeasure 0 1 (Metric.sphere 0 1)ᶜ = 0 := circleMeasure_compl_sphere zero_le_one
  -- Cancel `B`: it does not vanish on a punctured neighborhood of `0`, since its order there is
  -- the finite multiplicity of `f` at `0`, and the identity theorem spreads `G = G'` to the disc.
  have hBan : AnalyticOnNhd ℂ B unitDisc := analyticOnNhd_blaschkeProduct hB
  have hBne : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, B z ≠ 0 := by
    refine (hBan 0 h0).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hB0 => ?_
    have hord := analyticOrderAt_blaschkeProduct hB h0
    rw [analyticOrderAt_eq_top.mpr hB0] at hord
    exact hB.ne_top h0 hord.symm
  have hGan : ∀ (G : ℂ → ℂ) (ρ₁ ρ₂ : Measure ℂ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      IsOuterFunction G → ρ₁ (Metric.sphere 0 1)ᶜ = 0 → ρ₂ (Metric.sphere 0 1)ᶜ = 0 →
      AnalyticOnNhd ℂ (fun z => G z * singularFunction ρ₁ z / singularFunction ρ₂ z)
        unitDisc := by
    intro G ρ₁ ρ₂ _ _ hG hρ₁ hρ₂
    exact Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp
      ((hG.analyticOn.mul (analyticOn_singularFunction hρ₁)).div
        (analyticOn_singularFunction hρ₂) fun z _ => singularFunction_ne_zero ρ₂ z)
  have hdiff := (hGan F ν₁ ν₂ hF hν₁ hν₂).sub (hGan F' μ₁ μ₂ hF' hμ₁ hμ₂)
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ,
      (F z * singularFunction ν₁ z / singularFunction ν₂ z -
        F' z * singularFunction μ₁ z / singularFunction μ₂ z) = 0 := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [hBne, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds h0)]
      with z hBz hz
    have hBG : B z * (F z * singularFunction ν₁ z / singularFunction ν₂ z -
        F' z * singularFunction μ₁ z / singularFunction μ₂ z) = 0 := by
      linear_combination (heq z hz).symm.trans (heq' z hz)
    exact (mul_eq_zero.mp hBG).resolve_left hBz
  have hG : ∀ z ∈ unitDisc, F z * singularFunction ν₁ z / singularFunction ν₂ z =
      F' z * singularFunction μ₁ z / singularFunction μ₂ z := fun z hz =>
    sub_eq_zero.mp
      (hdiff.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
        h0 hfreq hz)
  -- `log |G| = P[k dσ + ν₂ - ν₁]` and `log |G'| = P[k' dσ + μ₂ - μ₁]`, so the measures agree.
  have hlogG : ∀ (G : ℂ → ℂ) (ρ₁ ρ₂ : Measure ℂ) [IsFiniteMeasure ρ₁]
      [IsFiniteMeasure ρ₂], IsOuterFunction G → ρ₁ (Metric.sphere 0 1)ᶜ = 0 →
      ρ₂ (Metric.sphere 0 1)ᶜ = 0 → ∃ l : ℂ → ℝ, ∀ z ∈ unitDisc,
        Real.log ‖G z * singularFunction ρ₁ z / singularFunction ρ₂ z‖ =
          P[0; l ∂ᵥ circleMeasure 0 1 + (ρ₂.toSignedMeasure - ρ₁.toSignedMeasure)] z := by
    intro G ρ₁ ρ₂ _ _ hG hρ₁ hρ₂
    obtain ⟨l, hl, hlogF⟩ := hG.exists_log_norm_eq
    refine ⟨l, fun z hz => ?_⟩
    have hG0 : ‖G z‖ ≠ 0 := norm_ne_zero_iff.mpr (hG.ne_zero hz)
    have hS₁ : ‖singularFunction ρ₁ z‖ ≠ 0 := norm_ne_zero_iff.mpr (singularFunction_ne_zero ρ₁ z)
    have hS₂ : ‖singularFunction ρ₂ z‖ ≠ 0 := norm_ne_zero_iff.mpr (singularFunction_ne_zero ρ₂ z)
    rw [norm_div, norm_mul, Real.log_div (mul_ne_zero hG0 hS₁) hS₂,
      Real.log_mul hG0 hS₁, hlogF z hz, log_norm_singularFunction hρ₁ hz,
      log_norm_singularFunction hρ₂ hz,
      poissonIntegral_add (integrable_poissonKernel_withDensityᵥ hσ hz hl)
        ((integrable_poissonKernel_toSignedMeasure hρ₂ hz).sub_vectorMeasure
          (integrable_poissonKernel_toSignedMeasure hρ₁ hz)),
      poissonIntegral_toSignedMeasure_sub hρ₂ hρ₁ hz]
    ring
  obtain ⟨k, hlog⟩ := hlogG F ν₁ ν₂ hF hν₁ hν₂
  obtain ⟨k', hlog'⟩ := hlogG F' μ₁ μ₂ hF' hμ₁ hμ₂
  have hcarried : ∀ (l : ℂ → ℝ) (ρ₁ ρ₂ : Measure ℂ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      ρ₁ (Metric.sphere 0 1)ᶜ = 0 → ρ₂ (Metric.sphere 0 1)ᶜ = 0 →
      SignedMeasure.totalVariation
        (l ∂ᵥ circleMeasure 0 1 + (ρ₂.toSignedMeasure - ρ₁.toSignedMeasure))
        (Metric.sphere 0 1)ᶜ = 0 := by
    intro l ρ₁ ρ₂ _ _ hρ₁ hρ₂
    have hd := (SignedMeasure.totalVariation_apply_eq_zero_iff_forall hS).mp
      (SignedMeasure.totalVariation_withDensityᵥ_apply_eq_zero (f := l) hS hσ)
    have hm := (SignedMeasure.totalVariation_apply_eq_zero_iff_forall hS).mp
      (totalVariation_toSignedMeasure_sub_eq_zero hρ₂ hρ₁)
    refine (SignedMeasure.totalVariation_apply_eq_zero_iff_forall hS).mpr fun A hA hAm => ?_
    rw [add_apply, hd A hA hAm, hm A hA hAm, add_zero]
  have hmeas : k ∂ᵥ circleMeasure 0 1 + (ν₂.toSignedMeasure - ν₁.toSignedMeasure) =
      k' ∂ᵥ circleMeasure 0 1 + (μ₂.toSignedMeasure - μ₁.toSignedMeasure) :=
    eq_of_eqOn_poissonIntegral one_pos
      (hcarried k ν₁ ν₂ hν₁ hν₂) (hcarried k' μ₁ μ₂ hμ₁ hμ₂)
      fun z hz => by rw [← hlog z hz, ← hlog' z hz, hG z hz]
  -- The singular parts `ν₂ - ν₁` and `μ₂ - μ₁` are the signed measures of the Jordan
  -- decompositions `(ν₂, ν₁)` and `(μ₂, μ₁)`; Lebesgue uniqueness identifies them.
  let jν : JordanDecomposition ℂ :=
    { posPart := ν₂, negPart := ν₁, mutuallySingular := hν.symm }
  let jμ : JordanDecomposition ℂ :=
    { posPart := μ₂, negPart := μ₁, mutuallySingular := hμ.symm }
  have hsing : ∀ j : JordanDecomposition ℂ, j.posPart ⟂ₘ circleMeasure 0 1 →
      j.negPart ⟂ₘ circleMeasure 0 1 →
      j.toSignedMeasure ⟂ᵥ (circleMeasure 0 1).toENNRealVectorMeasure := fun j hp hn =>
    SignedMeasure.mutuallySingular_toENNRealVectorMeasure_iff.mpr
      (by rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]; exact ⟨hp, hn⟩)
  have hj : jν.toSignedMeasure = jμ.toSignedMeasure :=
    (SignedMeasure.eq_singularPart _ k (hsing jν hν₂σ hν₁σ) (add_comm _ _)).trans
      ((congrArg (SignedMeasure.singularPart · (circleMeasure 0 1)) hmeas).trans
        (SignedMeasure.eq_singularPart _ k' (hsing jμ hμ₂σ hμ₁σ) (add_comm _ _)).symm)
  -- Jordan uniqueness gives `νⱼ = μⱼ`; dividing out the common singular factors gives `F = F'`.
  have hjj := JordanDecomposition.toSignedMeasure_injective hj
  have h₂ : ν₂ = μ₂ := congrArg JordanDecomposition.posPart hjj
  have h₁ : ν₁ = μ₁ := congrArg JordanDecomposition.negPart hjj
  refine ⟨h₁, h₂, fun z hz => ?_⟩
  have hs : singularFunction μ₁ z / singularFunction μ₂ z ≠ 0 :=
    div_ne_zero (singularFunction_ne_zero μ₁ z) (singularFunction_ne_zero μ₂ z)
  have hGz := hG z hz
  rw [h₁, h₂] at hGz
  show F z = F' z
  exact mul_right_cancel₀ hs (by linear_combination hGz)

end Factorization

/-! ### The decomposition map -/

/-- The data of a canonical factorization `C * B_m * O_k * S_{μ₁} / S_{μ₂}`. -/
structure CanonicalData where
  /-- The unimodular constant `C`. -/
  const : ℂ
  /-- The zero multiplicities `m`, which give the Blaschke product `B_m`. -/
  zeros : ℂ → ℕ∞
  /-- The boundary log-modulus `k`, which gives the outer function `O_k`. -/
  logModulus : ℂ → ℝ
  /-- The singular measure of the numerator. -/
  μ₁ : Measure ℂ
  /-- The singular measure of the denominator. -/
  μ₂ : Measure ℂ

/-- Reassemble a function from canonical data. -/
noncomputable def CanonicalData.toFun (d : CanonicalData) (z : ℂ) : ℂ :=
  d.const * BlaschkeProduct d.zeros z * outerFunction d.logModulus z *
    singularFunction d.μ₁ z / singularFunction d.μ₂ z

/-- Decompose a function into its canonical data. -/
noncomputable def canonicalData (f : ℂ → ℂ) : CanonicalData where
  const := unimodularConstant f
  zeros := analyticOrderAt f
  logModulus := fun ζ => Real.log ‖boundaryValue f ζ‖
  μ₁ := singularMeasure₁ f
  μ₂ := singularMeasure₂ f

/-- Decomposing and reassembling a nonzero Nevanlinna function gives it back on the disc. -/
theorem MemNevanlinnaDisc.toFun_canonicalData {f : ℂ → ℂ} (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) : ∀ z ∈ unitDisc, (canonicalData f).toFun z = f z :=
  fun z hz => (hf.eq_canonicalFactorization hf_ne z hz).symm

end Nevanlinna
