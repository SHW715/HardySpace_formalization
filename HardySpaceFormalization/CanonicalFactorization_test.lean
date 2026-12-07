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

/-! ### General lemmas -/

/-- Two analytic functions of equal modulus on a connected open set, the second zero-free, differ
by a unimodular constant: their quotient has constant modulus `1`, hence is constant by the
maximum modulus principle. -/
theorem AnalyticOn.exists_eq_const_mul_of_norm_eq {g h : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPreconnected U) (hUo : IsOpen U)
    (hg : AnalyticOn ℂ g U) (hh : AnalyticOn ℂ h U) (hh0 : ∀ z ∈ U, h z ≠ 0)
    (hnorm : ∀ z ∈ U, ‖g z‖ = ‖h z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ U, g z = c * h z := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨1, norm_one, fun z hz => hz.elim⟩
  set u : ℂ → ℂ := fun z => g z / h z with hu
  have hu_norm : ∀ z ∈ U, ‖u z‖ = 1 := fun z hz => by
    rw [hu, norm_div, hnorm z hz, div_self (norm_ne_zero_iff.mpr (hh0 z hz))]
  have hconst : Set.EqOn u (Function.const ℂ (u z₀)) U :=
    eqOn_of_isPreconnected_of_isMaxOn_norm hU hUo (hg.div hh hh0).differentiableOn hz₀
      (isMaxOn_iff.mpr fun z hz => by simp [hu_norm z hz, hu_norm z₀ hz₀])
  exact ⟨u z₀, hu_norm z₀ hz₀, fun z hz => (div_eq_iff (hh0 z hz)).mp (hconst hz)⟩

/-- A factor that does not vanish on a punctured neighborhood of a point of a connected open set
can be cancelled: `h G = h G'` forces `G = G'` near that point, hence everywhere by the identity
theorem. -/
theorem AnalyticOnNhd.eqOn_of_mul_eqOn {h G G' : ℂ → ℂ} {U : Set ℂ}
    (hU : IsPreconnected U) (hUo : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hG : AnalyticOnNhd ℂ G U) (hG' : AnalyticOnNhd ℂ G' U)
    (hh : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, h z ≠ 0)
    (heq : ∀ z ∈ U, h z * G z = h z * G' z) :
    Set.EqOn G G' U := by
  have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, (G - G') z = 0 := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [hh, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hz₀)] with z hz hzU
    exact sub_eq_zero.mpr (mul_left_cancel₀ hz (heq z hzU))
  exact fun z hz => sub_eq_zero.mp
    ((hG.sub hG').eqOn_zero_of_preconnected_of_frequently_eq_zero hU hz₀ hfreq hz)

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
  meromorphicTrailingCoeffAt f 0 / ‖meromorphicTrailingCoeffAt f 0‖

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

/-! #### Algebra of the unimodular constant -/

theorem unimodularConstant_mul {g : ℂ → ℂ} (hf : MeromorphicAt f 0) (hg : MeromorphicAt g 0) :
    unimodularConstant (fun z => f z * g z) = unimodularConstant f * unimodularConstant g := by
  rw [unimodularConstant, unimodularConstant, unimodularConstant,
    hf.meromorphicTrailingCoeffAt_fun_mul hg, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

theorem unimodularConstant_inv :
    unimodularConstant (fun z => (f z)⁻¹) = (unimodularConstant f)⁻¹ := by
  rw [unimodularConstant, unimodularConstant, meromorphicTrailingCoeffAt_fun_inv, norm_inv,
    Complex.ofReal_inv, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_inv, inv_inv]

theorem unimodularConstant_const {c : ℂ} (hc : ‖c‖ = 1) :
    unimodularConstant (fun _ => c) = c := by
  rw [unimodularConstant, meromorphicTrailingCoeffAt_const, hc, Complex.ofReal_one, div_one]

theorem unimodularConstant_congr {g : ℂ → ℂ} (h : f =ᶠ[nhdsWithin 0 {0}ᶜ] g) :
    unimodularConstant f = unimodularConstant g := by
  rw [unimodularConstant, unimodularConstant, meromorphicTrailingCoeffAt_congr_nhdsNE h]

/-- A positive real leading coefficient at `0` has phase `1`. -/
theorem unimodularConstant_eq_one_of_eq_pos {r : ℝ} (hr : 0 < r)
    (h : meromorphicTrailingCoeffAt f 0 = r) : unimodularConstant f = 1 := by
  rw [unimodularConstant, h, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact div_self (by exact_mod_cast hr.ne')

/-! #### The factors have unimodular constant `1` -/

/-- The leading coefficient of a Blaschke product at `0` is positive. -/
theorem unimodularConstant_blaschkeProduct {m : ℂ → ℕ∞} (hm : BlaschkeCondition m) :
    unimodularConstant (BlaschkeProduct m) = 1 := by
  obtain ⟨r, hr, h⟩ := hm.exists_pos_meromorphicTrailingCoeffAt_blaschkeProduct
  exact unimodularConstant_eq_one_of_eq_pos hr h

/-- `O_k(0) = e^{∫ k dσ} > 0`. -/
theorem unimodularConstant_outerFunction {k : ℂ → ℝ} (hk : Integrable k (circleMeasure 0 1)) :
    unimodularConstant (outerFunction k) = 1 := by
  have han : AnalyticAt ℂ (outerFunction k) 0 :=
    (Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp (analyticOn_outerFunction hk)) 0
      (Metric.mem_ball_self one_pos)
  refine unimodularConstant_eq_one_of_eq_pos (Real.exp_pos (∫ ζ, k ζ ∂circleMeasure 0 1)) ?_
  rw [han.meromorphicTrailingCoeffAt_of_ne_zero (outerFunction_ne_zero k 0), outerFunction_zero]

/-- `S_μ(0) = e^{-μ(T)} > 0`. -/
theorem unimodularConstant_singularFunction {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (Metric.sphere 0 1)ᶜ = 0) : unimodularConstant (singularFunction μ) = 1 := by
  have han : AnalyticAt ℂ (singularFunction μ) 0 :=
    (Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp (analyticOn_singularFunction hμ)) 0
      (Metric.mem_ball_self one_pos)
  refine unimodularConstant_eq_one_of_eq_pos (Real.exp_pos (-μ.real Set.univ)) ?_
  rw [han.meromorphicTrailingCoeffAt_of_ne_zero (singularFunction_ne_zero μ 0),
    singularFunction_zero hμ]

/-- The outer factor is an outer function. -/
theorem MemNevanlinnaDisc.isOuterFunction_outerFactor (hf : MemNevanlinnaDisc f)
    (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) : IsOuterFunction (outerFactor f) :=
  ⟨_, hf.integrable_log_norm_boundaryValue hf_ne, 1, norm_one, fun _ _ => (one_mul _).symm⟩

-- # Here are some properties that specifically dedicated to proof of Canonical factoriaztion

/-- `log |O_k S_{ρ₁} / S_{ρ₂}| = P[k dσ + (ρ₂ - ρ₁)]` on the disc, since `log |O_k| = P[k dσ]`
and `log |S_ρ| = -P[ρ]`. -/
theorem log_norm_outerFunction_mul_singularFunction_div {k : ℂ → ℝ}
    (hk : Integrable k (circleMeasure 0 1)) {ρ₁ ρ₂ : Measure ℂ}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (hρ₁ : ρ₁ (Metric.sphere 0 1)ᶜ = 0) (hρ₂ : ρ₂ (Metric.sphere 0 1)ᶜ = 0)
    {z : ℂ} (hz : z ∈ unitDisc) :
    Real.log ‖outerFunction k z * singularFunction ρ₁ z / singularFunction ρ₂ z‖ =
      P[0; k ∂ᵥ circleMeasure 0 1 + (ρ₂.toSignedMeasure - ρ₁.toSignedMeasure)] z := by
  have hO : ‖outerFunction k z‖ ≠ 0 := norm_ne_zero_iff.mpr (outerFunction_ne_zero k z)
  have hS₁ : ‖singularFunction ρ₁ z‖ ≠ 0 := norm_ne_zero_iff.mpr (singularFunction_ne_zero ρ₁ z)
  have hS₂ : ‖singularFunction ρ₂ z‖ ≠ 0 := norm_ne_zero_iff.mpr (singularFunction_ne_zero ρ₂ z)
  rw [norm_div, norm_mul, Real.log_div (mul_ne_zero hO hS₁) hS₂, Real.log_mul hO hS₁,
    log_norm_outerFunction hk hz, log_norm_singularFunction hρ₁ hz,
    log_norm_singularFunction hρ₂ hz,
    poissonIntegral_add
      (integrable_poissonKernel_withDensityᵥ (circleMeasure_compl_sphere zero_le_one) hz hk)
      ((integrable_poissonKernel_toSignedMeasure hρ₂ hz).sub_vectorMeasure
        (integrable_poissonKernel_toSignedMeasure hρ₁ hz)),
    poissonIntegral_toSignedMeasure_sub hρ₂ hρ₁ hz]
  ring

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
  -- II.5.2: `f = B g` with `g` zero-free and `log |g|` the least harmonic majorant of `log |f|`.
  have hgN := hf.memNevanlinnaDisc_blaschkeQuotient hf_ne
  have hg_ne := hf.blaschkeQuotient_ne_zero hf_ne
  have hfg := hf.eq_blaschkeProduct_mul_blaschkeQuotient hf_ne
  set g := blaschkeQuotient f
  -- (5.3): that majorant is `P[k dσ + μ_s]` with `k = log |f*|` and `μ_s = singularMeasure f`.
  set μs := singularMeasure f with hμs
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
  have hμs_eq : μs = μ₂.toSignedMeasure - μ₁.toSignedMeasure :=
    (SignedMeasure.toSignedMeasure_toJordanDecomposition μs).symm
  have hnorm : ∀ z ∈ unitDisc, ‖g z‖ = ‖Q z‖ := fun z hz => by
    have hQlog : Real.log ‖Q z‖ = P[0; k ∂ᵥ σ + μs] z := by
      rw [hμs_eq]
      exact log_norm_outerFunction_mul_singularFunction_div hk hcirc₁ hcirc₂ hz
    rw [← Real.exp_log (norm_pos_iff.mpr (hg_ne z hz)),
      ← Real.exp_log (norm_pos_iff.mpr (hQ_ne z)), hlog z hz, hQlog]
  -- `|g| = |Q|`, so `g = c Q` with `|c| = 1` by the maximum modulus principle.
  obtain ⟨c, hc_norm, hgc⟩ := hgN.1.exists_eq_const_mul_of_norm_eq
    (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hQ_an (fun z _ => hQ_ne z) hnorm
  have hfac : ∀ z ∈ unitDisc, f z = B z * (c * Q z) := fun z hz => by rw [hfg z hz, hgc z hz]
  -- Near `0`, `f = c * B * O_k * S₁ * S₂⁻¹`, and every factor but `c` has unimodular constant `1`.
  have hmero : ∀ {F : ℂ → ℂ}, AnalyticOn ℂ F unitDisc → MeromorphicAt F 0 := fun hF =>
    ((Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp hF) 0 h0).meromorphicAt
  have hB0 : MeromorphicAt B 0 := ((analyticOnNhd_blaschkeProduct hB) 0 h0).meromorphicAt
  have hO0 := hmero (analyticOn_outerFunction hk)
  have hS₁0 := hmero (analyticOn_singularFunction hcirc₁)
  have hS₂0 := hmero (analyticOn_singularFunction hcirc₂)
  have hBu : unimodularConstant B = 1 := unimodularConstant_blaschkeProduct hB
  have hev : f =ᶠ[nhdsWithin 0 {0}ᶜ] fun z => c * (B z * (outerFunction k z *
      (singularFunction μ₁ z * (singularFunction μ₂ z)⁻¹))) :=
    Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h0))
      fun z hz => by rw [hfac z hz]; simp only [hQ_def]; ring
  have hC : unimodularConstant f = c := by
    rw [unimodularConstant_congr hev,
      unimodularConstant_mul analyticAt_const.meromorphicAt
        (hB0.fun_mul (hO0.fun_mul (hS₁0.fun_mul hS₂0.fun_inv))),
      unimodularConstant_mul hB0 (hO0.fun_mul (hS₁0.fun_mul hS₂0.fun_inv)),
      unimodularConstant_mul hO0 (hS₁0.fun_mul hS₂0.fun_inv),
      unimodularConstant_mul hS₁0 hS₂0.fun_inv, unimodularConstant_inv,
      unimodularConstant_const hc_norm, hBu, unimodularConstant_outerFunction hk,
      unimodularConstant_singularFunction hcirc₁, unimodularConstant_singularFunction hcirc₂]
    simp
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
  have hGan : ∀ (G : ℂ → ℂ) (ρ₁ ρ₂ : Measure ℂ) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      IsOuterFunction G → ρ₁ (Metric.sphere 0 1)ᶜ = 0 → ρ₂ (Metric.sphere 0 1)ᶜ = 0 →
      AnalyticOnNhd ℂ (fun z => G z * singularFunction ρ₁ z / singularFunction ρ₂ z)
        unitDisc := by
    intro G ρ₁ ρ₂ _ _ hG hρ₁ hρ₂
    exact Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp
      ((hG.analyticOn.mul (analyticOn_singularFunction hρ₁)).div
        (analyticOn_singularFunction hρ₂) fun z _ => singularFunction_ne_zero ρ₂ z)
  -- Cancel `B`, whose zeros are isolated, from `B G = f = B G'`.
  have hG : ∀ z ∈ unitDisc, F z * singularFunction ν₁ z / singularFunction ν₂ z =
      F' z * singularFunction μ₁ z / singularFunction μ₂ z :=
    AnalyticOnNhd.eqOn_of_mul_eqOn (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball h0
      (hGan F ν₁ ν₂ hF hν₁ hν₂) (hGan F' μ₁ μ₂ hF' hμ₁ hμ₂)
      (hB.eventually_ne_zero_blaschkeProduct h0)
      fun z hz => by linear_combination (heq z hz).symm.trans (heq' z hz)
  -- `log |G| = P[k dσ + ν₂ - ν₁]` and `log |G'| = P[k' dσ + μ₂ - μ₁]`, so the measures agree.
  have hlogG : ∀ (G : ℂ → ℂ) (ρ₁ ρ₂ : Measure ℂ) [IsFiniteMeasure ρ₁]
      [IsFiniteMeasure ρ₂], IsOuterFunction G → ρ₁ (Metric.sphere 0 1)ᶜ = 0 →
      ρ₂ (Metric.sphere 0 1)ᶜ = 0 → ∃ l : ℂ → ℝ, ∀ z ∈ unitDisc,
        Real.log ‖G z * singularFunction ρ₁ z / singularFunction ρ₂ z‖ =
          P[0; l ∂ᵥ circleMeasure 0 1 + (ρ₂.toSignedMeasure - ρ₁.toSignedMeasure)] z := by
    intro G ρ₁ ρ₂ _ _ hG hρ₁ hρ₂
    obtain ⟨l, hl, c, hc, hGc⟩ := hG
    refine ⟨l, fun z hz => ?_⟩
    rw [hGc z hz, mul_assoc, mul_div_assoc, norm_mul, hc, one_mul]
    exact log_norm_outerFunction_mul_singularFunction_div hl hρ₁ hρ₂ hz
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

/-- **Garnett II.5.5 (converse).** Every function of the form (5.10) is in `N`: canonical data with
`m` satisfying the Blaschke condition, `k` integrable, and `μ₁, μ₂` finite, carried by the unit
circle and singular to arclength reassembles, extended by zero outside the disc, to a Nevanlinna
function. The constant need not be unimodular, and `μ₁, μ₂` need not be mutually singular.

Garnett majorizes `log |f|` by a Poisson integral and applies Theorem 5.1. Here instead each factor
lies in `N` (`B, S₁ ∈ H^∞`, `O_k ∈ N`, and `1 / S₂ ∈ N` since `S₂` has no zeros), and `N` is closed
under scalar multiplication and products. -/
theorem CanonicalData.memNevanlinnaDisc_indicator_toFun (d : CanonicalData)
    (hm : BlaschkeCondition d.zeros) (hk : Integrable d.logModulus (circleMeasure 0 1))
    [IsFiniteMeasure d.μ₁] [IsFiniteMeasure d.μ₂]
    (h₁ : d.μ₁ (Metric.sphere 0 1)ᶜ = 0) (h₂ : d.μ₂ (Metric.sphere 0 1)ᶜ = 0)
    (h₁σ : d.μ₁ ⟂ₘ circleMeasure 0 1) (h₂σ : d.μ₂ ⟂ₘ circleMeasure 0 1) :
    MemNevanlinnaDisc (unitDisc.indicator d.toFun) := by
  have hB : MemNevanlinnaDisc (unitDisc.indicator (BlaschkeProduct d.zeros)) :=
    memNevanlinnaDisc_of_memHpDisc (by simp) (memHpDisc_blaschkeProduct hm)
  have hS₁ := isSingularFunction_singularFunction h₁ h₁σ
  have hS₂ := isSingularFunction_singularFunction h₂ h₂σ
  have hS₁N : MemNevanlinnaDisc (unitDisc.indicator (singularFunction d.μ₁)) :=
    memNevanlinnaDisc_of_memHpDisc (by simp) hS₁.memHpDisc_indicator
  have hS₂N : MemNevanlinnaDisc (unitDisc.indicator (singularFunction d.μ₂))⁻¹ :=
    (memNevanlinnaDisc_of_memHpDisc (by simp) hS₂.memHpDisc_indicator).inv fun z hz => by
      rw [Set.indicator_of_mem hz]
      exact hS₂.ne_zero hz
  have heq : unitDisc.indicator d.toFun =
      d.const • (unitDisc.indicator (BlaschkeProduct d.zeros) *
        unitDisc.indicator (outerFunction d.logModulus) *
        unitDisc.indicator (singularFunction d.μ₁) *
        (unitDisc.indicator (singularFunction d.μ₂))⁻¹) := by
    funext z
    by_cases hz : z ∈ unitDisc
    · simp only [Set.indicator_of_mem hz, Pi.smul_apply, Pi.mul_apply, Pi.inv_apply,
        smul_eq_mul, CanonicalData.toFun]
      ring
    · simp [Set.indicator_of_notMem hz]
  rw [heq]
  exact (((hB.mul (isOuterFunction_outerFunction hk).memNevanlinnaDisc_indicator).mul hS₁N).mul
    hS₂N).smul d.const

/-! ### Canonical factorization -/

/-- `IsCanonicalFactorization f d` asserts that `f = C * B_m * O_k * S_{μ₁} / S_{μ₂}` on the disc
is a canonical factorization in the sense of Garnett II.5.5, formula (5.10): the constant is
unimodular, the multiplicities satisfy the Blaschke condition, the boundary log-modulus is
integrable, and `μ₁, μ₂` are finite positive measures carried by the unit circle, singular to
arclength and to each other. Values of `f` outside the disc are unrestricted. -/
structure IsCanonicalFactorization (f : ℂ → ℂ) (d : CanonicalData) : Prop where
  norm_const : ‖d.const‖ = 1
  blaschkeCondition : BlaschkeCondition d.zeros
  integrable_logModulus : Integrable d.logModulus (circleMeasure 0 1)
  isFiniteMeasure₁ : IsFiniteMeasure d.μ₁
  isFiniteMeasure₂ : IsFiniteMeasure d.μ₂
  measure_compl_sphere₁ : d.μ₁ (Metric.sphere 0 1)ᶜ = 0
  measure_compl_sphere₂ : d.μ₂ (Metric.sphere 0 1)ᶜ = 0
  mutuallySingular_circleMeasure₁ : d.μ₁ ⟂ₘ circleMeasure 0 1
  mutuallySingular_circleMeasure₂ : d.μ₂ ⟂ₘ circleMeasure 0 1
  mutuallySingular : d.μ₁ ⟂ₘ d.μ₂
  eqOn : ∀ z ∈ unitDisc, f z = d.toFun z

/-- A Blaschke product only depends on the multiplicities in the disc. -/
theorem blaschkeProduct_congr {m m' : ℂ → ℕ∞} (h : ∀ a ∈ Metric.ball (0 : ℂ) 1, m a = m' a) :
    BlaschkeProduct m = BlaschkeProduct m' := by
  have h0 := h 0 (Metric.mem_ball_self one_pos)
  have hfac : ∀ a : Metric.ball (0 : ℂ) 1, blaschkeProductFactor m a = blaschkeProductFactor m' a :=
    fun a => by simp only [blaschkeProductFactor, h a a.2]
  funext w
  simp only [BlaschkeProduct, h0, hfac]

/-- **Garnett II.5.5 (existence).** A nonzero Nevanlinna function has the canonical factorization
given by its canonical data. -/
theorem MemNevanlinnaDisc.isCanonicalFactorization_canonicalData {f : ℂ → ℂ}
    (hf : MemNevanlinnaDisc f) (hf_ne : ∃ z ∈ unitDisc, f z ≠ 0) :
    IsCanonicalFactorization f (canonicalData f) where
  norm_const := hf.norm_unimodularConstant hf_ne
  blaschkeCondition := hf.blaschkeCondition hf_ne
  integrable_logModulus := hf.integrable_log_norm_boundaryValue hf_ne
  isFiniteMeasure₁ := inferInstanceAs (IsFiniteMeasure (singularMeasure₁ f))
  isFiniteMeasure₂ := inferInstanceAs (IsFiniteMeasure (singularMeasure₂ f))
  measure_compl_sphere₁ := hf.singularMeasure₁_compl_sphere hf_ne
  measure_compl_sphere₂ := hf.singularMeasure₂_compl_sphere hf_ne
  mutuallySingular_circleMeasure₁ := singularMeasure₁_mutuallySingular_circleMeasure f
  mutuallySingular_circleMeasure₂ := singularMeasure₂_mutuallySingular_circleMeasure f
  mutuallySingular := singularMeasure₁_mutuallySingular_singularMeasure₂ f
  eqOn z hz := (hf.toFun_canonicalData hf_ne z hz).symm

/-- **Garnett II.5.5 (converse).** A function with a canonical factorization on the disc,
extended by zero outside the disc, is a Nevanlinna function. -/
theorem IsCanonicalFactorization.memNevanlinnaDisc_indicator {f : ℂ → ℂ} {d : CanonicalData}
    (h : IsCanonicalFactorization f d) : MemNevanlinnaDisc (unitDisc.indicator f) := by
  have := h.isFiniteMeasure₁
  have := h.isFiniteMeasure₂
  rw [Set.indicator_congr h.eqOn]
  exact d.memNevanlinnaDisc_indicator_toFun h.blaschkeCondition h.integrable_logModulus
    h.measure_compl_sphere₁ h.measure_compl_sphere₂ h.mutuallySingular_circleMeasure₁
    h.mutuallySingular_circleMeasure₂

/-- A canonical factorization of a Nevanlinna function `f` is given by the canonical data of `f`:
the constant and the singular measures agree, the multiplicities agree in the disc, and the
boundary log-modulus agrees almost everywhere.

The proof reduces to `canonicalFactorization_unique` with the outer function `C * O_k`: this
identifies the singular measures and gives `C * O_k = C_f * O_{log |f*|}`. Comparing unimodular
constants gives `C = C_f`, hence `O_k = O_{log |f*|}`, and comparing the Poisson integrals of the
log-moduli gives `k = log |f*|` almost everywhere. -/
theorem IsCanonicalFactorization.canonicalData_eq {f : ℂ → ℂ} {d : CanonicalData}
    (h : IsCanonicalFactorization f d) (hf : MemNevanlinnaDisc f) :
    (canonicalData f).const = d.const ∧
      (∀ w ∈ unitDisc, (canonicalData f).zeros w = d.zeros w) ∧
      (canonicalData f).logModulus =ᵐ[circleMeasure 0 1] d.logModulus ∧
      (canonicalData f).μ₁ = d.μ₁ ∧ (canonicalData f).μ₂ = d.μ₂ := by
  have := h.isFiniteMeasure₁
  have := h.isFiniteMeasure₂
  have h0 : (0 : ℂ) ∈ unitDisc := Metric.mem_ball_self one_pos
  have hm := h.blaschkeCondition
  have hk := h.integrable_logModulus
  -- `d.toFun = B * G` with `G = C * O_k * S₁ / S₂` analytic and zero-free on the disc.
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ z, G z = d.const * outerFunction d.logModulus z *
      singularFunction d.μ₁ z / singularFunction d.μ₂ z := ⟨_, fun _ => rfl⟩
  have hc0 : d.const ≠ 0 := norm_ne_zero_iff.mp (by rw [h.norm_const]; exact one_ne_zero)
  have hG_ne : ∀ z, G z ≠ 0 := fun z => by
    rw [hG]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hc0 (outerFunction_ne_zero _ z))
      (singularFunction_ne_zero _ z)) (singularFunction_ne_zero _ z)
  have hG_an : AnalyticOnNhd ℂ G unitDisc := by
    rw [show G = _ from funext hG]
    exact Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp
      (((analyticOn_const.mul (analyticOn_outerFunction hk)).mul
        (analyticOn_singularFunction h.measure_compl_sphere₁)).div
        (analyticOn_singularFunction h.measure_compl_sphere₂)
        fun z _ => singularFunction_ne_zero _ z)
  have hfBG : ∀ z ∈ unitDisc, f z = (BlaschkeProduct d.zeros * G) z := fun z hz => by
    rw [h.eqOn z hz, Pi.mul_apply, hG, CanonicalData.toFun]
    ring
  -- The zeros of `f` in the disc are those of `B`, so `f` has the Blaschke product `B`.
  have hzeros : ∀ w ∈ unitDisc, analyticOrderAt f w = d.zeros w := fun w hw => by
    rw [analyticOrderAt_congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hfBG),
      analyticOrderAt_mul (analyticOnNhd_blaschkeProduct hm w hw) (hG_an w hw),
      (hG_an w hw).analyticOrderAt_eq_zero.mpr (hG_ne w), add_zero,
      analyticOrderAt_blaschkeProduct hm hw]
  have hBeq : BlaschkeProduct (analyticOrderAt f) = BlaschkeProduct d.zeros :=
    blaschkeProduct_congr hzeros
  -- `f` is not identically zero, since `B` is not.
  obtain ⟨z₁, hBz₁, hz₁⟩ := ((hm.eventually_ne_zero_blaschkeProduct h0).and
    (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds h0))).exists
  have hf_ne : ∃ z ∈ unitDisc, f z ≠ 0 :=
    ⟨z₁, hz₁, by rw [hfBG z₁ hz₁]; exact mul_ne_zero hBz₁ (hG_ne z₁)⟩
  -- The uniqueness theorem with the outer function `C * O_k`.
  obtain ⟨h₁, h₂, hF⟩ := hf.canonicalFactorization_unique hf_ne
    (F := fun z => d.const * outerFunction d.logModulus z)
    ⟨d.logModulus, hk, d.const, h.norm_const, fun _ _ => rfl⟩
    h.measure_compl_sphere₁ h.measure_compl_sphere₂ h.mutuallySingular_circleMeasure₁
    h.mutuallySingular_circleMeasure₂ h.mutuallySingular
    (fun z hz => by
      rw [hBeq, hfBG z hz, Pi.mul_apply, hG]
      ring)
  -- Comparing unimodular constants in `C * O_k = C_f * O_{log |f*|}` gives `C = C_f`.
  have hk' := hf.integrable_log_norm_boundaryValue hf_ne
  have hO0 : MeromorphicAt (outerFunction d.logModulus) 0 :=
    ((Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp (analyticOn_outerFunction hk)) 0
      h0).meromorphicAt
  have hO0' : MeromorphicAt (outerFactor f) 0 :=
    ((Metric.isOpen_ball.analyticOn_iff_analyticOnNhd.mp (analyticOn_outerFunction hk')) 0
      h0).meromorphicAt
  have hOu : unimodularConstant (outerFactor f) = 1 := unimodularConstant_outerFunction hk'
  have hC : unimodularConstant f = d.const := by
    have hCO := unimodularConstant_congr (f := fun z => d.const * outerFunction d.logModulus z)
      (g := fun z => unimodularConstant f * outerFactor f z)
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h0)) hF)
    rw [unimodularConstant_mul analyticAt_const.meromorphicAt hO0,
      unimodularConstant_mul analyticAt_const.meromorphicAt hO0',
      unimodularConstant_const h.norm_const,
      unimodularConstant_const (hf.norm_unimodularConstant hf_ne),
      unimodularConstant_outerFunction hk, hOu, mul_one, mul_one] at hCO
    exact hCO.symm
  -- Hence `O_k = O_{log |f*|}`, and comparing `log |O|` gives `k = log |f*|` almost everywhere.
  have hO : ∀ z ∈ unitDisc, outerFunction d.logModulus z = outerFactor f z := fun z hz => by
    have hFz := hF z hz
    rw [hC] at hFz
    exact mul_left_cancel₀ hc0 hFz
  have hS : MeasurableSet (Metric.sphere (0 : ℂ) 1)ᶜ := Metric.isClosed_sphere.measurableSet.compl
  have hσ : circleMeasure 0 1 (Metric.sphere 0 1)ᶜ = 0 := circleMeasure_compl_sphere zero_le_one
  have hdens : (fun ζ => Real.log ‖boundaryValue f ζ‖) ∂ᵥ circleMeasure 0 1 =
      d.logModulus ∂ᵥ circleMeasure 0 1 :=
    eq_of_eqOn_poissonIntegral one_pos
      (SignedMeasure.totalVariation_withDensityᵥ_apply_eq_zero hS hσ)
      (SignedMeasure.totalVariation_withDensityᵥ_apply_eq_zero hS hσ) fun z hz => by
        rw [← log_norm_outerFunction hk' hz, ← log_norm_outerFunction hk hz, hO z hz]
        rfl
  exact ⟨hC, hzeros, hk'.ae_eq_of_withDensityᵥ_eq hk hdens, h₁.symm, h₂.symm⟩

/-- **Garnett II.5.5 (uniqueness).** Two canonical factorizations of the same function agree: the
constants and the singular measures are equal, the multiplicities agree in the disc, and the
boundary log-moduli agree almost everywhere. Unlike Garnett's statement there is no ambiguity in
the constant, since `O_k` is normalized to be positive at `0`.

Both are canonical factorizations of the Nevanlinna function `1_𝔻 f`, so both data agree with
its canonical data. -/
theorem IsCanonicalFactorization.unique {f : ℂ → ℂ} {d d' : CanonicalData}
    (h : IsCanonicalFactorization f d) (h' : IsCanonicalFactorization f d') :
    d.const = d'.const ∧ (∀ w ∈ unitDisc, d.zeros w = d'.zeros w) ∧
      d.logModulus =ᵐ[circleMeasure 0 1] d'.logModulus ∧ d.μ₁ = d'.μ₁ ∧ d.μ₂ = d'.μ₂ := by
  have hg := h.memNevanlinnaDisc_indicator
  have hgd : IsCanonicalFactorization (unitDisc.indicator f) d :=
    { h with eqOn := fun z hz => by rw [Set.indicator_of_mem hz]; exact h.eqOn z hz }
  have hgd' : IsCanonicalFactorization (unitDisc.indicator f) d' :=
    { h' with eqOn := fun z hz => by rw [Set.indicator_of_mem hz]; exact h'.eqOn z hz }
  obtain ⟨hC, hm, hk, h₁, h₂⟩ := hgd.canonicalData_eq hg
  obtain ⟨hC', hm', hk', h₁', h₂'⟩ := hgd'.canonicalData_eq hg
  exact ⟨hC.symm.trans hC', fun w hw => (hm w hw).symm.trans (hm' w hw), hk.symm.trans hk',
    h₁.symm.trans h₁', h₂.symm.trans h₂'⟩

end Nevanlinna
