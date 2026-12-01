import HardySpaceFormalization.Poisson_lemma
import HardySpaceFormalization.HarmonicComp
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import HardySpaceFormalization.SignedMeasure
import HardySpaceFormalization.Harmonic_max_principle_complex
import HardySpaceFormalization.circleMeasure
import HardySpaceFormalization.HardySpaceDisc
import HardySpaceFormalization.LpDuality
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import HardySpaceFormalization.FiniteMeasureCompact

noncomputable section

open Complex Metric Real Set MeasureTheory HardySpace Filter
open scoped Topology ENNReal

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℂ → E} {R : ℝ} {w c : ℂ} {s : Set ℂ}


/-!
### Integrals of parameterized harmonic families

The purpose is to reach `harmonicOnNhd_poissonIntegral`: a compact-parameter
interval integral of a jointly continuous family is continuous; ball averages commute with such an
integral; hence interval integrals, and then circle averages, of a harmonic family stay harmonic.
-/

/-- Joint continuity on `s ×ˢ uIcc a b` implies continuity of the compact-parameter interval
integral in the base variable. -/
theorem ContinuousOn.intervalIntegral_uIcc
    {a b : ℝ} {Φ : ℂ → ℝ → E} {s : Set ℂ}
    (hcont : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2) (s ×ˢ uIcc a b)) :
    ContinuousOn (fun w : ℂ => ∫ θ in a..b, Φ w θ) s := by
  -- codex without review
  rw [continuousOn_iff_continuous_domRestrict]
  by_cases hab : a ≤ b
  · let Ψ : s → ℝ → E := fun w θ =>
      Φ w ((Set.projIcc a b hab θ : Set.Icc a b) : ℝ)
    have hΨcont : Continuous (Function.uncurry Ψ) := by
      dsimp [Ψ, Function.uncurry]
      have hmap : Continuous fun p : s × ℝ =>
          ((p.1 : ℂ), ((Set.projIcc a b hab p.2 : Set.Icc a b) : ℝ)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      exact hcont.comp_continuous
        hmap
        (fun (p : s × ℝ) => by
          exact ⟨p.1.2, by
            simp [Set.uIcc_of_le hab, (Set.projIcc a b hab p.2).2]⟩)
    have hΨint_cont : Continuous fun w : s => ∫ θ in a..b, Ψ w θ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨcont a b
    refine hΨint_cont.congr fun w => ?_
    exact intervalIntegral.integral_congr fun θ hθ => by
      have hθIcc : θ ∈ Set.Icc a b := by
        simpa [Set.uIcc_of_le hab] using hθ
      simp [Ψ, Set.projIcc_of_mem hab hθIcc]
  · have hba : b ≤ a := le_of_not_ge hab
    let Ψ : s → ℝ → E := fun w θ =>
      Φ w ((Set.projIcc b a hba θ : Set.Icc b a) : ℝ)
    have hΨcont : Continuous (Function.uncurry Ψ) := by
      dsimp [Ψ, Function.uncurry]
      have hmap : Continuous fun p : s × ℝ =>
          ((p.1 : ℂ), ((Set.projIcc b a hba p.2 : Set.Icc b a) : ℝ)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      exact hcont.comp_continuous
        hmap
        (fun (p : s × ℝ) => by
          exact ⟨p.1.2, by
            simp [Set.uIcc_of_ge hba, (Set.projIcc b a hba p.2).2]⟩)
    have hΨint_cont : Continuous fun w : s => ∫ θ in a..b, Ψ w θ :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hΨcont a b
    refine hΨint_cont.congr fun w => ?_
    exact intervalIntegral.integral_congr fun θ hθ => by
      have hθIcc : θ ∈ Set.Icc b a := by
        simpa [Set.uIcc_of_ge hba] using hθ
      simp [Ψ, Set.projIcc_of_mem hba hθIcc]


/-- Ball averages commute with compact-parameter interval integrals for jointly continuous
integrands. -/
theorem ballAverage_intervalIntegral_comm
    {a b r : ℝ} {x : ℂ} {Φ : ℂ → ℝ → E}
    (hcont : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2)
      (closedBall x |r| ×ˢ uIcc a b)) :
    ballAverage (fun w : ℂ => ∫ θ in a..b, Φ w θ) x r =
      ∫ θ in a..b, ballAverage (fun w : ℂ => Φ w θ) x r := by
  -- codex without review
  have hcont_swap : ContinuousOn (fun p : ℝ × ℂ => Φ p.2 p.1)
      (uIcc a b ×ˢ closedBall x |r|) := by
    exact hcont.comp (f := fun p : ℝ × ℂ => (p.2, p.1))
     (continuous_snd.prodMk continuous_fst).continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
  have hcompact_int : IntegrableOn (fun p : ℝ × ℂ => Φ p.2 p.1)
      (uIcc a b ×ˢ closedBall x |r|) (volume.prod volume) := by
    exact hcont_swap.integrableOn_compact (isCompact_uIcc.prod (isCompact_closedBall x |r|))
  have hsmall_int : IntegrableOn (fun p : ℝ × ℂ => Φ p.2 p.1)
      (uIoc a b ×ˢ ball x r) (volume.prod volume) := by
    refine hcompact_int.mono_set (Set.prod_mono Set.uIoc_subset_uIcc ?_)
    intro y hy
    rw [Metric.mem_closedBall]
    exact (le_of_lt (by simpa [Metric.mem_ball] using hy)).trans (le_abs_self r)
  have hint : Integrable (Function.uncurry (fun θ w => Φ w θ))
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (ball x r))) := by
    rw [Measure.prod_restrict]
    exact hsmall_int
  unfold ballAverage
  conv_rhs => rw [intervalIntegral.integral_smul]
  have hfub := MeasureTheory.intervalIntegral_integral_swap
    (μ := volume.restrict (ball x r)) (f := fun θ w => Φ w θ) hint
  rw [hfub]

/-- Interval-integrating a jointly continuous compact-parameter family of harmonic functions
preserves harmonicity. -/
theorem harmonicOnNhd_intervalIntegral_of_harmonicOnNhd
    {a b : ℝ} {Φ : ℂ → ℝ → E} {s : Set ℂ} (hs : IsOpen s)
    (hcont : ContinuousOn (fun p : ℂ × ℝ => Φ p.1 p.2) (s ×ˢ uIcc a b))
    (hΦ : ∀ θ ∈ uIcc a b,
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => Φ w θ) s) :
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ => ∫ θ in a..b, Φ w θ) s := by
  -- codex without review
  -- Without completeness every Bochner integral vanishes, so the statement is trivial.
  by_cases hE : CompleteSpace E
  swap
  · have h0 : (fun w : ℂ => ∫ θ in a..b, Φ w θ) = fun _ => 0 := by
      funext w
      simp [intervalIntegral, integral_of_not_completeSpace hE]
    rw [h0]
    exact InnerProductSpace.harmonicOnNhd_const 0
  have hcont_int : ContinuousOn (fun w : ℂ => ∫ θ in a..b, Φ w θ) s :=
    hcont.intervalIntegral_uIcc
  refine HarmonicOnNhd_of_ballAverage_eq (E := ℂ) (F := E) hs hcont_int ?_
  intro x hx
  rcases Metric.isOpen_iff.mp hs x hx with ⟨ε, hε_pos, hε_sub⟩
  refine ⟨ε, hε_pos, ?_⟩
  intro r hr
  have hclosed_sub : closedBall x |r| ⊆ s := by
    intro y hy
    refine hε_sub ?_
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt ?_ hr.2
    simp [Metric.mem_closedBall] at hy
    simpa [abs_of_pos hr.1] using hy
  have hslice_mean : ∀ θ ∈ uIcc a b, ballAverage (fun w : ℂ => Φ w θ) x r = Φ x θ := by
    intro θ hθ
    exact HarmonicOnNhd.ballAverage_eq_complex hr.1
      ((hΦ θ hθ).mono (by simpa [abs_of_pos hr.1] using hclosed_sub))
  have hswap : ballAverage (fun w : ℂ => ∫ θ in a..b, Φ w θ) x r =
        ∫ θ in a..b, ballAverage (fun w : ℂ => Φ w θ) x r :=
      ballAverage_intervalIntegral_comm (hcont.mono (fun p hp => ⟨hclosed_sub hp.1, hp.2⟩))
  have hcollapse :
      (∫ θ in a..b, ballAverage (fun w : ℂ => Φ w θ) x r) = ∫ θ in a..b, Φ x θ := by
    exact intervalIntegral.integral_congr fun θ hθ => hslice_mean θ hθ
  exact hswap.trans hcollapse


/-!
### The scalar pairing on `ℝ`

The Poisson kernel is real-valued while the boundary data is `E`-valued, so `poissonIntegral` pairs
them with `∂•`. Mathlib's lemmas for a positive measure are stated for the opposite pairing `∂<•`;
for `E = ℝ` the two coincide, which is what transports them.
-/

/-- On `ℝ`, scalar multiplication agrees with its own flip: this is commutativity of
multiplication. -/
theorem ContinuousLinearMap.lsmul_flip_real :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
      = ContinuousLinearMap.lsmul ℝ ℝ := by ext; simp

/-- For a real-valued integrand against a signed measure the two scalar pairings agree. -/
theorem integral_smul_eq_integral_flip {X : Type*} [MeasurableSpace X]
    {μ : SignedMeasure X} {f : X → ℝ} :
    ∫ᵛ x, f x ∂•μ = ∫ᵛ x, f x ∂<•μ := by rw [ContinuousLinearMap.lsmul_flip_real]


/-!
### The Poisson integral

Boundary data is a vector measure. Data given as a function `f` against a reference measure `μ` is
the case `μ.withDensityᵥ f`, and a finite positive measure `ν` is the case `ν.toSignedMeasure`.
-/

/-- The Poisson integral of the boundary vector measure `ν` at the point `w`, for the Poisson kernel
centred at `c`. -/
noncomputable def poissonIntegral (c : ℂ) (ν : VectorMeasure ℂ E) (w : ℂ) : E :=
  ∫ᵛ z, poissonKernel c w z ∂•ν


/-! ### Notation

Two notations for `poissonIntegral`: `P[c; ν]` is the Poisson integral with boundary data given as a
vector measure; `P[c; f ∂ᵥμ]` is the Poisson integral with boundary data given as a function `f` on
the boundary against a reference measure `μ`, i.e. `μ.withDensityᵥ f`. -/

namespace PoissonIntegral

/-- `f ∂ᵥμ` is `μ.withDensityᵥ f`. -/
scoped notation:70 f " ∂ᵥ" μ:70 => MeasureTheory.Measure.withDensityᵥ μ f
-- This is not Poisson-specific, just an upstream candidate.

scoped notation "P[" c "; " ν "]" => poissonIntegral c ν

end PoissonIntegral

open scoped PoissonIntegral

variable {ν : VectorMeasure ℂ E} {μ : Measure ℂ} [IsFiniteMeasure μ] {f : ℂ → E}

#check P[c ; ν]  -- Poisson integral for signed measure
#check P[c ; f ∂ᵥμ] -- Poisson integral for function
#check P[c ; μ.toSignedMeasure]  -- Poisson integral for (positive) measure

/-!
### Linearity in the boundary measure

The Poisson integral is linear in the boundary vector measure. Negation and real scaling hold
everywhere. Addition and subtraction hold at every point `w` where the Poisson kernel is integrable
against both measures; elsewhere the integral takes the junk value `0`.
-/

section Linearity

variable {ν₁ ν₂ : VectorMeasure ℂ E}

/-- The Poisson integral of `-ν` is minus the Poisson integral of `ν`. -/
@[simp]
theorem poissonIntegral_neg (ν : VectorMeasure ℂ E) : P[c; -ν] = -P[c; ν] :=
  funext fun _ => VectorMeasure.integral_neg_vectorMeasure

/-- The Poisson integral commutes with real scaling of the boundary measure. -/
@[simp]
theorem poissonIntegral_smul (r : ℝ) (ν : VectorMeasure ℂ E) : P[c; r • ν] = r • P[c; ν] :=
  funext fun _ => VectorMeasure.integral_smul_vectorMeasure _ r

/-- The Poisson integral is additive in the boundary measure at every point where the Poisson
kernel is integrable against both measures. -/
theorem poissonIntegral_add (h₁ : ν₁.Integrable (poissonKernel c w))
    (h₂ : ν₂.Integrable (poissonKernel c w)) :
    P[c; ν₁ + ν₂] w = P[c; ν₁] w + P[c; ν₂] w :=
  VectorMeasure.integral_add_vectorMeasure h₁ h₂

/-- The Poisson integral is subtractive in the boundary measure at every point where the Poisson
kernel is integrable against both measures. -/
theorem poissonIntegral_sub (h₁ : ν₁.Integrable (poissonKernel c w))
    (h₂ : ν₂.Integrable (poissonKernel c w)) :
    P[c; ν₁ - ν₂] w = P[c; ν₁] w - P[c; ν₂] w :=
  VectorMeasure.integral_sub_vectorMeasure h₁ h₂

end Linearity


/-!
### Bridges to the Bochner integral

Boundary data given as a finite positive measure or as a density enters the definition through
`toSignedMeasure` and `withDensityᵥ`; these identify the results with ordinary Bochner integrals.
A signed boundary measure splits along its Jordan decomposition.
-/

/-- The Poisson integral of a finite positive boundary measure is the plain Bochner integral. -/
@[simp]
theorem poissonIntegral_toSignedMeasure {ν : Measure ℂ} [IsFiniteMeasure ν] :
    poissonIntegral c ν.toSignedMeasure = fun w => ∫ z, poissonKernel c w z ∂ν :=
  funext fun _ => by
    rw [poissonIntegral, integral_smul_eq_integral_flip,
      MeasureTheory.VectorMeasure.integral_toSignedMeasure]

/-- The pointwise form of `poissonIntegral_toSignedMeasure`. -/
@[simp]
theorem poissonIntegral_toSignedMeasure_apply {ν : Measure ℂ} [IsFiniteMeasure ν] :
    P[c; ν.toSignedMeasure] w = ∫ z, poissonKernel c w z ∂ν := by
  rw [poissonIntegral_toSignedMeasure]

/-- For an interior point, the Poisson kernel is integrable, in the vector-measure sense, against
a finite positive measure carried by the boundary circle. -/
theorem integrable_poissonKernel_toSignedMeasure {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (sphere c R)ᶜ = 0) (hw : w ∈ ball c R) :
    μ.toSignedMeasure.Integrable (fun z : ℂ => poissonKernel c w z) := by
  show Integrable (fun z : ℂ => poissonKernel c w z) μ.toSignedMeasure.variation
  rw [Measure.variation_toSignedMeasure]
  exact integrable_poissonKernel hμ hw

/-- For an interior point, the Poisson kernel is integrable, in the vector-measure sense, against
an integrable density times a finite measure carried by the boundary circle. -/
theorem integrable_poissonKernel_withDensityᵥ {μ : Measure ℂ} [IsFiniteMeasure μ]
    {k : ℂ → ℝ} (hμ : μ (sphere c R)ᶜ = 0) (hw : w ∈ ball c R) (hk : Integrable k μ) :
    (μ.withDensityᵥ k).Integrable (fun z : ℂ => poissonKernel c w z) := by
  -- `k dμ = k⁺ dμ - k⁻ dμ`, and both parts are finite measures carried by the circle.
  have := isFiniteMeasure_withDensity_ofReal (μ := μ) hk.2
  have := isFiniteMeasure_withDensity_ofReal (μ := μ) hk.neg.2
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hk, sub_eq_add_neg]
  exact (integrable_poissonKernel_toSignedMeasure (withDensity_absolutelyContinuous μ _ hμ)
    hw).add_vectorMeasure
    (integrable_poissonKernel_toSignedMeasure (withDensity_absolutelyContinuous μ _ hμ)
      hw).neg_vectorMeasure

/-- The Poisson integral of a density function is the weighted Bochner integral with Poisson kernel. -/
theorem poissonIntegral_withDensityᵥ {μ : Measure ℂ} [IsFiniteMeasure μ]
    {k : ℂ → ℝ} (hμ : μ (sphere c R)ᶜ = 0) (hw : w ∈ ball c R) (hk : Integrable k μ) :
    poissonIntegral c (μ.withDensityᵥ k) w = ∫ z, poissonKernel c w z • k z ∂μ := by
  -- Claude without review
  set P : ℂ → ℝ := fun z => poissonKernel c w z with hP
  -- The two positive parts of `k dμ`, as finite measures carried by the circle.
  set μ₁ : Measure ℂ := μ.withDensity fun x => ENNReal.ofReal (k x) with hμ₁
  set μ₂ : Measure ℂ := μ.withDensity fun x => ENNReal.ofReal (-k x) with hμ₂
  have hfin₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hk.2
  have hfin₂ : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal hk.neg.2
  have hcar₁ : μ₁ (sphere c R)ᶜ = 0 := withDensity_absolutelyContinuous μ _ hμ
  have hcar₂ : μ₂ (sphere c R)ᶜ = 0 := withDensity_absolutelyContinuous μ _ hμ
  -- Integrability of the kernel against each part, in the measure and the vector-measure sense.
  have hV₁ : (μ₁.toSignedMeasure).Integrable P := integrable_poissonKernel_toSignedMeasure hcar₁ hw
  have hV₂ : (μ₂.toSignedMeasure).Integrable P := integrable_poissonKernel_toSignedMeasure hcar₂ hw
  -- The two weighted integrals over `μ`, which the difference has to be reassembled from.
  have hsm₁ : Integrable (fun z : ℂ => (ENNReal.ofReal (k z)).toReal • P z) μ := by
    simpa [hP, ENNReal.toReal_ofReal', mul_comm] using
      integrable_poissonKernel_mul hμ hw hk.pos_part
  have hsm₂ : Integrable (fun z : ℂ => (ENNReal.ofReal (-k z)).toReal • P z) μ := by
    simpa [hP, ENNReal.toReal_ofReal', mul_comm] using
      integrable_poissonKernel_mul hμ hw hk.neg_part
  -- The densities have to be presented in exactly the form appearing in `μ₁`, `μ₂`.
  have hm₁ : AEMeasurable (fun x : ℂ => ENNReal.ofReal (k x)) μ :=
    hk.1.aemeasurable.ennreal_ofReal
  have hm₂ : AEMeasurable (fun x : ℂ => ENNReal.ofReal (-k x)) μ :=
    hk.1.aemeasurable.neg.ennreal_ofReal
  rw [poissonIntegral, integral_smul_eq_integral_flip,
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hk,
    VectorMeasure.integral_sub_vectorMeasure hV₁ hV₂,
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hm₁
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) P,
    integral_withDensity_eq_integral_toReal_smul₀ hm₂
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) P,
    ← integral_sub hsm₁ hsm₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hP, ENNReal.toReal_ofReal', smul_eq_mul]
  by_cases h : 0 ≤ k z
  · rw [max_eq_left h, max_eq_right (by linarith : -k z ≤ 0)]
    ring
  · have h' : k z < 0 := not_le.mp h
    rw [max_eq_right h'.le, max_eq_left (by linarith : (0 : ℝ) ≤ -k z)]
    ring

/-- For an interior point, the Poisson kernel is integrable against the total variation of a signed
measure carried by the boundary circle. -/
theorem integrable_poissonKernel_totalVariation {μ : SignedMeasure ℂ}
    (hμ : μ.totalVariation (sphere c R)ᶜ = 0) (hw : w ∈ ball c R) :
    μ.Integrable (fun z : ℂ => poissonKernel c w z) := by
  -- Claude without review
  have : IsFiniteMeasure μ.totalVariation := by
    rw [SignedMeasure.totalVariation]; infer_instance
  have hint : Integrable (fun z : ℂ => poissonKernel c w z) μ.totalVariation := by
    have h := (integrable_herglotzRieszKernel (μ := μ.totalVariation) hμ hw).re
    simpa [poissonKernel_eq_re_herglotzRieszKernel, RCLike.re_eq_complex_re] using h
  refine hint.mono_measure (VectorMeasure.variation_le_of_forall_enorm_le ?_)
  intro E hE
  set a := μ.toJordanDecomposition.posPart E with ha
  set b := μ.toJordanDecomposition.negPart E with hb
  have ha_ne : a ≠ ⊤ := measure_ne_top _ _
  have hb_ne : b ≠ ⊤ := measure_ne_top _ _
  have hEeq : μ E = a.toReal - b.toReal := by
    conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
    simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hE,
      measureReal_def, ha, hb]
  have habs : |a.toReal - b.toReal| ≤ a.toReal + b.toReal := by
    rw [abs_le]
    constructor <;> linarith [ENNReal.toReal_nonneg (a := a), ENNReal.toReal_nonneg (a := b)]
  rw [SignedMeasure.totalVariation, Measure.add_apply, ← ha, ← hb, Real.enorm_eq_ofReal_abs, hEeq]
  grw [ENNReal.ofReal_le_ofReal habs]
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ha_ne, ENNReal.ofReal_toReal hb_ne]

/-- The Poisson integral of a signed boundary measure splits along the Jordan decomposition
`μ = μ⁺ - μ⁻`, whenever the Poisson kernel is integrable against the total variation of `μ`. -/
theorem poissonIntegral_eq_posPart_sub_negPart {μ : SignedMeasure ℂ}
    (hint : μ.Integrable (fun z : ℂ => poissonKernel c w z)) :
    poissonIntegral c μ w =
      (∫ z, poissonKernel c w z ∂μ.toJordanDecomposition.posPart) -
        ∫ z, poissonKernel c w z ∂μ.toJordanDecomposition.negPart := by
  -- Claude without review
  obtain ⟨hpos_le, hneg_le⟩ := toJordanDecomposition_le_variation μ
  have hpos : Integrable (fun z : ℂ => poissonKernel c w z) μ.toJordanDecomposition.posPart :=
    hint.mono_measure hpos_le
  have hneg : Integrable (fun z : ℂ => poissonKernel c w z) μ.toJordanDecomposition.negPart :=
    hint.mono_measure hneg_le
  have hpos' : (μ.toJordanDecomposition.posPart.toSignedMeasure).Integrable
      (fun z : ℂ => poissonKernel c w z) := by
    show Integrable (fun z : ℂ => poissonKernel c w z)
      (μ.toJordanDecomposition.posPart.toSignedMeasure).variation
    rwa [Measure.variation_toSignedMeasure]
  have hneg' : (μ.toJordanDecomposition.negPart.toSignedMeasure).Integrable
      (fun z : ℂ => poissonKernel c w z) := by
    show Integrable (fun z : ℂ => poissonKernel c w z)
      (μ.toJordanDecomposition.negPart.toSignedMeasure).variation
    rwa [Measure.variation_toSignedMeasure]
  rw [poissonIntegral, integral_smul_eq_integral_flip]
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
  rw [show μ.toJordanDecomposition.toSignedMeasure
      = μ.toJordanDecomposition.posPart.toSignedMeasure
        - μ.toJordanDecomposition.negPart.toSignedMeasure from rfl,
    VectorMeasure.integral_sub_vectorMeasure hpos' hneg',
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]

/-- The Poisson integral of a difference of finite measures carried by the boundary circle is the
difference of their Poisson integrals. -/
theorem poissonIntegral_toSignedMeasure_sub {μ₁ μ₂ : Measure ℂ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (hμ₁ : μ₁ (sphere c R)ᶜ = 0) (hμ₂ : μ₂ (sphere c R)ᶜ = 0)
    (hw : w ∈ ball c R) :
    P[c; μ₁.toSignedMeasure - μ₂.toSignedMeasure] w =
      P[c; μ₁.toSignedMeasure] w - P[c; μ₂.toSignedMeasure] w :=
  poissonIntegral_sub (integrable_poissonKernel_toSignedMeasure hμ₁ hw)
    (integrable_poissonKernel_toSignedMeasure hμ₂ hw)

/-!
### The Poisson extension theorem
-/

/-- The circle average of a jointly continuous parameterized family of harmonic functions is
harmonic. -/
theorem harmonicOnNhd_circleAverage_of_harmonicOnNhd
    {Φ : ℂ → ℂ → E} {s : Set ℂ} (hR : 0 ≤ R) (hs : IsOpen s)
    (hcont : ContinuousOn (fun p : ℂ × ℂ => Φ p.1 p.2) (s ×ˢ sphere c R))
    (hΦ : ∀ z ∈ sphere c R, InnerProductSpace.HarmonicOnNhd (fun w : ℂ => Φ w z) s) :
    InnerProductSpace.HarmonicOnNhd (fun w : ℂ => circleAverage (fun z : ℂ => Φ w z) c R) s := by
  -- codex without review
  have hcont' : ContinuousOn
      (fun p : ℂ × ℝ => Φ p.1 (circleMap c R p.2))
      (s ×ˢ Set.uIcc 0 (2 * π)) := by
    refine hcont.comp
      (by fun_prop :
        ContinuousOn (fun p : ℂ × ℝ => (p.1, circleMap c R p.2))
          (s ×ˢ Set.uIcc 0 (2 * π))) ?_
    intro p hp
    exact ⟨hp.1, circleMap_mem_sphere c hR p.2⟩
  change InnerProductSpace.HarmonicOnNhd
    (fun w : ℂ => (2 * π)⁻¹ • ∫ θ in 0..2 * π, Φ w (circleMap c R θ)) s
  exact (harmonicOnNhd_intervalIntegral_of_harmonicOnNhd
    (Φ := fun w θ => Φ w (circleMap c R θ))
    (a := 0) (b := 2 * π) (s := s) hs hcont'
    (fun θ _hθ => hΦ (circleMap c R θ) (circleMap_mem_sphere c hR θ))).const_smul

/-- For continuous boundary data at an interior point, the integral of the kernel times the data
against the normalized circle measure is the corresponding circle average. -/
theorem integral_poissonKernel_smul_circleMeasure_eq_circleAverage (hR : 0 ≤ R)
  (hw : w ∈ ball c R) (hf : ContinuousOn f (sphere c R)) :
  ∫ z, poissonKernel c w z • f z ∂circleMeasure c R
    = circleAverage (fun z : ℂ => poissonKernel c w z • f z) c R :=
  (circleAverage_eq_integral_circleMeasure (ContinuousOn.circleIntegrable hR
    ((continuousOn_poissonKernel_right_of_mem_ball hw).smul hf))).symm

/-- For continuous real boundary data, the Poisson integral of the associated density against the
circle measure is the corresponding circle average.  This is the real-valued form of
`integral_poissonKernel_smul_circleMeasure_eq_circleAverage` phrased through `poissonIntegral`. -/
theorem poissonIntegral_circleMeasure_withDensityᵥ_eq_circleAverage {k : ℂ → ℝ} (hR : 0 ≤ R)
    (hw : w ∈ ball c R) (hk : ContinuousOn k (sphere c R)) :
    P[c; k ∂ᵥcircleMeasure c R] w
      = circleAverage (fun z : ℂ => poissonKernel c w z • k z) c R := by
  rw [poissonIntegral_withDensityᵥ (circleMeasure_compl_sphere hR) hw
      (hk.integrable_circleMeasure hR),
    integral_poissonKernel_smul_circleMeasure_eq_circleAverage hR hw hk]

/-- **Poisson integral formula**, in `circleMeasure` form.  A function harmonic on a neighbourhood
of the closed disk is reproduced at every interior point by its Poisson integral against the
normalized circle measure.

This is mathlib's `InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul` transported
along `poissonIntegral_circleMeasure_withDensityᵥ_eq_circleAverage`.  It is real-valued only:
mathlib states the Poisson formula for `f : ℂ → ℝ` and leaves the vector-valued version as an open
TODO. -/
theorem poissonIntegral_circleMeasure_eq_self {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (closedBall c R)) (hw : w ∈ ball c R) :
    P[c; u ∂ᵥcircleMeasure c R] w = u w := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  have hcont : ContinuousOn u (sphere c R) :=
    hu.continuousOn.mono sphere_subset_closedBall
  rw [poissonIntegral_circleMeasure_withDensityᵥ_eq_circleAverage hR hw hcont]
  exact InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hu hw

/-- **Poisson formula for the dilates** `u_r(z) = u(rz)`.  For `u` harmonic on the unit disc and
`0 < r < 1`, the dilate `u_r` is harmonic on a neighbourhood of the closed disc, so it is the
Poisson integral of its values on the unit circle. -/
lemma integral_poissonKernel_mul_radial_eq {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1)) {r : ℝ}
    (hr : 0 < r ∧ r < 1) {w : ℂ} (hw : w ∈ ball 0 1) :
    ∫ z, poissonKernel 0 w z * u (r * z) ∂circleMeasure 0 1 = u (r * w) := by
  have hmaps : MapsTo (fun z : ℂ => (r : ℂ) * z) (closedBall 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr.2
  have hur : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => u (r * z)) (closedBall 0 1) :=
    hu.comp_analyticOnNhd (fun z _ => analyticAt_const.mul analyticAt_id) hmaps
  have hc : ContinuousOn (fun z : ℂ => u (r * z)) (sphere 0 1) :=
    hur.continuousOn.mono sphere_subset_closedBall
  change (∫ z, poissonKernel 0 w z • u (r * z) ∂circleMeasure 0 1) = _
  rw [integral_poissonKernel_smul_circleMeasure_eq_circleAverage zero_le_one hw hc]
  exact hur.circleAverage_poissonKernel_smul hw

/-- **The Poisson kernel has total mass one.**  At an interior point, integrating the kernel
against normalized arclength gives `1`.

This is the `u ≡ 1` case of `poissonIntegral_circleMeasure_eq_self`.  It is what turns
`P[k](w) - k ζ` into `∫ P_w (k - k ζ) dσ`, the starting point of every approximate-identity
estimate. -/
theorem poissonIntegral_circleMeasure_eq_one (hw : w ∈ ball c R) :
    P[c; (circleMeasure c R).toSignedMeasure] w = 1 := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  have h := poissonIntegral_circleMeasure_eq_self (u := fun _ => 1)
    (by simp [InnerProductSpace.HarmonicOnNhd]) hw
  rw [poissonIntegral_withDensityᵥ (circleMeasure_compl_sphere hR) hw (integrable_const 1)] at h
  simpa using h

/--The circle average of the kernel times continuous boundary data on a circle is harmonic in the
open disk.-/
theorem harmonicOnNhd_circleAverage_poissonKernel_smul (hf : ContinuousOn f (sphere c R)) :
    InnerProductSpace.HarmonicOnNhd
      (fun w : ℂ => circleAverage (fun z : ℂ => poissonKernel c w z • f z) c R) (ball c R) := by
  -- Claude without review
  intro w hw
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  have hCA : InnerProductSpace.HarmonicOnNhd
      (fun w : ℂ => circleAverage (fun z : ℂ => poissonKernel c w z • f z) c R) (ball c R) := by
    have hcont : ContinuousOn (fun p : ℂ × ℂ => poissonKernel c p.1 p.2 • f p.2)
      ((ball c R) ×ˢ sphere c R) := by
      unfold poissonKernel
      refine ContinuousOn.smul ?_ ?_
      · refine ContinuousOn.div ?_ ?_ ?_
        · fun_prop
        · fun_prop
        · intro p hp hden
          rcases hp with ⟨hp_ball, hp_sphere⟩
          simp [sub_eq_zero] at hden
          simp at hp_ball
          simp [← dist_eq_norm] at hp_sphere
          rw [hden] at hp_sphere
          linarith
      · exact hf.comp continuous_snd.continuousOn (fun p hp => hp.2)
    refine harmonicOnNhd_circleAverage_of_harmonicOnNhd (E := E) (R := R) (c := c)
      (s := ball c R) hR (isOpen_ball) hcont ?_
    intro z hz
    convert
      (harmonicOnNhd_poissonKernel (c := c) (R := R) (w := z) hz).comp_CLM
        (ContinuousLinearMap.toSpanSingleton ℝ (f z) : ℝ →L[ℝ] E) using 1
    ext w
    simp [Function.comp_apply]
  exact hCA w hw

/-- The Poisson integral of a finite measure carried by the boundary circle is harmonic on the open
disc.  This is the easy direction of Garnett I.3.5(c), disc form. -/
theorem harmonicOnNhd_poissonIntegral_toSignedMeasure {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (sphere c R)ᶜ = 0) :
    InnerProductSpace.HarmonicOnNhd P[c; μ.toSignedMeasure] (ball c R) := by
  rw [poissonIntegral_toSignedMeasure]
  intro w hw
  have hharm := (analyticOnNhd_integral_herglotzRieszKernel hμ w hw).harmonicAt_re
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 hharm
  filter_upwards [isOpen_ball.mem_nhds hw] with x hx
  show (∫ z, poissonKernel c x z ∂μ) = (∫ z, herglotzRieszKernel c x z ∂μ).re
  rw [← RCLike.re_eq_complex_re,
    ← integral_re (integrable_herglotzRieszKernel hμ hx)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simpa [RCLike.re_eq_complex_re] using
    congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := c) (w := x)) z

/-- The Poisson integral of an integrable density against a finite measure carried by the circle is
harmonic on the open disc. -/
theorem harmonicOnNhd_poissonIntegral_withDensityᵥ {μ : Measure ℂ} [IsFiniteMeasure μ]
    {k : ℂ → ℝ} (hμ : μ (sphere c R)ᶜ = 0) (hk : Integrable k μ) :
    InnerProductSpace.HarmonicOnNhd P[c; k ∂ᵥμ] (ball c R) := by
  -- Claude without review
  set μ₁ : Measure ℂ := μ.withDensity fun x => ENNReal.ofReal (k x) with hμ₁
  set μ₂ : Measure ℂ := μ.withDensity fun x => ENNReal.ofReal (-k x) with hμ₂
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity_ofReal hk.2
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity_ofReal hk.neg.2
  have hcar₁ : μ₁ (sphere c R)ᶜ = 0 := withDensity_absolutelyContinuous μ _ hμ
  have hcar₂ : μ₂ (sphere c R)ᶜ = 0 := withDensity_absolutelyContinuous μ _ hμ
  -- `k dμ = k⁺ dμ - k⁻ dμ`, so `P[k dμ]` is a difference of Poisson integrals of measures.
  have heq (x : ℂ) (hx : x ∈ ball c R) :
      P[c; k ∂ᵥμ] x = P[c; μ₁.toSignedMeasure] x - P[c; μ₂.toSignedMeasure] x := by
    have hV₁ : (μ₁.toSignedMeasure).Integrable fun z => poissonKernel c x z :=
      integrable_poissonKernel_toSignedMeasure hcar₁ hx
    have hV₂ : (μ₂.toSignedMeasure).Integrable fun z => poissonKernel c x z :=
      integrable_poissonKernel_toSignedMeasure hcar₂ hx
    simp only [poissonIntegral, integral_smul_eq_integral_flip]
    rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hk,
      VectorMeasure.integral_sub_vectorMeasure hV₁ hV₂]
  intro x hx
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2
    (((harmonicOnNhd_poissonIntegral_toSignedMeasure hcar₁).sub
      (harmonicOnNhd_poissonIntegral_toSignedMeasure hcar₂)) x hx)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy using heq y hy

/-! ### The Dirichlet problem on a disc: boundary continuity of the Poisson integral -/

/-- Since the Poisson kernel has total mass one, the difference between the Poisson integral of
`u` and a constant `a` is the Poisson integral of `u - a`. -/
lemma poissonIntegral_circleMeasure_sub_const {u : ℂ → ℝ} (hu : ContinuousOn u (sphere c R))
    (hw : w ∈ ball c R) (a : ℝ) :
    P[c; u ∂ᵥcircleMeasure c R] w - a =
      ∫ ζ, poissonKernel c w ζ * (u ζ - a) ∂circleMeasure c R := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  have hP := continuousOn_poissonKernel_right_of_mem_ball hw
  have hone : ∫ ζ, poissonKernel c w ζ ∂circleMeasure c R = 1 := by
    simpa [poissonIntegral_toSignedMeasure] using poissonIntegral_circleMeasure_eq_one hw
  rw [poissonIntegral_withDensityᵥ (circleMeasure_compl_sphere hR) hw (hu.integrable_circleMeasure hR)]
  have hi₁ : Integrable (fun ζ => poissonKernel c w ζ * u ζ) (circleMeasure c R) :=
    (hP.mul hu).integrable_circleMeasure hR
  have hi₂ : Integrable (fun ζ => poissonKernel c w ζ * a) (circleMeasure c R) :=
    (hP.mul continuousOn_const).integrable_circleMeasure hR
  simp_rw [smul_eq_mul, mul_sub]
  rw [integral_sub hi₁ hi₂, integral_mul_const, hone, one_mul]

/-- Away from a boundary point `ζ₀`, the Poisson kernel is small when `w` is near `ζ₀`: if
`dist w ζ₀ < δ / 2` and `δ ≤ dist ζ ζ₀`, then `‖ζ - w‖ ≥ δ / 2`. -/
lemma poissonKernel_le_of_le_dist {ζ₀ ζ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hζ : ζ ∈ sphere c R)
    (hw : w ∈ ball c R) (hwζ₀ : dist w ζ₀ < δ / 2) (hζζ₀ : δ ≤ dist ζ ζ₀) :
    poissonKernel c w ζ ≤ 4 * (R ^ 2 - ‖w - c‖ ^ 2) / δ ^ 2 := by
  have hζc : ‖ζ - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hζ
  have hwc : ‖w - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
  have hN : 0 ≤ R ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c)]
  -- `ζ` stays at distance at least `δ / 2` from `w`.
  have hd : δ / 2 ≤ ‖ζ - w‖ := by
    have : δ ≤ dist ζ w + dist w ζ₀ := hζζ₀.trans (dist_triangle ζ w ζ₀)
    rw [dist_eq_norm ζ w] at this
    linarith
  rw [poissonKernel_def, hζc, sub_sub_sub_cancel_right,
    show 4 * (R ^ 2 - ‖w - c‖ ^ 2) / δ ^ 2 = (R ^ 2 - ‖w - c‖ ^ 2) / (δ / 2) ^ 2 by
      field_simp; ring]
  exact div_le_div_of_nonneg_left hN (by positivity) (pow_le_pow_left₀ (by positivity) hd 2)

/-- The approximate-identity estimate: split the circle into the arc `dist ζ ζ₀ < δ`, where `u` is
within `ε` of `u ζ₀`, and its complement, where the kernel is small. -/
lemma abs_poissonIntegral_circleMeasure_sub_le {u : ℂ → ℝ} (hu : ContinuousOn u (sphere c R))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ sphere c R) {ε δ M : ℝ} (hδ : 0 < δ)
    (hclose : ∀ ζ ∈ sphere c R, dist ζ ζ₀ < δ → |u ζ - u ζ₀| ≤ ε)
    (hM : ∀ ζ ∈ sphere c R, |u ζ| ≤ M) (hw : w ∈ ball c R) (hwζ₀ : dist w ζ₀ < δ / 2) :
    |P[c; u ∂ᵥcircleMeasure c R] w - u ζ₀| ≤
      ε + 2 * M * (4 * (R ^ 2 - ‖w - c‖ ^ 2) / δ ^ 2) := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  have hP := continuousOn_poissonKernel_right_of_mem_ball hw
  set K := 4 * (R ^ 2 - ‖w - c‖ ^ 2) / δ ^ 2 with hK
  have hK0 : 0 ≤ K := by
    have hwc : ‖w - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
    have : 0 ≤ R ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c)]
    positivity
  have hε : 0 ≤ ε := by simpa using hclose ζ₀ hζ₀ (by simpa using hδ)
  have hone : ∫ ζ, poissonKernel c w ζ ∂circleMeasure c R = 1 := by
    simpa [poissonIntegral_toSignedMeasure] using poissonIntegral_circleMeasure_eq_one hw
  -- Pointwise on the circle: near `ζ₀` use continuity, away from `ζ₀` use the kernel bound.
  have hpt : ∀ ζ ∈ sphere c R,
      |poissonKernel c w ζ * (u ζ - u ζ₀)| ≤ ε * poissonKernel c w ζ + 2 * M * K := by
    intro ζ hζ
    have hP0 := poissonKernel_nonneg hw hζ
    have h2M : |u ζ - u ζ₀| ≤ 2 * M := by
      have := abs_sub (u ζ) (u ζ₀)
      linarith [hM ζ hζ, hM ζ₀ hζ₀]
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ζ₀ hζ₀)
    rw [abs_mul, abs_of_nonneg hP0]
    by_cases hnear : dist ζ ζ₀ < δ
    · have := mul_le_mul_of_nonneg_left (hclose ζ hζ hnear) hP0
      nlinarith [mul_nonneg hM0 hK0]
    · have hPK := poissonKernel_le_of_le_dist hδ hζ hw hwζ₀ (not_lt.1 hnear)
      have := mul_le_mul hPK h2M (abs_nonneg _) hK0
      nlinarith [mul_nonneg hε hP0]
  rw [poissonIntegral_circleMeasure_sub_const hu hw (u ζ₀)]
  calc |∫ ζ, poissonKernel c w ζ * (u ζ - u ζ₀) ∂circleMeasure c R|
      ≤ ∫ ζ, |poissonKernel c w ζ * (u ζ - u ζ₀)| ∂circleMeasure c R :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ζ, (ε * poissonKernel c w ζ + 2 * M * K) ∂circleMeasure c R := by
        refine integral_mono_ae ?_ ?_ ?_
        · exact (hP.mul (hu.sub continuousOn_const)).abs.integrable_circleMeasure hR
        · exact ((continuousOn_const.mul hP).add continuousOn_const).integrable_circleMeasure hR
        · filter_upwards [ae_mem_sphere_circleMeasure (c := c) hR] with ζ hζ using hpt ζ hζ
    _ = ε + 2 * M * K := by
        have hi : Integrable (fun ζ => ε * poissonKernel c w ζ) (circleMeasure c R) :=
          (continuousOn_const.mul hP).integrable_circleMeasure hR
        rw [integral_add hi (integrable_const _), integral_const_mul, hone]
        simp

/-- The Poisson integral of continuous boundary data tends to the boundary value at each boundary
point, along the open disc. -/
theorem tendsto_poissonIntegral_circleMeasure_nhdsWithin_ball {u : ℂ → ℝ}
    (hu : ContinuousOn u (sphere c R)) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ sphere c R) :
    Tendsto (fun w => P[c; u ∂ᵥcircleMeasure c R] w) (𝓝[ball c R] ζ₀) (𝓝 (u ζ₀)) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hu
  simp only [Real.norm_eq_abs] at hM
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ζ₀ hζ₀)
  have hζ₀c : ‖ζ₀ - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hζ₀
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hu ζ₀ hζ₀) (ε / 2) (by positivity)
  have hclose : ∀ ζ ∈ sphere c R, dist ζ ζ₀ < δ → |u ζ - u ζ₀| ≤ ε / 2 := fun ζ hζ h => by
    simpa [Real.dist_eq] using (hcont hζ h).le
  have hR0 : 0 ≤ R := hζ₀c ▸ norm_nonneg _
  set η := min (δ / 2) (ε * δ ^ 2 / (32 * (M + 1) * (R + 1))) with hη
  refine ⟨η, lt_min (by positivity) (by positivity), fun {w} hw hwζ₀ => ?_⟩
  have hd1 : dist w ζ₀ < δ / 2 := hwζ₀.trans_le (min_le_left _ _)
  have hd2 : dist w ζ₀ < ε * δ ^ 2 / (32 * (M + 1) * (R + 1)) := hwζ₀.trans_le (min_le_right _ _)
  have hest := abs_poissonIntegral_circleMeasure_sub_le hu hζ₀ hδ hclose hM hw hd1
  -- The error term is controlled by `dist w ζ₀`, since `R - ‖w - c‖ ≤ ‖w - ζ₀‖`.
  have hwc : ‖w - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
  have hRw : R - ‖w - c‖ ≤ dist w ζ₀ := by
    have := norm_sub_le (ζ₀ - w) (c - w)
    rw [sub_sub_sub_cancel_right, ← hζ₀c] at *
    rw [dist_eq_norm, ← norm_neg (w - c), neg_sub, ← norm_neg (w - ζ₀), neg_sub] at *
    have h' := norm_sub_le (ζ₀ - c) (w - c)
    rw [sub_sub_sub_cancel_right] at h'
    linarith [norm_sub_rev ζ₀ w, norm_sub_rev w c]
  have hN : R ^ 2 - ‖w - c‖ ^ 2 ≤ 2 * R * dist w ζ₀ := by
    nlinarith [norm_nonneg (w - c), dist_nonneg (x := w) (y := ζ₀)]
  have hpos : 0 < 32 * (M + 1) * (R + 1) := by positivity
  have h3 : dist w ζ₀ * (32 * (M + 1) * (R + 1)) < ε * δ ^ 2 := (lt_div_iff₀ hpos).1 hd2
  have h4 : 2 * M * (4 * (R ^ 2 - ‖w - c‖ ^ 2) / δ ^ 2) < ε / 2 := by
    rw [show 2 * M * (4 * (R ^ 2 - ‖w - c‖ ^ 2) / δ ^ 2) = 8 * M * (R ^ 2 - ‖w - c‖ ^ 2) / δ ^ 2
      by ring, div_lt_iff₀ (by positivity)]
    have hd0 := dist_nonneg (x := w) (y := ζ₀)
    nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 8 * M),
      mul_nonneg hM0 hR0, mul_nonneg (mul_nonneg hM0 hR0) hd0, mul_nonneg hM0 hd0,
      mul_nonneg hR0 hd0]
  rw [Real.dist_eq]
  linarith

/-- The Poisson integral of continuous real-valued boundary data has a continuous extension to the
closed disk whose boundary values are the original boundary data. -/
theorem poissonIntegral_continuousOn_closedBall_eq_boundary
    {u : ℂ → ℝ} (hu_cont : ContinuousOn u (sphere c R)) :
    ∃ h : ℂ → ℝ, ContinuousOn h (closedBall c R) ∧ InnerProductSpace.HarmonicOnNhd h (ball c R)
    ∧ (∀ w ∈ ball c R, h w = P[c; u ∂ᵥcircleMeasure c R] w)
    ∧ (∀ y ∈ sphere c R, h y = u y) := by
  classical
  -- Glue the Poisson integral inside the disc with the boundary data on the circle.
  set h : ℂ → ℝ := fun w => if w ∈ ball c R then P[c; u ∂ᵥcircleMeasure c R] w else u w with hh
  have hball : ∀ w ∈ ball c R, h w = P[c; u ∂ᵥcircleMeasure c R] w := fun w hw => ite_eq_left hw
  have hsph : ∀ y ∈ sphere c R, h y = u y := fun y hy => ite_eq_right fun hy' => by
    rw [mem_ball] at hy'
    rw [mem_sphere] at hy
    linarith
  -- Interior harmonicity via the Herglotz--Riesz route (real part of an analytic function), which
  -- does not go through the converse of the mean value property.
  have hharm : InnerProductSpace.HarmonicOnNhd h (ball c R) := by
    intro w hw
    have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
    exact (InnerProductSpace.harmonicAt_congr_nhds
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hball)).2
      (harmonicOnNhd_poissonIntegral_withDensityᵥ (circleMeasure_compl_sphere hR)
        (hu_cont.integrable_circleMeasure hR) w hw)
  refine ⟨h, fun x hx => ?_, hharm, hball, hsph⟩
  rcases (mem_closedBall.1 hx).lt_or_eq with hlt | heq
  · exact (hharm.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball.2 hlt))).continuousWithinAt
  · -- At a boundary point, approach separately along the open disc and along the circle.
    have hxs : x ∈ sphere c R := heq
    rw [← ball_union_sphere, ContinuousWithinAt, nhdsWithin_union, hsph x hxs]
    exact Tendsto.sup
      ((tendsto_poissonIntegral_circleMeasure_nhdsWithin_ball hu_cont hxs).congr'
        (eventually_nhdsWithin_of_forall fun w hw => (hball w hw).symm))
      ((hu_cont x hxs).congr' (eventually_nhdsWithin_of_forall fun w hw => (hsph w hw).symm))

/-!
### Uniqueness of the boundary measure

Garnett I.3, after Theorem 3.1: a measure is determined by its Poisson integral.  Tested against
continuous `g`, Fubini and the symmetry of the kernel move the Poisson integral from the measure
onto `g`, and the Poisson extension of `g` lets `r → 1⁻`.
-/

open scoped BoundedContinuousFunction

/-- For `0 ≤ r < 1`, the radial point `c + r (z - c)` of a boundary point `z` lies in the open
disc. -/
theorem radial_mem_ball (hR : 0 < R) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ sphere c R) : c + r * (z - c) ∈ ball c R := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr.1, mem_sphere_iff_norm.1 hz]
  nlinarith [hr.2]

/-- **Fubini step.** For `0 ≤ r < 1`, integrating continuous data `g` against the Poisson integral
of a boundary measure `m` on the circle of radius `r R` equals integrating the Poisson integral
of `g` on that circle against `m`. -/
theorem integral_mul_poissonIntegral_radial_eq (hR : 0 < R) {m : Measure ℂ} [IsFiniteMeasure m]
    (hm : m (sphere c R)ᶜ = 0) (g : ℂ →ᵇ ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ ζ, g ζ * P[c; m.toSignedMeasure] (c + r * (ζ - c)) ∂circleMeasure c R =
      ∫ z, P[c; g ∂ᵥcircleMeasure c R] (c + r * (z - c)) ∂m := by
  -- Claude without review
  have hσ : circleMeasure c R (sphere c R)ᶜ = 0 := circleMeasure_compl_sphere hR.le
  have hσae : ∀ᵐ ζ ∂circleMeasure c R, ζ ∈ sphere c R := ae_mem_sphere_circleMeasure hR.le
  have hmae : ∀ᵐ z ∂m, z ∈ sphere c R := ae_iff.2 hm
  set F : ℂ → ℂ → ℝ := fun ζ z => g ζ * poissonKernel c (c + r * (z - c)) ζ with hF
  -- The kernel is bounded by `(1 + r) / (1 - r)` on the product of the two circles.
  have hint : Integrable (Function.uncurry F) ((circleMeasure c R).prod m) := by
    refine Integrable.of_bound (C := ‖g‖ * ((R + r * R) / (R - r * R))) ?_ ?_
    · have hg : Measurable g := g.continuous.measurable
      refine Measurable.aestronglyMeasurable ?_
      simp only [hF, Function.uncurry_def, poissonKernel]
      fun_prop
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hσae,
        Measure.quasiMeasurePreserving_snd.ae hmae] with p hp₁ hp₂
      have hw := radial_mem_ball hR hr hp₂
      have hn : ‖c + r * (p.2 - c) - c‖ = r * R := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr.1, mem_sphere_iff_norm.1 hp₂]
      show ‖g p.1 * poissonKernel c (c + r * (p.2 - c)) p.1‖ ≤ _
      rw [norm_mul]
      have := norm_poissonKernel_le_of_mem_ball hw hp₁
      rw [hn] at this
      exact mul_le_mul (g.norm_coe_le_norm _) this (norm_nonneg _) (norm_nonneg _)
  have hL : ∀ᵐ ζ ∂circleMeasure c R,
      g ζ * P[c; m.toSignedMeasure] (c + r * (ζ - c)) = ∫ z, F ζ z ∂m := by
    filter_upwards [hσae] with ζ hζ
    rw [poissonIntegral_toSignedMeasure_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmae] with z hz
    rw [hF, poissonKernel_symm_of_mem_sphere hz hζ r]
  have hR' : ∀ᵐ z ∂m, P[c; g ∂ᵥcircleMeasure c R] (c + r * (z - c)) =
      ∫ ζ, F ζ z ∂circleMeasure c R := by
    filter_upwards [hmae] with z hz
    rw [poissonIntegral_withDensityᵥ hσ (radial_mem_ball hR hr hz)
      (g.continuous.continuousOn.integrable_circleMeasure hR.le)]
    simp only [hF, smul_eq_mul, mul_comm]
  rw [integral_congr_ae hL, integral_congr_ae hR', integral_integral_swap hint]

/-- **Limit step.** As `r → 1⁻`, the integral against a boundary measure `m` of the Poisson
integral of continuous data `g` on the circle of radius `r R` tends to `∫ g dm`. -/
theorem tendsto_integral_poissonIntegral_radial (hR : 0 < R) {m : Measure ℂ} [IsFiniteMeasure m]
    (hm : m (sphere c R)ᶜ = 0) (g : ℂ →ᵇ ℝ) :
    Tendsto (fun r : ℝ => ∫ z, P[c; g ∂ᵥcircleMeasure c R] (c + r * (z - c)) ∂m) (𝓝[<] 1)
      (𝓝 (∫ z, g z ∂m)) := by
  -- Claude without review
  have hmae : ∀ᵐ z ∂m, z ∈ sphere c R := ae_iff.2 hm
  obtain ⟨u, hu_cont, -, hu_ball, hu_sph⟩ :=
    poissonIntegral_continuousOn_closedBall_eq_boundary (c := c) (R := R) g.continuous.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hu_cont
  have hIco : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsLT one_pos) Ioo_subset_Ico_self
  -- On the circle of radius `r R` the Poisson integral is the continuous extension `u`.
  refine Tendsto.congr' (f₁ := fun r : ℝ => ∫ z, u (c + r * (z - c)) ∂m) ?_ ?_
  · filter_upwards [hIco] with r hr
    refine integral_congr_ae ?_
    filter_upwards [hmae] with z hz
    exact hu_ball _ (radial_mem_ball hR hr hz)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const C) ?_
  · filter_upwards [hIco] with r hr
    have hcont : ContinuousOn (fun z : ℂ => u (c + r * (z - c))) (sphere c R) :=
      hu_cont.comp (by fun_prop) fun z hz => ball_subset_closedBall (radial_mem_ball hR hr hz)
    rw [← Measure.restrict_eq_self_of_ae_mem hmae]
    exact hcont.aestronglyMeasurable isClosed_sphere.measurableSet
  · filter_upwards [hIco] with r hr
    filter_upwards [hmae] with z hz
    exact hC _ (ball_subset_closedBall (radial_mem_ball hR hr hz))
  · filter_upwards [hmae] with z hz
    have hlim : Tendsto (fun r : ℝ => c + r * (z - c)) (𝓝[<] 1) (𝓝[closedBall c R] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ => c + r * (z - c)) (𝓝 1) (𝓝 (c + (1 : ℝ) * (z - c))) :=
          (by fun_prop : Continuous fun r : ℝ => c + r * (z - c)).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [hIco] with r hr
        exact ball_subset_closedBall (radial_mem_ball hR hr hz)
    rw [← hu_sph z hz]
    exact (hu_cont z (sphere_subset_closedBall hz)).tendsto.comp hlim

/-- **A boundary measure is determined by its Poisson integral.** Two finite signed measures
carried by the circle `sphere c R` whose Poisson integrals agree on the open disc are equal. -/
theorem eq_of_eqOn_poissonIntegral (hR : 0 < R) {μ ν : SignedMeasure ℂ}
    (hμ : μ.totalVariation (sphere c R)ᶜ = 0) (hν : ν.totalVariation (sphere c R)ᶜ = 0)
    (h : EqOn P[c; μ] P[c; ν] (ball c R)) : μ = ν := by
  -- Claude without review
  -- Compare the finite positive measures `μ⁺ + ν⁻` and `ν⁺ + μ⁻`.
  have hcar {ρ : SignedMeasure ℂ} (hρ : ρ.totalVariation (sphere c R)ᶜ = 0) :
      ρ.toJordanDecomposition.posPart (sphere c R)ᶜ = 0 ∧
        ρ.toJordanDecomposition.negPart (sphere c R)ᶜ = 0 := by
    rw [SignedMeasure.totalVariation, Measure.add_apply] at hρ
    exact add_eq_zero.1 hρ
  obtain ⟨hμ₁, hμ₂⟩ := hcar hμ
  obtain ⟨hν₁, hν₂⟩ := hcar hν
  set μ₁ := μ.toJordanDecomposition.posPart
  set μ₂ := μ.toJordanDecomposition.negPart
  set ν₁ := ν.toJordanDecomposition.posPart
  set ν₂ := ν.toJordanDecomposition.negPart
  have hm₁ : (μ₁ + ν₂) (sphere c R)ᶜ = 0 := by rw [Measure.add_apply, hμ₁, hν₂, add_zero]
  have hm₂ : (ν₁ + μ₂) (sphere c R)ᶜ = 0 := by rw [Measure.add_apply, hν₁, hμ₂, add_zero]
  have hP : EqOn P[c; (μ₁ + ν₂).toSignedMeasure] P[c; (ν₁ + μ₂).toSignedMeasure] (ball c R) := by
    intro w hw
    have hw' := h hw
    rw [poissonIntegral_eq_posPart_sub_negPart (integrable_poissonKernel_totalVariation hμ hw),
      poissonIntegral_eq_posPart_sub_negPart (integrable_poissonKernel_totalVariation hν hw)]
      at hw'
    rw [poissonIntegral_toSignedMeasure_apply, poissonIntegral_toSignedMeasure_apply,
      integral_add_measure (integrable_poissonKernel hμ₁ hw) (integrable_poissonKernel hν₂ hw),
      integral_add_measure (integrable_poissonKernel hν₁ hw) (integrable_poissonKernel hμ₂ hw)]
    linarith
  -- Both measures integrate every bounded continuous function to the same value.
  have hint (g : ℂ →ᵇ ℝ) : ∫ z, g z ∂(μ₁ + ν₂) = ∫ z, g z ∂(ν₁ + μ₂) := by
    refine tendsto_nhds_unique (tendsto_integral_poissonIntegral_radial hR hm₁ g)
      ((tendsto_integral_poissonIntegral_radial hR hm₂ g).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
    have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
    rw [← integral_mul_poissonIntegral_radial_eq hR hm₁ g hr',
      ← integral_mul_poissonIntegral_radial_eq hR hm₂ g hr']
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_sphere_circleMeasure hR.le] with ζ hζ
    rw [hP (radial_mem_ball hR hr' hζ)]
  have hm : (μ₁ + ν₂).toSignedMeasure = (ν₁ + μ₂).toSignedMeasure := by
    congr 1
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure hint
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hm
  rw [← μ.toSignedMeasure_toJordanDecomposition, ← ν.toSignedMeasure_toJordanDecomposition]
  show μ₁.toSignedMeasure - μ₂.toSignedMeasure = ν₁.toSignedMeasure - ν₂.toSignedMeasure
  rw [sub_eq_sub_iff_add_eq_add]
  exact hm

open Classical in
/-- The **representing measure** of a function `u` on the disc `ball c R`: the finite signed
measure carried by the circle `sphere c R` whose Poisson integral is `u` on the disc, or `0` if
there is none. It is unique by `eq_of_eqOn_poissonIntegral`, so the choice does not affect its
value. -/
noncomputable def poissonMeasure (c : ℂ) (R : ℝ) (u : ℂ → ℝ) : SignedMeasure ℂ :=
  if h : ∃ μ : SignedMeasure ℂ, μ.totalVariation (sphere c R)ᶜ = 0 ∧ EqOn u P[c; μ] (ball c R)
  then h.choose else 0

/-- If `u` is the Poisson integral of some finite signed measure carried by the circle, then
`poissonMeasure c R u` is such a measure. -/
theorem poissonMeasure_spec {u : ℂ → ℝ}
    (h : ∃ μ : SignedMeasure ℂ, μ.totalVariation (sphere c R)ᶜ = 0 ∧ EqOn u P[c; μ] (ball c R)) :
    (poissonMeasure c R u).totalVariation (sphere c R)ᶜ = 0 ∧
      EqOn u P[c; poissonMeasure c R u] (ball c R) := by
  rw [poissonMeasure, dite_eq_left h]
  exact h.choose_spec

/-- If `u` is the Poisson integral of a finite signed measure `μ` carried by the circle, then
`μ` is the representing measure of `u`. -/
theorem poissonMeasure_eq (hR : 0 < R) {u : ℂ → ℝ} {μ : SignedMeasure ℂ}
    (hμ : μ.totalVariation (sphere c R)ᶜ = 0) (hu : EqOn u P[c; μ] (ball c R)) :
    poissonMeasure c R u = μ := by
  obtain ⟨hcar, hP⟩ := poissonMeasure_spec ⟨μ, hμ, hu⟩
  exact eq_of_eqOn_poissonIntegral hR hcar hμ fun z hz => (hP hz).symm.trans (hu hz)



-- The rest is given in the help of Claude

/-!
### Harmonic functions as Poisson integrals

The disc form of Garnett, *Bounded Analytic Functions*, Theorem I.3.5.
-/


/-- The Poisson integral of a finite measure carried by the boundary circle is nonnegative on the
open disc. -/
theorem poissonIntegral_toSignedMeasure_nonneg {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : μ (sphere c R)ᶜ = 0) (hw : w ∈ ball c R) :
    0 ≤ P[c; μ.toSignedMeasure] w := by
  rw [poissonIntegral_toSignedMeasure]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_iff.2 hμ] with z hz using poissonKernel_nonneg hw hz



/- Now we'd like to show the **Hardy norm of the poisson integral** will be bounded by
the **Lp-norm of its boundary function**, which will be useful for proving one direction
of Garnett 1.3.5(a).-/


/-- The total mass one of the Poisson kernel, in `lintegral` form. -/
lemma lintegral_ofReal_poissonKernel_circleMeasure (hw : w ∈ ball c R) :
    ∫⁻ z, ENNReal.ofReal (poissonKernel c w z) ∂circleMeasure c R = 1 := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  have h := poissonIntegral_circleMeasure_eq_one hw
  rw [poissonIntegral_toSignedMeasure_apply] at h
  have hnn : 0 ≤ᵐ[circleMeasure c R] fun z => poissonKernel c w z := by
    filter_upwards [ae_mem_sphere_circleMeasure hR] with z hz using poissonKernel_nonneg hw hz
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuousOn_poissonKernel_right_of_mem_ball hw).integrable_circleMeasure hR) hnn,
    h, ENNReal.ofReal_one]

/-- The Poisson integral of integrable data is bounded by the Poisson integral of its modulus. -/
lemma enorm_poissonIntegral_le_lintegral {U : ℂ → ℝ} (hU : Integrable U (circleMeasure c R))
    (hw : w ∈ ball c R) :
    ‖P[c; U ∂ᵥcircleMeasure c R] w‖ₑ ≤
      ∫⁻ z, ENNReal.ofReal (poissonKernel c w z) * ‖U z‖ₑ ∂circleMeasure c R := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  rw [poissonIntegral_withDensityᵥ (circleMeasure_compl_sphere hR) hw hU]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_mem_sphere_circleMeasure hR] with z hz
  rw [enorm_smul, Real.enorm_eq_ofReal (poissonKernel_nonneg hw hz)]

/-- Jensen's inequality for the probability measure `P_w dσ`: for `1 ≤ p < ∞`,
`|P[U](w)|ᵖ ≤ P[|U|ᵖ](w)`. -/
lemma enorm_poissonIntegral_rpow_le_lintegral {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {U : ℂ → ℝ} (hU : MemLp U p (circleMeasure c R)) (hw : w ∈ ball c R) :
    ‖P[c; U ∂ᵥcircleMeasure c R] w‖ₑ ^ p.toReal ≤
      ∫⁻ z, ENNReal.ofReal (poissonKernel c w z) * ‖U z‖ₑ ^ p.toReal ∂circleMeasure c R := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hdm : Measurable fun z => ENNReal.ofReal (poissonKernel c w z) :=
    (measurable_poissonKernel c w).ennreal_ofReal
  have : IsProbabilityMeasure
      ((circleMeasure c R).withDensity fun z => ENNReal.ofReal (poissonKernel c w z)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_ofReal_poissonKernel_circleMeasure hw]⟩
  -- Jensen, in the form `‖U‖_{L¹(P_w dσ)} ≤ ‖U‖_{Lᵖ(P_w dσ)}`.
  have hUm := hU.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous
    (circleMeasure c R) fun z => ENNReal.ofReal (poissonKernel c w z))
  have hJ := eLpNorm_le_eLpNorm_of_exponent_le (f := U) hp (μ := (circleMeasure c R).withDensity
    fun z => ENNReal.ofReal (poissonKernel c w z))
  rw [eLpNorm_one_eq_lintegral_enorm hUm, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hUm,
    lintegral_withDensity_eq_lintegral_mul₀ hdm.aemeasurable
      hU.aestronglyMeasurable.aemeasurable.enorm,
    lintegral_withDensity_eq_lintegral_mul₀ hdm.aemeasurable
      (hU.aestronglyMeasurable.aemeasurable.enorm.pow_const _)] at hJ
  simp only [Pi.mul_apply] at hJ
  grw [ENNReal.rpow_le_rpow (enorm_poissonIntegral_le_lintegral (hU.integrable hp) hw) hq.le,
    ENNReal.rpow_le_rpow hJ hq.le]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]


/-- For a boundary point `z`, the Poisson kernel `P_{re^{iθ}}(z)` has total mass one as a function
of `θ`. -/
lemma lintegral_ofReal_poissonKernel_radial {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ}
    (hr : 0 < r ∧ r < 1) :
    ∫⁻ θ : ℝ, ENNReal.ofReal (poissonKernel 0 (r * exp (I * θ)) z) ∂angularMeasure = 1 := by
  have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1]
    exact hr.2
  have hsymm (θ : ℝ) :
      poissonKernel 0 (r * exp (I * θ)) z = poissonKernel 0 (r * z) (circleMap 0 1 θ) := by
    have hθ : circleMap 0 1 θ = exp (I * θ) := by simp [circleMap, mul_comm]
    have h := poissonKernel_symm_of_mem_sphere (mem_sphere_zero_iff_norm.2 hz)
      (circleMap_mem_sphere 0 zero_le_one θ) r
    simp only [zero_add, sub_zero] at h
    rwa [← hθ]
  simp_rw [hsymm]
  rw [(lintegral_map (measurable_poissonKernel 0 _).ennreal_ofReal
  (measurable_circleMap 0 1)).symm, ← lintegral_ofReal_poissonKernel_circleMeasure hrz, circleMeasure]


/-- For `1 ≤ p ≤ ∞` and `U ∈ Lᵖ(σ)`, the Poisson integral of `U` restricted to the circle of
radius `r < 1` has `Lᵖ` norm at most `‖U‖_p`. -/
theorem eLpNorm_poissonIntegral_radial_le {p : ℝ≥0∞} (hp : 1 ≤ p) {U : ℂ → ℝ}
    (hU : MemLp U p (circleMeasure 0 1)) {r : ℝ} (hr : 0 < r ∧ r < 1) :
    eLpNorm (fun θ : ℝ => P[0; U ∂ᵥcircleMeasure 0 1] (r * exp (I * θ))) p angularMeasure
      ≤ eLpNorm U p (circleMeasure 0 1) := by
  -- Claude with review
  -- Garnett proves (3.5) with Minkowski's integral inequality, which mathlib lacks; we use
  -- Jensen for `P_w dσ`, Tonelli, and the symmetry of the kernel instead.
  have hw (θ : ℝ) : (r : ℂ) * exp (I * θ) ∈ ball (0 : ℂ) 1 :=
    radial_point_mem_unitDisc hr.1 hr.2
  have hPm : AEStronglyMeasurable
      (fun θ : ℝ => P[0; U ∂ᵥcircleMeasure 0 1] (r * exp (I * θ))) angularMeasure :=
    radial_aestronglyMeasurable (harmonicOnNhd_poissonIntegral_withDensityᵥ
      (circleMeasure_compl_sphere zero_le_one) (hU.integrable hp)).continuousOn hr _
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hPm, eLpNorm_exponent_top hU.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_enorm_bound (Filter.Eventually.of_forall fun θ => ?_)
    refine (enorm_poissonIntegral_le_lintegral (hU.integrable hp) (hw θ)).trans ?_
    grw [lintegral_mono_ae (ae_le_eLpNormEssSup.mono fun z hz => mul_le_mul_right hz _)]
    rw [lintegral_mul_const _ (measurable_poissonKernel _ _).ennreal_ofReal,
            lintegral_ofReal_poissonKernel_circleMeasure (hw θ), one_mul]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hPm,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hU.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hFm : AEMeasurable (Function.uncurry fun (θ : ℝ) (z : ℂ) =>
        ENNReal.ofReal (poissonKernel 0 (r * exp (I * θ)) z) * ‖U z‖ₑ ^ p.toReal)
        (angularMeasure.prod (circleMeasure 0 1)) := by
      refine AEMeasurable.mul (Measurable.aemeasurable (Measurable.ennreal_ofReal ?_))
        (hU.aestronglyMeasurable.aemeasurable.enorm.pow_const _).comp_snd
      unfold poissonKernel; fun_prop
    grw [lintegral_mono fun θ => enorm_poissonIntegral_rpow_le_lintegral hp hp_top hU (hw θ)]
    rw [lintegral_lintegral_swap hFm]
    refine (lintegral_congr_ae ?_).le
    filter_upwards [ae_mem_sphere_circleMeasure zero_le_one] with z hz
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le enorm_ne_top),
        lintegral_ofReal_poissonKernel_radial (mem_sphere_zero_iff_norm.1 hz) hr, one_mul]

/-- The Hardy `p`-norm of the Poisson integral of `Lᵖ` boundary data is at most the `Lᵖ` norm of
the data, for `1 ≤ p ≤ ∞`. -/
theorem hardyNorm_poissonIntegral_le {p : ℝ≥0∞} (hp : 1 ≤ p) {U : ℂ → ℝ}
    (hU : MemLp U p (circleMeasure 0 1)) :
    hardyNorm P[0; U ∂ᵥcircleMeasure 0 1] p ≤ eLpNorm U p (circleMeasure 0 1) := by
  have hp' : p ∉ Ioo 0 1 := fun h => absurd h.2 (not_lt.mpr hp)
  unfold hardyNorm
  refine iSup₂_le fun r hr => ?_
  rw [eLpNormFixed, ite_eq_right hp']
  exact eLpNorm_poissonIntegral_radial_le hp hU hr


/-- **Garnett I.3.5(a), disc form.** For `1 < p ≤ ∞`, harmonic functions with uniformly bounded
radial `Lᵖ` norms are exactly the Poisson integrals of `Lᵖ` boundary data. -/
theorem harmonicOnNhd_hardyNorm_lt_top_iff_exists_memLp_eq_poissonIntegral
    {p : ℝ≥0∞} (hp : 1 < p) {u : ℂ → ℝ} :
    (InnerProductSpace.HarmonicOnNhd u (ball 0 1) ∧ hardyNorm u p < ∞) ↔
      ∃ U : ℂ → ℝ, MemLp U p (circleMeasure 0 1) ∧
        ∀ w ∈ ball 0 1, u w = P[0; U ∂ᵥcircleMeasure 0 1] w := by
  constructor
  · -- codex without review
    rintro ⟨hu, hbdd⟩
    let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
    let : Fact (1 ≤ p) := ⟨hp.le⟩
    let : p.HolderConjugate q := ENNReal.holderConjugate_iff.mpr (by
      dsimp [q]
      rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp.le)])
    let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
    have hc (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
        ContinuousOn (fun z : ℂ => u (r * z)) (sphere 0 1) := by
      refine hu.continuousOn.comp (by fun_prop) ?_
      intro z hz
      simpa only [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1, mem_sphere_zero_iff_norm.mp hz, mul_one] using hr.2
    let f (r : ℝ) : Lp ℝ p (circleMeasure 0 1) :=
      if hr : r ∈ Ioo (0 : ℝ) 1 then
        ((hc r hr).memLp_circleMeasure zero_le_one p).toLp (fun z : ℂ => u (r * z))
      else 0
    have hf_norm (r : ℝ) : ‖f r‖ ≤ (hardyNorm u p).toReal := by
      dsimp [f]
      split_ifs with hr
      · rw [Lp.norm_toLp]
        apply ENNReal.toReal_mono hbdd.ne
        have hm := ((hc r hr).memLp_circleMeasure zero_le_one p).aestronglyMeasurable
        rw [circleMeasure, eLpNorm_map_measure hm (measurable_circleMap 0 1).aemeasurable]
        have hp' : p ∉ Ioo 0 1 := fun h => (not_lt_of_ge hp.le) h.2
        simpa [eLpNormFixed, hp', angularMeasure, Function.comp_def, circleMap, mul_comm]
          using hardyNorm_radial_le u p hr
      · simp
    let F (r : ℝ) : WeakDual ℝ (Lp ℝ q (circleMeasure 0 1)) :=
      StrongDual.toWeakDual ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (circleMeasure 0 1) p q (f r))
    obtain ⟨Λ, _, hΛ⟩ :=
      (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ q (circleMeasure 0 1)))
        (hardyNorm u p).toReal).exists_mapClusterPt
        (f := 𝓝[<] (1 : ℝ)) (u := F) (by
          rw [Filter.le_principal_iff]
          change ∀ᶠ r in 𝓝[<] (1 : ℝ), F r ∈
            WeakDual.toStrongDual ⁻¹' closedBall 0 (hardyNorm u p).toReal
          exact Filter.Eventually.of_forall fun r => by
            change WeakDual.toStrongDual (F r) ∈ closedBall 0 (hardyNorm u p).toReal
            rw [mem_closedBall, dist_zero_right]
            exact (Lp.norm_lpPairing_mul_apply_le (q := q) (f r)).trans (hf_norm r))
    obtain ⟨U, _, hU⟩ := Lp.exists_eq_integral_mul_of_isFiniteMeasure (p := p) hq Λ.toStrongDual
    refine ⟨U, Lp.memLp U, fun w hw => ?_⟩
    have hK := (continuousOn_poissonKernel_right_of_mem_ball hw).memLp_circleMeasure zero_le_one q
    let K : Lp ℝ q (circleMeasure 0 1) := hK.toLp (poissonKernel 0 w)
    have hFr (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : F r K = u (r * w) := by
      change (ContinuousLinearMap.mul ℝ ℝ).lpPairing (circleMeasure 0 1) p q (f r) K = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine (integral_congr_ae ?_).trans (integral_poissonKernel_mul_radial_eq hu hr hw)
      have hfr : (f r : ℂ → ℝ) =ᵐ[circleMeasure 0 1] fun z => u (r * z) := by
        dsimp [f]
        rw [dite_eq_left hr]
        exact MemLp.coeFn_toLp _
      filter_upwards [hfr, MemLp.coeFn_toLp hK] with z hz hk
      simp [K, hz, hk, mul_comm]
    have hlim : Tendsto (fun r : ℝ => F r K) (𝓝[<] 1) (𝓝 (u w)) := by
      have ht : Tendsto (fun r : ℝ => u (r * w)) (𝓝[<] 1) (𝓝 (u w)) := by
        have hmul : Tendsto (fun r : ℝ => (r : ℂ) * w) (𝓝 1) (𝓝 w) := by
          simpa using (Complex.continuous_ofReal.tendsto 1).mul_const w
        exact ((hu w hw).1.continuousAt.tendsto.comp hmul).mono_left nhdsWithin_le_nhds
      apply ht.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      exact (hFr r hr).symm
    have heval : Λ K = u w := eq_of_nhds_neBot
      (((hΛ.continuousAt_comp (WeakDual.eval_continuous K).continuousAt).clusterPt.mono hlim))
    rw [← heval, ← WeakDual.toStrongDual_apply, hU, ContinuousLinearMap.lpPairing_eq_integral,
      poissonIntegral_withDensityᵥ (circleMeasure_compl_sphere zero_le_one) hw ((Lp.memLp U).integrable hp.le)]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hK] with z hz
    simp [K, hz, mul_comm]
  · -- Claude without review
    rintro ⟨U, hU, hu⟩
    refine ⟨fun w hw => ?_, ?_⟩
    · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2
        (harmonicOnNhd_poissonIntegral_withDensityᵥ (circleMeasure_compl_sphere zero_le_one)
          (hU.integrable hp.le) w hw)
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx using hu x hx
    · have hcongr : hardyNorm u p = hardyNorm P[0; U ∂ᵥcircleMeasure 0 1] p := by
        unfold hardyNorm
        refine iSup_congr fun r => iSup_congr fun hr => ?_
        congr 1
        funext θ
        exact hu _ (radial_point_mem_unitDisc hr.1 hr.2)
      rw [hcongr]
      exact (hardyNorm_poissonIntegral_le hp.le hU).trans_lt hU.eLpNorm_lt_top

/-- **Poisson formula against a positive boundary measure.**  A function harmonic on a
neighbourhood of the closed disc and nonnegative on its boundary circle is, at every interior
point, the integral of the Poisson kernel against the circle measure weighted by its boundary
values. -/
lemma integral_poissonKernel_withDensity_circleMeasure_eq {v : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (closedBall c R))
    (hv_nonneg : ∀ z ∈ sphere c R, 0 ≤ v z) (hw : w ∈ ball c R) :
    ∫ z, poissonKernel c w z ∂((circleMeasure c R).withDensity fun z => ENNReal.ofReal (v z)) =
      v w := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  have hcont : ContinuousOn v (sphere c R) := hv.continuousOn.mono sphere_subset_closedBall
  have hint : CircleIntegrable (fun z => v z * poissonKernel c w z) c R :=
    (hcont.mul (continuousOn_poissonKernel_right_of_mem_ball hw)).circleIntegrable hR
  rw [← integral_withDensity_circleMeasure_eq_circleAverage_mul
    (hcont.integrable_circleMeasure hR).aemeasurable
    ((ae_mem_sphere_circleMeasure hR).mono hv_nonneg) hint,
    ← hv.circleAverage_poissonKernel_smul hw]
  congr 1
  funext z
  simp [smul_eq_mul, mul_comm]

/-- **Garnett I.3.5(c), disc form**: the nonnegative harmonic functions
on `ball c R` are exactly the Poisson integrals of finite nonnegative measures carried by
`sphere c R`. -/
theorem harmonicOnNhd_nonneg_iff_exists_eq_poissonIntegral (hR : 0 < R) {u : ℂ → ℝ} :
    (InnerProductSpace.HarmonicOnNhd u (ball c R) ∧ ∀ w ∈ ball c R, 0 ≤ u w) ↔
      ∃ (μ : Measure ℂ) (_ : IsFiniteMeasure μ), μ (sphere c R)ᶜ = 0 ∧
        ∀ w ∈ ball c R, u w = P[c; μ.toSignedMeasure] w := by
  constructor
  · rintro ⟨hu, hu_nonneg⟩
    -- The radial dilates `u_r(z) = u (c + r (z - c))` and the boundary measures `u_r dσ`.
    let ν (r : ℝ) : Measure ℂ :=
      (circleMeasure c R).withDensity fun z => ENNReal.ofReal (u (c + r * (z - c)))
    have hur (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
        InnerProductSpace.HarmonicOnNhd (fun z : ℂ => u (c + r * (z - c))) (closedBall c R) :=
      hu.comp_radial hR hr
    have hur_nonneg (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) (z : ℂ) (hz : z ∈ sphere c R) :
        0 ≤ u (c + r * (z - c)) :=
      hu_nonneg _ (radial_mem_ball hR hr hz)
    -- Mean value property: each `ν r` has mass `u c`.
    have hν_univ (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : ν r univ = ENNReal.ofReal (u c) := by
      have hcont := (hur r hr).continuousOn.mono sphere_subset_closedBall
      rw [withDensity_circleMeasure_univ
        ((ae_mem_sphere_circleMeasure hR.le).mono (hur_nonneg r hr)) (hcont.circleIntegrable hR.le),
        InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rw [abs_of_pos hR]; exact hur r hr)]
      simp
    have hν_fin (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : IsFiniteMeasure (ν r) :=
      ⟨by rw [hν_univ r hr]; exact ENNReal.ofReal_lt_top⟩
    have hν_compl (r : ℝ) : ν r (sphere c R)ᶜ = 0 :=
      withDensity_absolutelyContinuous _ _ (circleMeasure_compl_sphere hR.le)
    let μs (r : ℝ) : FiniteMeasure ℂ := if hr : r ∈ Ico (0 : ℝ) 1 then ⟨ν r, hν_fin r hr⟩ else 0
    have hμs (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : (μs r : Measure ℂ) = ν r := by
      simp [μs, hr]
    have hμs_compl (r : ℝ) : μs r (sphere c R)ᶜ = 0 := by
      by_cases hr : r ∈ Ico (0 : ℝ) 1
      · rw [FiniteMeasure.null_iff_toMeasure_null, hμs r hr]
        exact hν_compl r
      · simp [μs, hr]
    -- Weak-star compactness: one cluster point `μ` as `r ↑ 1`, chosen before any `w` is fixed.
    obtain ⟨μ, ⟨-, hμ_compl⟩, hμ⟩ :=
      (isCompact_setOfPred_finiteMeasure_le_of_isCompact (u c).toNNReal
        (isCompact_sphere c R)).exists_mapClusterPt (f := 𝓝[<] (1 : ℝ)) (u := μs) (by
          rw [Filter.le_principal_iff, Filter.mem_map]
          refine Filter.univ_mem' fun r => ⟨?_, hμs_compl r⟩
          by_cases hr : r ∈ Ico (0 : ℝ) 1
          · have h : ((μs r).mass : ℝ≥0∞) = ((u c).toNNReal : ℝ≥0∞) := by
              rw [FiniteMeasure.ennreal_mass, hμs r hr, hν_univ r hr]
              rfl
            exact (ENNReal.coe_inj.1 h).le
          · simp [μs, hr])
    obtain ⟨U, hU, hUμ⟩ := mapClusterPt_iff_ultrafilter.1 hμ
    have hU_mem : ∀ᶠ r in (U : Filter ℝ), r ∈ Ico (0 : ℝ) 1 :=
      hU (mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) Ioo_subset_Ico_self)
    refine ⟨μ, inferInstance, (FiniteMeasure.null_iff_toMeasure_null μ _).1 hμ_compl,
      fun w hw => ?_⟩
    rw [poissonIntegral_toSignedMeasure_apply]
    -- Test the cluster point against the fixed kernel `P_w`.
    have hlim := FiniteMeasure.tendsto_integral_of_continuousOn (isCompact_sphere c R)
      (continuousOn_poissonKernel_right_of_mem_ball hw) hUμ
      (Filter.Eventually.of_forall hμs_compl) hμ_compl
    have hint (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) :
        ∫ z, poissonKernel c w z ∂(μs r : Measure ℂ) = u (c + r * (w - c)) := by
      rw [hμs r hr]
      exact integral_poissonKernel_withDensity_circleMeasure_eq (hur r hr) (hur_nonneg r hr) hw
    have hrad : Tendsto (fun r : ℝ => u (c + r * (w - c))) (𝓝[<] 1) (𝓝 (u w)) := by
      have h : Tendsto (fun r : ℝ => c + (r : ℂ) * (w - c)) (𝓝 1) (𝓝 w) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).mul_const (w - c)).const_add c
      exact ((hu w hw).1.continuousAt.tendsto.comp h).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ((hrad.mono_left hU).congr' (hU_mem.mono fun r hr => (hint r hr).symm))
      hlim
  · rintro ⟨μ, _, hμ, hu⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2
        (harmonicOnNhd_poissonIntegral_toSignedMeasure hμ w hw)
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx using hu x hx
    · rw [hu w hw]
      exact poissonIntegral_toSignedMeasure_nonneg hμ hw















end
