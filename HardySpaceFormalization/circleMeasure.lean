import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage

open Complex MeasureTheory Metric Real
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normalized angular measure on one full turn.  This is the measure used by
`circleAverage` before pushing forward by `circleMap`. -/
def angularMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * π)) • volume.restrict (Set.Ico 0 (2 * π))

/-- The normalized measure on the circle with center `c` and signed radius `R`, obtained by
pushing normalized angular measure forward along `circleMap c R`. -/
def circleMeasure (c : ℂ) (R : ℝ) : Measure ℂ := Measure.map (circleMap c R) angularMeasure

-- # Note: this is duplicate with `circle_measure_isProbabilityMeasure` in `HardySpaceDisc.lean`
/-- Integration against `circleMeasure` is integration of the pullback along `circleMap` against
the normalized angular measure. -/
lemma integral_circleMeasure_eq_integral_angularMeasure
    {c : ℂ} {R : ℝ} {f : ℂ → E}
    (hf : AEStronglyMeasurable f (circleMeasure c R)) :
    ∫ z, f z ∂circleMeasure c R = ∫ θ, f (circleMap c R θ) ∂angularMeasure := by
  simpa [circleMeasure] using
    (integral_map (μ := angularMeasure) (φ := circleMap c R)
      (measurable_circleMap c R).aemeasurable hf)

/-- Lower Lebesgue integration against `circleMeasure` is integration of the pullback along
`circleMap` against the normalized angular measure. -/
lemma lintegral_circleMeasure_eq_lintegral_angularMeasure {c : ℂ} {R : ℝ} {f : ℂ → ℝ≥0∞}
    (hf : AEMeasurable f (circleMeasure c R)) :
    ∫⁻ z, f z ∂circleMeasure c R = ∫⁻ θ, f (circleMap c R θ) ∂angularMeasure :=
  lintegral_map' hf (measurable_circleMap c R).aemeasurable

/-- The normalized angular measure is a probability measure. -/
instance isProbabilityMeasure_angularMeasure :
    IsProbabilityMeasure angularMeasure := by
  unfold angularMeasure
  rw [isProbabilityMeasure_iff]
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico]
  simp only [smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hreal : 1 / (2 * π) * (2 * π - 0) = 1 := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hreal, ENNReal.ofReal_one]

/-- The circle measure is a probability measure. -/
instance isProbabilityMeasure_circleMeasure {c : ℂ} {R : ℝ} :
    IsProbabilityMeasure (circleMeasure c R) := by
  rw [circleMeasure]
  exact inferInstance

omit [NormedSpace ℝ E] in
/-- Circle-integrability gives almost-everywhere strong measurability of the pullback to the
angular parameter measure. -/
lemma CircleIntegrable.aestronglyMeasurable_comp_circleMap_angularMeasure
    {c : ℂ} {R : ℝ} {f : ℂ → E} (hf : CircleIntegrable f c R) :
    AEStronglyMeasurable (fun θ : ℝ => f (circleMap c R θ)) angularMeasure := by
  have hIco :
      IntegrableOn (fun θ : ℝ => f (circleMap c R θ)) (Set.Ico 0 (2 * π)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ico_of_le (by positivity)]
    exact hf
  unfold angularMeasure
  exact AEStronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
    hIco.aestronglyMeasurable

/-- On one half-open period, a nondegenerate circle parametrization is a measurable embedding. -/
lemma measurableEmbedding_circleMap_Ico {c : ℂ} {R : ℝ} (hR : R ≠ 0) :
    MeasurableEmbedding ((Set.Ico (0 : ℝ) (2 * π)).domRestrict (circleMap c R)) := by
  refine ContinuousOn.measurableEmbedding measurableSet_Ico
    (continuous_circleMap c R).continuousOn ?_
  exact injOn_circleMap_of_abs_sub_le' (c := c) (R := R) hR (by linarith)

omit [NormedSpace ℝ E] in
/-- Circle-integrability gives almost-everywhere strong measurability with respect to the
normalized circle measure. -/
lemma CircleIntegrable.aestronglyMeasurable_circleMeasure
    {c : ℂ} {R : ℝ} {f : ℂ → E} (hf : CircleIntegrable f c R) :
    AEStronglyMeasurable f (circleMeasure c R) := by
  -- codex without review
  by_cases hR : R = 0
  · subst R
    have hmap0 :
        Measure.map (Function.const ℝ c) angularMeasure = Measure.dirac c := by
      change Measure.map (fun _ : ℝ => c) angularMeasure = Measure.dirac c
      rw [Measure.map_const]
      simp [measure_univ]
    rw [circleMeasure, circleMap_zero_radius, hmap0]
    exact aestronglyMeasurable_dirac
  · let s : Set ℝ := Set.Ico 0 (2 * π)
    let μs : Measure s := Measure.comap ((↑) : s → ℝ) (volume.restrict s)
    have hsubtype_map : Measure.map ((↑) : s → ℝ) μs = volume.restrict s := by
      calc
        Measure.map ((↑) : s → ℝ) μs = (volume.restrict s).restrict s := by
          simpa [μs] using map_comap_subtype_coe (s := s) measurableSet_Ico
            (volume.restrict s)
        _ = volume.restrict s := by
          rw [Measure.restrict_restrict measurableSet_Ico]
          simp [s]
    have hIco :
        IntegrableOn (fun θ : ℝ => f (circleMap c R θ)) s volume := by
      change IntegrableOn (fun θ : ℝ => f (circleMap c R θ))
        (Set.Ico 0 (2 * π)) volume
      rw [← intervalIntegrable_iff_integrableOn_Ico_of_le (by positivity)]
      exact hf
    have hsub :
        AEStronglyMeasurable
          (fun θ : s => f (circleMap c R θ)) μs := by
      have hmap :
          AEStronglyMeasurable (fun θ : ℝ => f (circleMap c R θ))
            (Measure.map ((↑) : s → ℝ) μs) := by
        rw [hsubtype_map]
        exact hIco.aestronglyMeasurable
      exact ((MeasurableEmbedding.subtype_coe measurableSet_Ico).aestronglyMeasurable_map_iff).1
        hmap
    have hemb : MeasurableEmbedding (s.domRestrict (circleMap c R)) := by
      simpa [s] using measurableEmbedding_circleMap_Ico (c := c) (R := R) hR
    have hcircle_base :
        AEStronglyMeasurable f (Measure.map (s.domRestrict (circleMap c R)) μs) :=
      (hemb.aestronglyMeasurable_map_iff).2 hsub
    have hmap_base :
        Measure.map (circleMap c R) (volume.restrict s) =
          Measure.map (s.domRestrict (circleMap c R)) μs := by
      rw [← hsubtype_map]
      rw [Measure.map_map (measurable_circleMap c R) measurable_subtype_coe]
      rfl
    have hcircle_eq :
        circleMeasure c R =
          ENNReal.ofReal (1 / (2 * π)) • Measure.map (s.domRestrict (circleMap c R)) μs := by
      unfold circleMeasure angularMeasure
      rw [Measure.map_smul, hmap_base]
      exact (measurable_circleMap c R).aemeasurable
    exact AEStronglyMeasurable.mono_ac
      (by rw [hcircle_eq]; exact Measure.smul_absolutelyContinuous) hcircle_base

omit [NormedSpace ℝ E] in
/-- Circle-integrable functions are integrable against normalized circle measure. -/
lemma CircleIntegrable.integrable_circleMeasure
    {c : ℂ} {R : ℝ} {f : ℂ → E} (hf : CircleIntegrable f c R) :
    Integrable f (circleMeasure c R) := by
  apply (integrable_map_measure hf.aestronglyMeasurable_circleMeasure
    (measurable_circleMap c R).aemeasurable).2
  have hIco : IntegrableOn (fun θ : ℝ => f (circleMap c R θ))
      (Set.Ico 0 (2 * π)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ico_of_le (by positivity)]
    exact hf
  exact hIco.smul_measure ENNReal.ofReal_ne_top

omit [NormedSpace ℝ E] in
/-- Integrability against the normalized circle measure gives circle integrability. -/
lemma MeasureTheory.Integrable.circleIntegrable_of_circleMeasure {c : ℂ} {R : ℝ} {f : ℂ → E}
    (hf : Integrable f (circleMeasure c R)) : CircleIntegrable f c R := by
  have h1 : Integrable (fun θ => f (circleMap c R θ)) angularMeasure :=
    (integrable_map_measure hf.aestronglyMeasurable (measurable_circleMap c R).aemeasurable).1 hf
  unfold angularMeasure at h1
  rw [integrable_smul_measure (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]
    at h1
  unfold CircleIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by positivity)]
  exact h1

/-- `circleAverage` is integration with respect to the normalized circle measure. -/
lemma circleAverage_eq_integral_circleMeasure {c : ℂ} {R : ℝ} {f : ℂ → E}
    (hf : CircleIntegrable f c R) :
    circleAverage f c R = ∫ z, f z ∂circleMeasure c R := by
  rw [integral_circleMeasure_eq_integral_angularMeasure
    hf.aestronglyMeasurable_circleMeasure]
  unfold circleAverage angularMeasure
  rw [integral_smul_measure]
  rw [intervalIntegral.integral_of_le (by positivity)]
  rw [← integral_Ico_eq_integral_Ioc]
  congr 1
  rw [ENNReal.toReal_ofReal]
  · field_simp [Real.pi_ne_zero]
  · positivity

/-- The circle measure is supported on its circle. -/
lemma ae_mem_sphere_circleMeasure {c : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ z ∂circleMeasure c R, z ∈ sphere c R :=
    (ae_map_iff (measurable_circleMap c R).aemeasurable
    (p := fun z => z ∈ sphere c R) Metric.isClosed_sphere.measurableSet).2 <|
      ae_of_all _ fun θ => circleMap_mem_sphere c hR θ


/-- The circle measure vanishes off its circle. -/
theorem circleMeasure_compl_sphere {c : ℂ} {R : ℝ} (hR : 0 ≤ R) : circleMeasure c R (sphere c R)ᶜ = 0 := by
  have h := ae_mem_sphere_circleMeasure (c := c) (R := R) hR
  rwa [ae_iff, ← Set.compl_ofPred, Set.ofPred_mem_eq] at h

/-- An open set meeting a circle of positive radius has positive circle measure. -/
lemma circleMeasure_pos_of_isOpen {c : ℂ} {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (hUs : (U ∩ sphere c R).Nonempty) : 0 < circleMeasure c R U := by
  obtain ⟨z, hzU, hz⟩ := hUs
  have hz' : z ∈ Set.range (circleMap c R) := by rwa [range_circleMap, abs_of_pos hR]
  obtain ⟨θ₀, rfl⟩ := hz'
  -- Move the parameter into one period `[0, 2π)`.
  set θ₁ := toIcoMod two_pi_pos 0 θ₀ with hθ₁_def
  have hθ₁ : θ₁ ∈ Set.Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico _ _ _
  rw [zero_add] at hθ₁
  have hθ₁U : circleMap c R θ₁ ∈ U := by
    rw [hθ₁_def, ← self_sub_toIcoDiv_zsmul, (periodic_circleMap c R).sub_zsmul_eq]
    exact hzU
  -- The preimage of `U` is open, so it contains `[θ₁, θ₁ + ε)`.
  have hV : IsOpen (circleMap c R ⁻¹' U) := hU.preimage (continuous_circleMap c R)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV θ₁ hθ₁U
  set b := min (θ₁ + ε) (2 * π)
  have hb : θ₁ < b := lt_min (by linarith) hθ₁.2
  have hsub : Set.Ioo θ₁ b ⊆ circleMap c R ⁻¹' U ∩ Set.Ico 0 (2 * π) := by
    intro x hx
    refine ⟨hεV ?_, hθ₁.1.trans hx.1.le, hx.2.trans_le (min_le_right _ _)⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hx.1], hx.2.trans_le (min_le_left _ _)⟩
  rw [circleMeasure, Measure.map_apply (measurable_circleMap c R) hU.measurableSet,
    angularMeasure, Measure.smul_apply, Measure.restrict_apply hV.measurableSet, smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' ?_
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hb)

/-- Continuous boundary data is integrable against the circle measure. -/
theorem ContinuousOn.integrable_circleMeasure {k : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hk : ContinuousOn k (sphere c R)) : Integrable k (circleMeasure c R) := by
  have hae := ae_mem_sphere_circleMeasure (c := c) (R := R) hR
  have hmeas : AEStronglyMeasurable k (circleMeasure c R) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hk.aestronglyMeasurable Metric.isClosed_sphere.measurableSet
  obtain ⟨C, hC⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hk
  refine (integrable_const C).mono' hmeas ?_
  filter_upwards [hae] with z hz using hC z hz

/-- Continuous real boundary data belongs to every Lp space on the circle. -/
theorem ContinuousOn.memLp_circleMeasure {k : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hk : ContinuousOn k (sphere c R)) (hR : 0 ≤ R) (p : ℝ≥0∞) :
    MemLp k p (circleMeasure c R) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hk
  exact MemLp.of_bound (hk.integrable_circleMeasure hR).aestronglyMeasurable C
    ((ae_mem_sphere_circleMeasure hR).mono fun z hz => hC z hz)

/-- If `P * φ` is circle-integrable, then `φ` is integrable against the circle measure weighted by
the nonnegative density `P`. -/
lemma integrable_withDensity_circleMeasure_of_circleIntegrable
    {c : ℂ} {R : ℝ} {P φ : ℂ → ℝ}
    (hP_meas : AEMeasurable P (circleMeasure c R))
    (hP_nonneg : ∀ᵐ z ∂circleMeasure c R, 0 ≤ P z)
    (hPφ : CircleIntegrable (fun z : ℂ => P z * φ z) c R) :
    Integrable φ ((circleMeasure c R).withDensity fun z => ENNReal.ofReal (P z)) := by
  apply (integrable_withDensity_iff_integrable_smul₀' hP_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
  refine hPφ.integrable_circleMeasure.congr ?_
  filter_upwards [hP_nonneg] with z hz
  simp [ENNReal.toReal_ofReal hz, smul_eq_mul]

/-- Integrating against a density with respect to circle measure is the same as taking the
circle average after multiplying by that density. -/
lemma integral_withDensity_circleMeasure_eq_circleAverage_mul
    {c : ℂ} {R : ℝ} {P φ : ℂ → ℝ}
    (hP_meas : AEMeasurable P (circleMeasure c R))
    (hP_nonneg : ∀ᵐ z ∂circleMeasure c R, 0 ≤ P z)
    (hPφ : CircleIntegrable (fun z : ℂ => P z * φ z) c R) :
    circleAverage (fun z : ℂ => P z * φ z) c R =
     ∫ z, φ z ∂((circleMeasure c R).withDensity fun z => ENNReal.ofReal (P z)) := by
  rw [circleAverage_eq_integral_circleMeasure hPφ,
    integral_withDensity_eq_integral_toReal_smul₀ hP_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hP_nonneg] with z hz
  simp [ENNReal.toReal_ofReal hz, smul_eq_mul]

-- # might possibly goes to Mathlib
/-- The mass that a measure weighted by a nonnegative integrable real density gives to a measurable
set is the integral of the density over that set. -/
lemma withDensity_ofReal_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    {s : Set α} (hs : MeasurableSet s) (hf : IntegrableOn f s μ)
    (hf_nonneg : 0 ≤ᵐ[μ.restrict s] f) :
    μ.withDensity (fun x => ENNReal.ofReal (f x)) s = ENNReal.ofReal (∫ x in s, f x ∂μ) := by
  rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hf hf_nonneg]

/-- The total mass of the circle measure weighted by a nonnegative circle-integrable density is the
circle average of the density. -/
lemma withDensity_circleMeasure_univ
    {c : ℂ} {R : ℝ} {P : ℂ → ℝ} (hP_nonneg : ∀ᵐ z ∂circleMeasure c R, 0 ≤ P z)
    (hP_int : CircleIntegrable P c R) :
    (circleMeasure c R).withDensity (fun z => ENNReal.ofReal (P z)) Set.univ =
      ENNReal.ofReal (circleAverage P c R) := by
  rw [withDensity_ofReal_apply MeasurableSet.univ hP_int.integrable_circleMeasure.integrableOn
    (by rwa [Measure.restrict_univ]), setIntegral_univ,
    ← circleAverage_eq_integral_circleMeasure hP_int]

/-- If a circle-density is nonnegative and has circle average one, then the corresponding weighted
circle measure is a probability measure. -/
lemma isProbabilityMeasure_withDensity_circleMeasure
    {c : ℂ} {R : ℝ} {P : ℂ → ℝ}
    (hP_nonneg : ∀ᵐ z ∂circleMeasure c R, 0 ≤ P z)
    (hP_int : CircleIntegrable P c R)
    (hP_avg : circleAverage P c R = 1) :
    IsProbabilityMeasure ((circleMeasure c R).withDensity fun z => ENNReal.ofReal (P z)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hP_int.integrable_circleMeasure hP_nonneg,
    ← circleAverage_eq_integral_circleMeasure hP_int, hP_avg, ENNReal.ofReal_one]

end
