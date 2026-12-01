import HardySpaceFormalization.ForMathlib.LpPairingIsometry_hand
import HardySpaceFormalization.ForMathlib.RNP_hand

open ENNReal MeasureTheory ComplexConjugate Filter Topology


namespace MeasureTheory

-- Target: `Mathlib/MeasureTheory/Function/LpSpace/Indicator.lean`, after `indicatorConstLp_sub`.
section IndicatorConstLp

variable {α E 𝕜 : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] {s : Set α} {hs : MeasurableSet s} {hμs : μ s ≠ ∞} {c : E}
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- A version of `Set.indicator_smul` for `MeasureTheory.indicatorConstLp` -/
theorem indicatorConstLp_smul {a : 𝕜} :
    a • indicatorConstLp p hs hμs c = indicatorConstLp p hs hμs (a • c) := by
  simp_rw [indicatorConstLp, ← MemLp.toLp_const_smul, Set.indicator_smul]
  rfl

variable (𝕜 p) in
/-- `MeasureTheory.indicatorConstLp` as a linear map in the constant `c`. -/
noncomputable def indicatorConstLpₗ (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    E →ₗ[𝕜] Lp E p μ where
  toFun := indicatorConstLp p hs hμs
  map_add' _ _ := indicatorConstLp_add.symm
  map_smul' _ _ := indicatorConstLp_smul.symm

@[simp]
theorem indicatorConstLpₗ_apply :
    indicatorConstLpₗ 𝕜 p hs hμs c = indicatorConstLp p hs hμs c := rfl

theorem norm_indicatorConstLpₗ_le :
    ‖indicatorConstLpₗ 𝕜 p hs hμs c‖ ≤ μ.real s ^ (1 / p.toReal) * ‖c‖ := by
  rw [indicatorConstLpₗ_apply, mul_comm]
  exact norm_indicatorConstLp_le

end IndicatorConstLp

section IndicatorConstLpCLM

variable {α E 𝕜 : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedAddCommGroup E] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  {s : Set α} {hs : MeasurableSet s} {hμs : μ s ≠ ∞} {c : E}

variable (𝕜 p) in
/-- `MeasureTheory.indicatorConstLp` as a continuous linear map in the constant `c`. -/
noncomputable def indicatorConstLpCLM (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    E →L[𝕜] Lp E p μ :=
  (indicatorConstLpₗ 𝕜 p hs hμs).mkContinuous (μ.real s ^ (1 / p.toReal))
    fun _ ↦ norm_indicatorConstLpₗ_le

@[simp]
theorem indicatorConstLpCLM_apply :
    indicatorConstLpCLM 𝕜 p hs hμs c = indicatorConstLp p hs hμs c := rfl

theorem norm_indicatorConstLpCLM_le :
    ‖(indicatorConstLpCLM 𝕜 p hs hμs : E →L[𝕜] Lp E p μ)‖ ≤ μ.real s ^ (1 / p.toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg measureReal_nonneg _) _

end IndicatorConstLpCLM

end MeasureTheory


noncomputable section

universe u

variable {α : Type u} {𝕜 E F G : Type*} {m : MeasurableSpace α} {μ : Measure α} {p q : ENNReal}
    [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    (B : E →L[𝕜] F →L[𝕜] 𝕜)

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]
variable [HolderConjugate p q] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G] [CompleteSpace G]



namespace ContinuousLinearMap

/- ## The `F*`-valued vector measure induced by a functional on `L^q(μ; F)` -/

open scoped Classical in
/-- The set function `A ↦ (v ↦ Φ (𝟙_{A ∩ s} v))` induced by `Φ ∈ (L^q(μ; F))*`. -/
def indicatorComp (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) : Set α → StrongDual 𝕜 F := fun A ↦
  if hA : MeasurableSet A then
    Φ.comp (indicatorConstLpCLM 𝕜 q (hA.inter hs) (measure_inter_lt_top_of_right_ne_top hμs).ne)
  else 0

lemma indicatorComp_apply (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) {A : Set α} (hA : MeasurableSet A) (v : F) :
    indicatorComp Φ hs hμs A v =
      Φ (indicatorConstLp q (hA.inter hs) (measure_inter_lt_top_of_right_ne_top hμs).ne v) := by
  simp [indicatorComp, hA]

lemma indicatorComp_of_measurableSet (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {A : Set α} (hA : MeasurableSet A) :
    indicatorComp Φ hs hμs A =
      Φ.comp (indicatorConstLpCLM 𝕜 q (hA.inter hs) (measure_inter_lt_top_of_right_ne_top hμs).ne) := by
  simp [indicatorComp, hA]

lemma indicatorComp_of_not_measurable (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {A : Set α} (hA : ¬MeasurableSet A) :
    indicatorComp Φ hs hμs A = 0 := by
  simp [indicatorComp, hA]

lemma indicatorComp_empty (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) : indicatorComp Φ hs hμs ∅ = 0 := by
  ext v
  simp [indicatorComp]

lemma indicatorComp_union (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) :
    indicatorComp Φ hs hμs (A ∪ B) = indicatorComp Φ hs hμs A + indicatorComp Φ hs hμs B := by
  ext v
  rw [add_apply, indicatorComp_apply Φ hs hμs (hA.union hB),
    indicatorComp_apply Φ hs hμs hA, indicatorComp_apply Φ hs hμs hB]
  simp_rw [Set.union_inter_distrib_right]
  rw [indicatorConstLp_disjoint_union, map_add]
  exact hAB.mono Set.inter_subset_left Set.inter_subset_left

lemma norm_indicatorComp_le (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (A : Set α) :
    ‖indicatorComp Φ hs hμs A‖ ≤ ‖Φ‖ * μ.real (A ∩ s) ^ (1 / q.toReal) := by
  by_cases hA : MeasurableSet A
  · rw [indicatorComp_of_measurableSet Φ hs hμs hA]
    grw [opNorm_comp_le _ _]
    gcongr
    exact norm_indicatorConstLpCLM_le
  · rw [indicatorComp_of_not_measurable Φ hs hμs hA, norm_zero]
    positivity

/-- Finite additivity of `indicatorComp` over a finset of pairwise disjoint measurable sets. -/
lemma indicatorComp_biUnion_finset (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {A : ℕ → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Function.onFun Disjoint A)) (S : Finset ℕ) :
    ∑ i ∈ S, indicatorComp Φ hs hμs (A i) = indicatorComp Φ hs hμs (⋃ i ∈ S, A i) := by
  -- Claude without review
  induction S using Finset.induction_on with
  | empty => simp [indicatorComp_empty]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.set_biUnion_insert,
      indicatorComp_union Φ hs hμs (hA a) (Finset.measurableSet_biUnion S fun i _ ↦ hA i)]
    exact Set.disjoint_iUnion₂_right.2 fun i hi ↦ hAd (ne_of_mem_of_not_mem hi ha).symm

/-- `G(A) - G(B) = G(A \ B)` for measurable `B ⊆ A`. -/
lemma indicatorComp_diff (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    indicatorComp Φ hs hμs A - indicatorComp Φ hs hμs B = indicatorComp Φ hs hμs (A \ B) := by
  rw [sub_eq_iff_eq_add', ← indicatorComp_union Φ hs hμs hB (hA.diff hB) Set.disjoint_sdiff_right,
    Set.union_sdiff_cancel hBA]

/-- For pairwise disjoint measurable `Aᵢ` with `μ (⋃ i, Aᵢ) < ∞`, the measure of the tail
`(⋃ i, Aᵢ) \ ⋃ i ∈ S, Aᵢ` tends to `0` along finsets `S`. -/
lemma _root_.MeasureTheory.tendsto_measure_iUnion_diff_biUnion_finset {A : ℕ → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Function.onFun Disjoint A))
    (hμA : μ (⋃ i, A i) ≠ ∞) :
    Tendsto (fun S : Finset ℕ ↦ μ ((⋃ i, A i) \ ⋃ i ∈ S, A i)) atTop (𝓝 0) := by
  -- Claude without review
  have hsum : ∑' i, μ (A i) ≠ ∞ := by rwa [← measure_iUnion hAd hA]
  refine (ENNReal.tendsto_tsum_compl_atTop_zero hsum).congr fun S ↦ ?_
  have hset : (⋃ i, A i) \ ⋃ i ∈ S, A i = ⋃ i : {i // i ∉ S}, A i := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, Subtype.exists, exists_prop, not_exists, not_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hS⟩
      exact ⟨i, fun h ↦ hS i h hi, hi⟩
    · rintro ⟨i, hiS, hi⟩
      exact ⟨⟨i, hi⟩, fun j hj hxj ↦
        Set.disjoint_left.1 (hAd (ne_of_mem_of_not_mem hj hiS)) hxj hi⟩
  rw [hset, measure_iUnion (f := fun i : {i // i ∉ S} ↦ A i)
    (fun i j hij ↦ hAd fun h ↦ hij (Subtype.ext h)) fun i ↦ hA i]

/-- Countable additivity of `indicatorComp` on disjoint measurable sets; this uses `q ≠ ∞`. -/
lemma hasSum_indicatorComp_iUnion (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {A : ℕ → Set α} (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise (Function.onFun Disjoint A)) :
    HasSum (fun i ↦ indicatorComp Φ hs hμs (A i)) (indicatorComp Φ hs hμs (⋃ i, A i)) := by
  sorry

/-- The `F*`-valued vector measure `A ↦ (v ↦ Φ (𝟙_{A ∩ s} v))` induced by `Φ ∈ (L^q(μ; F))*`.-/
def toVectorMeasure (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : VectorMeasure α (StrongDual 𝕜 F) where
  measureOf' := indicatorComp Φ hs hμs
  empty' := indicatorComp_empty Φ hs hμs
  not_measurable' _ hA := indicatorComp_of_not_measurable Φ hs hμs hA
  m_iUnion' _ hA hAd := hasSum_indicatorComp_iUnion hq Φ hs hμs hA hAd

lemma toVectorMeasure_apply (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (A : Set α) :
    toVectorMeasure hq Φ hs hμs A = indicatorComp Φ hs hμs A := rfl

lemma norm_toVectorMeasure_le (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (A : Set α) :
    ‖toVectorMeasure hq Φ hs hμs A‖ ≤ ‖Φ‖ * μ.real (A ∩ s) ^ (1 / q.toReal) :=
  norm_indicatorComp_le Φ hs hμs A

-- # Here are some properties of `toVectorMeasure` that will be useful in proving surjectivity:

/-- The claim `|G|(A) ≤ ‖Φ‖ μ(A ∩ s)^{1/q}` for the variation `|G|` of `G = toVectorMeasure`. -/
lemma variation_toVectorMeasure_le (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {A : Set α} (hA : MeasurableSet A) :
    VectorMeasure.variation (V := StrongDual 𝕜 F) (toVectorMeasure hq Φ hs hμs) A ≤
      ‖Φ‖ₑ * μ (A ∩ s) ^ (1 / q.toReal) := by
  sorry

/-- `|G|(X) < ∞`. -/
lemma isFiniteMeasure_variation_toVectorMeasure (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ))
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    IsFiniteMeasure (VectorMeasure.variation (V := StrongDual 𝕜 F) (toVectorMeasure hq Φ hs hμs)) :=
  -- Claude without review
  ⟨(variation_toVectorMeasure_le hq Φ hs hμs MeasurableSet.univ).trans_lt <| by
    rw [Set.univ_inter]
    exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμs)⟩

/-- `|G| ≪ μ`. -/
lemma variation_toVectorMeasure_absolutelyContinuous (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ))
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    VectorMeasure.variation (V := StrongDual 𝕜 F) (toVectorMeasure hq Φ hs hμs) ≪ μ := by
  -- Claude without review
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ nonpos_iff_eq_zero.1 ?_
  have hq₀ : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  calc _ ≤ ‖Φ‖ₑ * μ (A ∩ s) ^ (1 / q.toReal) := variation_toVectorMeasure_le hq Φ hs hμs hA
    _ = 0 := by
      rw [measure_mono_null Set.inter_subset_left hμA, ENNReal.zero_rpow_of_pos (by positivity),
        mul_zero]

/-- `G ≪ μ`. -/
lemma toVectorMeasure_absolutelyContinuous (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ))
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    toVectorMeasure hq Φ hs hμs ≪ᵥ μ.toENNRealVectorMeasure := by
  -- Claude without review
  intro A hA
  by_cases hAm : MeasurableSet A
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hAm] at hA
    exact enorm_eq_zero.1 <| nonpos_iff_eq_zero.1 <|
      (VectorMeasure.enorm_measure_le_variation (V := StrongDual 𝕜 F) _ A).trans_eq
        (variation_toVectorMeasure_absolutelyContinuous hq Φ hs hμs hA)
  · exact VectorMeasure.not_measurable _ hAm

/- ## The converse of the pairing map: the density `g` of `Φ` -/

/-- The density `g ∈ L¹(μ; F*)` of `G = toVectorMeasure hq Φ hs hμs`, given by the RNP of `F*`:
`G(A) = ∫_A g dμ` for all measurable `A`. -/
def rnDensity (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    α → StrongDual 𝕜 F :=
  (hX _ (isFiniteMeasure_variation_toVectorMeasure hq Φ hs hμs)
    (toVectorMeasure_absolutelyContinuous hq Φ hs hμs)).choose

-- Claude without review
lemma integrable_rnDensity (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    Integrable (rnDensity hX hq Φ hs hμs) μ :=
  (hX _ (isFiniteMeasure_variation_toVectorMeasure hq Φ hs hμs)
    (toVectorMeasure_absolutelyContinuous hq Φ hs hμs)).choose_spec.1

-- Claude without review
lemma withDensityᵥ_rnDensity (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    μ.withDensityᵥ (rnDensity hX hq Φ hs hμs) = toVectorMeasure hq Φ hs hμs :=
  (hX _ (isFiniteMeasure_variation_toVectorMeasure hq Φ hs hμs)
    (toVectorMeasure_absolutelyContinuous hq Φ hs hμs)).choose_spec.2

-- Claude without review
/-- `Φ (𝟙_{A ∩ s} v) = ∫_A g(x)(v) dμ(x)` for the density `g = rnDensity hX hq Φ hs hμs`. -/
lemma apply_indicatorConstLp_eq_setIntegral_rnDensity
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    {A : Set α} (hA : MeasurableSet A) (v : F) :
    Φ (indicatorConstLp q (hA.inter hs) (measure_inter_lt_top_of_right_ne_top hμs).ne v) =
      ∫ x in A, rnDensity hX hq Φ hs hμs x v ∂μ := by
  rw [← indicatorComp_apply Φ hs hμs hA, ← toVectorMeasure_apply hq,
    ← withDensityᵥ_rnDensity hX, withDensityᵥ_apply (integrable_rnDensity hX hq Φ hs hμs) hA,
    integral_apply (integrable_rnDensity hX hq Φ hs hμs).integrableOn]

-- Think about how to make it into mathlib
omit [Fact (1 ≤ q)] in
/-- `𝟙_s f ∈ L^q(μ; F)` for a simple function `f` and `μ s < ∞`. -/
lemma _root_.MeasureTheory.SimpleFunc.memLp_indicator (f : SimpleFunc α F) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) : MemLp (s.indicator f) q μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (f.memLp_of_isFiniteMeasure q _)

/-- `Φ (𝟙_s f) = ∫_s g(x)(f(x)) dμ(x)` for every simple function `f`, where
`g = rnDensity hX hq Φ hs hμs`. -/
lemma apply_toLp_indicator_eq_setIntegral_rnDensity
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (f : SimpleFunc α F) :
    Φ ((f.memLp_indicator hs hμs).toLp (s.indicator f)) =
      ∫ x in s, rnDensity hX hq Φ hs hμs x (f x) ∂μ := by
  -- Claude without review
  set g := rnDensity hX hq Φ hs hμs
  have hg : Integrable g μ := integrable_rnDensity hX hq Φ hs hμs
  have hint (f : SimpleFunc α F) : Integrable (fun x ↦ g x (f x)) μ := by
    obtain ⟨C, hC⟩ := f.exists_forall_norm_le
    refine Integrable.mono' (hg.norm.mul_const C) ?_ (.of_forall fun x ↦ ?_)
    · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.prodMk f.aestronglyMeasurable)
    · exact (le_opNorm _ _).trans (by gcongr; exact hC x)
  induction f using SimpleFunc.induction with
  | @const c A hA =>
    have hA' := hA.inter hs
    have : (SimpleFunc.memLp_indicator _ hs hμs).toLp
        (s.indicator (SimpleFunc.piecewise A hA (SimpleFunc.const α c) (SimpleFunc.const α 0))) =
        indicatorConstLp q (hA'.inter hs) (measure_inter_lt_top_of_right_ne_top hμs).ne c :=
      MemLp.toLp_congr _ _ (.of_forall fun x ↦ by
        by_cases hxA : x ∈ A <;> by_cases hxs : x ∈ s <;> simp [hxA, hxs])
    rw [this, apply_indicatorConstLp_eq_setIntegral_rnDensity hX hq Φ hs hμs hA' c,
      ← integral_indicator hs, ← integral_indicator hA']
    congr 1
    ext x
    by_cases hxA : x ∈ A <;> by_cases hxs : x ∈ s <;> simp [hxA, hxs, g]
  | @add f₁ f₂ _ h₁ h₂ =>
    rw [MemLp.toLp_congr _ ((f₁.memLp_indicator hs hμs).add (f₂.memLp_indicator hs hμs))
        (.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]),
      MemLp.toLp_add (f₁.memLp_indicator hs hμs) (f₂.memLp_indicator hs hμs), map_add, h₁, h₂,
      ← integral_add (hint f₁).integrableOn (hint f₂).integrableOn]
    simp

/-- The claim `‖g‖_p ≤ ‖Φ‖` for the density `g = rnDensity hX hq Φ hs hμs`. -/
lemma eLpNorm_rnDensity_le (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F))
    (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) :
    eLpNorm (rnDensity hX hq Φ hs hμs) p μ ≤ ‖Φ‖ₑ := by
  sorry

/-- `g ∈ L^p(μ; F*)` for the density `g = rnDensity hX hq Φ hs hμs`. -/
lemma memLp_rnDensity
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    MemLp (rnDensity hX hq Φ hs hμs) p μ :=
  (eLpNorm_rnDensity_le hX hq Φ hs hμs).trans_lt enorm_lt_top

/-- `Φ (𝟙_s f) = ∫_s g(x)(f(x)) dμ(x)` for every `f ∈ L^q(μ; F)`, where
`g = rnDensity hX hq Φ hs hμs`. -/
lemma apply_toLp_indicator_eq_setIntegral_rnDensity_of_Lp
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (f : Lp F q μ) :
    Φ (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)) =
      ∫ x in s, rnDensity hX hq Φ hs hμs x (f x) ∂μ := by
  -- Claude without review
  set g := rnDensity hX hq Φ hs hμs
  -- `L f = 𝟙_s f` as a map `L^q → L^q`; it is `1`-Lipschitz.
  let L : Lp F q μ → Lp F q μ := fun f ↦
    ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)
  have hL_coe (f : Lp F q μ) : L f =ᵐ[μ] s.indicator f := MemLp.coeFn_toLp _
  have hL : LipschitzWith 1 L := by
    refine LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← MemLp.toLp_sub, Lp.norm_toLp,
      Lp.norm_def, ← Set.indicator_sub']
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [eLpNorm_congr_ae (Lp.coeFn_sub f₁ f₂)]
    exact eLpNorm_indicator_le _ hs.nullMeasurableSet
  -- The right-hand side is `Φ_J(g)(𝟙_s f)`.
  let p := q.conjExponent
  have : Fact (1 ≤ p) := ⟨le_self_add⟩
  have : HolderConjugate p q := (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have hg := memLp_rnDensity (p := p) hX hq Φ hs hμs
  have hR (f : Lp F q μ) : ∫ x in s, g x (f x) ∂μ =
      (ContinuousLinearMap.id 𝕜 (F →L[𝕜] 𝕜)).lpPairing μ p q (hg.toLp g) (L f) := by
    rw [lpPairing_eq_integral, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hL_coe f] with x h₁ h₂
    rw [h₁, h₂]
    by_cases hx : x ∈ s <;> simp [hx, g]
  -- Both sides are continuous in `f` and agree on simple functions.
  have key : (fun f ↦ Φ (L f)) = fun f ↦ ∫ x in s, g x (f x) ∂μ := by
    simp_rw [hR]
    refine (Lp.simpleFunc.denseRange hq).equalizer (Φ.continuous.comp hL.continuous)
      (((ContinuousLinearMap.id 𝕜 (F →L[𝕜] 𝕜)).lpPairing μ p q (hg.toLp g)).continuous.comp
        hL.continuous) (funext fun φ ↦ ?_)
    simp only [Function.comp_apply, ← hR]
    have hφ := Lp.simpleFunc.toSimpleFunc_eq_toFun φ
    have h₁ : L φ = ((Lp.simpleFunc.toSimpleFunc φ).memLp_indicator hs hμs).toLp
        (s.indicator (Lp.simpleFunc.toSimpleFunc φ)) :=
      MemLp.toLp_congr _ _ (by filter_upwards [hφ] with x hx; simp [Set.indicator, hx])
    rw [h₁, apply_toLp_indicator_eq_setIntegral_rnDensity]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hφ] with x hx
    rw [hx]
  exact congrFun key f

/-- `Φ_J(g)(𝟙_s f) = Φ(𝟙_s f)` for every `f ∈ L^q(μ; F)`, where `g = rnDensity hX hq Φ hs hμs`:
on functions supported in `s`, the functional induced by `g` is `Φ`. -/
lemma lpPairing_rnDensity_indicator
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F))
    (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (f : Lp F q μ) :
    (ContinuousLinearMap.id 𝕜 (F →L[𝕜] 𝕜)).lpPairing μ p q
        ((memLp_rnDensity hX hq Φ hs hμs).toLp _)
        (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)) =
      Φ (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)) := by
  -- Claude without review
  rw [ContinuousLinearMap.lpPairing_toLp_indicator_right _ _ hs,
    apply_toLp_indicator_eq_setIntegral_rnDensity_of_Lp hX hq Φ hs hμs f]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [(memLp_rnDensity (p := p) hX hq Φ hs hμs).coeFn_toLp] with x hx
  simp [hx]

/- ## Surjectivity of L^p pairing : canonical pairing `F* × F → 𝕜` such that `F*` has the RNP -/

theorem lpPairing_id_surjective_of_finite [IsFiniteMeasure μ] (hq : q ≠ ∞)
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) :
    Function.Surjective ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] 𝕜)).lpPairing μ p q) := by
  -- Claude without review
  intro Φ
  have hμ : μ Set.univ ≠ ∞ := measure_ne_top μ _
  refine ⟨(memLp_rnDensity hX hq Φ MeasurableSet.univ hμ).toLp _, ?_⟩
  ext f
  simpa using lpPairing_rnDensity_indicator hX hq Φ MeasurableSet.univ hμ f

-- # Now we'd like to extend finite measure case to σ-finite case:

/-- For `μ` σ-finite, the global density `g` of `Φ`, glued from the local densities on the
spanning sets `Xₙ = spanningSets μ n`: `g = gₙ` on `Xₙ \ Xₙ₋₁`, where
`gₙ = rnDensity hX hq Φ (measurableSet_spanningSets μ n) _`. -/
def rnDensitySigmaFinite [SigmaFinite μ] (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F))
    (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) : α → StrongDual 𝕜 F := fun x ↦
  rnDensity hX hq Φ (measurableSet_spanningSets μ (spanningSetsIndex μ x))
    (measure_spanningSets_lt_top μ _).ne x

/-- The claim `‖g‖_p ≤ ‖Φ‖` for the global density `g = rnDensitySigmaFinite hX hq Φ`,
for `p ≠ ∞` (monotone convergence). -/
lemma eLpNorm_rnDensitySigmaFinite_le_of_ne_top [SigmaFinite μ] (hp : p ≠ ∞)
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) :
    eLpNorm (rnDensitySigmaFinite hX hq Φ) p μ ≤ ‖Φ‖ₑ := by
  sorry

/-- The claim `‖g‖_p ≤ ‖Φ‖` for the global density `g = rnDensitySigmaFinite hX hq Φ`,
for `p = ∞`. -/
lemma eLpNorm_rnDensitySigmaFinite_le_of_eq_top [SigmaFinite μ] (hp : p = ∞)
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) :
    eLpNorm (rnDensitySigmaFinite hX hq Φ) p μ ≤ ‖Φ‖ₑ := by
  sorry

/-- `g ∈ L^p(μ; F*)` for the global density `g = rnDensitySigmaFinite hX hq Φ`. -/
lemma memLp_rnDensitySigmaFinite [SigmaFinite μ]
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) :
    MemLp (rnDensitySigmaFinite hX hq Φ) p μ := by
  by_cases hp : p = ∞
  · exact (eLpNorm_rnDensitySigmaFinite_le_of_eq_top hp hX hq Φ).trans_lt enorm_lt_top
  · exact (eLpNorm_rnDensitySigmaFinite_le_of_ne_top hp hX hq Φ).trans_lt enorm_lt_top

/-- Uniqueness of the local densities: for `s ⊆ t`, the densities of `Φ` on `s` and on `t`
agree a.e. on `s`. -/
lemma rnDensity_ae_eq_of_subset (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F))
    (hq : q ≠ ∞) (Φ : StrongDual 𝕜 (Lp F q μ)) {s t : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (hst : s ⊆ t) :
    rnDensity hX hq Φ hs hμs =ᵐ[μ.restrict s] rnDensity hX hq Φ ht hμt := by
  -- Claude without review
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (integrable_rnDensity hX hq Φ hs hμs).restrict
    (integrable_rnDensity hX hq Φ ht hμt).restrict fun A hA _ ↦ ?_
  rw [Measure.restrict_restrict hA,
    ← withDensityᵥ_apply (integrable_rnDensity hX hq Φ hs hμs) (hA.inter hs),
    ← withDensityᵥ_apply (integrable_rnDensity hX hq Φ ht hμt) (hA.inter hs),
    withDensityᵥ_rnDensity, withDensityᵥ_rnDensity, toVectorMeasure_apply,
    toVectorMeasure_apply]
  ext v
  rw [indicatorComp_apply Φ hs hμs (hA.inter hs), indicatorComp_apply Φ ht hμt (hA.inter hs)]
  have h₁ : A ∩ s ∩ s = A ∩ s := by simp [Set.inter_assoc]
  have h₂ : A ∩ s ∩ t = A ∩ s := Set.inter_eq_left.2 (Set.inter_subset_right.trans hst)
  simp_rw [h₁, h₂]

/-- The global density `g` agrees a.e. on `Xₙ = spanningSets μ n` with the local density
`gₙ = rnDensity hX hq Φ (measurableSet_spanningSets μ n) _`. -/
lemma rnDensitySigmaFinite_ae_eq [SigmaFinite μ]
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) (n : ℕ) :
    rnDensitySigmaFinite hX hq Φ =ᵐ[μ.restrict (spanningSets μ n)]
      rnDensity hX hq Φ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne := by
  -- Claude without review
  have key : ∀ k, ∀ᵐ x ∂μ, x ∈ spanningSets μ k → x ∈ spanningSets μ n →
      rnDensity hX hq Φ (measurableSet_spanningSets μ k) (measure_spanningSets_lt_top μ k).ne x =
        rnDensity hX hq Φ (measurableSet_spanningSets μ n)
          (measure_spanningSets_lt_top μ n).ne x := by
    intro k
    rcases le_total k n with hkn | hnk
    · filter_upwards [(ae_restrict_iff' (measurableSet_spanningSets μ k)).1
        (rnDensity_ae_eq_of_subset hX hq Φ _ _ _ _ (monotone_spanningSets μ hkn))]
        with x hx hxk _
      exact hx hxk
    · filter_upwards [(ae_restrict_iff' (measurableSet_spanningSets μ n)).1
        (rnDensity_ae_eq_of_subset hX hq Φ _ _ _ _ (monotone_spanningSets μ hnk))]
        with x hx _ hxn
      exact (hx hxn).symm
  refine (ae_restrict_iff' (measurableSet_spanningSets μ n)).2 ?_
  filter_upwards [ae_all_iff.2 key] with x hx hxn
  exact hx _ (mem_spanningSetsIndex μ x) hxn

/-- `Φ_J(g)(𝟙_{Xₙ} f) = Φ(𝟙_{Xₙ} f)` for the global density `g = rnDensitySigmaFinite hX hq Φ`
and `Xₙ = spanningSets μ n`. -/
lemma lpPairing_rnDensitySigmaFinite_indicator [SigmaFinite μ]
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) (hq : q ≠ ∞)
    (Φ : StrongDual 𝕜 (Lp F q μ)) (n : ℕ) (f : Lp F q μ) :
    (ContinuousLinearMap.id 𝕜 (F →L[𝕜] 𝕜)).lpPairing μ p q
        ((memLp_rnDensitySigmaFinite hX hq Φ).toLp _)
        (((Lp.memLp f).indicator (measurableSet_spanningSets μ n).nullMeasurableSet).toLp
          ((spanningSets μ n).indicator f)) =
      Φ (((Lp.memLp f).indicator (measurableSet_spanningSets μ n).nullMeasurableSet).toLp
          ((spanningSets μ n).indicator f)) := by
  -- Claude without review
  rw [ContinuousLinearMap.lpPairing_toLp_indicator_right _ _ (measurableSet_spanningSets μ n),
    apply_toLp_indicator_eq_setIntegral_rnDensity_of_Lp hX hq Φ
      (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne f]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (memLp_rnDensitySigmaFinite (p := p) hX hq Φ).coeFn_toLp,
    rnDensitySigmaFinite_ae_eq hX hq Φ n] with x h₁ h₂
  simp [h₁, h₂]

/-- `𝟙_{Sₙ} f → f` in `L^q(μ; F)` for `q ≠ ∞`, whenever every point eventually lies in `Sₙ`. -/
lemma _root_.MeasureTheory.Lp.tendsto_toLp_indicator (hq : q ≠ ∞) (f : Lp F q μ)
    {S : ℕ → Set α} (hS : ∀ n, MeasurableSet (S n)) (hSx : ∀ x, ∀ᶠ n in atTop, x ∈ S n) :
    Tendsto (fun n ↦ ((Lp.memLp f).indicator (hS n).nullMeasurableSet).toLp ((S n).indicator f))
      atTop (𝓝 f) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₀ : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  -- `𝟙_{Sₙ} f - f = - 𝟙_{Sₙᶜ} f`, so it suffices that `‖𝟙_{Sₙᶜ} f‖_q → 0`
  have h (n : ℕ) : eLpNorm (⇑(((Lp.memLp f).indicator (hS n).nullMeasurableSet).toLp
      ((S n).indicator f)) - ⇑f) q μ = eLpNorm ((S n)ᶜ.indicator f) q μ := by
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).indicator (hS n).nullMeasurableSet)] with x hx
    rw [Pi.neg_apply, Pi.sub_apply, hx]
    by_cases hxs : x ∈ S n <;> simp [hxs]
  simp_rw [h, eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq
    ((Lp.aestronglyMeasurable f).indicator (hS _).compl)]
  -- dominated convergence for `∫⁻ ‖𝟙_{Sₙᶜ} f‖ₑ ^ q`, dominated by `‖f‖ₑ ^ q`
  have hlim : Tendsto (fun n ↦ ∫⁻ x, ‖(S n)ᶜ.indicator f x‖ₑ ^ q.toReal ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero]
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖f x‖ₑ ^ q.toReal)
      (fun n ↦ ((Lp.aestronglyMeasurable f).indicator (hS n).compl).enorm.pow_const _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0 hq (Lp.eLpNorm_lt_top f)).ne
      (ae_of_all _ fun x ↦ ?_)
    · by_cases hxs : x ∈ S n <;> simp [hxs, hq₀]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hSx x] with n hxn
      simp [hxn, hq₀]
  simpa [hq₀] using hlim.ennrpow_const (1 / q.toReal)

theorem lpPairing_id_surjective_of_sigmaFinite [SigmaFinite μ] (hq : q ≠ ∞)
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) :
    Function.Surjective ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] 𝕜)).lpPairing μ p q) := by
  intro Φ
  set J := (ContinuousLinearMap.id 𝕜 (F →L[𝕜] 𝕜)).lpPairing μ p q
  refine ⟨(memLp_rnDensitySigmaFinite hX hq Φ).toLp _, ?_⟩
  ext f
  have hf := Lp.tendsto_toLp_indicator hq f (measurableSet_spanningSets μ)
    (eventually_mem_spanningSets μ)
  refine tendsto_nhds_unique (((J _).continuous.tendsto f).comp hf) ?_
  refine ((Φ.continuous.tendsto f).comp hf).congr fun n ↦ ?_
  exact (lpPairing_rnDensitySigmaFinite_indicator hX hq Φ n f).symm

theorem lpPairing_id_surjective_of_ne_top [HasRadonNikodymProperty.{u} (StrongDual 𝕜 F)]
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    Function.Surjective ((ContinuousLinearMap.id 𝕜 (F →L[𝕜] 𝕜)).lpPairing μ p q) := by sorry

/- ## From the canonical pairing to a general `B` -/

-- # may be able to put in mathlib
theorem compLpL_surjective_of_isometry (hB : Isometry B) (hB_surj : Function.Surjective B) :
    Function.Surjective (B.compLpL p μ) := by
  -- helped by Claude with review
  set e := LinearIsometryEquiv.ofSurjective
    ⟨B.toLinearMap, (AddMonoidHomClass.isometry_iff_norm B).1 hB⟩ hB_surj
  let L : (F →L[𝕜] 𝕜) →L[𝕜] E := e.symm.toContinuousLinearEquiv
  intro g
  refine ⟨L.compLp g, ?_⟩
  ext
  filter_upwards [B.coeFn_compLpL (L.compLp g), L.coeFn_compLp g] with x h1 h2
  rw [h1, h2]
  exact e.apply_symm_apply (g x)

/- ## Surjectivity of L^p pairing : for general `B` such that `F*` has the RNP -/

theorem lpPairing_surjective_of_finite [IsFiniteMeasure μ] (hq : q ≠ ∞)
    (hB : Isometry B) (hB_surj : Function.Surjective B)
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) :
    Function.Surjective (B.lpPairing μ p q) := by
  rw [lpPairing_eq_compLpL]
  exact (lpPairing_id_surjective_of_finite hq hX).comp
    (compLpL_surjective_of_isometry B hB hB_surj)

theorem lpPairing_surjective_of_sigmaFinite [SigmaFinite μ] (hq : q ≠ ∞)
    (hB : Isometry B) (hB_surj : Function.Surjective B)
    (hX : μ.HasRadonNikodymProperty (StrongDual 𝕜 F)) :
    Function.Surjective (B.lpPairing μ p q) := by
  rw [lpPairing_eq_compLpL]
  exact (lpPairing_id_surjective_of_sigmaFinite hq hX).comp
    (compLpL_surjective_of_isometry B hB hB_surj)

theorem lpPairing_surjective_of_ne_top [HasRadonNikodymProperty.{u} (StrongDual 𝕜 F)]
    (hp : p ≠ ∞) (hq : q ≠ ∞) (hB : Isometry B) (hB_surj : Function.Surjective B) :
    Function.Surjective (B.lpPairing μ p q) := by
  rw [lpPairing_eq_compLpL]
  exact (lpPairing_id_surjective_of_ne_top hp hq).comp
    (compLpL_surjective_of_isometry B hB hB_surj)

/- ## Surjectivity of L^p pairing : the scalar case `F = 𝕜` -/

lemma lpPairing_id_scalar_surjective_of_finite [IsFiniteMeasure μ] (hq : q ≠ ∞) :
    Function.Surjective ((ContinuousLinearMap.id 𝕜 (𝕜 →L[𝕜] 𝕜)).lpPairing μ p q) := by sorry

theorem lpPairing_id_scalar_surjective_of_sigmaFinite [SigmaFinite μ] (hq : q ≠ ∞) :
    Function.Surjective ((ContinuousLinearMap.id 𝕜 (𝕜 →L[𝕜] 𝕜)).lpPairing μ p q) :=
  lpPairing_id_surjective_of_sigmaFinite hq (HasRadonNikodymProperty.out μ)

theorem lpPairing_id_scalar_surjective_of_ne_top (hp : p ≠ ∞) (hq : q ≠ ∞) :
    Function.Surjective ((ContinuousLinearMap.id 𝕜 (𝕜 →L[𝕜] 𝕜)).lpPairing μ p q) :=
  lpPairing_id_surjective_of_ne_top hp hq



end ContinuousLinearMap



namespace MeasureTheory

namespace Lp

#check LinearIsometry

variable (𝕜 μ p q) in
/-- `Lᵖ-duality` for `1 < p < ∞`: `Lᵖ(μ; 𝕜*) ≃ₗᵢ (L^q(μ; 𝕜))*` for any measure. -/
def dualEquiv (hp : p ≠ ∞) (hq : q ≠ ∞) :
    Lp (StrongDual 𝕜 𝕜) p μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ) :=
  LinearIsometryEquiv.ofSurjective
    ⟨((ContinuousLinearMap.id 𝕜 (𝕜 →L[𝕜] 𝕜)).lpPairing μ p q).toLinearMap,
      ContinuousLinearMap.norm_lpPairing_id_apply_ne_top hp⟩
    (ContinuousLinearMap.lpPairing_id_scalar_surjective_of_ne_top hp hq)

variable (𝕜 μ p q) in
/-- `Lᵖ-duality` for `1 < p ≤ ∞`: `Lᵖ(μ; 𝕜*) ≃ₗᵢ (L^q(μ; 𝕜))*` for `μ`: σ-finite. -/
def dualEquivOfSigmaFinite [SigmaFinite μ] (hq : q ≠ ∞) :
    Lp (StrongDual 𝕜 𝕜) p μ ≃ₗᵢ[𝕜] StrongDual 𝕜 (Lp 𝕜 q μ) :=
  LinearIsometryEquiv.ofSurjective
    ⟨((ContinuousLinearMap.id 𝕜 (𝕜 →L[𝕜] 𝕜)).lpPairing μ p q).toLinearMap,
      ContinuousLinearMap.norm_lpPairing_id_apply⟩
    (ContinuousLinearMap.lpPairing_id_scalar_surjective_of_sigmaFinite hq)


end Lp

end MeasureTheory

end
