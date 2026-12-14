import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import HardySpaceFormalization.ForMathlib.LpPairingIsometry_hand

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
    [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G] [CompleteSpace G]

/-! # Lp duality

We'd like to show: `(L^q)^* ≅ L^p` for `1/p + 1/q = 1`, where `1 ≤ q < ∞`.
-/

/-- For `U ∈ Lp ℝ p μ`, the functional `f ↦ ∫ U f ∂μ` on `Lp ℝ q μ` has norm at most `‖U‖`. -/
theorem MeasureTheory.Lp.norm_lpPairing_mul_apply_le (U : Lp ℝ p μ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q U‖ ≤ ‖U‖ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q).le_of_opNorm_le
    ((ContinuousLinearMap.norm_lpPairing_le _).trans (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)) U
    |>.trans_eq (one_mul _)

/-- Uniqueness of the representing function: for σ-finite `μ` and `1 ≤ p`, if
`∫ U f ∂μ = ∫ V f ∂μ` for all `f ∈ Lp ℝ q μ`, then `U = V` in `Lp ℝ p μ`. -/
theorem MeasureTheory.Lp.eq_of_forall_integral_mul_eq
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [SigmaFinite μ] {U V : Lp ℝ p μ}
  (h : ∀ f : Lp ℝ q μ, ∫ x, U x * f x ∂μ = ∫ x, V x * f x ∂μ) : U = V := by
  apply Lp.ext
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs => integrableOn_Lp_of_measure_ne_top U (Fact.out : 1 ≤ p) hs.ne)
    (fun s _ hs => integrableOn_Lp_of_measure_ne_top V (Fact.out : 1 ≤ p) hs.ne) ?_
  intro s hs hμs
  have h_integral (W : Lp ℝ p μ) :
      ∫ x, W x * indicatorConstLp q hs hμs.ne (1 : ℝ) x ∂μ = ∫ x in s, W x ∂μ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμs.ne)
      (c := (1 : ℝ))] with x hx
    rw [hx, ← Set.indicator_mul_right]
    simp
  simpa only [h_integral] using h (indicatorConstLp q hs hμs.ne (1 : ℝ))

/-- The real Lp integral pairing is injective for sigma-finite measures. -/
theorem MeasureTheory.Lp.lpPairing_mul_injective [SigmaFinite μ] :
    Function.Injective ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q) := by
  intro U V h
  apply MeasureTheory.Lp.eq_of_forall_integral_mul_eq (q := q)
  intro f
  simpa [ContinuousLinearMap.lpPairing_eq_integral] using DFunLike.congr_fun h f

namespace MeasureTheory.Lp

section FiniteMeasure

open Filter Topology

variable [IsFiniteMeasure μ]

open scoped Classical in
/-- The set function `A ↦ Λ (𝟙_A)` of a functional `Λ` on `Lp ℝ q μ`, for a finite measure. -/
noncomputable def dualSetFun (Λ : Lp ℝ q μ →L[ℝ] ℝ) (A : Set α) : ℝ :=
  if hA : MeasurableSet A then Λ (indicatorConstLp q hA (measure_ne_top μ A) (1 : ℝ)) else 0

theorem dualSetFun_of_measurableSet (Λ : Lp ℝ q μ →L[ℝ] ℝ) {A : Set α} (hA : MeasurableSet A) :
    dualSetFun Λ A = Λ (indicatorConstLp q hA (measure_ne_top μ A) (1 : ℝ)) := by
  simp [dualSetFun, hA]

/-- Finite additivity of `dualSetFun` on two disjoint measurable sets. -/
theorem dualSetFun_union (Λ : Lp ℝ q μ →L[ℝ] ℝ) {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    dualSetFun Λ (A ∪ B) = dualSetFun Λ A + dualSetFun Λ B := by
  rw [dualSetFun_of_measurableSet Λ (hA.union hB), dualSetFun_of_measurableSet Λ hA,
    dualSetFun_of_measurableSet Λ hB,
    indicatorConstLp_disjoint_union hA hB (measure_ne_top μ A) (measure_ne_top μ B) hAB, map_add]

/-- Finite additivity of `dualSetFun` over a finset of pairwise disjoint measurable sets. -/
theorem dualSetFun_biUnion_finset (Λ : Lp ℝ q μ →L[ℝ] ℝ) {A : ℕ → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Function.onFun Disjoint A))
    (S : Finset ℕ) : ∑ i ∈ S, dualSetFun Λ (A i) = dualSetFun Λ (⋃ i ∈ S, A i) := by
  induction S using Finset.induction_on with
  | empty => simp [dualSetFun]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.set_biUnion_insert,
      dualSetFun_union Λ (hA a) (Finset.measurableSet_biUnion S fun i _ ↦ hA i)]
    exact Set.disjoint_iUnion₂_right.2 fun i hi ↦ hAd (ne_of_mem_of_not_mem hi ha).symm

/-- `dualSetFun Λ A - dualSetFun Λ B = dualSetFun Λ (A \ B)` for measurable `B ⊆ A`. -/
theorem dualSetFun_diff (Λ : Lp ℝ q μ →L[ℝ] ℝ) {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBA : B ⊆ A) :
    dualSetFun Λ A - dualSetFun Λ B = dualSetFun Λ (A \ B) := by
  rw [sub_eq_iff_eq_add', ← dualSetFun_union Λ hB (hA.diff hB) Set.disjoint_sdiff_right,
    Set.union_sdiff_cancel hBA]

/-- `|Λ (𝟙_A)| ≤ ‖Λ‖ μ(A)^{1/q}`. -/
theorem norm_dualSetFun_le (Λ : Lp ℝ q μ →L[ℝ] ℝ) (A : Set α) :
    ‖dualSetFun Λ A‖ ≤ ‖Λ‖ * μ.real A ^ (1 / q.toReal) := by
  by_cases hA : MeasurableSet A
  · rw [dualSetFun_of_measurableSet Λ hA]
    refine (Λ.le_opNorm _).trans ?_
    gcongr
    exact norm_indicatorConstLp_le.trans_eq (by simp)
  · calc ‖dualSetFun Λ A‖ = 0 := by simp [dualSetFun, hA]
      _ ≤ _ := by positivity

/-- For pairwise disjoint measurable `Aᵢ` with `μ (⋃ i, Aᵢ) < ∞`, the measure of the tail
`(⋃ i, Aᵢ) \ ⋃ i ∈ S, Aᵢ` tends to `0` along finsets `S`. -/
private theorem tendsto_measure_iUnion_diff_biUnion_finset' {ν : Measure α} {A : ℕ → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Function.onFun Disjoint A))
    (hνA : ν (⋃ i, A i) ≠ ∞) :
    Tendsto (fun S : Finset ℕ ↦ ν ((⋃ i, A i) \ ⋃ i ∈ S, A i)) atTop (𝓝 0) := by
  have hsum : ∑' i, ν (A i) ≠ ∞ := by rwa [← measure_iUnion hAd hA]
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

/-- Countable additivity of `A ↦ Λ (𝟙_A)`; this uses `q ≠ ∞`. -/
theorem hasSum_dualSetFun (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) {A : ℕ → Set α}
    (hA : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Function.onFun Disjoint A)) :
    HasSum (fun i ↦ dualSetFun Λ (A i)) (dualSetFun Λ (⋃ i, A i)) := by
  have hq₀ : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  have hAU : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA
  have htail : Tendsto (fun S : Finset ℕ ↦
      ‖Λ‖ * μ.real ((⋃ i, A i) \ ⋃ i ∈ S, A i) ^ (1 / q.toReal)) atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_iUnion_diff_biUnion_finset' hA hAd (measure_ne_top μ _))).rpow_const
      (p := 1 / q.toReal) (Or.inr (by positivity))
    have h' := h.const_mul ‖Λ‖
    rwa [ENNReal.toReal_zero, Real.zero_rpow (one_div_pos.2 hq₀).ne', mul_zero] at h'
  refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun S ↦ ?_) htail
  have hS : MeasurableSet (⋃ i ∈ S, A i) := Finset.measurableSet_biUnion S fun i _ ↦ hA i
  rw [dualSetFun_biUnion_finset Λ hA hAd S, norm_sub_rev,
    dualSetFun_diff Λ hAU hS (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion A i)]
  exact norm_dualSetFun_le Λ _

/-- The signed measure `A ↦ Λ (𝟙_A)` of a functional `Λ` on `Lp ℝ q μ`, `q ≠ ∞`. -/
noncomputable def dualSignedMeasure (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) : SignedMeasure α where
  measureOf' := dualSetFun Λ
  empty' := by simp [dualSetFun]
  not_measurable' _ hA := by simp [dualSetFun, hA]
  m_iUnion' _ hA hAd := hasSum_dualSetFun hq Λ hA hAd

theorem dualSignedMeasure_apply (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) {A : Set α}
    (hA : MeasurableSet A) :
    dualSignedMeasure hq Λ A = Λ (indicatorConstLp q hA (measure_ne_top μ A) (1 : ℝ)) :=
  dualSetFun_of_measurableSet Λ hA

theorem dualSignedMeasure_absolutelyContinuous (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) :
    dualSignedMeasure hq Λ ≪ᵥ μ.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hA0
  have h0 : indicatorConstLp q hA (measure_ne_top μ A) (1 : ℝ) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine indicatorConstLp_coeFn.trans ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0] with x hx
    simp [hx]
  rw [dualSignedMeasure_apply hq Λ hA, h0, map_zero]

/-- `Λ (𝟙_A) = ∫_A g dμ` for the Radon–Nikodym density `g` of `A ↦ Λ (𝟙_A)`. -/
theorem apply_indicatorConstLp_eq_setIntegral_rnDeriv (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ)
    {A : Set α} (hA : MeasurableSet A) :
    Λ (indicatorConstLp q hA (measure_ne_top μ A) (1 : ℝ)) =
      ∫ x in A, (dualSignedMeasure hq Λ).rnDeriv μ x ∂μ := by
  rw [← dualSignedMeasure_apply hq Λ hA, ← withDensityᵥ_apply
    (SignedMeasure.integrable_rnDeriv _ _) hA, SignedMeasure.withDensityᵥ_rnDeriv_eq _ _
    (dualSignedMeasure_absolutelyContinuous hq Λ)]

/-- `Λ φ = ∫ g φ dμ` for every simple function `φ`, where `g` is the Radon–Nikodym density of
`A ↦ Λ (𝟙_A)`. -/
theorem apply_simpleFunc_eq_integral_rnDeriv (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ)
    (φ : SimpleFunc α ℝ) :
    Λ ((φ.memLp_of_isFiniteMeasure q μ).toLp φ) =
      ∫ x, (dualSignedMeasure hq Λ).rnDeriv μ x * φ x ∂μ := by
  set g := (dualSignedMeasure hq Λ).rnDeriv μ
  have hg : Integrable g μ := SignedMeasure.integrable_rnDeriv _ μ
  have hint (φ : SimpleFunc α ℝ) : Integrable (fun x ↦ g x * φ x) μ := by
    obtain ⟨C, hC⟩ := φ.exists_forall_norm_le
    refine Integrable.mono' (hg.norm.mul_const C)
      (hg.aestronglyMeasurable.mul φ.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  induction φ using SimpleFunc.induction with
  | @const c A hA =>
    set ψ := SimpleFunc.piecewise A hA (SimpleFunc.const α c) (SimpleFunc.const α 0)
    have : (ψ.memLp_of_isFiniteMeasure q μ).toLp ψ =
        c • indicatorConstLp q hA (measure_ne_top μ A) (1 : ℝ) := by
      refine Lp.ext ?_
      filter_upwards [MemLp.coeFn_toLp (ψ.memLp_of_isFiniteMeasure q μ),
        Lp.coeFn_smul c (indicatorConstLp q hA (measure_ne_top μ A) (1 : ℝ)),
        indicatorConstLp_coeFn (p := q) (hs := hA) (hμs := measure_ne_top μ A) (c := (1 : ℝ))]
        with x h₁ h₂ h₃
      rw [h₁, h₂, Pi.smul_apply, h₃]
      by_cases hx : x ∈ A <;> simp [ψ, hx]
    rw [this, map_smul, apply_indicatorConstLp_eq_setIntegral_rnDeriv hq Λ hA,
      ← integral_indicator hA, smul_eq_mul, ← integral_const_mul]
    congr 1
    ext x
    by_cases hx : x ∈ A <;> simp [ψ, hx, g, mul_comm]
  | @add φ₁ φ₂ _ h₁ h₂ =>
    rw [MemLp.toLp_congr _ ((φ₁.memLp_of_isFiniteMeasure q μ).add
        (φ₂.memLp_of_isFiniteMeasure q μ)) (.of_forall fun x ↦ by simp),
      MemLp.toLp_add (φ₁.memLp_of_isFiniteMeasure q μ) (φ₂.memLp_of_isFiniteMeasure q μ),
      map_add, h₁, h₂, ← integral_add (hint φ₁) (hint φ₂)]
    simp [mul_add]

/-- On a measurable set `E` where `g` is `Lᵖ`, the pairing with `𝟙_E g` is `f ↦ Λ (𝟙_E f)`. -/
theorem lpPairing_indicator_rnDeriv (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) {E : Set α}
    (hE : MeasurableSet E)
    (hgE : MemLp (E.indicator ((dualSignedMeasure hq Λ).rnDeriv μ)) p μ) (f : Lp ℝ q μ) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hgE.toLp _) f =
      Λ (((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)) := by
  -- `L f = 𝟙_E f` as a map `L^q → L^q`; it is `1`-Lipschitz.
  let L : Lp ℝ q μ → Lp ℝ q μ := fun f ↦
    ((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator f)
  have hL : LipschitzWith 1 L := by
    refine LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_
    rw [_root_.dist_eq_norm, _root_.dist_eq_norm, NNReal.coe_one, one_mul, ← MemLp.toLp_sub,
      Lp.norm_toLp, Lp.norm_def, ← Set.indicator_sub']
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [eLpNorm_congr_ae (Lp.coeFn_sub f₁ f₂)]
    exact eLpNorm_indicator_le _ hE.nullMeasurableSet
  -- Both sides are continuous in `f` and agree on simple functions.
  have key : (fun f ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hgE.toLp _) f) =
      fun f ↦ Λ (L f) := by
    refine (Lp.simpleFunc.denseRange hq).equalizer
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hgE.toLp _)).continuous
      (Λ.continuous.comp hL.continuous) (funext fun φ ↦ ?_)
    set φs := Lp.simpleFunc.toSimpleFunc φ
    have hφ : φs =ᵐ[μ] φ := Lp.simpleFunc.toSimpleFunc_eq_toFun φ
    have h₁ : L φ = ((φs.restrict E).memLp_of_isFiniteMeasure q μ).toLp (φs.restrict E) :=
      MemLp.toLp_congr _ _ (by
        filter_upwards [hφ] with x hx
        by_cases hxE : x ∈ E <;> simp [SimpleFunc.coe_restrict _ hE, hxE, hx])
    simp only [Function.comp_apply]
    rw [h₁, apply_simpleFunc_eq_integral_rnDeriv hq, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hgE.coeFn_toLp, hφ] with x h₁ h₂
    rw [h₁, SimpleFunc.coe_restrict _ hE, ← h₂]
    by_cases hx : x ∈ E <;> simp [hx]
  exact congrFun key f

/-- `‖g‖_p ≤ ‖Λ‖` for the Radon–Nikodym density `g` of `A ↦ Λ (𝟙_A)`. -/
theorem eLpNorm_rnDeriv_le (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) :
    eLpNorm ((dualSignedMeasure hq Λ).rnDeriv μ) p μ ≤ ‖Λ‖ₑ := by
  set g := (dualSignedMeasure hq Λ).rnDeriv μ
  have hgm : Measurable g := SignedMeasure.measurable_rnDeriv _ _
  -- Truncate `g` to the sets `E n = {‖g‖ ≤ n}`, where it is bounded, hence in `Lᵖ`.
  let E : ℕ → Set α := fun n ↦ {x | ‖g x‖ ≤ n}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le hgm.norm measurable_const
  have hgE (n : ℕ) : MemLp ((E n).indicator g) p μ := by
    refine MemLp.of_bound (hgm.indicator (hE n)).aestronglyMeasurable n
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ E n
    · rw [Set.indicator_of_mem hx]; exact hx
    · simp [Set.indicator_of_notMem hx]
  -- By the isometry `Lᵖ → (L^q)*`, `‖𝟙_{E n} g‖_p = ‖f ↦ Λ (𝟙_{E n} f)‖ ≤ ‖Λ‖`.
  have hbound (n : ℕ) : eLpNorm ((E n).indicator g) p μ ≤ ‖Λ‖ₑ := by
    have h1 : ‖(hgE n).toLp _‖ ≤ ‖Λ‖ := by
      rw [← ContinuousLinearMap.norm_mul_lpPairing_apply (q := q)]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      rw [lpPairing_indicator_rnDeriv hq Λ (hE n) (hgE n) f]
      refine (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_indicator_le _ (hE n).nullMeasurableSet)
    rw [Lp.norm_toLp] at h1
    rw [← ENNReal.ofReal_toReal (hgE n).eLpNorm_ne_top, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h1
  -- `𝟙_{E n} g → g` pointwise, so conclude by Fatou's lemma for `eLpNorm`.
  have hlim : ∀ x, Tendsto (fun n ↦ (E n).indicator g x) atTop (𝓝 (g x)) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge ‖g x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx : x ∈ E n := hN.trans (by exact_mod_cast hn)
    rw [Set.indicator_of_mem hx]
  calc eLpNorm g p μ ≤ atTop.liminf fun n ↦ eLpNorm ((E n).indicator g) p μ :=
        eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (hgE n).aestronglyMeasurable) g
          hgm.aestronglyMeasurable (Eventually.of_forall hlim)
    _ ≤ ‖Λ‖ₑ := Filter.liminf_le_of_frequently_le' (Frequently.of_forall hbound)

/-- The case of `MeasureTheory.Lp.exists_eq_integral_mul` for a finite measure; the first step of
its proof. -/
theorem exists_eq_integral_mul_of_isFiniteMeasure
    (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) :
    ∃ U : Lp ℝ p μ, ‖U‖ = ‖Λ‖ ∧ Λ = (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q U := by
  set g := (dualSignedMeasure hq Λ).rnDeriv μ
  have hg : MemLp g p μ := (eLpNorm_rnDeriv_le hq Λ).trans_lt enorm_lt_top
  have hgU : MemLp (Set.univ.indicator g) p μ := by rwa [Set.indicator_univ]
  have hΛ : Λ = (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hg.toLp g) := by
    ext f
    have h := lpPairing_indicator_rnDeriv hq Λ MeasurableSet.univ hgU f
    rw [MemLp.toLp_congr hgU hg (by simp),
      MemLp.toLp_congr _ (Lp.memLp f) (by simp), Lp.toLp_coeFn] at h
    exact h.symm
  refine ⟨hg.toLp g, ?_, hΛ⟩
  rw [hΛ, ContinuousLinearMap.norm_mul_lpPairing_apply]

end FiniteMeasure

section SigmaFinite

open Filter Topology

variable {s : Set α}

/-- If `f = g` a.e. on `s` (for `μ.restrict s`), then `𝟙_s f = 𝟙_s g` `μ`-a.e. -/
private theorem indicator_ae_eq_of_ae_restrict_eq (hs : MeasurableSet s) {f g : α → ℝ}
    (h : f =ᵐ[μ.restrict s] g) : s.indicator f =ᵐ[μ] s.indicator g := by
  filter_upwards [(ae_restrict_iff' hs).1 h] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs, hx hxs]
  · simp [hxs]

/-- Extension by zero `Lᵖ(μ|_s) → Lᵖ(μ)`, as a linear map. -/
private noncomputable def extendByZeroₗ (hs : MeasurableSet s) :
    Lp ℝ q (μ.restrict s) →ₗ[ℝ] Lp ℝ q μ where
  toFun f := ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).toLp
    (s.indicator f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2
        (Lp.memLp (f + g))),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp g)),
      Lp.coeFn_add (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)).toLp
        (s.indicator f)) (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2
          (Lp.memLp g)).toLp (s.indicator g)),
      indicator_ae_eq_of_ae_restrict_eq hs (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h4, h1, Pi.add_apply, h2, h3, h5]
    by_cases hxs : x ∈ s <;> simp [hxs]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2
        (Lp.memLp (c • f))),
      MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f)),
      Lp.coeFn_smul c (((memLp_indicator_iff_restrict hs.nullMeasurableSet).2
        (Lp.memLp f)).toLp (s.indicator f)),
      indicator_ae_eq_of_ae_restrict_eq hs (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h3, h1, Pi.smul_apply, h2, h4]
    by_cases hxs : x ∈ s <;> simp [hxs]

omit [Fact (1 ≤ q)] in
private theorem norm_extendByZeroₗ (hs : MeasurableSet s) (f : Lp ℝ q (μ.restrict s)) :
    ‖extendByZeroₗ hs f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, extendByZeroₗ, LinearMap.coe_mk, AddHom.coe_mk,
    eLpNorm_congr_ae (MemLp.coeFn_toLp _),
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

/-- Extension by zero `Lᵖ(μ|_s) → Lᵖ(μ)`. -/
noncomputable def extendByZero (hs : MeasurableSet s) :
    Lp ℝ q (μ.restrict s) →L[ℝ] Lp ℝ q μ :=
  (extendByZeroₗ hs).mkContinuous 1 fun f ↦ by rw [norm_extendByZeroₗ, one_mul]

theorem coeFn_extendByZero (hs : MeasurableSet s) (f : Lp ℝ q (μ.restrict s)) :
    extendByZero hs f =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp f))

theorem norm_extendByZero_le (hs : MeasurableSet s) :
    ‖(extendByZero hs : Lp ℝ q (μ.restrict s) →L[ℝ] Lp ℝ q μ)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- On a measurable set `s` of finite measure, the functional `f ↦ Λ (𝟙_s f)` is represented by a
measurable `g` vanishing off `s` with `‖g‖_p ≤ ‖Λ‖`. -/
theorem exists_representation_of_measure_ne_top (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ)
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ x ∉ s, g x = 0) ∧ eLpNorm g p μ ≤ ‖Λ‖ₑ ∧
      ∀ f : Lp ℝ q μ, ∫ x, g x * f x ∂μ =
        Λ (((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  set Λs : Lp ℝ q (μ.restrict s) →L[ℝ] ℝ := Λ.comp (extendByZero hs) with hΛs_def
  set h := (dualSignedMeasure hq Λs).rnDeriv (μ.restrict s)
  have hhm : Measurable h := SignedMeasure.measurable_rnDeriv _ _
  -- `‖Λs‖ ≤ ‖Λ‖`, since extension by zero has norm at most `1`.
  have hΛs : ‖Λs‖ₑ ≤ ‖Λ‖ₑ := by
    have : ‖Λs‖ ≤ ‖Λ‖ := (Λ.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_extendByZero_le hs))
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal this
  have hhp : eLpNorm h p (μ.restrict s) ≤ ‖Λ‖ₑ := (eLpNorm_rnDeriv_le hq Λs).trans hΛs
  refine ⟨s.indicator h, hhm.indicator hs, fun x hx ↦ Set.indicator_of_notMem hx _, ?_, ?_⟩
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
    exact hhp
  intro f
  have hh : MemLp h p (μ.restrict s) := hhp.trans_lt enorm_lt_top
  have hhU : MemLp (Set.univ.indicator h) p (μ.restrict s) := by rwa [Set.indicator_univ]
  set fs : Lp ℝ q (μ.restrict s) := ((Lp.memLp f).restrict s).toLp f
  have hfs : fs =ᵐ[μ.restrict s] f := MemLp.coeFn_toLp _
  -- The pairing of `h` with `fs` is `Λs fs`.
  have key := lpPairing_indicator_rnDeriv hq Λs MeasurableSet.univ hhU fs
  rw [MemLp.toLp_congr hhU hh (by simp), MemLp.toLp_congr _ (Lp.memLp fs) (by simp),
    Lp.toLp_coeFn, ContinuousLinearMap.lpPairing_eq_integral] at key
  -- Extending `fs` by zero gives `𝟙_s f`.
  have hext : extendByZero hs fs =
      ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_extendByZero hs fs, MemLp.coeFn_toLp
      ((Lp.memLp f).indicator hs.nullMeasurableSet), (ae_restrict_iff' hs).1 hfs]
      with x h₁ h₂ h₃
    rw [h₁, h₂]
    by_cases hx : x ∈ s
    · simp [hx, h₃ hx]
    · simp [hx]
  rw [← hext, ← ContinuousLinearMap.comp_apply, ← hΛs_def, ← key]
  have : (fun x ↦ s.indicator h x * f x) = s.indicator (fun x ↦ h x * f x) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [this, integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp, hfs] with x h₁ h₂
  simp [h₁, h₂]

/-- `𝟙_{T n} f → f` in `L^q` when every point eventually lies in `T n`; this uses `q ≠ ∞`. -/
private theorem tendsto_toLp_indicator' (hq : q ≠ ∞) (f : Lp ℝ q μ) {T : ℕ → Set α}
    (hT : ∀ n, MeasurableSet (T n)) (hTx : ∀ x, ∀ᶠ n in atTop, x ∈ T n) :
    Tendsto (fun n ↦ ((Lp.memLp f).indicator (hT n).nullMeasurableSet).toLp ((T n).indicator f))
      atTop (𝓝 f) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₀ : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  -- `𝟙_{Tₙ} f - f = - 𝟙_{Tₙᶜ} f`, so it suffices that `‖𝟙_{Tₙᶜ} f‖_q → 0`
  have h (n : ℕ) : eLpNorm (⇑(((Lp.memLp f).indicator (hT n).nullMeasurableSet).toLp
      ((T n).indicator f)) - ⇑f) q μ = eLpNorm ((T n)ᶜ.indicator f) q μ := by
    rw [← eLpNorm_neg]
    refine eLpNorm_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).indicator (hT n).nullMeasurableSet)] with x hx
    rw [Pi.neg_apply, Pi.sub_apply, hx]
    by_cases hxs : x ∈ T n <;> simp [hxs]
  simp_rw [h, eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq
    ((Lp.aestronglyMeasurable f).indicator (hT _).compl)]
  -- dominated convergence for `∫⁻ ‖𝟙_{Tₙᶜ} f‖ₑ ^ q`, dominated by `‖f‖ₑ ^ q`
  have hlim : Tendsto (fun n ↦ ∫⁻ x, ‖(T n)ᶜ.indicator f x‖ₑ ^ q.toReal ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero]
    refine tendsto_lintegral_of_dominated_convergence' (fun x ↦ ‖f x‖ₑ ^ q.toReal)
      (fun n ↦ ((Lp.aestronglyMeasurable f).indicator (hT n).compl).enorm.pow_const _)
      (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq0 hq (Lp.eLpNorm_lt_top f)).ne
      (ae_of_all _ fun x ↦ ?_)
    · by_cases hxs : x ∈ T n <;> simp [hxs, hq₀]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hTx x] with n hxn
      simp [hxn, hq₀]
  simpa [hq₀] using hlim.ennrpow_const (1 / q.toReal)

end SigmaFinite

end MeasureTheory.Lp

/-- Riesz representation of `(L^q)*` (Rudin, *Real and Complex Analysis*, Thm. 6.16, real case,
with `p` and `q` interchanged): for σ-finite `μ`, `1 ≤ q < ∞` and `p` conjugate to `q`, every
bounded linear functional `Λ` on `Lp ℝ q μ` is `f ↦ ∫ U f ∂μ` for some `U ∈ Lp ℝ p μ` with
`‖U‖ = ‖Λ‖`. -/
theorem MeasureTheory.Lp.exists_eq_integral_mul [SigmaFinite μ]
    (hq : q ≠ ∞) (Λ : Lp ℝ q μ →L[ℝ] ℝ) :
    ∃ U : Lp ℝ p μ, ‖U‖ = ‖Λ‖ ∧ Λ = (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q U := by
  open Filter Topology in
  -- Split `α` into pairwise disjoint measurable sets `D n` of finite measure.
  obtain ⟨D, hD_def⟩ : ∃ D : ℕ → Set α, D = disjointed (spanningSets μ) := ⟨_, rfl⟩
  have hD (n : ℕ) : MeasurableSet (D n) :=
    hD_def ▸ MeasurableSet.disjointed (measurableSet_spanningSets μ) n
  have hμD (n : ℕ) : μ (D n) ≠ ∞ := by
    rw [hD_def]
    exact ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μ n)).ne
  have hDd : Pairwise (Function.onFun Disjoint D) := hD_def ▸ disjoint_disjointed _
  have hDx (x : α) : ∃ m, x ∈ D m := by
    have : x ∈ ⋃ n, D n := by
      rw [hD_def, iUnion_disjointed, iUnion_spanningSets]; exact Set.mem_univ x
    simpa using this
  have hDuniq {x : α} {m n : ℕ} (hm : x ∈ D m) (hn : x ∈ D n) : n = m := by
    by_contra h
    exact Set.disjoint_left.1 (hDd h) hn hm
  -- Represent `f ↦ Λ (𝟙_{D n} f)` by `g n` on each piece.
  choose g hgm hg0 hgp hgint using fun n ↦
    exists_representation_of_measure_ne_top (p := p) hq Λ (hD n) (hμD n)
  have hgL (n : ℕ) : MemLp (g n) p μ := (hgp n).trans_lt enorm_lt_top
  have hgz {x : α} {m n : ℕ} (hm : x ∈ D m) (hnm : n ≠ m) : g n x = 0 :=
    hg0 n x fun hn ↦ hnm (hDuniq hm hn)
  -- Glue the pieces together: `G = g m` on `D m`.
  obtain ⟨G, hG_def⟩ : ∃ G : α → ℝ, G = fun x ↦ ∑' n, g n x := ⟨_, rfl⟩
  have hG {x : α} {m : ℕ} (hm : x ∈ D m) : G x = g m x := by
    rw [hG_def]
    exact tsum_eq_single m fun n hn ↦ hgz hm hn
  -- The finite unions `T N = ⋃ n < N, D n` and the partial sums `H N = 𝟙_{T N} G`.
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ → Set α, T = fun N ↦ ⋃ n ∈ Finset.range N, D n := ⟨_, rfl⟩
  have hT (N : ℕ) : MeasurableSet (T N) := by
    rw [hT_def]; exact Finset.measurableSet_biUnion _ fun n _ ↦ hD n
  have hTsucc (N : ℕ) : T (N + 1) = D N ∪ T N := by
    simp only [hT_def, Finset.range_add_one, Finset.set_biUnion_insert]
  have hDT (N : ℕ) : Disjoint (D N) (T N) := by
    rw [hT_def]
    exact Set.disjoint_iUnion₂_right.2 fun n hn ↦ hDd (Finset.mem_range.1 hn).ne'
  have hTx (x : α) : ∀ᶠ N in atTop, x ∈ T N := by
    obtain ⟨m, hm⟩ := hDx x
    filter_upwards [eventually_gt_atTop m] with N hN
    rw [hT_def]
    exact Set.mem_biUnion (Finset.mem_range.2 hN) hm
  obtain ⟨H, hH_def⟩ : ∃ H : ℕ → α → ℝ, H = fun N x ↦ ∑ n ∈ Finset.range N, g n x :=
    ⟨_, rfl⟩
  have hHT (N : ℕ) (x : α) : H N x = (T N).indicator G x := by
    obtain ⟨m, hm⟩ := hDx x
    rw [hH_def]
    by_cases hmN : m < N
    · have hxT : x ∈ T N := by
        rw [hT_def]; exact Set.mem_biUnion (Finset.mem_range.2 hmN) hm
      rw [Set.indicator_of_mem hxT, hG hm]
      exact Finset.sum_eq_single_of_mem m (Finset.mem_range.2 hmN) fun n _ hn ↦ hgz hm hn
    · have hxT : x ∉ T N := by
        simp only [hT_def, Set.mem_iUnion, Finset.mem_range, not_exists]
        intro n hn hxn
        exact hmN (hDuniq hm hxn ▸ hn)
      rw [Set.indicator_of_notMem hxT]
      exact Finset.sum_eq_zero fun n hn ↦ hgz hm fun h ↦ hmN (h ▸ Finset.mem_range.1 hn)
  have hHm (N : ℕ) : Measurable (H N) := by
    rw [hH_def]; exact Finset.measurable_sum _ fun n _ ↦ hgm n
  have hHL (N : ℕ) : MemLp (H N) p μ := by
    rw [hH_def]; exact memLp_finsetSum _ fun n _ ↦ hgL n
  -- `∫ H N f = Λ (𝟙_{T N} f)`.
  have hInt (N : ℕ) (f : Lp ℝ q μ) : ∫ x, H N x * f x ∂μ =
      Λ (((Lp.memLp f).indicator (hT N).nullMeasurableSet).toLp ((T N).indicator f)) := by
    induction N with
    | zero =>
      have h0 : ((Lp.memLp f).indicator (hT 0).nullMeasurableSet).toLp ((T 0).indicator f) = 0 :=
        by
        rw [Lp.eq_zero_iff_ae_eq_zero]
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).indicator (hT 0).nullMeasurableSet)]
          with x hx
        rw [hx]
        simp [hT_def]
      simp [hH_def, h0]
    | succ N ih =>
      have hsplit : ((Lp.memLp f).indicator (hT (N + 1)).nullMeasurableSet).toLp
          ((T (N + 1)).indicator f) =
          ((Lp.memLp f).indicator (hD N).nullMeasurableSet).toLp ((D N).indicator f) +
          ((Lp.memLp f).indicator (hT N).nullMeasurableSet).toLp ((T N).indicator f) := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
        rw [hTsucc, Set.indicator_union_of_disjoint (hDT N)]
        rfl
      have h1 : Integrable (fun x ↦ H N x * f x) μ := (hHL N).integrable_mul (Lp.memLp f)
      have h2 : Integrable (fun x ↦ g N x * f x) μ := (hgL N).integrable_mul (Lp.memLp f)
      have hHs : ∀ x, H (N + 1) x * f x = H N x * f x + g N x * f x := fun x ↦ by
        simp [hH_def, Finset.sum_range_succ, add_mul]
      simp_rw [hHs]
      rw [integral_add h1 h2, ih, hgint N, hsplit, map_add, add_comm]
  -- By the isometry `Lᵖ → (L^q)*`, `‖H N‖_p = ‖f ↦ Λ (𝟙_{T N} f)‖ ≤ ‖Λ‖`.
  have hbound (N : ℕ) : eLpNorm (H N) p μ ≤ ‖Λ‖ₑ := by
    have h1 : ‖(hHL N).toLp _‖ ≤ ‖Λ‖ := by
      rw [← ContinuousLinearMap.norm_mul_lpPairing_apply (q := q)]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      have hJ : (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q ((hHL N).toLp _) f =
          ∫ x, H N x * f x ∂μ := by
        rw [ContinuousLinearMap.lpPairing_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [(hHL N).coeFn_toLp] with x hx
        rw [hx]
        rfl
      rw [hJ, hInt N f]
      refine (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_indicator_le _ (hT N).nullMeasurableSet)
    rw [Lp.norm_toLp] at h1
    rw [← ENNReal.ofReal_toReal (hHL N).eLpNorm_ne_top, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h1
  -- `H N → G` pointwise, so `‖G‖_p ≤ ‖Λ‖` by Fatou's lemma.
  have hlim (x : α) : Tendsto (fun N ↦ H N x) atTop (𝓝 (G x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hTx x] with N hN
    rw [hHT, Set.indicator_of_mem hN]
  have hGm : Measurable G := measurable_of_tendsto_metrizable hHm (tendsto_pi_nhds.2 hlim)
  have hGp : eLpNorm G p μ ≤ ‖Λ‖ₑ :=
    calc eLpNorm G p μ ≤ atTop.liminf fun N ↦ eLpNorm (H N) p μ :=
          eLpNorm_lim_le_liminf_eLpNorm (fun N ↦ (hHm N).aestronglyMeasurable) G
            hGm.aestronglyMeasurable (Eventually.of_forall hlim)
      _ ≤ ‖Λ‖ₑ := Filter.liminf_le_of_frequently_le' (Frequently.of_forall hbound)
  have hGL : MemLp G p μ := hGp.trans_lt enorm_lt_top
  -- `Λ f` and `∫ G f` are the limits of `Λ (𝟙_{T N} f) = ∫ G 𝟙_{T N} f`.
  have hΛ : Λ = (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hGL.toLp G) := by
    ext f
    set J := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q (hGL.toLp G)
    have hf := tendsto_toLp_indicator' hq f hT hTx
    refine tendsto_nhds_unique ((Λ.continuous.tendsto f).comp hf) ?_
    refine ((J.continuous.tendsto f).comp hf).congr fun N ↦ ?_
    simp only [Function.comp_apply]
    rw [← hInt N f, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hGL.coeFn_toLp,
      MemLp.coeFn_toLp ((Lp.memLp f).indicator (hT N).nullMeasurableSet)] with x h₁ h₂
    rw [h₁, h₂, hHT]
    by_cases hx : x ∈ T N <;> simp [hx]
  refine ⟨hGL.toLp G, ?_, hΛ⟩
  rw [hΛ, ContinuousLinearMap.norm_mul_lpPairing_apply]
