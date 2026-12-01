import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

/-- A positive constant can be pulled through the auxiliary real representative of a
`WithBot ℝ` value. -/
lemma unbotD_const_mul_of_pos {p : ℝ} (hp : 0 < p) (x : WithBot ℝ) :
    (WithBot.unbotD 0) ((p : WithBot ℝ) * x) = p * (WithBot.unbotD 0) x := by
  cases x with
  | bot =>
      have hp_ne : (p : WithBot ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      simp [WithBot.unbotD, WithBot.mul_bot hp_ne]
  | coe a =>
      simp [WithBot.unbotD, ← WithBot.coe_mul]

/-- The auxiliary real representative of a sum is pointwise bounded by the sum of the norms of
the two auxiliary representatives. -/
lemma norm_unbotD_add_le (x y : WithBot ℝ) :
    ‖(WithBot.unbotD 0) (x + y)‖ ≤ ‖(WithBot.unbotD 0) x‖ + ‖(WithBot.unbotD 0) y‖ := by
  cases x with
  | bot => simp [WithBot.unbotD]
  | coe a =>
      cases y with
      | bot => simp [WithBot.unbotD]
      | coe b =>
          simpa [WithBot.unbotD, ← WithBot.coe_add] using norm_add_le a b

/-- For a positive constant, multiplying by that constant preserves and reflects `⊥`. -/
lemma const_mul_eq_bot_iff_of_pos {p : ℝ} (hp : 0 < p) (x : WithBot ℝ) :
    (p : WithBot ℝ) * x = ⊥ ↔ x = ⊥ := by
  cases x with
  | bot =>
      have hp_ne : (p : WithBot ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      simp [WithBot.mul_bot hp_ne]
  | coe a =>
      rw [WithBot.mul_eq_bot_iff]
      simp

/-- Positive constant multiplication is monotone on `WithBot ℝ`. -/
lemma WithBot.const_mul_le_const_mul_of_pos {p : ℝ} (hp : 0 < p)
    {x y : WithBot ℝ} (hxy : x ≤ y) :
    (p : WithBot ℝ) * x ≤ (p : WithBot ℝ) * y := by
  cases x with
  | bot =>
      have hp_ne : (p : WithBot ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      cases y <;> simp [WithBot.mul_bot hp_ne]
  | coe a =>
      cases y with
      | bot =>
          simp at hxy
      | coe b =>
          exact WithBot.coe_le_coe.mpr
            (mul_le_mul_of_nonneg_left (WithBot.coe_le_coe.mp hxy) hp.le)

/-- A real scalar coerced to `WithBot ℝ` distributes over `WithBot` addition. This is not a global
`mul_add` instance for `WithBot ℝ`; it is the finite scalar case needed below. -/
lemma WithBot.coe_mul_add (q : ℝ) (x y : WithBot ℝ) :
    (q : WithBot ℝ) * (x + y) = (q : WithBot ℝ) * x + (q : WithBot ℝ) * y := by
  by_cases hq : q = 0
  · simp [hq]
  · cases x with
    | bot =>
        have hq_wb : (q : WithBot ℝ) ≠ 0 := by exact_mod_cast hq
        cases y with
        | bot => simp [WithBot.mul_bot hq_wb]
        | coe b => simp [WithBot.mul_bot hq_wb]
    | coe a =>
        have hq_wb : (q : WithBot ℝ) ≠ 0 := by exact_mod_cast hq
        cases y with
        | bot => simp [WithBot.mul_bot hq_wb]
        | coe b =>
            norm_num [← WithBot.coe_add, ← WithBot.coe_mul]
            ring

lemma WithBot.add_neg_coe_le_zero_iff (x : WithBot ℝ) (a : ℝ) :
    x + ((-a : ℝ) : WithBot ℝ) ≤ 0 ↔ x ≤ a := by
  cases x with
  | bot => simp
  | coe b =>
      constructor
      · intro h
        exact WithBot.coe_le_coe.mpr (by
          have hreal : b + -a ≤ 0 := WithBot.coe_le_coe.mp (by simpa using h)
          linarith)
      · intro h
        have hreal : b ≤ a := WithBot.coe_le_coe.mp h
        exact WithBot.coe_le_coe.mpr (by linarith)

-- # Now we'd like to define `withBotIntegral` to integrate `WithBot ℝ`-valued function:

open Classical in
/-- The integral of a `WithBot ℝ`-valued function. If the `⊥` set has positive measure and the
integrand is integrable, the integral is defined to be `⊥`; otherwise we integrate the real-valued
representative obtained by sending `⊥` to `0`. -/
def withBotIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (u : α → WithBot ℝ) :
    WithBot ℝ :=
  if μ {x | u x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ u) μ then
      ((∫ x, (u x).unbotD 0 ∂μ : ℝ) : WithBot ℝ)
  else ⊥

notation3 "∫ᴮ " (...) ", " r:60:(scoped f => f) " ∂" μ:70 => withBotIntegral μ r
notation3 "∫ᴮ " (...) ", " r:60:(scoped f => withBotIntegral volume f) => r
notation3 "∫ᴮ " (...) " in " s ", " r:60:(scoped f => f) " ∂" μ:70 =>
  withBotIntegral (Measure.restrict μ s) r
notation3 "∫ᴮ " (...) " in " s ", " r:60:(scoped f => withBotIntegral (Measure.restrict volume s) f) =>
  r

/-- For a real-valued function coerced to `WithBot ℝ`, the `WithBot` integral is just the ordinary
Bochner integral, coerced to `WithBot ℝ`. -/
lemma withBotIntegral_coe {α : Type*} [MeasurableSpace α] (u : α → ℝ) (A : Set α)
  (μ : Measure α)
  (hu : IntegrableOn u A μ) :
  ∫ᴮ x in A, (u x : WithBot ℝ) ∂μ = ((∫ x in A, u x ∂μ : ℝ) : WithBot ℝ) := by
  have hint : Integrable ((WithBot.unbotD 0) ∘ fun x => (u x : WithBot ℝ)) (μ.restrict A) := by
    simpa [Function.comp_def, WithBot.unbotD] using hu.integrable
  simp [withBotIntegral, hint, WithBot.unbotD]

/-- If a `WithBot ℝ`-valued function agrees almost everywhere with a real-valued representative,
then the auxiliary real representative obtained by `(WithBot.unbotD 0)` is integrable wherever the
real representative is integrable. -/
lemma integrableOn_unbotD_of_eq_coe_ae {α : Type*} [MeasurableSpace α]
    {u : α → WithBot ℝ} {v : α → ℝ} {A : Set α} {μ : Measure α}
    (hv : IntegrableOn v A μ)(huv : ∀ᵐ x ∂μ.restrict A, u x = v x) :
    IntegrableOn ((WithBot.unbotD 0) ∘ u) A μ := by
  refine hv.congr_fun_ae ?_
  filter_upwards [huv] with x hx
  simp [hx, WithBot.unbotD]

/-- Positive constant multiplication commutes with the `WithBot` integral. -/
lemma withBotIntegral_const_mul_of_pos {α : Type*} [MeasurableSpace α] {p : ℝ} (hp : 0 < p)
    (u : α → WithBot ℝ) (μ : Measure α) :
    withBotIntegral μ (fun x => (p : WithBot ℝ) * u x) =
      (p : WithBot ℝ) * withBotIntegral μ u := by
  have hint_iff :
      Integrable ((WithBot.unbotD 0) ∘ fun x => (p : WithBot ℝ) * u x) μ ↔
        Integrable ((WithBot.unbotD 0) ∘ u) μ := by
    simpa [Function.comp_def, unbotD_const_mul_of_pos hp] using
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hp.ne')
        (fun x => (u x).unbotD 0) (μ := μ))
  have hbotset :
      {x | (p : WithBot ℝ) * u x = ⊥} = {x | u x = ⊥} := by
    ext x
    simp [const_mul_eq_bot_iff_of_pos hp]
  unfold withBotIntegral
  rw [hbotset]
  rw [hint_iff]
  by_cases hcond :
      μ {x | u x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ u) μ
  · simp [hcond, unbotD_const_mul_of_pos hp, integral_const_mul]
  · simp [hcond]
    have hp_ne : (p : WithBot ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    simp [WithBot.mul_bot hp_ne]

/-- The auxiliary real representative of a sum is integrable if both representatives are integrable
and both summands are finite almost everywhere on the integration set. -/
lemma integrableOn_unbotD_add_of_bot_null {α : Type*} [MeasurableSpace α]
    {u v : α → WithBot ℝ} {A : Set α}
    {μ : Measure α} (hA : MeasurableSet A)
    (hu_bot : μ (A ∩ {x | u x = ⊥}) = 0)
    (hv_bot : μ (A ∩ {x | v x = ⊥}) = 0)
    (hu_int : IntegrableOn ((WithBot.unbotD 0) ∘ u) A μ)
    (hv_int : IntegrableOn ((WithBot.unbotD 0) ∘ v) A μ) :
    IntegrableOn ((WithBot.unbotD 0) ∘ (u + v)) A μ := by
  refine (hu_int.add hv_int).congr_fun_ae ?_
  have hu_ne : ∀ᵐ x ∂μ.restrict A, u x ≠ ⊥ := by
    rw [ae_iff, Measure.restrict_apply_eq_zero' hA.nullMeasurableSet]
    simpa [inter_comm] using hu_bot
  have hv_ne : ∀ᵐ x ∂μ.restrict A, v x ≠ ⊥ := by
    rw [ae_iff, Measure.restrict_apply_eq_zero' hA.nullMeasurableSet]
    simpa [inter_comm] using hv_bot
  filter_upwards [hu_ne, hv_ne] with x hux hvx
  cases hux' : u x with
  | bot => exact False.elim (hux hux')
  | coe a =>
      cases hvx' : v x with
      | bot => exact False.elim (hvx hvx')
      | coe b =>
          simp [Function.comp_def, WithBot.unbotD, hux', hvx', ← WithBot.coe_add]

/-- Linearity of the `WithBot` integral under addition.  If either summand is `⊥` on a set of
positive measure, both sides reduce to `⊥`; otherwise this is ordinary Bochner integral linearity
for the real representatives. -/
lemma withBotIntegral_add {α : Type*} [MeasurableSpace α] {u v : α → WithBot ℝ}
    {μ : Measure α}
    (hu_int : Integrable ((WithBot.unbotD 0) ∘ u) μ)
    (hv_int : Integrable ((WithBot.unbotD 0) ∘ v) μ) :
    (∫ᴮ x, u x + v x ∂μ) = (∫ᴮ x, u x ∂μ) + (∫ᴮ x, v x ∂μ) := by
  unfold withBotIntegral
  by_cases hu_bot : μ {x | u x = ⊥} = 0
  · by_cases hv_bot : μ {x | v x = ⊥} = 0
    · have hu_cond :
          μ {x | u x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ u) μ := by
        exact ⟨hu_bot, hu_int⟩
      have hv_cond :
          μ {x | v x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ v) μ := by
        exact ⟨hv_bot, hv_int⟩
      have hu_ne : ∀ᵐ x ∂μ, u x ≠ ⊥ := by
        rw [ae_iff]
        simpa using hu_bot
      have hv_ne : ∀ᵐ x ∂μ, v x ≠ ⊥ := by
        rw [ae_iff]
        simpa using hv_bot
      have hsum_int :
          Integrable ((WithBot.unbotD 0) ∘ fun x => u x + v x) μ := by
        refine (hu_int.add hv_int).congr ?_
        filter_upwards [hu_ne, hv_ne] with x hux hvx
        cases hux' : u x with
        | bot => exact False.elim (hux hux')
        | coe a =>
            cases hvx' : v x with
            | bot => exact False.elim (hvx hvx')
            | coe b =>
                simp [Function.comp_def, WithBot.unbotD, hux', hvx', ← WithBot.coe_add]
      have hsum_bot : μ {x | u x + v x = ⊥} = 0 := by
        refine measure_mono_null ?_ (measure_union_null hu_bot hv_bot)
        intro x hx
        rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
        simpa [WithBot.add_eq_bot] using hx
      have hsum_bot_or : μ {x | u x = ⊥ ∨ v x = ⊥} = 0 := by
        simpa [ofPred_or] using measure_union_null hu_bot hv_bot
      have hsum_cond :
          μ {x | u x + v x = ⊥} = 0 ∧
            Integrable ((WithBot.unbotD 0) ∘ fun x => u x + v x) μ := by
        exact ⟨hsum_bot, hsum_int⟩
      simp [hsum_cond, hu_cond, hv_cond, hsum_bot_or]
      have hsum_eq :
          (fun x => (WithBot.unbotD 0) (u x + v x)) =ᵐ[μ]
            fun x => (WithBot.unbotD 0) (u x) + (WithBot.unbotD 0) (v x) := by
        filter_upwards [hu_ne, hv_ne] with x hux hvx
        cases hux' : u x with
        | bot => exact False.elim (hux hux')
        | coe a =>
            cases hvx' : v x with
            | bot => exact False.elim (hvx hvx')
            | coe b =>
                simp [WithBot.unbotD, ← WithBot.coe_add]
      rw [integral_congr_ae hsum_eq]
      rw [integral_add]
      · simp
      · simpa [Function.comp_def] using hu_int
      · simpa [Function.comp_def] using hv_int
    · have hv_cond_not :
          ¬(μ {x | v x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ v) μ) := by
        exact fun h => hv_bot h.1
      have hsum_bot_or_ne : μ {x | u x = ⊥ ∨ v x = ⊥} ≠ 0 := by
        intro hsum_bot_or
        apply hv_bot
        refine measure_mono_null ?_ hsum_bot_or
        intro x hx
        exact Or.inr hx
      have hsum_bot_ne : μ {x | u x + v x = ⊥} ≠ 0 := by
        intro hsum_bot
        apply hv_bot
        refine measure_mono_null ?_ hsum_bot
        intro x hx
        change u x + v x = ⊥
        rw [WithBot.add_eq_bot]
        exact Or.inr hx
      have hsum_cond_not :
          ¬(μ {x | u x + v x = ⊥} = 0 ∧
              Integrable ((WithBot.unbotD 0) ∘ fun x => u x + v x) μ) := by
        exact fun h => hsum_bot_ne h.1
      simp [hsum_bot_or_ne, hv_cond_not]
  · have hu_cond_not :
        ¬(μ {x | u x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ u) μ) := by
      exact fun h => hu_bot h.1
    have hsum_bot_or_ne : μ {x | u x = ⊥ ∨ v x = ⊥} ≠ 0 := by
      intro hsum_bot_or
      apply hu_bot
      refine measure_mono_null ?_ hsum_bot_or
      intro x hx
      exact Or.inl hx
    have hsum_bot_ne : μ {x | u x + v x = ⊥} ≠ 0 := by
      intro hsum_bot
      apply hu_bot
      refine measure_mono_null ?_ hsum_bot
      intro x hx
      change u x + v x = ⊥
      rw [WithBot.add_eq_bot]
      exact Or.inl hx
    have hsum_cond_not :
        ¬(μ {x | u x + v x = ⊥} = 0 ∧
            Integrable ((WithBot.unbotD 0) ∘ fun x => u x + v x) μ) := by
      exact fun h => hsum_bot_ne h.1
    simp [hsum_bot_or_ne, hu_cond_not]

/-- Set-notation wrapper for `withBotIntegral_add`; this is just the measure-level statement
applied to `μ.restrict A`. -/
lemma withBotIntegral_add_set {α : Type*} [MeasurableSpace α] {u v : α → WithBot ℝ}
    {A : Set α} {μ : Measure α}
    (hu_int : IntegrableOn ((WithBot.unbotD 0) ∘ u) A μ)
    (hv_int : IntegrableOn ((WithBot.unbotD 0) ∘ v) A μ) :
    (∫ᴮ x in A, u x + v x ∂μ) = (∫ᴮ x in A, u x ∂μ) + (∫ᴮ x in A, v x ∂μ) := by
  exact withBotIntegral_add (μ := μ.restrict A) hu_int.integrable hv_int.integrable

/-- `withBotIntegral` is monotone: an a.e. pointwise `≤` implies the `WithBot`-integrals compare.
The key cases are:
· if the lower function has positive `⊥`-set or nonintegrable real representative, the left side
  is `⊥`;
· otherwise the comparison is the standard integral monotonicity for the real representatives. -/
lemma withBotIntegral_mono {α : Type*} [MeasurableSpace α] {u v : α → WithBot ℝ}
    {μ : Measure α}
    (h : ∀ᵐ x ∂μ, u x ≤ v x)
    (hv_int : Integrable (fun x => (WithBot.unbotD 0) (v x)) μ) :
    withBotIntegral μ u ≤ withBotIntegral μ v := by
  unfold withBotIntegral
  by_cases hu_cond :
      μ {x | u x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ u) μ
  · have hu_bot : μ {x | u x = ⊥} = 0 := hu_cond.1
    have hu_int : Integrable (fun x => (WithBot.unbotD 0) (u x)) μ := by
      simpa [Function.comp_def] using hu_cond.2
    have hu_ne_bot : ∀ᵐ x ∂μ, u x ≠ ⊥ := by
      rw [ae_iff]
      simpa using hu_bot
    have hv_ne_bot : ∀ᵐ x ∂μ, v x ≠ ⊥ := by
      filter_upwards [h, hu_ne_bot] with x huv hux_ne
      intro hvx
      exact hux_ne (le_antisymm (hvx ▸ huv) bot_le)
    have hv_bot : μ {x | v x = ⊥} = 0 := by
      simpa using (ae_iff.mp hv_ne_bot)
    have hv_cond :
        μ {x | v x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ v) μ := by
      simpa [Function.comp_def] using And.intro hv_bot hv_int
    simp [hu_cond, hv_cond]
    have hv_ne_bot : ∀ᵐ x ∂μ, v x ≠ ⊥ := by
      rw [ae_iff]
      simpa using hv_bot
    have hle_real :
        (fun x => (WithBot.unbotD 0) (u x)) ≤ᵐ[μ]
          fun x => (WithBot.unbotD 0) (v x) := by
      filter_upwards [h, hu_ne_bot, hv_ne_bot] with x huv hux_ne hvx_ne
      cases hux : u x with
      | bot => exact False.elim (hux_ne hux)
      | coe a =>
          cases hvx : v x with
          | bot => exact False.elim (hvx_ne hvx)
          | coe b =>
              simpa [WithBot.unbotD, hux, hvx] using
                WithBot.coe_le_coe.mp (by simpa [hux, hvx] using huv)
    exact integral_mono_ae hu_int hv_int hle_real
  · simp [hu_cond]

/-- Set-notation wrapper for `withBotIntegral_mono`; this is just the measure-level statement
applied to `μ.restrict A`. -/
lemma withBotIntegral_mono_set {α : Type*} [MeasurableSpace α] {u v : α → WithBot ℝ}
    {A : Set α} {μ : Measure α}
    (h : ∀ᵐ x ∂μ.restrict A, u x ≤ v x)
    (hv_int : IntegrableOn (fun x => (WithBot.unbotD 0) (v x)) A μ) :
    withBotIntegral (μ.restrict A) u ≤ withBotIntegral (μ.restrict A) v := by
  exact withBotIntegral_mono (μ := μ.restrict A) h hv_int.integrable

/-- If a `WithBot ℝ`-valued function agrees almost everywhere with an integrable real function,
its `WithBot` integral is the Bochner integral of that function. -/
lemma withBotIntegral_eq_coe_of_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → WithBot ℝ} {f : α → ℝ} (h : ∀ᵐ x ∂μ, u x = f x) (hf : Integrable f μ) :
    withBotIntegral μ u = ((∫ x, f x ∂μ : ℝ) : WithBot ℝ) := by
  have hbot : μ {x | u x = ⊥} = 0 := by
    have h' : ∀ᵐ x ∂μ, u x ≠ ⊥ := h.mono fun x hx => by rw [hx]; exact WithBot.coe_ne_bot
    simpa using ae_iff.mp h'
  have hunbot : (fun x => (u x).unbotD 0) =ᵐ[μ] f :=
    h.mono fun x hx => by simp only [hx, WithBot.unbotD_coe]
  have hcond : μ {x | u x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ u) μ :=
    ⟨hbot, hf.congr hunbot.symm⟩
  unfold withBotIntegral
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), integral_congr_ae hunbot]

/-- The `WithBot` integral only depends on the integrand almost everywhere. -/
lemma withBotIntegral_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → WithBot ℝ} (h : u =ᵐ[μ] v) : withBotIntegral μ u = withBotIntegral μ v := by
  have hset : {x | u x = ⊥} =ᵐ[μ] {x | v x = ⊥} := h.mono fun x hx => by simp [hx]
  have hunbot : (WithBot.unbotD 0) ∘ u =ᵐ[μ] (WithBot.unbotD 0) ∘ v :=
    h.mono fun x hx => by simp [hx]
  unfold withBotIntegral
  rw [measure_congr hset, integrable_congr hunbot,
    integral_congr_ae (f := fun x => (u x).unbotD 0) hunbot]
  rfl

/-- Change of variables for `withBotIntegral` along a pushforward measure, in the direction that
needs no measurability of `u`: if the integral against `μ.map f` is not `⊥`, the pulled-back
integral agrees with it. -/
lemma withBotIntegral_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) (u : β → WithBot ℝ) :
    withBotIntegral (μ.map f) u ≤ withBotIntegral μ (u ∘ f) := by
  unfold withBotIntegral
  by_cases h : μ.map f {y | u y = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ u) (μ.map f)
  · have h' : μ {x | (u ∘ f) x = ⊥} = 0 ∧ Integrable ((WithBot.unbotD 0) ∘ u ∘ f) μ :=
      ⟨le_zero_iff.1 ((Measure.le_map_apply hf _).trans_eq h.1),
        (integrable_map_measure h.2.aestronglyMeasurable hf).1 h.2⟩
    rw [ite_eq_left h, ite_eq_left h',
      integral_map (f := fun y => (u y).unbotD 0) hf h.2.aestronglyMeasurable]
    rfl
  · rw [ite_eq_right h]
    exact bot_le


/-- **Monotone convergence from above for `withBotIntegral`.** Let `g n` be integrable real
functions, decreasing in `n`, that approximate `u` from above almost everywhere: `u ≤ g n`, and
`g n x < a` for some `n` whenever `u x < a` (so `g n x → -∞` where `u x = ⊥`). Then any `b` below
every `∫ g n` is below the `WithBot` integral of `u`.

If `u ≠ ⊥` a.e. and its real representative is integrable, this is monotone convergence for the
Bochner integral; otherwise `∫ g n → -∞`, which forces `b = ⊥`. -/
lemma le_withBotIntegral_of_antitone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} {u : α → WithBot ℝ} (hg : ∀ n, Integrable (g n) μ)
    (hanti : ∀ᵐ x ∂μ, Antitone fun n => g n x) (hle : ∀ᵐ x ∂μ, ∀ n, u x ≤ g n x)
    (hlim : ∀ᵐ x ∂μ, ∀ a : ℝ, u x < a → ∃ n, g n x < a)
    {b : WithBot ℝ} (hb : ∀ n, b ≤ ((∫ x, g n x ∂μ : ℝ) : WithBot ℝ)) :
    b ≤ withBotIntegral μ u := by
  cases b with
  | bot => exact bot_le
  | coe β =>
  have hβ : ∀ n, β ≤ ∫ x, g n x ∂μ := fun n => WithBot.coe_le_coe.mp (hb n)
  -- `F = sup_n (g 0 - g n)` (in `ℝ≥0∞`) has finite lintegral, at most `∫ g 0 - β`.
  have hmeas : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (g 0 x - g n x)) μ :=
    fun n => ((hg 0).aemeasurable.sub (hg n).aemeasurable).ennreal_ofReal
  obtain ⟨F, hF⟩ : ∃ F : α → ℝ≥0∞, F = fun x => ⨆ n, ENNReal.ofReal (g 0 x - g n x) := ⟨_, rfl⟩
  have hF_ne_top : ∫⁻ x, F x ∂μ ≠ ∞ := by
    rw [hF, lintegral_iSup' hmeas
      (hanti.mono fun x hx m n hmn => ENNReal.ofReal_le_ofReal (by linarith [hx hmn]))]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ x, g 0 x ∂μ - β))
      (iSup_le fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => g 0 x - g n x) ((hg 0).sub (hg n))
      (hanti.mono fun x hx => sub_nonneg.2 (hx (Nat.zero_le n)))]
    exact ENNReal.ofReal_le_ofReal (by rw [integral_sub (hg 0) (hg n)]; linarith [hβ n])
  have hF_lt : ∀ᵐ x ∂μ, F x < ∞ := ae_lt_top' (hF ▸ AEMeasurable.iSup hmeas) hF_ne_top
  -- Pointwise: `u x` is finite, and `g n x` decreases to it.
  have hconv : ∀ᵐ x ∂μ, u x = ((u x).unbotD 0 : ℝ) ∧
      Tendsto (fun n => g n x) atTop (𝓝 ((u x).unbotD 0)) := by
    filter_upwards [hanti, hle, hlim, hF_lt] with x hxa hxle hxlim hxF
    cases hux : u x with
    | bot =>
      -- Otherwise `g 0 x - g n x` is unbounded, contradicting `F x < ∞`.
      exfalso
      obtain ⟨n, hn⟩ := hxlim (g 0 x - (F x).toReal - 1)
        (by rw [hux]; exact WithBot.bot_lt_coe _)
      have h1 : ENNReal.ofReal (g 0 x - g n x) ≤ F x := by
        rw [hF]; exact le_iSup (fun n => ENNReal.ofReal (g 0 x - g n x)) n
      have h2 := ENNReal.toReal_mono hxF.ne h1
      rw [ENNReal.toReal_ofReal (by linarith [hxa (Nat.zero_le n)])] at h2
      linarith
    | coe t =>
      simp only [WithBot.unbotD_coe, true_and]
      refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ?_, fun a ha => ?_⟩
      · have := hxle n
        rw [hux] at this
        exact ha.trans_le (WithBot.coe_le_coe.mp this)
      · obtain ⟨N, hN⟩ := hxlim a (by rw [hux]; exact WithBot.coe_lt_coe.mpr ha)
        exact eventually_atTop.2 ⟨N, fun n hn => (hxa hn).trans_lt hN⟩
  have htend : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 ((u x).unbotD 0)) :=
    hconv.mono fun _ hx => hx.2
  -- `g 0 - u` is a.e. equal to `F`, so it is integrable; hence so is `u`.
  have hFv : ∀ᵐ x ∂μ, F x = ENNReal.ofReal (g 0 x - (u x).unbotD 0) := by
    filter_upwards [hanti, htend] with x hxa hx
    rw [hF]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn =>
      ENNReal.ofReal_le_ofReal (by linarith [hxa hmn]))
      ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hx))
  have hw_int : Integrable (fun x => g 0 x - (u x).unbotD 0) μ := by
    refine ⟨(hg 0).1.sub (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hg n).1) htend),
      (hasFiniteIntegral_iff_ofReal ?_).2 ?_⟩
    · filter_upwards [hanti, htend] with x hxa hx
      exact sub_nonneg.2 (le_of_tendsto' hx fun n => hxa (Nat.zero_le n))
    · rw [← lintegral_congr_ae hFv]
      exact hF_ne_top.lt_top
  have hv_int : Integrable (fun x => (u x).unbotD 0) μ :=
    ((hg 0).sub hw_int).congr (Eventually.of_forall fun x => by simp)
  -- Monotone convergence for the Bochner integral.
  rw [withBotIntegral_eq_coe_of_ae_eq (hconv.mono fun _ hx => hx.1) hv_int]
  exact WithBot.coe_le_coe.mpr
    (ge_of_tendsto' (integral_tendsto_of_tendsto_of_antitone hg hv_int hanti htend) hβ)
