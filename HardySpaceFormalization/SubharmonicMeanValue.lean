import HardySpaceFormalization.Subharmonic

/-!
# The circle mean inequality for subharmonic functions

For a subharmonic function `u` (comparison definition `SubharmonicOn`), a closed disc
`closedBall c R` inside its domain and `w` in the open disc, Garnett's proofs of Theorem I.6.3 and
Corollary I.6.4 use

`u w ≤ (1 / 2π) ∫ P(w, c + R e^{iθ}) u (c + R e^{iθ}) dθ`,

with `P` the Poisson kernel; for `w = c` this is the circle mean inequality
`u c ≤ (1 / 2π) ∫ u (c + R e^{iθ}) dθ`.

The argument: approximate the upper semicontinuous boundary values from above by a decreasing
sequence of continuous functions `g n`, solve the Dirichlet problem for each `g n`, compare, and
pass to the limit by monotone convergence.

* `SubharmonicOn.le_circleAverage_of_le_on_sphere`: the step for one continuous majorant (`w = c`);
* `UpperSemicontinuousOn.exists_antitone_continuous_seq`: the approximation from above;
* `circleAverageWithBot`: the circle average of a `WithBot ℝ`-valued function;
* `SubharmonicOn.le_circleAverageWithBot_poissonKernel_mul`: the Poisson-weighted inequality;
* `SubharmonicOn.le_circleAverageWithBot`: the circle mean inequality, its case `w = c`.
-/

open MeasureTheory Metric Set Real Filter
open scoped Topology PoissonIntegral

noncomputable section

/-- Circle mean inequality against a continuous majorant: if `u` is subharmonic and `u ≤ g` on
the circle with `g` continuous there, then `u c` is at most the circle average of `g`. -/
theorem SubharmonicOn.le_circleAverage_of_le_on_sphere {u : ℂ → WithBot ℝ} {s : Set ℂ} {c : ℂ}
    {R : ℝ} {g : ℂ → ℝ} (hu : SubharmonicOn u s) (hR : 0 < R) (hclosed : closedBall c R ⊆ s)
    (hg : ContinuousOn g (sphere c R)) (hle : ∀ ζ ∈ sphere c R, u ζ ≤ g ζ) :
    u c ≤ (circleAverage g c R : ℝ) := by
  obtain ⟨h, hcont, hharm, hPoisson, hboundary⟩ :=
    poissonIntegral_continuousOn_closedBall_eq_boundary (c := c) (R := R) hg
  have hc : c ∈ ball c R := mem_ball_self hR
  have hbd : ∀ ζ ∈ sphere c R, u ζ ≤ h ζ := fun ζ hζ => by
    rw [hboundary ζ hζ]
    exact hle ζ hζ
  refine (hu.2 c R h hclosed hcont hharm hbd c hc).trans_eq ?_
  rw [hPoisson c hc, poissonIntegral_circleMeasure_withDensityᵥ_eq_circleAverage hR.le hc hg]
  congr 1
  refine circleAverage_congr_sphere fun ζ hζ => ?_
  rw [abs_of_pos hR, mem_sphere, Complex.dist_eq] at hζ
  simp [poissonKernel_def, hζ, hR.ne']

/-- An upper semicontinuous `WithBot ℝ`-valued function on a compact subset of a metric space is
the pointwise limit of a decreasing sequence of continuous real-valued functions. -/
theorem UpperSemicontinuousOn.exists_antitone_continuous_seq {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {u : X → WithBot ℝ} (hu : UpperSemicontinuousOn u K) :
    ∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n)) ∧ Antitone g ∧ (∀ n, ∀ x ∈ K, u x ≤ g n x) ∧
      ∀ x ∈ K, ∀ a : ℝ, u x < a → ∃ n, g n x < a := by
  -- `g n x = sup_{y ∈ K} (max (u y) (-n) - n * dist x y)`: Lipschitz, decreasing in `n`, above `u`.
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨fun _ _ => 0, fun _ => continuous_const, fun _ _ _ _ => le_rfl,
      fun _ x hx => absurd hx (Set.notMem_empty x), fun x hx => absurd hx (Set.notMem_empty x)⟩
  have : Nonempty K := hKne.to_subtype
  -- A real upper bound `C ≥ 0` for `u` on `K`.
  obtain ⟨M, hM⟩ := hu.bddAbove_of_isCompact hK
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, u y ≤ C := by
    cases M with
    | bot => exact ⟨0, le_rfl, fun y hy => (hM ⟨y, hy, rfl⟩).trans bot_le⟩
    | coe m => exact ⟨max m 0, le_max_right _ _, fun y hy =>
        (hM ⟨y, hy, rfl⟩).trans (WithBot.coe_le_coe.mpr (le_max_left _ _))⟩
  -- Truncation of `u` at `-n`, as a real function.
  set w : ℕ → X → ℝ := fun n y => max ((u y).unbotD (-(n : ℝ))) (-(n : ℝ)) with hw
  have hw_ge (n : ℕ) (y : X) : u y ≤ w n y := by
    simp only [hw]
    cases u y with
    | bot => exact bot_le
    | coe t => exact WithBot.coe_le_coe.mpr (by simp)
  have hw_anti {m n : ℕ} (hmn : m ≤ n) (y : X) : w n y ≤ w m y := by
    have hnm : -(n : ℝ) ≤ -(m : ℝ) := neg_le_neg (by exact_mod_cast hmn)
    simp only [hw]
    cases u y with
    | bot => simpa using hnm
    | coe t => simp only [WithBot.unbotD_coe]; exact max_le_max le_rfl hnm
  have hw_le_C (n : ℕ) {y : X} (hy : y ∈ K) : w n y ≤ C := by
    have hn : -(n : ℝ) ≤ C := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    have hCy := hC y hy
    simp only [hw]
    cases h : u y with
    | bot => simpa using hn
    | coe t =>
      rw [h] at hCy
      exact max_le (by simpa using WithBot.coe_le_coe.mp hCy) hn
  have hw_lt (n : ℕ) {y : X} {a' : ℝ} (hya : u y < a') : w n y ≤ max a' (-(n : ℝ)) := by
    simp only [hw]
    cases h : u y with
    | bot => simp
    | coe t =>
      rw [h] at hya
      exact max_le_max (by simpa using (WithBot.coe_lt_coe.mp hya).le) le_rfl
  -- The Lipschitz approximations.
  set g : ℕ → X → ℝ := fun n x => ⨆ y : K, (w n y - n * dist x y) with hg
  have hbdd (n : ℕ) (x : X) : BddAbove (Set.range fun y : K => w n y - n * dist x y) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := hw_le_C n y.2
    have : 0 ≤ (n : ℝ) * dist x y := mul_nonneg n.cast_nonneg dist_nonneg
    linarith
  have hle_g (n : ℕ) (x : X) {y : X} (hy : y ∈ K) : w n y - n * dist x y ≤ g n x :=
    le_ciSup (f := fun y : K => w n y - n * dist x y) (hbdd n x) ⟨y, hy⟩
  refine ⟨g, fun n => ?_, fun m n hmn x => ?_, fun n x hx => ?_, fun x hx a hlt => ?_⟩
  · -- `g n` is `n`-Lipschitz.
    refine (LipschitzWith.of_le_add_mul (n : NNReal) fun x x' => ?_).continuous
    refine ciSup_le fun y => ?_
    have htri : dist x' y ≤ dist x' x + dist x y := dist_triangle _ _ _
    have h1 := hle_g n x' y.2
    have h2 : (n : ℝ) * dist x' y ≤ n * dist x' x + n * dist x y := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri n.cast_nonneg
    simp only [NNReal.coe_natCast, dist_comm x' x] at h2 ⊢
    linarith
  · -- Antitone in `n`.
    refine ciSup_le fun y => (le_trans ?_ (hle_g m x y.2))
    have h1 := hw_anti hmn (y : X)
    have h2 : (m : ℝ) * dist x y ≤ n * dist x y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) dist_nonneg
    linarith
  · -- `u ≤ g n` on `K`.
    refine (hw_ge n x).trans (WithBot.coe_le_coe.mpr ?_)
    simpa using hle_g n x hx
  · -- Convergence: `g n x < a` for large `n`.
    obtain ⟨a', hxa', ha'a⟩ : ∃ a' : ℝ, u x < a' ∧ a' < a := by
      cases h : u x with
      | bot => exact ⟨a - 1, WithBot.bot_lt_coe _, by linarith⟩
      | coe t =>
        rw [h] at hlt
        have ht : t < a := WithBot.coe_lt_coe.mp hlt
        exact ⟨(t + a) / 2, WithBot.coe_lt_coe.mpr (by linarith), by linarith⟩
    -- Upper semicontinuity at `x`: `u < a'` on `K` near `x`.
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hu x hx a' hxa'))
    obtain ⟨n, hn⟩ := exists_nat_gt (max (-a') ((C - a') / δ))
    have hn1 : -(n : ℝ) < a' := by linarith [le_max_left (-a') ((C - a') / δ)]
    have hn2 : C - a' < n * δ :=
      (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    refine ⟨n, lt_of_le_of_lt (ciSup_le fun y => ?_) ha'a⟩
    have hdist : 0 ≤ (n : ℝ) * dist x y := mul_nonneg n.cast_nonneg dist_nonneg
    by_cases hy : dist (y : X) x < δ
    · -- Near `x`: the truncation is below `a'`.
      have := hw_lt n (hnear hy y.2)
      rw [max_eq_left hn1.le] at this
      linarith
    · -- Far from `x`: the distance penalty wins.
      have hfar : (n : ℝ) * δ ≤ n * dist x y := by
        rw [dist_comm]; exact mul_le_mul_of_nonneg_left (not_lt.mp hy) n.cast_nonneg
      have := hw_le_C n y.2
      linarith

/-- Circle average of a `WithBot ℝ`-valued function, using `withBotIntegral` against the
normalized circle measure. It is `⊥` when the function is `⊥` on a set of positive measure or
its real representative is not integrable. -/
def circleAverageWithBot (u : ℂ → WithBot ℝ) (c : ℂ) (R : ℝ) : WithBot ℝ :=
  ∫ᴮ ζ, u ζ ∂circleMeasure c R

/-- For a circle integrable real-valued function, `circleAverageWithBot` is the ordinary circle
average. -/
lemma circleAverageWithBot_coe {f : ℂ → ℝ} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    circleAverageWithBot (fun ζ => (f ζ : WithBot ℝ)) c R = (circleAverage f c R : ℝ) := by
  unfold circleAverageWithBot
  rw [withBotIntegral_eq_coe_of_ae_eq (f := f) (ae_of_all _ fun _ => rfl)
    hf.integrable_circleMeasure, circleAverage_eq_integral_circleMeasure hf]

/-- **Poisson-weighted circle inequality** (Garnett, proof of Corollary I.6.4): a subharmonic
function is at most the Poisson integral of its values on any circle bounding a closed disc inside
its domain. This is the `WithBot ℝ` version of `SubharmonicOn.le_circleAverage_poissonKernel_smul`,
without continuity on the circle; for `w = c` it is `SubharmonicOn.le_circleAverageWithBot`. -/
theorem SubharmonicOn.le_circleAverageWithBot_poissonKernel_mul {u : ℂ → WithBot ℝ} {s : Set ℂ}
    {c w : ℂ} {R : ℝ} (hu : SubharmonicOn u s) (hclosed : closedBall c R ⊆ s)
    (hw : w ∈ ball c R) :
    u w ≤ circleAverageWithBot (fun ζ => (poissonKernel c w ζ : WithBot ℝ) * u ζ) c R := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  -- The Poisson kernel is continuous and bounded below by a positive constant on the circle.
  have hwR : ‖w - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
  have hP_pos : ∀ ζ ∈ sphere c R, 0 < poissonKernel c w ζ := fun ζ hζ =>
    (div_pos (sub_pos.2 hwR) (by linarith [norm_nonneg (w - c)])).trans_le
      (le_poissonKernel_of_mem_ball hw hζ)
  have hP_cont : ContinuousOn (poissonKernel c w) (sphere c R) :=
    continuousOn_poissonKernel_right_of_mem_ball hw
  -- Decreasing continuous majorants `g n ↓ u` on the circle.
  obtain ⟨g, hg_cont, hg_anti, hg_le, hg_lim⟩ :=
    (hu.1.mono (sphere_subset_closedBall.trans hclosed)).exists_antitone_continuous_seq
      (isCompact_sphere c R)
  have hae : ∀ᵐ ζ ∂circleMeasure c R, ζ ∈ sphere c R := ae_mem_sphere_circleMeasure hR
  have hPg_cont (n : ℕ) : ContinuousOn (fun ζ => poissonKernel c w ζ * g n ζ) (sphere c R) :=
    hP_cont.mul (hg_cont n).continuousOn
  -- Monotone convergence for the weighted majorants `P g n ↓ P u`.
  refine le_withBotIntegral_of_antitone (g := fun n ζ => poissonKernel c w ζ * g n ζ)
    (fun n => (hPg_cont n).integrable_circleMeasure hR)
    (hae.mono fun ζ hζ m n hmn => mul_le_mul_of_nonneg_left (hg_anti hmn ζ) (hP_pos ζ hζ).le)
    (hae.mono fun ζ hζ n => ?_) (hae.mono fun ζ hζ a ha => ?_) fun n => ?_
  · rw [WithBot.coe_mul]
    exact WithBot.const_mul_le_const_mul_of_pos (hP_pos ζ hζ) (hg_le n ζ hζ)
  · -- `P u < a` gives `u < a / P`, then some `g n < a / P`.
    beta_reduce at ha
    have hP := hP_pos ζ hζ
    have hua : u ζ < ((a / poissonKernel c w ζ : ℝ) : WithBot ℝ) := by
      cases h : u ζ with
      | bot => exact WithBot.bot_lt_coe _
      | coe t =>
        rw [h, ← WithBot.coe_mul] at ha
        exact WithBot.coe_lt_coe.mpr ((lt_div_iff₀' hP).2 (WithBot.coe_lt_coe.mp ha))
    obtain ⟨n, hn⟩ := hg_lim ζ hζ _ hua
    exact ⟨n, (lt_div_iff₀' hP).1 hn⟩
  · -- For each `g n`: solve the Dirichlet problem and compare at `w`.
    obtain ⟨h, hcont, hharm, hPoisson, hboundary⟩ :=
      poissonIntegral_continuousOn_closedBall_eq_boundary (c := c) (R := R)
        (hg_cont n).continuousOn
    have hle : u w ≤ h w := hu.2 c R h hclosed hcont hharm
      (fun ζ hζ => by rw [hboundary ζ hζ]; exact hg_le n ζ hζ) w hw
    rw [hPoisson w hw, poissonIntegral_circleMeasure_withDensityᵥ_eq_circleAverage hR hw
      (hg_cont n).continuousOn] at hle
    simp only [smul_eq_mul] at hle
    rwa [circleAverage_eq_integral_circleMeasure ((hPg_cont n).circleIntegrable hR)] at hle

/-- **Circle mean inequality** (Garnett, proof of Theorem I.6.3): a subharmonic function is at
most its average over any circle bounding a closed disc inside its domain. This is the case `w = c`
of `SubharmonicOn.le_circleAverageWithBot_poissonKernel_mul`. -/
theorem SubharmonicOn.le_circleAverageWithBot {u : ℂ → WithBot ℝ} {s : Set ℂ} {c : ℂ} {R : ℝ}
    (hu : SubharmonicOn u s) (hR : 0 < R) (hclosed : closedBall c R ⊆ s) :
    u c ≤ circleAverageWithBot u c R := by
  refine (hu.le_circleAverageWithBot_poissonKernel_mul hclosed (mem_ball_self hR)).trans_eq
    (withBotIntegral_congr_ae ((ae_mem_sphere_circleMeasure hR.le).mono fun ζ hζ => ?_))
  -- `P(c, c, ζ) = 1` on the circle.
  rw [mem_sphere, dist_eq_norm] at hζ
  simp [poissonKernel_def, hζ, hR.ne']

/-- Garnett, proof of Corollary I.6.4: if a subharmonic function is finite at some point of an open
disc whose closure lies in its domain, then on the boundary circle it is finite almost everywhere
and its real representative is integrable. The Poisson-weighted circle average is at least
`u w > ⊥`, and the Poisson kernel is bounded below by a positive constant on the circle. -/
theorem SubharmonicOn.ae_ne_bot_and_integrable_circleMeasure {u : ℂ → WithBot ℝ} {s : Set ℂ}
    {c w : ℂ} {R : ℝ} (hu : SubharmonicOn u s) (hclosed : closedBall c R ⊆ s)
    (hw : w ∈ ball c R) (huw : u w ≠ ⊥) :
    (∀ᵐ ζ ∂circleMeasure c R, u ζ ≠ ⊥) ∧
      Integrable (fun ζ => (u ζ).unbotD 0) (circleMeasure c R) := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.mp hw).le
  have hae : ∀ᵐ ζ ∂circleMeasure c R, ζ ∈ sphere c R := ae_mem_sphere_circleMeasure hR
  -- On the circle the Poisson kernel lies above a positive constant `m`.
  have hwR : ‖w - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hw
  set m : ℝ := (R - ‖w - c‖) / (R + ‖w - c‖) with hm
  have hm_pos : 0 < m := div_pos (sub_pos.2 hwR) (by linarith [norm_nonneg (w - c)])
  have hP_ge : ∀ ζ ∈ sphere c R, m ≤ poissonKernel c w ζ := fun ζ hζ =>
    le_poissonKernel_of_mem_ball hw hζ
  have hP_pos : ∀ ζ ∈ sphere c R, 0 < poissonKernel c w ζ := fun ζ hζ =>
    hm_pos.trans_le (hP_ge ζ hζ)
  -- The Poisson-weighted circle average is at least `u w ≠ ⊥`, so it is not `⊥`.
  have hcond : circleMeasure c R {ζ | (poissonKernel c w ζ : WithBot ℝ) * u ζ = ⊥} = 0 ∧
      Integrable ((WithBot.unbotD 0) ∘ fun ζ => (poissonKernel c w ζ : WithBot ℝ) * u ζ)
        (circleMeasure c R) := by
    by_contra hnot
    have hbot :
        circleAverageWithBot (fun ζ => (poissonKernel c w ζ : WithBot ℝ) * u ζ) c R = ⊥ := by
      simp only [circleAverageWithBot, withBotIntegral]
      exact ite_eq_right hnot
    exact huw (le_bot_iff.mp (hbot ▸ hu.le_circleAverageWithBot_poissonKernel_mul hclosed hw))
  -- Divide out the Poisson kernel.
  have hne : ∀ᵐ ζ ∂circleMeasure c R, (poissonKernel c w ζ : WithBot ℝ) * u ζ ≠ ⊥ :=
    ae_iff.2 (by simpa only [ne_eq, not_not] using hcond.1)
  refine ⟨(hne.and hae).mono fun ζ ⟨h, hζ⟩ hb =>
    h ((const_mul_eq_bot_iff_of_pos (hP_pos ζ hζ) _).2 hb), ?_⟩
  refine (hcond.2.bdd_mul (f := fun ζ => (poissonKernel c w ζ)⁻¹) (c := m⁻¹)
    (measurable_poissonKernel c w).inv.aestronglyMeasurable
    (hae.mono fun ζ hζ => ?_)).congr (hae.mono fun ζ hζ => ?_)
  · rw [norm_inv, Real.norm_of_nonneg (hP_pos ζ hζ).le]
    exact inv_anti₀ hm_pos (hP_ge ζ hζ)
  · simp only [Function.comp_apply, unbotD_const_mul_of_pos (hP_pos ζ hζ)]
    rw [← mul_assoc, inv_mul_cancel₀ (hP_pos ζ hζ).ne', one_mul]
