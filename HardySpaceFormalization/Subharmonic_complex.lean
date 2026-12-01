import HardySpaceFormalization.Subharmonic
import HardySpaceFormalization.SubharmonicMeanValue
import HardySpaceFormalization.Harmonic_max_principle_complex

/-!
# Subharmonic functions on `ℂ`

A `ℂ` copy of the part of `Subharmonic.lean` that depends on the general (still `sorry`) mean value
property `HarmonicOnNhd.ballAverage_eq` of `Harmonic_max_principle.lean`. Here the harmonic
maximum/comparison principles and the ball mean value property come from
`Harmonic_max_principle_complex.lean` instead, where they are proved.

Each such declaration `foo` of `Subharmonic.lean` has a counterpart `foo_complex` here, with the
same hypotheses for `E = ℂ` (minus `[Nontrivial E]`) and the same proof, so code on `ℂ` switches by
importing this file and renaming. `Subharmonic.lean` itself is left unchanged as the record of the
general version; the project uses only its definitions and its `sorry`-free lemmas.

This file also imports `SubharmonicMeanValue.lean`, which sits downstream of `Subharmonic.lean`:
the circle mean inequality there, together with the polar-coordinate formula for ball averages,
is what `SubharmonicOn.hasLocalSubMeanOn_complex` (Garnett I.6.3, comparison ⇒ sub-mean) needs.
-/

open MeasureTheory Metric Set Real Filter
open scoped ENNReal Topology PoissonIntegral

noncomputable section

variable {s : Set ℂ} {u : ℂ → WithBot ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Every harmonic function on `s : Set ℂ` is subharmonic on `s`. -/
theorem harmonicOnNhd_subharmonicOn_complex
    (u : ℂ → ℝ) (s : Set ℂ) (hu : InnerProductSpace.HarmonicOnNhd u s) :
    SubharmonicOn (fun z => (u z : WithBot ℝ)) s := by
  constructor
  · intro x hx a hlt
    cases a with
    | bot => exact False.elim (not_lt_bot hlt)
    | coe a =>
      have hlt_real : u x < a := WithBot.coe_lt_coe.mp hlt
      filter_upwards [(hu.continuousOn x hx) (Iio_mem_nhds hlt_real)] with x' hx'
      exact WithBot.coe_lt_coe.mpr hx'
  · intro x r h hclosed hcont hharm hbd y hy
    refine WithBot.coe_le_coe.mpr ?_
    have hu_ball : InnerProductSpace.HarmonicOnNhd u (ball x r) :=
      hu.mono fun z hz => hclosed (ball_subset_closedBall hz)
    have hu_cont_closed : ContinuousOn u (closedBall x r) :=
      hu.continuousOn.mono hclosed
    have hbd_real : ∀ z ∈ sphere x r, u z ≤ h z := by
      intro z hz; exact WithBot.coe_le_coe.mp (hbd z hz)
    exact harmonic_comparison_principle_on_ball_complex (u := u) (v := h) (x := x) (r := r)
      hu_ball hharm hu_cont_closed hcont hbd_real y hy

/-! ## Equivalent definition of subharmonic functions (Garnett I.6.3) -/

/-- A real-valued harmonic function on an open set of `ℂ` has the local sub-mean property (with
equality), by the mean value property. -/
theorem hasLocalSubMeanOn_of_harmonicOnNhd_complex (u : ℂ → ℝ) (hs : IsOpen s)
    (hu : InnerProductSpace.HarmonicOnNhd u s) :
    HasLocalSubMeanOn (fun z => (u z : WithBot ℝ)) s := by
  intro x hx
  rcases Metric.isOpen_iff.mp hs x hx with ⟨ρ, hρ_pos, hρ_sub⟩
  refine ⟨ρ / 2, half_pos hρ_pos, ?_, ?_⟩
  · intro y hy
    exact hρ_sub (Metric.ball_subset_ball (by linarith) hy)
  · intro r hr
    have hclosed_sub : closedBall x |r| ⊆ s := by
      intro y hy
      exact hρ_sub (by
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hy)
          (by rw [abs_of_pos hr.1]; linarith))
    have hu_int : IntegrableOn u (ball x r) volume :=
      (hu.continuousOn.mono hclosed_sub).integrableOn_of_subset_isCompact
        (isCompact_closedBall x |r|) measurableSet_ball
        (by
          intro y hy
          rw [Metric.mem_closedBall]
          rw [Metric.mem_ball] at hy
          exact le_of_lt (by simpa [abs_of_pos hr.1] using hy))
        measure_ball_lt_top.ne
    rw [ballAverageWithBot_coe u x r hu_int]
    refine WithBot.coe_le_coe.mpr ?_
    have hmean : ballAverage u x r = u x :=
      HarmonicOnNhd.ballAverage_eq_complex hr.1
        (hu.mono (by simpa [abs_of_pos hr.1] using hclosed_sub))
    exact le_of_eq hmean.symm

/-- Harmonic comparison on a disc for the local sub-mean property: if `u ≤ h` on the boundary
circle, with `h` continuous on the closed disc and harmonic inside, then `u ≤ h` inside.
Subtract `h` and apply the maximum principle. -/
theorem HasLocalSubMeanOn.le_of_le_on_sphere_of_harmonicOnNhd_complex {x : ℂ} {r : ℝ}
    {h : ℂ → ℝ} (husc : UpperSemicontinuousOn u (closedBall x r))
    (hu : HasLocalSubMeanOn u (ball x r)) (hcont : ContinuousOn h (closedBall x r))
    (hharm : InnerProductSpace.HarmonicOnNhd h (ball x r))
    (hbd : ∀ y ∈ sphere x r, u y ≤ h y) : ∀ y ∈ ball x r, u y ≤ h y := by
  intro y hy
  let v : ℂ → WithBot ℝ := u + fun z => ((-h z : ℝ) : WithBot ℝ)
  have hv_usc : UpperSemicontinuousOn v (closedBall x r) :=
    husc.withBot_add (hcont.neg.upperSemicontinuousOn.withBot_coe)
  have hv_mean : HasLocalSubMeanOn v (ball x r) :=
    hu.add (hasLocalSubMeanOn_of_harmonicOnNhd_complex (fun z => -h z) isOpen_ball hharm.neg)
  have hv_bd : ∀ z ∈ sphere x r, v z ≤ ((0 : ℝ) : WithBot ℝ) := fun z hz =>
    (WithBot.add_neg_coe_le_zero_iff (u z) (h z)).2 (hbd z hz)
  exact (WithBot.add_neg_coe_le_zero_iff (u y) (h y)).1
    (hv_mean.le_of_le_on_sphere hv_usc hv_bd y hy)

/-- Garnett I.6.3, sub-mean ⇒ comparison, on `ℂ`: an upper semicontinuous function with the local
sub-mean property is subharmonic. -/
theorem SubharmonicOn.of_hasLocalSubMeanOn_complex (husc : UpperSemicontinuousOn u s)
    (hu : HasLocalSubMeanOn u s) : SubharmonicOn u s :=
  ⟨husc, fun _x _r _h hclosed hcont hharm hbd =>
    HasLocalSubMeanOn.le_of_le_on_sphere_of_harmonicOnNhd_complex (husc.mono hclosed)
      (hu.mono (ball_subset_closedBall.trans hclosed) isOpen_ball) hcont hharm hbd⟩

/-- Garnett I.6.3, comparison ⇒ sub-mean, on open subsets of `ℂ`. Approximate the upper
semicontinuous boundary values from above by continuous functions, solve the Dirichlet problems,
and pass to the circle mean inequality; integrating in the radius gives the ball mean
inequality. -/
theorem SubharmonicOn.hasLocalSubMeanOn_complex {u : ℂ → WithBot ℝ} {s : Set ℂ} (hs : IsOpen s)
    (hu : SubharmonicOn u s) : HasLocalSubMeanOn u s := by
  intro x hx
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.mp hs x hx
  refine ⟨ρ, hρ, hρs, fun r hr => ?_⟩
  have hclosed : closedBall x r ⊆ s := (closedBall_subset_ball hr.2).trans hρs
  -- Deviation from Garnett's order: he integrates the circle mean inequality for `u` in the
  -- radius. Doing that here needs polar coordinates for a `WithBot ℝ`-valued, possibly
  -- non-integrable `u`. Instead we integrate the circle inequality for each continuous majorant
  -- `g n` (polar formula for continuous functions), then pass to the limit `g n ↓ u` on the ball.
  cases hux : u x with
  | bot => exact bot_le
  | coe β =>
  -- Decreasing continuous majorants `g n ↓ u` on the closed disc.
  obtain ⟨g, hg_cont, hg_anti, hg_le, hg_lim⟩ :=
    (hu.1.mono hclosed).exists_antitone_continuous_seq (isCompact_closedBall x r)
  have hV : 0 < (volume (ball x r)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne
  -- For each `g n`: the circle inequality on every circle of radius `t ≤ r`, integrated in the
  -- radius (polar coordinates), gives `β ≤ ballAverage (g n) x r`.
  have hball : ∀ n, (volume (ball x r)).toReal * β ≤ ∫ z in ball x r, g n z := by
    intro n
    have hcirc : ∀ t ∈ Icc 0 r, t * β ≤ t * circleAverage (g n) x t := by
      rintro t ⟨ht0, htr⟩
      rcases ht0.eq_or_lt with rfl | ht0
      · simp
      have hsub : closedBall x t ⊆ closedBall x r := closedBall_subset_closedBall htr
      have h := hu.le_circleAverage_of_le_on_sphere ht0 (hsub.trans hclosed)
        (hg_cont n).continuousOn fun ζ hζ => hg_le n ζ (hsub (sphere_subset_closedBall hζ))
      rw [hux] at h
      exact mul_le_mul_of_nonneg_left (WithBot.coe_le_coe.mp h) ht0.le
    have hint : ∫ t in (0 : ℝ)..r, t * β ≤ ∫ t in (0 : ℝ)..r, t * circleAverage (g n) x t :=
      intervalIntegral.integral_mono_on hr.1.le
        ((continuous_id.mul continuous_const).intervalIntegrable _ _)
        ((continuous_id.mul (hg_cont n).circleAverage).intervalIntegrable _ _) hcirc
    rw [intervalIntegral.integral_mul_const, integral_id] at hint
    have havg := ballAverage_eq_intervalIntegral_circleAverage (c := x) hr.1
      (hg_cont n).continuousOn
    unfold ballAverage at havg
    simp only [smul_eq_mul] at havg
    have key : β ≤ ((volume (ball x r)).toReal)⁻¹ * ∫ z in ball x r, g n z := by
      rw [havg]
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.1.ne'
      calc β = 2 / r ^ 2 * ((r ^ 2 - 0 ^ 2) / 2 * β) := by
            rw [zero_pow two_ne_zero, sub_zero, ← mul_assoc, div_mul_div_comm, mul_comm 2 (r ^ 2),
              div_self (mul_ne_zero hr2 two_ne_zero), one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hint (by positivity)
    have := mul_le_mul_of_nonneg_left key hV.le
    rwa [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul] at this
  -- Monotone convergence on the ball.
  have hlim_ball := le_withBotIntegral_of_antitone (μ := volume.restrict (ball x r)) (u := u)
    (fun n => ((hg_cont n).continuousOn.integrableOn_compact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
    (ae_of_all _ fun z _ _ hmn => hg_anti hmn z)
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz n =>
      hg_le n z (ball_subset_closedBall hz))
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz =>
      hg_lim z (ball_subset_closedBall hz))
    (b := (((volume (ball x r)).toReal * β : ℝ) : WithBot ℝ))
    fun n => WithBot.coe_le_coe.mpr (hball n)
  unfold ballAverageWithBot
  calc ((β : ℝ) : WithBot ℝ)
      = ((((volume (ball x r)).toReal)⁻¹ : ℝ) : WithBot ℝ) *
          (((volume (ball x r)).toReal * β : ℝ) : WithBot ℝ) := by
        rw [← WithBot.coe_mul, inv_mul_cancel_left₀ hV.ne']
    _ ≤ _ := WithBot.const_mul_le_const_mul_of_pos (inv_pos.2 hV) hlim_ball

/-- **Garnett I.6.3**: on an open subset of `ℂ`, the comparison definition of subharmonicity
agrees with Garnett's definition (6.1): upper semicontinuity and the local sub-mean property. -/
theorem subharmonicOn_iff_hasLocalSubMeanOn_complex {u : ℂ → WithBot ℝ} {s : Set ℂ}
    (hs : IsOpen s) :
    SubharmonicOn u s ↔ UpperSemicontinuousOn u s ∧ HasLocalSubMeanOn u s :=
  ⟨fun hu => ⟨hu.1, hu.hasLocalSubMeanOn_complex hs⟩,
    fun h => SubharmonicOn.of_hasLocalSubMeanOn_complex h.1 h.2⟩

/-- A function that is locally harmonic at a finite point satisfies the sub-mean inequality there
(with equality) on all small balls. -/
lemma exists_le_ballAverageWithBot_of_harmonicAtWithBot_complex {u : ℂ → WithBot ℝ} {x : ℂ}
    (hu : HarmonicAtWithBot u x) :
    ∃ ρ > 0, ∀ r, 0 < r ∧ r < ρ → u x ≤ ballAverageWithBot u x r := by
  obtain ⟨v, hv, huv⟩ := hu
  -- A metric ball where `u = v`, and one where `v` is harmonic at every point.
  obtain ⟨N_uv, hN_uv, huv_N⟩ := huv.exists_mem
  obtain ⟨ρ_uv, hρ_uv_pos, hρ_uv_sub⟩ := Metric.mem_nhds_iff.mp hN_uv
  obtain ⟨N_v, hN_v, hv_N⟩ := hv.eventually.exists_mem
  obtain ⟨ρ_v, hρ_v_pos, hρ_v_sub⟩ := Metric.mem_nhds_iff.mp hN_v
  refine ⟨min ρ_uv ρ_v, lt_min hρ_uv_pos hρ_v_pos, ?_⟩
  intro r ⟨hr_pos, hr_lt⟩
  have hr_lt_uv : r < ρ_uv := lt_of_lt_of_le hr_lt (min_le_left _ _)
  have hr_lt_v : r < ρ_v := lt_of_lt_of_le hr_lt (min_le_right _ _)
  -- u = v on ball x r
  have hu_eq_v_ball : ∀ y ∈ ball x r, u y = (v y : WithBot ℝ) := fun y hy =>
    huv_N (hρ_uv_sub (Metric.ball_subset_ball hr_lt_uv.le hy))
  -- u x = v x
  have hux_eq : u x = (v x : WithBot ℝ) := huv_N (mem_of_mem_nhds hN_uv)
  -- v is harmonic at every point of closedBall x r
  have hv_harm : InnerProductSpace.HarmonicOnNhd v (closedBall x r) := fun y hy =>
    hv_N y (hρ_v_sub (Metric.closedBall_subset_ball hr_lt_v hy))
  -- Mean value property: ballAverage v x r = v x
  have hmean : ballAverage v x r = v x :=
    HarmonicOnNhd.ballAverage_eq_complex hr_pos hv_harm
  have hv_int : IntegrableOn v (ball x r) volume :=
    hv_harm.continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall x r) measurableSet_ball ball_subset_closedBall
      measure_ball_lt_top.ne
  -- Real integrals agree on the ball since u = v there
  have hint_eq : ∫ y in ball x r, (u y).unbotD 0 = ∫ y in ball x r, v y := by
    apply setIntegral_congr_ae measurableSet_ball (ae_of_all _ _)
    intro y hy
    rw [hu_eq_v_ball y hy]
    simp [WithBot.unbotD]
  have hu_int : IntegrableOn ((WithBot.unbotD 0) ∘ u) (ball x r) volume := by
    refine integrableOn_unbotD_of_eq_coe_ae hv_int ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hu_eq_v_ball y hy
  -- withBotIntegrals agree
  have h_u_bot : volume (ball x r ∩ {y | u y = ⊥}) = 0 := by
    have hempty : ball x r ∩ {y | u y = ⊥} = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hy_ball; rw [hu_eq_v_ball y hy_ball]; exact WithBot.coe_ne_bot
    simp [hempty, measure_empty]
  have hwbi_eq : withBotIntegral (volume.restrict (ball x r)) u =
      withBotIntegral (volume.restrict (ball x r)) (fun y => (v y : WithBot ℝ)) := by
    -- Both sides are the Bochner integral of `v`, since `u = v` on the ball.
    rw [withBotIntegral_eq_coe_of_ae_eq (f := v) ?_ hv_int,
      withBotIntegral_eq_coe_of_ae_eq (f := v) (ae_of_all _ fun _ => rfl) hv_int]
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy using hu_eq_v_ball y hy
  -- ballAverageWithBots agree
  have hball_avg_eq : ballAverageWithBot u x r =
      ballAverageWithBot (fun y => (v y : WithBot ℝ)) x r := by
    simp only [ballAverageWithBot, hwbi_eq]
  -- Conclude: u x = ballAverageWithBot u x r
  suffices heq : u x = ballAverageWithBot u x r from heq.le
  calc u x
      = (v x : WithBot ℝ) := hux_eq
    _ = ((ballAverage (F := ℝ) v x r : ℝ) : WithBot ℝ) := by exact_mod_cast hmean.symm
    _ = ballAverageWithBot (fun y => (v y : WithBot ℝ)) x r :=
      (ballAverageWithBot_coe v x r hv_int).symm
    _ = ballAverageWithBot u x r := hball_avg_eq.symm

/-- An upper semicontinuous `WithBot ℝ`-valued function on `ℂ` which is locally harmonic at every
finite point is subharmonic. -/
theorem subharmonicOn_of_upperSemicontinuousOn_of_harmonicAtWithBot_complex
    {u : ℂ → WithBot ℝ} {s : Set ℂ} (husc : UpperSemicontinuousOn u s)
    (hu : ∀ z ∈ s, u z ≠ ⊥ → HarmonicAtWithBot u z) : SubharmonicOn u s := by
  refine ⟨husc, fun c R h hclosed hcont hharm hbd => ?_⟩
  refine HasLocalSubMeanOn.le_of_le_on_sphere_of_harmonicOnNhd_complex (husc.mono hclosed) ?_
    hcont hharm hbd
  -- The sub-mean inequality holds at every point of the open ball, on balls inside it.
  intro y hy
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isOpen_ball y hy
  by_cases huy : u y = ⊥
  · exact ⟨ε, hε, hεsub, fun _ _ => huy ▸ bot_le⟩
  obtain ⟨ρ, hρ, hmean⟩ := exists_le_ballAverageWithBot_of_harmonicAtWithBot_complex
    (hu y (hclosed (ball_subset_closedBall hy)) huy)
  exact ⟨min ρ ε, lt_min hρ hε, (ball_subset_ball (min_le_right _ _)).trans hεsub,
    fun r hr => hmean r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩⟩

/-- A nonnegative constant multiple of a subharmonic function on `ℂ` is subharmonic. -/
theorem SubharmonicOn.const_mul_complex {p : ℝ} (hp : 0 ≤ p) (hu : SubharmonicOn u s) :
    SubharmonicOn (fun z => (p : WithBot ℝ) * u z) s := by
  constructor
  · exact hu.1.const_mul hp
  · intro x r h hclosed hcont hharm hbd y hy
    by_cases hp0 : p = 0
    · have hzero_harm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ => (0 : ℝ)) (ball x r) := by
        simp
      have hzero_cont : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (closedBall x r) := continuousOn_const
      have hbd_real : ∀ z ∈ sphere x r, (0 : ℝ) ≤ h z := by
        intro z hz
        exact WithBot.coe_le_coe.mp (by simpa [hp0] using hbd z hz)
      have hball : ∀ z ∈ ball x r, (0 : ℝ) ≤ h z :=
        harmonic_comparison_principle_on_ball_complex
          (u := fun _ : ℂ => (0 : ℝ)) (v := h) (x := x) (r := r)
          hzero_harm hharm hzero_cont hcont hbd_real
      exact by
        simpa [hp0] using WithBot.coe_le_coe.mpr (hball y hy)
    · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      let hscaled : ℂ → ℝ := fun z => p⁻¹ * h z
      have hscaled_cont : ContinuousOn hscaled (closedBall x r) := by
        simpa [hscaled] using hcont.const_mul p⁻¹
      have hscaled_harm : InnerProductSpace.HarmonicOnNhd hscaled (ball x r) := by
        have hscaled_eq : hscaled = p⁻¹ • h := by
          funext z
          simp [hscaled, smul_eq_mul]
        rw [hscaled_eq]
        exact hharm.const_smul (c := p⁻¹)
      have hbd_scaled : ∀ z ∈ sphere x r, u z ≤ (hscaled z : WithBot ℝ) := by
        intro z hz
        cases huz : u z with
        | bot => simp [hscaled]
        | coe a =>
          have hle : p * a ≤ h z := by
            exact WithBot.coe_le_coe.mp (by simpa [huz] using hbd z hz)
          have hle_scaled : a ≤ p⁻¹ * h z := by
            rw [inv_mul_eq_div]
            exact (le_div_iff₀' hp_pos).mpr hle
          exact WithBot.coe_le_coe.mpr hle_scaled
      have hy_scaled : u y ≤ (hscaled y : WithBot ℝ) :=
        hu.2 x r hscaled hclosed hscaled_cont hscaled_harm hbd_scaled y hy
      cases huy : u y with
      | bot =>
        have hp_ne : (p : WithBot ℝ) ≠ 0 := by exact_mod_cast hp0
        simp [huy, WithBot.mul_bot hp_ne]
      | coe a =>
        have hle_scaled : a ≤ p⁻¹ * h y := by
          exact WithBot.coe_le_coe.mp (by simpa [hscaled, huy] using hy_scaled)
        have hle : p * a ≤ h y := by
          rw [inv_mul_eq_div] at hle_scaled
          exact (le_div_iff₀' hp_pos).mp hle_scaled
        simpa [huy] using WithBot.coe_le_coe.mpr hle

/-! ## Logarithms and powers of the modulus of analytic functions -/

/-- Scalar-valued analytic functions have subharmonic logarithmic modulus. -/
theorem logNormBot_comp_analytic_subharmonicOn_scalar_complex {f : ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (hf : AnalyticOn ℂ f s) : SubharmonicOn (logNormBot ∘ f) s := by
  refine subharmonicOn_of_upperSemicontinuousOn_of_harmonicAtWithBot_complex
    (logNormBot_comp_analytic_upperSemicontinuousOn_banach hs hf) ?_
  intro z hz hfinite
  have hfz_ne : f z ≠ 0 := by
    intro hfz
    exact hfinite (by simp [logNormBot, hfz])
  have hfz_an : AnalyticAt ℂ f z := hf.analyticAt (hs.mem_nhds hz)
  let v : ℂ → ℝ := fun y => log ‖f y‖
  have hvz : InnerProductSpace.HarmonicAt v z :=
    hfz_an.harmonicAt_log_norm hfz_ne
  refine ⟨v, hvz, ?_⟩
  filter_upwards [hfz_an.continuousAt.eventually_ne hfz_ne] with y hy
  simp [logNormBot, v, hy]

/-- Vector-valued analytic functions have subharmonic logarithmic norm. -/
theorem logNormBot_comp_analytic_subharmonicOn_banach_complex [DecidableEq F] {f : ℂ → F}
    {s : Set ℂ} (hs : IsOpen s) (hf : AnalyticOn ℂ f s) : SubharmonicOn (logNormBot ∘ f) s := by
  constructor
  · exact logNormBot_comp_analytic_upperSemicontinuousOn_banach hs hf
  · intro c R h hclosed hcont hharm hbd w hw
    by_cases hfw : f w = 0
    · simp [logNormBot, hfw]
    · obtain ⟨ℓ, hℓ_norm, hℓw⟩ := exists_dual_vector'' ℂ (f w)
      let g : ℂ → ℂ := ℓ ∘ f
      have hg_analytic : AnalyticOn ℂ g s := ℓ.comp_analyticOn hf
      have hg_sub : SubharmonicOn (logNormBot.comp g) s :=
        logNormBot_comp_analytic_subharmonicOn_scalar_complex hs hg_analytic
      have hbd_g : ∀ z ∈ sphere c R, (logNormBot.comp g) z ≤ h z := by
        intro z hz
        have hlog_le : logNormBot (ℓ (f z)) ≤ logNormBot (f z) := by
          by_cases hℓz : ℓ (f z) = 0
          · simp [logNormBot, hℓz]
          · have hfz : f z ≠ 0 := by intro hfz; apply hℓz; simp [hfz]
            have hnorm_le : ‖ℓ (f z)‖ ≤ ‖f z‖ := by
              grw [ℓ.le_opNorm (f z), hℓ_norm]; simp
            simp [logNormBot, hℓz, hfz]
            exact Real.log_le_log (norm_pos_iff.mpr hℓz) hnorm_le
        exact hlog_le.trans (hbd z hz)
      have hg_eq : (logNormBot.comp g) w = (logNormBot.comp f) w := by
        have hℓfw_ne : ℓ (f w) ≠ 0 := by
          rw [hℓw]
          exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hfw)
        simp [Function.comp_def, g, logNormBot, hfw, hℓw]
      rw [← hg_eq]
      exact hg_sub.2 c R h hclosed hcont hharm hbd_g w hw

/-- For analytic `f` and `p > 0`, the function `‖f‖ ^ p` is subharmonic. -/
theorem norm_rpow_comp_analytic_subharmonicOn_banach_complex [DecidableEq F] {f : ℂ → F} {p : ℝ}
    {s : Set ℂ} (hs : IsOpen s) (hf : AnalyticOn ℂ f s) (hp : 0 < p) :
    SubharmonicOn (fun z => ((‖f z‖ ^ p : ℝ) : WithBot ℝ)) s := by
  simpa [Function.comp_def, exp_mul_logNorm_eq_norm_rpow hp] using
    ((logNormBot_comp_analytic_subharmonicOn_banach_complex hs hf).const_mul_complex
      hp.le).expBot_comp

/-- For analytic `f`, the function `log⁺ ‖f‖ = max (log ‖f‖) 0` is subharmonic. -/
theorem posLog_norm_comp_analytic_subharmonicOn_banach_complex {f : ℂ → F} {s : Set ℂ}
    [DecidableEq F] (hs : IsOpen s) (hf : AnalyticOn ℂ f s) :
    SubharmonicOn (fun z => (log⁺ ‖f z‖ : WithBot ℝ)) s := by
  have h0 : SubharmonicOn (fun _ : ℂ => ((0 : ℝ) : WithBot ℝ)) s :=
    harmonicOnNhd_subharmonicOn_complex _ s (InnerProductSpace.harmonicOnNhd_const 0)
  convert (logNormBot_comp_analytic_subharmonicOn_banach_complex hs hf).sup h0 using 1
  funext z
  by_cases hfz : f z = 0
  · simp [logNormBot, hfz]
  · simp [logNormBot, hfz, posLog_apply, max_comm]
