/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallRegularity

/-!
# Second derivatives of the mollified envelope

The mollifications of the envelope on the unit ball converge uniformly on smaller balls
(`BallProblem.mollEnvelope_close`), have uniformly bounded second derivatives
(`BallProblem.mollEnvelope_hess`), and are nearly plurisubharmonic relative to the background form
(`BallProblem.mollEnvelope_psd`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ}

namespace BallProblem

variable (P : BallProblem n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)

-- One eighth of the distance from `r` to `1`.
def radiusStep (r : ℝ) : ℝ := (1 - r) / 8

include hr1 in
theorem radiusStep_pos : 0 < radiusStep r := by unfold radiusStep; linarith

theorem radiusStep_sum : r + 8 * radiusStep r = 1 := by unfold radiusStep; ring

-- For `0 ≤ r < 1`, a smooth function on `ℂⁿ` which equals `1` on the closed ball of radius
-- `r + 5 * radiusStep r` and vanishes outside of the open ball of radius `r + 6 * radiusStep r`.
def ballCutoff : ContDiffBump (0 : En n) :=
  ⟨r + 5 * radiusStep r, r + 6 * radiusStep r, by have := radiusStep_pos hr1; positivity, by
    have := radiusStep_pos hr1; linarith⟩

-- The envelope multiplied by the cutoff function `ballCutoff`, as a function on `ℂⁿ`.
def cutEnvelope (z : En n) : ℝ := ballCutoff hr0 hr1 z * P.envelope z

private theorem ballCutoff_zero {z : En n} (hz : r + 6 * radiusStep r ≤ ‖z‖) :
    ballCutoff hr0 hr1 z = 0 :=
  (ballCutoff hr0 hr1).zero_of_le_dist (by simpa [ballCutoff] using hz)

private theorem ballCutoff_one {z : En n} (hz : ‖z‖ ≤ r + 5 * radiusStep r) :
    ballCutoff hr0 hr1 z = 1 :=
  (ballCutoff hr0 hr1).one_of_mem_closedBall (by simpa [ballCutoff] using hz)

theorem cutEnvelope_eq {z : En n} (hz : ‖z‖ ≤ r + 5 * radiusStep r) :
    P.cutEnvelope hr0 hr1 z = P.envelope z := by
  rw [cutEnvelope, ballCutoff_one hr0 hr1 hz, one_mul]

private theorem cut_cont {f : En n → ℝ}
    (hf : ContinuousOn f (Metric.ball 0 (r + 7 * radiusStep r))) :
    Continuous fun z ↦ ballCutoff hr0 hr1 z * f z := by
  have hs := radiusStep_pos hr1
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : ‖z‖ < r + 7 * radiusStep r
  · exact (ballCutoff hr0 hr1).continuous.continuousAt.mul
      (hf.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa using hz)))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have : {y : En n | r + 6 * radiusStep r < ‖y‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (by
        change r + 6 * radiusStep r < ‖z‖; linarith)
    filter_upwards [this] with y hy
    rw [ballCutoff_zero hr0 hr1 (le_of_lt hy), zero_mul]

private theorem cut_supp (f : En n → ℝ) : HasCompactSupport fun z ↦ ballCutoff hr0 hr1 z * f z := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : En n) (r + 6 * radiusStep r)) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hz (by simp only; rw [ballCutoff_zero hr0 hr1 (not_le.mp h).le, zero_mul])

theorem cutEnvelope_cont : Continuous (P.cutEnvelope hr0 hr1) := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  obtain ⟨L, hL⟩ := P.envelope_lip (r₀ := r + 7 * radiusStep r) (by positivity) (by linarith)
  exact cut_cont hr0 hr1 (hL.continuousOn.mono Metric.ball_subset_closedBall)

private theorem cutEnvelope_supp : HasCompactSupport (P.cutEnvelope hr0 hr1) :=
    cut_supp hr0 hr1 P.envelope

-- The average of the cut off envelope against the mollifier of radius `ρ`.
def mollEnvelope (ρ : ℝ) (hρ : 0 < ρ) : En n → ℝ :=
    mollify (mollifier n ρ hρ) (P.cutEnvelope hr0 hr1)

theorem mollEnvelope_contDiff {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ ∞ (P.mollEnvelope hr0 hr1 ρ hρ) :=
  mollify_contDiff (mollifier_contDiff hρ) (mollifier_compact hρ) (P.cutEnvelope_cont hr0 hr1)

theorem mollEnvelope_close :
    ∃ L, 0 ≤ L ∧ ∀ ρ (hρ : 0 < ρ), ρ ≤ radiusStep r → ∀ x : En n, ‖x‖ ≤ r + 4 * radiusStep r →
      |P.mollEnvelope hr0 hr1 ρ hρ x - P.envelope x| ≤ L * ρ := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  obtain ⟨L, hL⟩ := P.envelope_lip (r₀ := r + 5 * radiusStep r) (by positivity) (by linarith)
  refine ⟨L, L.2, fun ρ hρ hρ1 x hx ↦ ?_⟩
  have hk := mollifier_integral (n := n) hρ
  have hpc : Continuous (mollifier n ρ hρ) := (mollifier_contDiff hρ).continuous
  have hi : ∀ g : En n → ℝ, Continuous g → Integrable fun q ↦ mollifier n ρ hρ q * g q := fun g hg ↦
    mollify_integrable hpc (mollifier_compact hρ) hg
  have hW : Continuous fun q ↦ P.cutEnvelope hr0 hr1 (x - q) :=
    (P.cutEnvelope_cont hr0 hr1).comp (by fun_prop)
  have e : P.mollEnvelope hr0 hr1 ρ hρ x - P.envelope x =
      ∫ q, mollifier n ρ hρ q * (P.cutEnvelope hr0 hr1 (x - q) - P.envelope x) := by
    have h1 : ∀ q, mollifier n ρ hρ q * (P.cutEnvelope hr0 hr1 (x - q) - P.envelope x) =
        mollifier n ρ hρ q * P.cutEnvelope hr0 hr1 (x - q) - mollifier n ρ hρ q * P.envelope x :=
          fun q ↦ mul_sub _ _ _
    rw [integral_congr_ae (Eventually.of_forall h1), integral_sub (hi _ hW)
      (hi _ continuous_const), integral_mul_const, hk, one_mul]
    rfl
  rw [e]
  have h2 : ∀ q, ‖mollifier n ρ hρ q * (P.cutEnvelope hr0 hr1 (x - q) - P.envelope x)‖ ≤
      mollifier n ρ hρ q * (L * ρ) := fun q ↦ by
    rw [norm_mul, Real.norm_of_nonneg (mollifier_nonneg hρ q)]
    by_cases hq : mollifier n ρ hρ q = 0
    · rw [hq]; simp
    have hq1 : ‖q‖ ≤ ρ := by
      by_contra h; exact hq (mollifier_zero hρ (not_le.mp h))
    have hxq : ‖x - q‖ ≤ r + 5 * radiusStep r := (norm_sub_le _ _).trans (by linarith)
    refine mul_le_mul_of_nonneg_left ?_ (mollifier_nonneg hρ q)
    rw [P.cutEnvelope_eq hr0 hr1 hxq]
    have h3 := hL.dist_le_mul (x - q) (by simpa using hxq) x (by
      have : ‖x‖ ≤ r + 5 * radiusStep r := by linarith
      simpa using this)
    rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hq1 L.2)
  have h4 := norm_integral_le_of_norm_le (hi _ continuous_const) (Eventually.of_forall h2)
  rw [integral_mul_const, hk, one_mul] at h4
  exact h4

private theorem mollEnvelope_upper :
    ∃ C, 0 ≤ C ∧ ∀ ρ (hρ : 0 < ρ), ρ ≤ radiusStep r / 2 → ∀ x : En n,
      ‖x‖ ≤ r + 4 * radiusStep r → ∀ u,
      secondDeriv (P.mollEnvelope hr0 hr1 ρ hρ) x u ≤ C * ‖u‖ ^ 2 := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  obtain ⟨C, t₁, hC, ht₁, -, h⟩ := P.envelope_regular (r₀ := r + 5 * radiusStep r) (by positivity)
    (by linarith)
  refine ⟨C, hC, fun ρ hρ hρ1 x hx u ↦ ?_⟩
  refine secondDeriv_le_of_diff (((P.mollEnvelope_contDiff hr0 hr1 hρ).of_le (by simp)).contDiffAt)
    ?_
  have hsm : ∀ᶠ s : ℝ in 𝓝 0, ‖s • u‖ < min t₁ (radiusStep r / 2) := by
    have hc : ContinuousAt (fun s : ℝ ↦ ‖s • u‖) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simp [ht₁, hs]))
  filter_upwards [hsm] with s hsu
  have hsu1 : ‖s • u‖ ≤ t₁ := hsu.le.trans (min_le_left _ _)
  have hsu2 : ‖s • u‖ ≤ radiusStep r / 2 := hsu.le.trans (min_le_right _ _)
  have hk := mollifier_integral (n := n) hρ
  have hpc : Continuous (mollifier n ρ hρ) := (mollifier_contDiff hρ).continuous
  have hi : ∀ g : En n → ℝ, Continuous g → Integrable fun q ↦ mollifier n ρ hρ q * g q := fun g hg ↦
    mollify_integrable hpc (mollifier_compact hρ) hg
  have hW : ∀ y : En n, Continuous fun q ↦ P.cutEnvelope hr0 hr1 (y - q) := fun y ↦
    (P.cutEnvelope_cont hr0 hr1).comp (by fun_prop)
  have e : P.mollEnvelope hr0 hr1 ρ hρ (x + s • u) + P.mollEnvelope hr0 hr1 ρ hρ (x - s • u) -
      2 * P.mollEnvelope hr0 hr1 ρ hρ x =
        ∫ q, mollifier n ρ hρ q * (P.cutEnvelope hr0 hr1 (x + s • u - q) +
        P.cutEnvelope hr0 hr1 (x - s • u - q) - 2 * P.cutEnvelope hr0 hr1 (x - q)) := by
    have h1 : ∀ q, mollifier n ρ hρ q * (P.cutEnvelope hr0 hr1 (x + s • u - q) +
        P.cutEnvelope hr0 hr1 (x - s • u - q) - 2 * P.cutEnvelope hr0 hr1 (x - q)) =
        (mollifier n ρ hρ q * P.cutEnvelope hr0 hr1 (x + s • u - q) +
          mollifier n ρ hρ q * P.cutEnvelope hr0 hr1 (x - s • u - q)) -
          2 * (mollifier n ρ hρ q * P.cutEnvelope hr0 hr1 (x - q)) := fun q ↦ by ring
    have i1 := hi _ (hW (x + s • u))
    have i2 := hi _ (hW (x - s • u))
    have i3 := (hi _ (hW x)).const_mul 2
    have i12 : Integrable fun q ↦ mollifier n ρ hρ q * P.cutEnvelope hr0 hr1 (x + s • u - q) +
      mollifier n ρ hρ q * P.cutEnvelope hr0 hr1 (x - s • u - q) := i1.add i2
    rw [integral_congr_ae (Eventually.of_forall h1), integral_sub i12 i3, integral_add i1 i2,
      integral_const_mul]
    rfl
  rw [e]
  have e2 : C * ‖u‖ ^ 2 * s ^ 2 = ∫ q, mollifier n ρ hρ q * (C * ‖u‖ ^ 2 * s ^ 2) := by
    rw [integral_mul_const, hk, one_mul]
  rw [e2]
  refine integral_mono (hi _ (((hW _).add (hW _)).sub (continuous_const.mul (hW _))))
    (hi _ continuous_const) fun q ↦ ?_
  simp only
  by_cases hq : mollifier n ρ hρ q = 0
  · rw [hq]; simp
  have hq1 : ‖q‖ ≤ ρ := by
    by_contra h; exact hq (mollifier_zero hρ (not_le.mp h))
  refine mul_le_mul_of_nonneg_left ?_ (mollifier_nonneg hρ q)
  have hb : ‖x - q‖ ≤ r + 9 / 2 * radiusStep r := (norm_sub_le _ _).trans (by linarith)
  have e3 : x + s • u - q = (x - q) + s • u := by abel
  have e4 : x - s • u - q = (x - q) - s • u := by abel
  rw [e3, e4, P.cutEnvelope_eq hr0 hr1 (z := x - q) (by linarith),
    P.cutEnvelope_eq hr0 hr1 (z := (x - q) + s • u) ((norm_add_le _ _).trans (by linarith)),
    P.cutEnvelope_eq hr0 hr1 (z := (x - q) - s • u) ((norm_sub_le _ _).trans (by linarith))]
  have h5 := (h (x - q) (s • u) (by linarith) hsu1).2
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h5
  linarith

private theorem mollEnvelope_levi {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ radiusStep r / 2) {x : En n}
    (hx : ‖x‖ ≤ r + 4 * radiusStep r)
    (u : En n) : -(∫ q, mollifier n ρ hρ q * P.X (x - q) ![u, I • u]) ≤
      secondDeriv (P.mollEnvelope hr0 hr1 ρ hρ) x u + secondDeriv (P.mollEnvelope hr0 hr1 ρ hρ) x
        (I • u) := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  set p := mollifier n ρ hρ with hp
  have hps : ContDiff ℝ ∞ p := mollifier_contDiff hρ
  have hpc : HasCompactSupport p := mollifier_compact hρ
  have hq1 : ∀ q, q ∈ tsupport p → ‖q‖ ≤ ρ := fun q hq ↦ by simpa using mollifier_tsupport hρ hq
  have cd : ∀ w : En n, Continuous fun y ↦ secondDeriv p y w := fun w ↦ by
    have h3 : Continuous (fderiv ℝ (fderiv ℝ p)) :=
      ((hps.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1)
        (by norm_num)).continuous_fderiv (by norm_num)
    exact (h3.clm_apply continuous_const).clm_apply continuous_const
  let N : En n → ℝ := fun w ↦ ∫ q, ballCutoff hr0 hr1 q * |secondDeriv p (x - q) w|
  have hN0 : ∀ w, 0 ≤ N w := fun w ↦ integral_nonneg fun q ↦
    mul_nonneg (ballCutoff hr0 hr1).nonneg (abs_nonneg _)
  have hNi : ∀ w, Integrable fun q ↦ ballCutoff hr0 hr1 q * |secondDeriv p (x - q) w| := fun w ↦ by
    have hc : Continuous fun q ↦ |secondDeriv p (x - q) w| := ((cd w).comp (by fun_prop)).abs
    exact ((ballCutoff hr0 hr1).continuous.mul hc).integrable_of_hasCompactSupport
      (cut_supp hr0 hr1 _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε' := ε / (N u + N (I • u) + 1) with hε'
  have hden : 0 < N u + N (I • u) + 1 := by have := hN0 u; have := hN0 (I • u); linarith
  have hε0 : 0 < ε' := by positivity
  obtain ⟨h, hh, hhe⟩ := P.envelope_approx_fam (r₀ := r + 6 * radiusStep r) (by positivity)
    (by linarith) hε0
  let F : En n → ℝ := fun z ↦ ballCutoff hr0 hr1 z * h z
  have hFs : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < 1
    · exact (ballCutoff hr0 hr1).contDiffAt.mul (hh.2.1 z (by simpa using hz)).1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : {y : En n | r + 6 * radiusStep r < ‖y‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by
          change r + 6 * radiusStep r < ‖z‖; linarith)
      filter_upwards [this] with y hy
      simp only [F]
      rw [ballCutoff_zero hr0 hr1 (le_of_lt hy), zero_mul]
  have hF2 : ContDiff ℝ 2 F := hFs.of_le (by simp)
  have hFc : HasCompactSupport F := cut_supp hr0 hr1 h
  have hWF : ∀ q, |P.cutEnvelope hr0 hr1 q - F q| ≤ ε' * ballCutoff hr0 hr1 q := fun q ↦ by
    have e : P.cutEnvelope hr0 hr1 q - F q = ballCutoff hr0 hr1 q * (P.envelope q - h q) := by
      simp only [cutEnvelope, F]; ring
    rw [e]
    by_cases hq : ‖q‖ ≤ r + 6 * radiusStep r
    · have a1 := hhe q (by simpa using hq)
      have a2 := P.le_envelope hh (z := q) (by
        have : ‖q‖ ≤ 1 := by linarith
        simpa using this)
      rw [abs_mul, abs_of_nonneg (ballCutoff hr0 hr1).nonneg, abs_of_nonneg (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (ballCutoff hr0 hr1).nonneg
    · rw [ballCutoff_zero hr0 hr1 (not_le.mp hq).le]; simp
  have hdiff : ∀ w, secondDeriv (mollify p F) x w - ε' * N w ≤
    secondDeriv (P.mollEnvelope hr0 hr1 ρ hρ) x w := fun w ↦ by
    have e1 : secondDeriv (P.mollEnvelope hr0 hr1 ρ hρ) x w =
      mollify (P.cutEnvelope hr0 hr1) (fun y ↦ secondDeriv p y w) x :=
      secondDeriv_mollify_left hps hpc (P.cutEnvelope_cont hr0 hr1) (P.cutEnvelope_supp hr0 hr1) x w
    have e2 : secondDeriv (mollify p F) x w = mollify F (fun y ↦ secondDeriv p y w) x :=
      secondDeriv_mollify_left hps hpc hFs.continuous hFc x w
    have hcw : Continuous fun q ↦ secondDeriv p (x - q) w := (cd w).comp (by fun_prop)
    have i1 : Integrable fun q ↦ P.cutEnvelope hr0 hr1 q * secondDeriv p (x - q) w :=
      ((P.cutEnvelope_cont hr0 hr1).mul hcw).integrable_of_hasCompactSupport
        (P.cutEnvelope_supp hr0 hr1).mul_right
    have i2 : Integrable fun q ↦ F q * secondDeriv p (x - q) w :=
      (hFs.continuous.mul hcw).integrable_of_hasCompactSupport hFc.mul_right
    rw [e1, e2, mollify, mollify]
    have e3 : ε' * N w = ∫ q, ε' * (ballCutoff hr0 hr1 q * |secondDeriv p (x - q) w|) :=
      (integral_const_mul _ _).symm
    rw [e3, ← integral_sub i2 ((hNi w).const_mul _)]
    refine integral_mono (i2.sub ((hNi w).const_mul _)) i1 fun q ↦ ?_
    simp only
    have a1 := hWF q
    have a2 : |(P.cutEnvelope hr0 hr1 q - F q) * secondDeriv p (x - q) w| ≤
        ε' * ballCutoff hr0 hr1 q * |secondDeriv p (x - q) w| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
    have a3 := (abs_le.mp a2).1
    have a4 : (P.cutEnvelope hr0 hr1 q - F q) * secondDeriv p (x - q) w =
      P.cutEnvelope hr0 hr1 q * secondDeriv p (x - q) w - F q * secondDeriv p (x - q) w := by ring
    rw [a4] at a3
    linarith
  have hlow : -(∫ q, p q * P.X (x - q) ![u, I • u]) ≤
      secondDeriv (mollify p F) x u + secondDeriv (mollify p F) x (I • u) := by
    have cF : ∀ w : En n, Continuous fun y ↦ secondDeriv F y w := fun w ↦ by
      have h3 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
        (hF2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
      exact (h3.clm_apply continuous_const).clm_apply continuous_const
    have i1 : ∀ w : En n, Integrable fun q ↦ p q * secondDeriv F (x - q) w := fun w ↦
      mollify_integrable hps.continuous hpc ((cF w).comp (by fun_prop))
    rw [secondDeriv_mollify hps hpc hF2, secondDeriv_mollify hps hpc hF2, mollify, mollify,
      ← integral_add (i1 _) (i1 _),
      ← integral_neg]
    have hXc : ContinuousOn (fun q ↦ P.X (x - q) ![u, I • u]) (tsupport p) := by
      intro q hq
      have hxq : x - q ∈ Metric.closedBall (0 : En n) 1 := by
        have := hq1 q hq
        have : ‖x - q‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
        simpa using this
      have c1 : ContinuousAt (fun q ↦ P.X (x - q)) q :=
        ContinuousAt.comp (g := P.X) (f := fun q ↦ x - q) (P.X_smooth _ hxq).continuousAt
          (by fun_prop)
      exact ((continuous_eval_const _).continuousAt.comp c1).continuousWithinAt
    refine integral_mono (integrable_kernel_smul (G := ℝ) hps.continuous hpc hXc).neg
      ((i1 _).add (i1 _)) fun q ↦ ?_
    simp only
    by_cases hq : p q = 0
    · rw [hq]; simp
    have hq2 := hq1 q (subset_tsupport _ hq)
    have hxq : ‖x - q‖ < r + 5 * radiusStep r := (norm_sub_le _ _).trans_lt (by linarith)
    have hxq1 : ‖x - q‖ < 1 := by linarith
    have hev : F =ᶠ[𝓝 (x - q)] h := by
      have : {y : En n | ‖y‖ < r + 5 * radiusStep r} ∈ 𝓝 (x - q) :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hxq
      filter_upwards [this] with y hy
      simp only [F]
      rw [ballCutoff_one hr0 hr1 (le_of_lt hy), one_mul]
    obtain ⟨a1, a2⟩ := hh.2.1 (x - q) (by simpa using hxq1)
    have a3 := a2.1.2 u
    rw [ContinuousAlternatingMap.add_apply, ddcEuclid_quad (a1.of_le (by simp))] at a3
    rw [secondDeriv_congr hev, secondDeriv_congr hev]
    have a4 := mul_le_mul_of_nonneg_left a3 (mollifier_nonneg hρ q)
    have a5 : mollifier n ρ hρ q = p q := rfl
    rw [a5] at a4
    linarith
  have b1 := hdiff u
  have b2 := hdiff (I • u)
  have b3 : ε' * N u + ε' * N (I • u) ≤ ε := by
    rw [← mul_add, hε', div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith
  linarith

theorem mollEnvelope_psd {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀, 0 < ρ₀ ∧ ∀ ρ (hρ : 0 < ρ), ρ < ρ₀ → ∀ x : En n, ‖x‖ ≤ r + 4 * radiusStep r →
      Psd (P.X x + ddcEuclid (P.mollEnvelope hr0 hr1 ρ hρ) x + ε • stdForm n) := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  have hXc : ContinuousOn P.X (Metric.closedBall (0 : En n) 1) := fun z hz ↦
    (P.X_smooth z hz).continuousAt.continuousWithinAt
  obtain ⟨ρ₁, hρ₁, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : En n) 1).uniformContinuousOn_of_continuous hXc) ε hε
  refine ⟨min ρ₁ (radiusStep r / 2), by positivity, fun ρ hρ hρ1 x hx ↦ ?_⟩
  have hρ2 : ρ < ρ₁ := hρ1.trans_le (min_le_left _ _)
  have hρ3 : ρ ≤ radiusStep r / 2 := hρ1.le.trans (min_le_right _ _)
  have hx1 : x ∈ Metric.closedBall (0 : En n) 1 := by
    have : ‖x‖ ≤ 1 := by linarith
    simpa using this
  have cg : ContDiffAt ℝ 2 (P.mollEnvelope hr0 hr1 ρ hρ) x :=
    ((P.mollEnvelope_contDiff hr0 hr1 hρ).of_le (by simp)).contDiffAt
  refine ⟨((P.X_type x hx1).add (ddcEuclid_oneOne cg)).add (stdForm_oneOne.smul _), fun u ↦ ?_⟩
  have h1 := P.mollEnvelope_levi hr0 hr1 hρ hρ3 hx u
  have h2 : (P.X x + ddcEuclid (P.mollEnvelope hr0 hr1 ρ hρ) x + ε • stdForm n) ![u, I • u] =
      P.X x ![u, I • u] + ddcEuclid (P.mollEnvelope hr0 hr1 ρ hρ) x ![u, I • u] +
        ε * stdForm n ![u, I • u] := rfl
  rw [h2, ddcEuclid_quad cg, stdForm_quad]
  have hk := mollifier_integral (n := n) hρ
  have hpc : Continuous (mollifier n ρ hρ) := (mollifier_contDiff hρ).continuous
  have hXq : ContinuousOn (fun q ↦ P.X (x - q) ![u, I • u]) (tsupport (mollifier n ρ hρ)) := by
    intro q hq
    have hq1 : ‖q‖ ≤ ρ := by simpa using mollifier_tsupport hρ hq
    have hxq : x - q ∈ Metric.closedBall (0 : En n) 1 := by
      have : ‖x - q‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
      simpa using this
    have c1 : ContinuousAt (fun q ↦ P.X (x - q)) q :=
      ContinuousAt.comp (g := P.X) (f := fun q ↦ x - q) (P.X_smooth _ hxq).continuousAt
        (by fun_prop)
    exact ((continuous_eval_const _).continuousAt.comp c1).continuousWithinAt
  have h3 : ∫ q, mollifier n ρ hρ q * P.X (x - q) ![u, I • u] ≤
      ∫ q, mollifier n ρ hρ q * (P.X x ![u, I • u] + ε * ‖u‖ ^ 2) := by
    refine integral_mono (integrable_kernel_smul (G := ℝ) hpc (mollifier_compact hρ) hXq)
      (mollify_integrable hpc (mollifier_compact hρ) continuous_const) fun q ↦ ?_
    simp only
    by_cases hq : mollifier n ρ hρ q = 0
    · rw [hq]; simp
    have hq1 : ‖q‖ ≤ ρ := by
      by_contra h; exact hq (mollifier_zero hρ (not_le.mp h))
    have hxq : x - q ∈ Metric.closedBall (0 : En n) 1 := by
      have : ‖x - q‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
      simpa using this
    refine mul_le_mul_of_nonneg_left ?_ (mollifier_nonneg hρ q)
    have h4 := hu (x - q) hxq x hx1 (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
    rw [dist_eq_norm] at h4
    have h5 := (le_abs_self _).trans (abs_two_apply_I_le (P.X (x - q) - P.X x) u)
    rw [ContinuousAlternatingMap.sub_apply] at h5
    have h6 := mul_le_mul_of_nonneg_right h4.le (sq_nonneg ‖u‖)
    linarith
  rw [integral_mul_const, hk, one_mul] at h3
  linarith

theorem mollEnvelope_hess : ∃ K ρ₀, 0 ≤ K ∧ 0 < ρ₀ ∧ ∀ ρ (hρ : 0 < ρ), ρ < ρ₀ → ∀ x : En n,
    ‖x‖ ≤ r + 4 * radiusStep r → ‖fderiv ℝ (fderiv ℝ (P.mollEnvelope hr0 hr1 ρ hρ)) x‖ ≤ K := by
  have hs := radiusStep_pos hr1
  have h8 := radiusStep_sum (r := r)
  obtain ⟨C, hC, hup⟩ := P.mollEnvelope_upper hr0 hr1
  obtain ⟨ρ₁, hρ₁, hlow⟩ := P.mollEnvelope_psd hr0 hr1 one_pos
  have hXc : ContinuousOn P.X (Metric.closedBall (0 : En n) 1) := fun z hz ↦
    (P.X_smooth z hz).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : En n) 1).exists_bound_of_continuousOn hXc
  refine ⟨C + |B| + 1, min ρ₁ (radiusStep r / 2), by positivity, by positivity, fun ρ hρ hρ1 x hx ↦
    ?_⟩
  have hρ2 : ρ < ρ₁ := hρ1.trans_le (min_le_left _ _)
  have hρ3 : ρ ≤ radiusStep r / 2 := hρ1.le.trans (min_le_right _ _)
  have cg : ContDiffAt ℝ 2 (P.mollEnvelope hr0 hr1 ρ hρ) x :=
    ((P.mollEnvelope_contDiff hr0 hr1 hρ).of_le (by simp)).contDiffAt
  refine norm_bilin_le (cg.isSymmSndFDerivAt (by simp)).eq (by positivity) fun u ↦ ?_
  have h1 := hup ρ hρ hρ3 x hx u
  have h2 := hup ρ hρ hρ3 x hx (I • u)
  have h3 := (hlow ρ hρ hρ2 x hx).2 u
  have e : (P.X x + ddcEuclid (P.mollEnvelope hr0 hr1 ρ hρ) x + (1 : ℝ) • stdForm n) ![u, I • u] =
      P.X x ![u, I • u] + ddcEuclid (P.mollEnvelope hr0 hr1 ρ hρ) x ![u, I • u] +
        1 * stdForm n ![u, I • u] := rfl
  rw [e, ddcEuclid_quad cg, stdForm_quad] at h3
  rw [norm_I_smul] at h2
  have hx1 : x ∈ Metric.closedBall (0 : En n) 1 := by
    have : ‖x‖ ≤ 1 := by linarith
    simpa using this
  have h4 := (le_abs_self _).trans (abs_two_apply_I_le (P.X x) u)
  have h5 := mul_le_mul_of_nonneg_right ((hB x hx1).trans (le_abs_self B)) (sq_nonneg ‖u‖)
  have h6 : 0 ≤ |B| * ‖u‖ ^ 2 := by positivity
  change |secondDeriv (P.mollEnvelope hr0 hr1 ρ hρ) x u| ≤ _
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖u‖]

end BallProblem

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
