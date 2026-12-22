/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalWalk

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalWalk`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalWalk

open MathlibExt.Probability.Martingale.BurkholderConformal

/-- The stopped conformal walk at `p = 3` with the extremal transform constant `|κ|² = 4/3`
throughout: after `N` steps of size `h` with `N h² = T`, the average of `U_η` over the walk
stopped at the exit of the ball of radius `10` is at most `U_η(z₀) + ε T/2`. -/
example (η : ℝ) (hη : η ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (z₀ : ℂ × ℂ) (h : ℝ), |h| ≤ δ →
      (∀ σ, ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ 10 ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ 10 ∧ ‖S.κ σ‖ ^ 2 = 4 / 3) →
      ∀ (N : ℕ) (T : ℝ), N * h ^ 2 = T →
        pathAvg N (fun σ => smoothU 3 η (S.stopped h 10 z₀ σ).1.1 (S.stopped h 10 z₀ σ).1.2) ≤
          smoothU 3 η z₀.1 z₀.2 + ε * T / 2 := by
  obtain ⟨δ, hδ, H⟩ := pathAvg_stopped_le_time (p := 3) (by norm_num) hη 10 hε
  refine ⟨δ, hδ, fun S z₀ h hh hA => H S z₀ h hh fun σ _ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hA σ
  exact ⟨h1, h2, by rw [h3]; norm_num⟩

/-- `pathAvg 2` is the plain average over the 16 histories of length 2. -/
example (f : List (Fin 4) → ℝ) :
    pathAvg 2 f = (∑ i : Fin 4, ∑ j : Fin 4, f [j, i]) / 16 := by
  simp only [pathAvg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A scheme with zero amplitudes never moves. -/
example (h : ℝ) (z₀ : ℂ × ℂ) (σ : List (Fin 4)) :
    (ConfScheme.mk 0 0 0 0).pos h z₀ σ = z₀ := by
  induction σ with
  | nil => rfl
  | cons j σ ih => simp [ConfScheme.pos, ConfScheme.step, ih, stepH, stepK]

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_mono

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_add_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_add_const

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_const

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.stopped_inBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.stopped_inBall

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.alive_of_alive_cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.alive_of_alive_cons

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.stopped_fst_of_alive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.ConfScheme.stopped_fst_of_alive

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_stopped_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_stopped_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_stopped_le_time' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_stopped_le_time

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_bjΦ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_bjΦ_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_smoothU_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_smoothU_le

end MathlibExtTest.BurkholderConformalWalk
