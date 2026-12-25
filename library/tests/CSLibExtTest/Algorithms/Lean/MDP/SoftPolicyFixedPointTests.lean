/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.SoftPolicyFixedPoint
import Mathlib.Tactic.FinCases

/-!
# Tests for fixed points of approximate policy iteration with soft policies

Two states and two actions, with discount `1/2`. In the first state, "stay" earns `1` and stays,
and "move" earns `0` and goes to the second state; in the second state, both actions earn `-1`
and go back to the first state. One feature: `1` for staying, `2` for moving, `1` in the second
state. States and actions are booleans: `true` is the first state and the action "stay".

* Greedy policies cycle: the temporal-difference weight of "always stay" is `2`, for which moving
  looks better, and that of "always move" is `-1/3`, for which staying looks better.
* With the soft policies that stay with probability `max (1/4) (min (3/4) (1/2 - w))` in the
  first state and are uniform in the second, the reference policy uniform everywhere has a cube
  with positive entries, so the first theorem applies. The stationary laws and the
  temporal-difference weights are computed for every probability of staying: the fixed point is
  `w = 0`, and the iteration also has the cycle `-4/19 ↦ 32/93 ↦ -4/19`, so existence does not
  give convergence.
* The policies that stay with probability `max (1/4) (min (3/4) (1/2 + Q(1, stay) - Q(1, move)))`
  in the first state are Lipschitz in the action values with constant `4`; with the identity as
  the averaging matrix and the discount `1/10`, the constant of the second theorem is at most
  `40/81`, so the fixed point is unique and the iteration converges to it.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.SoftPolicyFixedPoint

open Convexity Finset Matrix
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.SoftPolicyFixedPoint

/-- The Markov decision process of the tests. -/
noncomputable def M : MDP Bool Bool ℝ where
  reward s a := if s then (if a then 1 else 0) else -1
  prob s a y := if s then (if a then (if y then 1 else 0) else (if y then 0 else 1))
    else (if y then 1 else 0)

theorem M_reward (s a : Bool) : M.reward s a = if s then (if a then 1 else 0) else -1 := rfl

theorem M_stochastic : M.Stochastic := by
  refine ⟨fun s a y => ?_, fun s a => ?_⟩
  · cases s <;> cases a <;> cases y <;> simp [M]
  · cases s <;> cases a <;> simp [M]

/-- The policy that stays with probability `p` in the first state and is uniform in the second. -/
noncomputable def pol (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StochasticPolicy Bool Bool :=
  fun s =>
    { weights := Finsupp.equivFunOnFinite.symm
        fun a => if s then (if a then p else 1 - p) else 1 / 2
      nonneg := fun a => by
        change (0 : ℝ) ≤ if s then (if a then p else 1 - p) else 1 / 2
        split_ifs <;> linarith
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change (∑ a : Bool, if s then (if a then p else 1 - p) else 1 / 2) = 1
        cases s <;> simp }

theorem pol_prob (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s a : Bool) :
    (pol p hp0 hp1).prob s a = if s then (if a then p else 1 - p) else 1 / 2 := rfl

-- The matrix of state-action pairs of these policies, applied to an action-value function.
theorem kernel_mulVec (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Bool × Bool → ℝ) :
    stateActionKernel M (pol p hp0 hp1) *ᵥ Q = fun i =>
      if i.1 then (if i.2 then p * Q (true, true) + (1 - p) * Q (true, false)
        else (Q (false, true) + Q (false, false)) / 2)
      else p * Q (true, true) + (1 - p) * Q (true, false) := by
  funext i
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp [(stateActionKernel_mulVec_apply _ _ _ _ _).1, M, pol_prob]
  ring

/-- The feature: `1` for staying, `2` for moving, `1` in the second state. -/
def Φ : Matrix (Bool × Bool) (Fin 1) ℝ := fun i _ => if i.1 then (if i.2 then 1 else 2) else 1

theorem Φ_injective : Function.Injective Φ.mulVec := by
  intro u v h
  have h1 := congrFun h (false, true)
  funext j
  fin_cases j
  simpa [Φ, mulVec, dotProduct] using h1

/-- The policy that always stays in the first state. -/
noncomputable abbrev stay : StochasticPolicy Bool Bool := pol 1 (by norm_num) le_rfl

/-- The policy that always moves in the first state. -/
noncomputable abbrev move : StochasticPolicy Bool Bool := pol 0 le_rfl (by norm_num)

/-- The stationary law of staying: everything on the pair (first state, stay). -/
noncomputable def dStay : Bool × Bool → ℝ := fun i => if i = (true, true) then 1 else 0

/-- The stationary law of moving: `1/2` on (first state, move), `1/4` on each pair of the second
state. -/
noncomputable def dMove : Bool × Bool → ℝ :=
  fun i => if i.1 then (if i.2 then 0 else 1 / 2) else 1 / 4

/-! ### Greedy policies cycle -/

-- The law of staying is stationary, and the only temporal-difference weight is `2`.
example : dStay ᵥ* stateActionKernel M stay = dStay ∧
    ∀ u : Fin 1 → ℝ,
      Φᵀ *ᵥ (diagonal dStay *ᵥ (Φ *ᵥ u - stochQBellman M (1 / 2) stay (Φ *ᵥ u))) = 0 ↔
        u = fun _ => 2 := by
  refine ⟨?_, fun u => ?_⟩
  · funext j
    rcases j with ⟨_ | _, _ | _⟩ <;>
      simp [vecMul, dotProduct, Fintype.sum_prod_type, stateActionKernel, dStay, M, pol_prob]
  · constructor
    · intro h
      have h0 := congrFun h 0
      simp only [stochQBellman, kernel_mulVec] at h0
      simp [mulVec, dotProduct, Φ, dStay, M_reward, diagonal] at h0
      funext j
      fin_cases j
      simp
      linarith
    · rintro rfl
      funext j
      fin_cases j
      simp only [stochQBellman, kernel_mulVec]
      simp [mulVec, dotProduct, Φ, dStay, M_reward, diagonal]
      norm_num

-- The law of moving is stationary, and the only temporal-difference weight is `-1/3`.
example : dMove ᵥ* stateActionKernel M move = dMove ∧
    ∀ u : Fin 1 → ℝ,
      Φᵀ *ᵥ (diagonal dMove *ᵥ (Φ *ᵥ u - stochQBellman M (1 / 2) move (Φ *ᵥ u))) = 0 ↔
        u = fun _ => -1 / 3 := by
  refine ⟨?_, fun u => ?_⟩
  · funext j
    rcases j with ⟨_ | _, _ | _⟩ <;>
      simp [vecMul, dotProduct, Fintype.sum_prod_type, stateActionKernel, dMove, M, pol_prob] <;>
      norm_num
  · constructor
    · intro h
      have h0 := congrFun h 0
      simp only [stochQBellman, kernel_mulVec] at h0
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Φ, dMove, M_reward, diagonal] at h0
      funext j
      fin_cases j
      simp
      linarith
    · rintro rfl
      funext j
      fin_cases j
      simp only [stochQBellman, kernel_mulVec]
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Φ,
        dMove, M_reward, diagonal]
      norm_num

-- With the weight `2`, moving looks better in the first state; with `-1/3`, staying does.
example : (Φ *ᵥ fun _ => 2) (true, true) < (Φ *ᵥ fun _ => 2) (true, false) ∧
    (Φ *ᵥ fun _ => -1 / 3) (true, false) < (Φ *ᵥ fun _ => -1 / 3) (true, true) := by
  simp [Φ, mulVec, dotProduct]
  norm_num

/-! ### Soft policies have a fixed point -/

/-- A number clipped to `[1/4, 3/4]`. -/
noncomputable def clipR (x : ℝ) : ℝ := max (1 / 4) (min (3 / 4) x)

theorem clipR_ge (x : ℝ) : 1 / 4 ≤ clipR x := le_max_left _ _

theorem clipR_le (x : ℝ) : clipR x ≤ 3 / 4 := max_le (by norm_num) (min_le_left _ _)

theorem abs_clipR_sub_le (x y : ℝ) : |clipR x - clipR y| ≤ |x - y| := by
  unfold clipR
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

/-- The probability of staying in the first state under the weights `w`. -/
noncomputable def clip (w : Fin 1 → ℝ) : ℝ := clipR (1 / 2 - w 0)

theorem clip_ge (w : Fin 1 → ℝ) : 1 / 4 ≤ clip w := clipR_ge _

theorem clip_le (w : Fin 1 → ℝ) : clip w ≤ 3 / 4 := clipR_le _

/-- The soft policies. -/
noncomputable def soft (w : Fin 1 → ℝ) : StochasticPolicy Bool Bool :=
  pol (clip w) (by linarith [clip_ge w]) (by linarith [clip_le w])

theorem soft_continuous (s a : Bool) : Continuous fun w => (soft w).prob s a := by
  have hc : Continuous clip :=
    (continuous_const.max (continuous_const.min (continuous_const.sub (continuous_apply 0))) :
      Continuous fun w : Fin 1 → ℝ => max (1 / 4 : ℝ) (min (3 / 4) (1 / 2 - w 0)))
  cases s <;> cases a
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.sub hc
  · exact hc

theorem soft_ge (w : Fin 1 → ℝ) (s a : Bool) : 1 / 4 ≤ (soft w).prob s a := by
  have h1 := clip_ge w
  have h2 := clip_le w
  change 1 / 4 ≤ (if s then (if a then clip w else 1 - clip w) else 1 / 2)
  split_ifs <;> linarith

/-- The uniform policy. -/
noncomputable abbrev uniform : StochasticPolicy Bool Bool := pol (1 / 2) (by norm_num) (by norm_num)

theorem uniform_cube_pos (i j : Bool × Bool) : 0 < (stateActionKernel M uniform ^ 3) i j := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type, stateActionKernel, M, pol_prob] <;>
    norm_num

/-- The stationary law of the policy that stays with probability `p` in the first state: the first
state has mass `1/(2 - p)`, split as `p` and `1 - p` between its actions, and the second state has
mass `(1 - p)/(2 - p)`, split equally. -/
noncomputable def dOf (p : ℝ) : Bool × Bool → ℝ :=
  fun i => if i.1 then (if i.2 then p / (2 - p) else (1 - p) / (2 - p)) else (1 - p) / (2 * (2 - p))

/-- The temporal-difference weight of the policy that stays with probability `p`. -/
noncomputable def wOf (p : ℝ) : ℝ := 2 * (2 * p - 1) / (6 - 5 * p)

theorem dOf_sum (p : ℝ) (hp1 : p ≤ 1) : ∑ i, dOf p i = 1 := by
  have h2 : (2 : ℝ) - p ≠ 0 := by linarith
  simp [dOf, Fintype.sum_prod_type]
  field_simp
  ring

theorem dOf_stationary (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    dOf p ᵥ* stateActionKernel M (pol p hp0 hp1) = dOf p := by
  have h2 : (2 : ℝ) - p ≠ 0 := by linarith
  funext j
  rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [vecMul, dotProduct, Fintype.sum_prod_type, stateActionKernel, dOf, M, pol_prob] <;>
    field_simp <;> ring

-- The temporal-difference equation of the policy that stays with probability `p`, weighted by its
-- stationary law, is `(6 - 5p) u = 2 (2p - 1)`.
theorem td_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Fin 1 → ℝ) :
    (Φᵀ *ᵥ (diagonal (dOf p) *ᵥ (Φ *ᵥ u - stochQBellman M (1 / 2) (pol p hp0 hp1) (Φ *ᵥ u)))) 0 =
      ((6 - 5 * p) * u 0 - 2 * (2 * p - 1)) / (2 * (2 - p)) := by
  have h2 : (2 : ℝ) - p ≠ 0 := by linarith
  simp only [stochQBellman, kernel_mulVec]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Φ, dOf, M_reward, diagonal]
  field_simp
  ring

theorem td_iff (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Fin 1 → ℝ) :
    Φᵀ *ᵥ (diagonal (dOf p) *ᵥ (Φ *ᵥ u - stochQBellman M (1 / 2) (pol p hp0 hp1) (Φ *ᵥ u))) = 0 ↔
      u = fun _ => wOf p := by
  have h2 : (2 : ℝ) - p ≠ 0 := by linarith
  have h6 : (6 : ℝ) - 5 * p ≠ 0 := by linarith
  constructor
  · intro h
    have h0 := congrFun h 0
    rw [td_apply, Pi.zero_apply, div_eq_zero_iff] at h0
    have h0' : (6 - 5 * p) * u 0 - 2 * (2 * p - 1) = 0 := by
      rcases h0 with h0 | h0
      · exact h0
      · exact absurd h0 (mul_ne_zero two_ne_zero h2)
    funext j
    fin_cases j
    simp only [wOf, Fin.zero_eta]
    rw [eq_div_iff h6]
    linarith
  · rintro rfl
    funext j
    fin_cases j
    rw [Fin.zero_eta, td_apply, Pi.zero_apply, wOf]
    field_simp
    ring

-- The first theorem applies, and its map from weights to temporal-difference weights is
-- `w ↦ wOf (clip w)`: it has the fixed point `0`, and also the cycle `-4/19 ↦ 32/93 ↦ -4/19`, so
-- iterating it need not converge.
example : ∃ (d : (Fin 1 → ℝ) → Bool × Bool → ℝ) (G : (Fin 1 → ℝ) → Fin 1 → ℝ),
    (∀ w u, Φᵀ *ᵥ (diagonal (d w) *ᵥ (Φ *ᵥ u - stochQBellman M (1 / 2) (soft w) (Φ *ᵥ u))) = 0 ↔
      u = G w) ∧ (∃ w, G w = w) ∧ G 0 = 0 ∧
    G (fun _ => -4 / 19) = (fun _ => 32 / 93) ∧ G (fun _ => 32 / 93) = fun _ => -4 / 19 := by
  obtain ⟨d, G, -, hduniq, -, -, -, hsol, hfix⟩ := exists_fixed_point_projected_bellman
    M_stochastic (γ := 1 / 2) (by norm_num) (by norm_num) Φ Φ_injective soft soft_continuous
    (by norm_num : (0 : ℝ) < 1 / 4) soft_ge uniform uniform_cube_pos
  have hp0 : ∀ w, 0 ≤ clip w := fun w => by linarith [clip_ge w]
  have hp1 : ∀ w, clip w ≤ 1 := fun w => by linarith [clip_le w]
  have hd : ∀ w, dOf (clip w) = d w := fun w =>
    hduniq w _ (dOf_sum _ (hp1 w)) (dOf_stationary _ (hp0 w) (hp1 w))
  have hG : ∀ w, G w = fun _ => wOf (clip w) := fun w => by
    refine ((hsol w _).1 ?_).symm
    rw [← hd w]
    exact (td_iff _ (hp0 w) (hp1 w) _).2 rfl
  refine ⟨d, G, hsol, hfix, ?_, ?_, ?_⟩
  · rw [hG]
    funext j
    norm_num [wOf, clip, clipR]
  · rw [hG]
    funext j
    norm_num [wOf, clip, clipR]
  · rw [hG]
    funext j
    norm_num [wOf, clip, clipR]

/-! ### Lipschitz policies and averaging -/

/-- The probability of staying in the first state given an action-value function: it grows with
the advantage of staying, clipped to `[1/4, 3/4]`. -/
noncomputable def clipQ (Q : Bool × Bool → ℝ) : ℝ :=
  clipR (1 / 2 + Q (true, true) - Q (true, false))

theorem clipQ_ge (Q : Bool × Bool → ℝ) : 1 / 4 ≤ clipQ Q := clipR_ge _

theorem clipQ_le (Q : Bool × Bool → ℝ) : clipQ Q ≤ 3 / 4 := clipR_le _

/-- The soft policies of the action values. -/
noncomputable def softQ (Q : Bool × Bool → ℝ) : StochasticPolicy Bool Bool :=
  pol (clipQ Q) (by linarith [clipQ_ge Q]) (by linarith [clipQ_le Q])

-- The soft policies are Lipschitz with constant `4`: the probability of staying moves by at most
-- the change of a difference of two values.
theorem softQ_lipschitz (Q Q' : Bool × Bool → ℝ) (s : Bool) :
    ∑ a, |(softQ Q).prob s a - (softQ Q').prob s a| ≤ 4 * ‖Q - Q'‖ := by
  have hQ : ∀ i, |Q i - Q' i| ≤ ‖Q - Q'‖ := fun i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (Q - Q') i
  have hclip : |clipQ Q - clipQ Q'| ≤ 2 * ‖Q - Q'‖ := by
    refine (abs_clipR_sub_le _ _).trans ?_
    have h1 := hQ (true, true)
    have h2 := hQ (true, false)
    calc |1 / 2 + Q (true, true) - Q (true, false) - (1 / 2 + Q' (true, true) - Q' (true, false))|
        = |(Q (true, true) - Q' (true, true)) - (Q (true, false) - Q' (true, false))| := by
          ring_nf
      _ ≤ |Q (true, true) - Q' (true, true)| + |Q (true, false) - Q' (true, false)| :=
          abs_sub _ _
      _ ≤ 2 * ‖Q - Q'‖ := by linarith
  cases s
  · simp [softQ, pol_prob]
  · simp only [Fintype.sum_bool, softQ, pol_prob, ite_true]
    have : |1 - clipQ Q - (1 - clipQ Q')| = |clipQ Q - clipQ Q'| := by
      rw [abs_sub_comm]
      ring_nf
    simp only [Bool.false_eq_true, ite_false, this]
    linarith

-- With the identity as the averaging matrix, the discount `1/10` and the constant `4`, the
-- constant of the second theorem is at most `40/81`: the fixed point is unique and the iteration
-- converges to it geometrically.
example : ∃ Q, Q = (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) *ᵥ
      stochQBellman M (1 / 10) (softQ Q) Q ∧
    (∀ Q', Q' = (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) *ᵥ
      stochQBellman M (1 / 10) (softQ Q') Q' → Q' = Q) ∧
    ∀ Qs : ℕ → Bool × Bool → ℝ,
      (∀ k, Qs (k + 1) = (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) *ᵥ
        stochQBellman M (1 / 10) (softQ (Qs k)) (Qs (k + 1))) →
      ∀ k, ‖Qs k - Q‖ ≤ ((1 / 10) * 4 * ‖Function.uncurry M.reward‖ / (1 - 1 / 10) ^ 2) ^ k *
        ‖Qs 0 - Q‖ := by
  have hr : ‖Function.uncurry M.reward‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rcases i with ⟨_ | _, _ | _⟩ <;> simp [M_reward]
  have hD0 : ∀ i j, (0 : ℝ) ≤ (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) i j := fun i j => by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have hD1 : ∀ i, ∑ j, (1 : Matrix (Bool × Bool) (Bool × Bool) ℝ) i j ≤ 1 := fun i => by
    simp [Matrix.one_apply]
  exact (averager_policy_iteration_fixed_point M_stochastic (γ := 1 / 10) (by norm_num)
    (by norm_num) hD0 hD1).2.2.2 softQ 4 softQ_lipschitz
      (by rw [div_lt_one (by norm_num)]; linarith)

end CSLibExtTest.Algorithms.Lean.MDP.SoftPolicyFixedPoint
