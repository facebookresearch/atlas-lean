/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ValueAdvantageRecursion
import CSLibExt.Algorithms.Lean.MDP.QBellman
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the value–advantage recursion

* One state, two actions, reward `0`, `γ = 1/2`, `μ = (3/4, 1/4)`, and the evaluation operator of
  the policy that plays the second action: `(T Q)(a) = Q(second action) / 2`, with fixed point `0`.
  From `V_0 = 0` and `A_0 = (-1, 1)` the recursion gives `V_1 = 3/4`, while
  `γ (‖V_0 - V̂‖ + ‖A_0 - Â‖) ≤ 1/2`. (Here `C = 3/2`, so `V_1 = γ C`; this equality is not
  checked below.)
* The theorem applies to the optimality operator `qBellman` with fixed point `optimalQ`.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.ValueAdvantage

namespace CSLibExtTest.Algorithms.Lean.MDP.ValueAdvantageRecursion

/-- The centring policy `μ = (3/4, 1/4)`. -/
noncomputable def μ : Unit → Fin 2 → ℝ := fun _ => ![3 / 4, 1 / 4]

/-- The evaluation operator of the policy that plays the second action, with `γ = 1/2`. -/
noncomputable def T (Q : Unit × Fin 2 → ℝ) : Unit × Fin 2 → ℝ := fun _ => Q ((), 1) / 2

/-- The value–advantage recursion from `V_0 = 0`, `A_0 = (-1, 1)`. -/
noncomputable def va : ℕ → (Unit → ℝ) × (Unit × Fin 2 → ℝ)
  | 0 => (0, fun p => ![-1, 1] p.2)
  | t + 1 =>
    let Q : Unit × Fin 2 → ℝ := fun p =>
      (va t).1 p.1 + (va t).2 p - ∑ b, μ p.1 b * (va t).2 (p.1, b)
    (fun s => ∑ a, μ s a * T Q (s, a), fun p => T Q p - (va t).1 p.1)

/-- One step of the recursion gives `V_1 = 3/4`. -/
theorem va_one : (va 1).1 () = 3 / 4 := by
  simp [va, T, μ, Fin.sum_univ_two]
  norm_num

/-- The constant `‖V_0 - V̂‖ + ‖A_0 - Â‖` (here `V̂ = 0` and `Â = 0`) does not bound `V_1 / γ`:
`γ (‖V_0‖ + ‖A_0‖) ≤ 1/2 < 3/4 = V_1`. -/
example : (1 / 2 : ℝ) * (dist (va 0).1 0 + dist (va 0).2 0) < dist (va 1).1 0 := by
  have h0 : dist (va 0).1 0 = 0 := by simp [va]
  have hA : dist (va 0).2 0 ≤ 1 := by
    refine (dist_pi_le_iff zero_le_one).2 fun p => ?_
    obtain ⟨u, a⟩ := p
    fin_cases a <;> simp [va]
  have h1 : (3 / 4 : ℝ) ≤ dist (va 1).1 0 := by
    have := dist_le_pi_dist (va 1).1 0 ()
    rwa [va_one, Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)] at this
  rw [h0]
  linarith

/-- The theorem for the optimality operator of a finite Markov decision process. -/
example {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} (hM : M.Stochastic)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {μ : S → A → ℝ} (hμ0 : ∀ s a, 0 ≤ μ s a)
    (hμ1 : ∀ s, ∑ a, μ s a = 1) {V : ℕ → S → ℝ} {Adv Qt : ℕ → S × A → ℝ}
    (hQt : ∀ t p, Qt t p = V t p.1 + Adv t p - ∑ b, μ p.1 b * Adv t (p.1, b))
    (hV : ∀ t s, V (t + 1) s = ∑ a, μ s a * qBellman M γ (Qt t) (s, a))
    (hA : ∀ t p, Adv (t + 1) p = qBellman M γ (Qt t) p - V t p.1) (t : ℕ) :
    dist (V t) (fun s => ∑ a, μ s a * optimalQ M γ hM hγ0 hγ1 (s, a)) ≤
      γ ^ t * dist (Qt 0) (optimalQ M γ hM hγ0 hγ1) :=
  (valueAdvantage_recursion hμ0 hμ1 hγ0
    (fun Q Q' => by
      simpa [Real.coe_toNNReal _ hγ0] using
        (qBellman_contracting hM hγ0 hγ1).2.dist_le_mul Q Q')
    (qBellman_optimalQ hM hγ0 hγ1) (fun _ => rfl) (fun _ => rfl) hQt hV hA).2.1 t

end CSLibExtTest.Algorithms.Lean.MDP.ValueAdvantageRecursion
