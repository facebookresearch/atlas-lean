/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StochasticComplexBalance

/-!
# Tests of complex balanced stationary distributions on irreducible components

For the one-reaction network `A → 0` under mass action, the empty state is an irreducible
component with no active reaction, and the point mass there is a complex balanced stationary
distribution on it.
-/

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Biophysics.IrreducibleStateSpaces
open Domains.Biology.Dynamics.StochasticComplexBalance

namespace StochasticComplexBalanceTest

/-- The degradation network `A → 0`. -/
private def N : ReactionNetwork (Fin 1) (Fin 1) := ⟨fun _ _ => 1, fun _ _ => 0⟩

/-- The point mass at the empty state. -/
private noncomputable def δ (x : Fin 1 → ℕ) : ℝ := if x = 0 then 1 else 0

-- The degradation reaction is active on the whole state space.
example (r : Fin 1) : IsActiveOn N Set.univ r := ⟨fun _ => 1, trivial, le_rfl⟩

-- No reaction is active on the empty state.
private theorem not_isActiveOn_zero (r : Fin 1) : ¬ IsActiveOn N {0} r := by
  rintro ⟨x, hx, hle⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  simpa [N] using hle 0

-- The empty state is an irreducible component under mass action.
example (κ : Fin 1 → ℝ) : IsIrreducibleStateSpace N (N.propensity κ) Set.univ {0} := by
  have hstep : ∀ y, ¬ Step N (N.propensity κ) 0 y := by
    rintro y ⟨r, hr, -⟩
    simp [ReactionNetwork.propensity, N] at hr
  refine ⟨Set.subset_univ _, ⟨0, rfl⟩, ?_, ?_⟩
  · rintro x rfl y - h
    induction h with
    | refl => rfl
    | tail _ hs ih => exact absurd (Set.mem_singleton_iff.mp ih ▸ hs) (hstep _)
  · rintro x rfl y rfl
    exact Relation.ReflTransGen.refl

-- Its `Γ`-network has no reactions, so it is weakly reversible.
example : (gammaNetwork N {0}).IsWeaklyReversible := fun r =>
  absurd (of_eq_true r.2) (not_isActiveOn_zero r.1)

-- The point mass at the empty state is a complex balanced stationary distribution on it.
example (κ : Fin 1 → ℝ) : IsComplexBalancedStationaryOn N (N.propensity κ) {0} δ := by
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, ?_, fun x hx => ?_, ?_⟩
  · unfold δ
    split_ifs <;> norm_num
  · have hR : ∀ r, δ (N.unfire r x) = 0 := by
      intro r
      have h : N.unfire r x ≠ 0 := fun h => by
        simpa [ReactionNetwork.unfire, N] using congrFun h 0
      simp [δ, h]
    have hL : δ x * ∑ r, N.propensity κ r x = 0 := by
      by_cases hx : x = 0
      · subst hx
        simp [ReactionNetwork.propensity, N]
      · simp [δ, hx]
    rw [hL]
    exact (Finset.sum_eq_zero fun r _ => by rw [hR r, zero_mul]).symm
  · unfold δ
    convert hasSum_ite_eq (0 : Fin 1 → ℕ) (1 : ℝ)
  · simpa [δ] using hx
  · rintro y' (⟨r, -⟩ | ⟨r, -⟩) <;> exact absurd (of_eq_true r.2) (not_isActiveOn_zero r.1)

end StochasticComplexBalanceTest
