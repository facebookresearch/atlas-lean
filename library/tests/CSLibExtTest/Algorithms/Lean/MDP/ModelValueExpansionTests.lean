/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ModelValueExpansion

/-!
# Tests for the length of an expansion in a learned model

* An interior best length for errors that grow along the trajectory: with `γ = 1/2`, `δ = 1` and
  the one-step errors `e = (0, 1/4, 3/4, 1, 1, …)`, the errors cross `(1 - γ) δ = 1/2` at `k* = 2`;
  the bounds are `C₀ = 1`, `C₁ = 1/2`, `C₂ = 3/8`, `C₃ = 7/16`, and `C₂` is the smallest.
* Attainment with numbers: with `γ = 1/2`, `e = 1/4` and `δ = 1`, the error after two steps of the
  shifted model is exactly `5/8`, for every process and every policy.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ModelValueExpansionTests

open Finset Cslib.Algorithms.Lean.MarkovDecision.ModelValueExpansion

-- The one-step errors `0, 1/4, 3/4, 1, 1, …`.
private noncomputable def errs (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 / 4 else if j = 2 then 3 / 4 else 1

-- The bound `C_k` with `γ = 1/2` and `δ = 1`.
private noncomputable def bnd (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ k * 1 + ∑ j ∈ range k, (1 / 2 : ℝ) ^ j * errs j

example : bnd 0 = 1 ∧ bnd 1 = 1 / 2 ∧ bnd 2 = 3 / 8 ∧ bnd 3 = 7 / 16 := by
  simp only [bnd, errs, sum_range_succ, sum_range_zero]
  norm_num

-- The best length is `2`.
example : ∀ k, bnd 2 ≤ bnd k := by
  have h := ((expansion_bound_sharp (S := Unit) (A := Unit) (γ := 1 / 2) (by norm_num)
    (by norm_num)).2.2 errs 1).2 2
    (fun k hk => by
      rcases k with _ | _ | k
      · norm_num [errs]
      · norm_num [errs]
      · omega)
    (fun k hk => by
      rcases k with _ | _ | _ | k
      · omega
      · omega
      · norm_num [errs]
      · have h0 : k + 3 ≠ 0 := by omega
        have h1 : k + 3 ≠ 1 := by omega
        have h2 : k + 3 ≠ 2 := by omega
        simp only [errs, h0, h1, h2, ite_false]
        norm_num)
  exact h

variable {S A : Type*} [Fintype S]

-- Attainment with numbers: the error after two steps is `5/8`.
example (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (s : S) :
    (policyBellman (shiftReward M (1 / 4)) (1 / 2) π)^[2]
        (fun y => policyValue M (1 / 2) hM (by norm_num) (by norm_num) π y + 1) s -
      policyValue M (1 / 2) hM (by norm_num) (by norm_num) π s = 5 / 8 := by
  rw [((expansion_bound_sharp (S := S) (A := A) (γ := 1 / 2) (by norm_num)
    (by norm_num)).1 M hM π 1 (1 / 4)).2 2 s]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.ModelValueExpansionTests
