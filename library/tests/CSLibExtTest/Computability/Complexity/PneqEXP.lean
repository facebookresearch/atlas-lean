/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PneqEXP
import CSLibExt.Computability.Machines.Turing.Universal.DiagonalDecider

/-!
# Tests for the P versus EXP separation

Tests covered in this file:
1. Direct type check of `MetaMathlibExt.Complexity.KeyTheorems.PneqEXP.p_ne_exp`.
2. Strict class inequality `EXP ≠ P` and `¬ EXP ⊆ P` derived from `p_ne_exp`.
3. Unfolding the `EXP` membership of a witness `L` to obtain a finite-state binary
   `MultiTapeTM` deciding `langOf L` on the empty bitstring `[]`, `[false]`, and `[true]`,
   within its exponential time bound.
4. Some language `L` in `EXP` differs from the polynomial-time diagonal language
   `Cslib.Turing.Universal.diag (fun n ↦ n ^ 2 + 1)`, using the witness of `p_ne_exp`.
5. Axiom check on `MetaMathlibExt.Complexity.KeyTheorems.PneqEXP.p_ne_exp`.
-/

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.PneqEXP.Tests

open _root_.Turing Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

/-- Test 1: exact signature of `p_ne_exp`. -/
example : ∃ L : DecisionProblem, L ∈ EXP ∧ L ∉ P := p_ne_exp

/-- Test 2: `EXP ≠ P` and `¬ EXP ⊆ P`. -/
example : EXP ≠ P ∧ ¬ EXP ⊆ P := by
  obtain ⟨L, hExp, hNotP⟩ := p_ne_exp
  exact ⟨fun h ↦ hNotP (h ▸ hExp), fun h ↦ hNotP (h hExp)⟩

/-- Test 3: unfolding the `EXP` witness gives a finite-state binary multi-tape decider that
halts on `[]`, `[false]`, and `[true]` with the exact indicator bits within its `2 ^ (n ^ d)`
time bound. -/
example :
    ∃ (L : DecisionProblem) (d c₁ c₂ k : ℕ) (S : Type) (_ : Finite S)
      (tm : MultiTapeTM k Bool S),
      L ∉ P ∧
      tm.Computes [] [L []] ∧ tm.RunsInTime [] (c₁ * 2 ^ (0 ^ d) + c₂) ∧
      tm.Computes [false] [L [false]] ∧ tm.RunsInTime [false] (c₁ * 2 ^ (1 ^ d) + c₂) ∧
      tm.Computes [true] [L [true]] ∧ tm.RunsInTime [true] (c₁ * 2 ^ (1 ^ d) + c₂) := by
  obtain ⟨L, ⟨d, hExp⟩, hNotP⟩ := p_ne_exp
  obtain ⟨c₁, c₂, k, S, hS, tm, hdec, htime, _⟩ :=
    Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mp hExp
  have hind (x : List Bool) : MultiTapeTM.indicator (langOf L) x = L x := by
    by_cases h : L x = true <;> simp [MultiTapeTM.indicator, langOf, h]
  refine ⟨L, d, c₁, c₂, k, S, hS, tm, hNotP,
    hind [] ▸ hdec [], htime [],
    hind [false] ▸ hdec [false], htime [false],
    hind [true] ▸ hdec [true], htime [true]⟩

/-- Test 4: some language in `EXP` is distinct from a known member of `P`. -/
example : ∃ L : DecisionProblem,
    L ∈ EXP ∧ L ≠ Cslib.Turing.Universal.diag (fun n ↦ n ^ 2 + 1) := by
  obtain ⟨L, hExp, hNotP⟩ := p_ne_exp
  exact ⟨L, hExp, fun h ↦ hNotP (h ▸ Cslib.Turing.Universal.diag_sq_add_one_mem_P)⟩

-- Test 5: standard axioms only.
#print axioms MetaMathlibExt.Complexity.KeyTheorems.PneqEXP.p_ne_exp

end MetaMathlibExt.Complexity.KeyTheorems.PneqEXP.Tests
