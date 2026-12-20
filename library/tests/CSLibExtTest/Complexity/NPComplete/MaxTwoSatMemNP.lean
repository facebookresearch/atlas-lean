/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxTwoSatMemNP

/-!
# MAXIMUM 2-SATISFIABILITY NP membership tests

The tests decide a 2-CNF formula of which an assignment satisfies two clauses but none satisfies
all three, the empty formula with the bounds `0` and `1`, a formula over `2⁶⁴` variables and two
malformed instances (a literal on a missing variable, and a clause of three literals with the bound
`0`), and they extract the verifier that NP membership provides. The tests of the yes- and
no-instances, of the empty formula, of the malformed instances and of the extracted verifier are
adapted from those of `CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, and the
test of a clause of three literals follows the one in
`CSLibExtTest.Complexity.NPComplete.MaxTwoSatDefs`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxTwoSatMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxTwoSat
open Cslib.Logic.LegacyPL

-- The clauses `x₀`, `¬x₀` and `x₀ ∨ x₁` over two variables, with the bound `K`.
private def clauses (K : ℕ) : MaxTwoSatInstance :=
  (2, [[(0, true)], [(0, false)], [(0, true), (1, true)]], K)

-- `x₀ = true` satisfies the first and the third clause.
private theorem twoClauses_accepted : maxTwoSatDec (bitEncode (clauses 2)) = true := by
  classical
  simp only [maxTwoSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed clauses; decide, [true, false], rfl,
    [[(0, true)], [(0, true), (1, true)]], by decide, by decide, ?_⟩
  unfold CNFClause.Satisfies CNFLiteral.Satisfies
  decide

-- No assignment satisfies both `x₀` and `¬x₀`, so no assignment satisfies all three clauses.
private theorem threeClauses_rejected : maxTwoSatDec (bitEncode (clauses 3)) = false := by
  classical
  simp only [maxTwoSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, assign, -, sub, hsub, hK, hsat⟩
  have he := hsub.eq_of_length_le hK
  subst he
  have h₁ := hsat [(0, true)] (by simp [clauses])
  have h₂ := hsat [(0, false)] (by simp [clauses])
  simp only [CNFClause.satisfies_def, List.mem_singleton, exists_eq_left] at h₁ h₂
  rw [h₁] at h₂
  exact Bool.noConfusion h₂

-- The empty formula has zero satisfied clauses: the bound `0` is met and the bound `1` is not.
example : maxTwoSatDec (bitEncode ((0, [], 0) : MaxTwoSatInstance)) = true ∧
    maxTwoSatDec (bitEncode ((0, [], 1) : MaxTwoSatInstance)) = false := by
  classical
  simp only [maxTwoSatDec, bitDecode_bitEncode, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨by simp [WellFormed], [], rfl, [], List.Sublist.slnil, le_rfl, by simp⟩, ?_⟩
  rintro ⟨-, assign, -, sub, hsub, hK, -⟩
  rw [List.sublist_nil.mp hsub] at hK
  exact absurd hK (by decide)

-- The variable count is binary: `2⁶⁴` variables are allowed.
example : maxTwoSatDec (bitEncode ((2 ^ 64, [[(0, true)]], 1) : MaxTwoSatInstance)) = true := by
  classical
  simp only [maxTwoSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun c hc => ?_, List.replicate (2 ^ 64) true, List.length_replicate, [[(0, true)]],
    List.Sublist.refl _, le_rfl, fun c hc => ?_⟩
  · rw [List.mem_singleton.mp hc]
    refine ⟨by decide, fun l hl => ?_⟩
    rw [List.mem_singleton.mp hl]
    exact Nat.two_pow_pos 64
  · rw [List.mem_singleton.mp hc]
    exact ⟨(0, true), List.mem_singleton_self _, List.getD_replicate _ (Nat.two_pow_pos 64)⟩

-- Two malformed instances, both rejected although every assignment meets the bound `0`: a literal
-- on the variable `2` when there are two variables, and a clause of three literals.
example : maxTwoSatDec (bitEncode ((2, [[(2, true)]], 0) : MaxTwoSatInstance)) = false ∧
    maxTwoSatDec (bitEncode ((3, [[(0, true), (1, false), (2, true)]], 0) : MaxTwoSatInstance)) =
      false := by
  classical
  simp only [maxTwoSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact ⟨fun h => absurd h.1 (by simp [WellFormed]), fun h => absurd h.1 (by simp [WellFormed])⟩

-- The verifier that NP membership provides passes a short certificate for `clauses K` exactly
-- when `K ≤ 2`, checked for the bounds `2` and `3`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ K ∈ [2, 3],
      (K ≤ 2 ↔ ∃ w : List Bool, w.length ≤ p.eval (bitEncode (clauses K)).length ∧
        R (bitEncode (clauses K), w) = true) := by
  obtain ⟨p, R, hR, h⟩ := maxTwoSat_mem_NP
  refine ⟨p, R, hR, fun K hK => ?_⟩
  rw [← h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl
  · simp [twoClauses_accepted]
  · simp [threeClauses_rejected]

end CSLibExtTest.Complexity.NPComplete.MaxTwoSatMemNP
