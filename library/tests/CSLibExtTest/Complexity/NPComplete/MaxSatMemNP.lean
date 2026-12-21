/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaxSatMemNP

/-!
# MAXIMUM SATISFIABILITY NP membership tests

The tests decide a formula of which an assignment satisfies two clauses but none satisfies all
three, the empty formula with the bounds `0` and `1`, a formula over `2⁶⁴` variables, a malformed
instance and an undecodable bit string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxSatMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxSat
open Cslib.Logic.LegacyPL

-- The clauses `x₀`, `¬x₀` and `x₀ ∨ x₁` over two variables, with the bound `K`.
private def clauses (K : ℕ) : MaxSatInstance :=
  (2, [[(0, true)], [(0, false)], [(0, true), (1, true)]], K)

-- `x₀ = true` satisfies the first and the third clause.
private theorem twoClauses_accepted : maxSatDec (bitEncode (clauses 2)) = true := by
  classical
  simp only [maxSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed clauses; decide, [true, false], rfl,
    [[(0, true)], [(0, true), (1, true)]], by decide, by decide, ?_⟩
  unfold CNFClause.Satisfies CNFLiteral.Satisfies
  decide

-- No assignment satisfies both `x₀` and `¬x₀`, so no assignment satisfies all three clauses.
private theorem threeClauses_rejected : maxSatDec (bitEncode (clauses 3)) = false := by
  classical
  simp only [maxSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, assign, -, sub, hsub, hK, hsat⟩
  have he := hsub.eq_of_length_le hK
  subst he
  have h₁ := hsat [(0, true)] (by simp [clauses])
  have h₂ := hsat [(0, false)] (by simp [clauses])
  simp only [CNFClause.satisfies_def, List.mem_singleton, exists_eq_left] at h₁ h₂
  rw [h₁] at h₂
  exact Bool.noConfusion h₂

-- The empty formula has zero satisfied clauses: the bound `0` is met and the bound `1` is not.
example : maxSatDec (bitEncode ((0, [], 0) : MaxSatInstance)) = true := by
  classical
  simp only [maxSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], [], rfl, [], List.Sublist.slnil, le_rfl, by simp⟩

example : maxSatDec (bitEncode ((0, [], 1) : MaxSatInstance)) = false := by
  classical
  simp only [maxSatDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, assign, -, sub, hsub, hK, -⟩
  rw [List.sublist_nil.mp hsub] at hK
  exact absurd hK (by decide)

-- The variable count is binary: `2⁶⁴` variables are allowed.
example : maxSatDec (bitEncode ((2 ^ 64, [[(0, true)]], 1) : MaxSatInstance)) = true := by
  classical
  simp only [maxSatDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨fun c hc l hl => ?_, List.replicate (2 ^ 64) true, List.length_replicate, [[(0, true)]],
    List.Sublist.refl _, le_rfl, fun c hc => ?_⟩
  · rw [List.mem_singleton.mp hc, List.mem_singleton] at hl
    rw [hl]
    exact Nat.two_pow_pos 64
  · rw [List.mem_singleton.mp hc]
    exact ⟨(0, true), List.mem_singleton_self _, List.getD_replicate _ (Nat.two_pow_pos 64)⟩

-- A literal on the variable `2` is malformed when there are two variables.
example : maxSatDec (bitEncode ((2, [[(2, true)]], 0) : MaxSatInstance)) = false := by
  classical
  simp [maxSatDec, WellFormed]

example : maxSatDec [true] = false := by
  have hd : bitDecode (α := MaxSatInstance) [true] = none := rfl
  simp [maxSatDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (clauses 2)).length ∧
      R (bitEncode (clauses 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (clauses 3)).length →
      R (bitEncode (clauses 3), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maxSat_mem_NP
  refine ⟨p, R, hR, (h _).mp twoClauses_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (clauses 3), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [threeClauses_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MaxSatMemNP
