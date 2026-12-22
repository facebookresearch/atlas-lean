/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP

/-!
# CONJUNCTIVE BOOLEAN QUERY NP membership tests

The tests decide a query with two atoms sharing a variable, a query with a domain element, a
query with no satisfying assignment, an empty domain with and without a variable, a malformed
instance and an undecodable bit string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConjunctiveBooleanQuery

-- `D = {0, 1, 2}`, `R₀ = {(0, 1), (1, 2)}` and `Q = (∃ y₀ y₁ y₂)(R₀(y₀, y₁) ∧ R₀(y₁, y₂))`.
private def path : ConjunctiveBooleanQueryInstance :=
  (3, [(2, [[0, 1], [1, 2]])], 3, [(0, [(true, 0), (true, 1)]), (0, [(true, 1), (true, 2)])])

private theorem path_accepted : conjunctiveBooleanQueryDec (bitEncode path) = true := by
  classical
  simp only [conjunctiveBooleanQueryDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [path, WellFormed], fun v => v, fun v hv => hv, ?_⟩
  simp [path, termValue]

-- `Q = (∃ y₀)(R₀(y₀, 2))` holds with `y₀ = 1`.
example : conjunctiveBooleanQueryDec
    (bitEncode ((3, [(2, [[0, 1], [1, 2]])], 1, [(0, [(true, 0), (false, 2)])]) :
      ConjunctiveBooleanQueryInstance)) = true := by
  classical
  simp only [conjunctiveBooleanQueryDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun _ => 1, fun _ _ => by simp, ?_⟩
  simp [termValue]

-- `Q = (∃ y₀)(R₀(y₀, y₀))` fails: no tuple of `R₀` has equal entries.
private def loop : ConjunctiveBooleanQueryInstance :=
  (3, [(2, [[0, 1], [1, 2]])], 1, [(0, [(true, 0), (true, 0)])])

private theorem loop_rejected : conjunctiveBooleanQueryDec (bitEncode loop) = false := by
  classical
  simp only [conjunctiveBooleanQueryDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, -, h⟩
  have := h (0, [(true, 0), (true, 0)]) (by simp [loop])
  simp only [loop, termValue, List.map_cons, List.map_nil, ite_true, List.getD_cons_zero,
    List.mem_cons, List.cons.injEq, List.not_mem_nil, and_true, or_false] at this
  omega

-- With an empty domain, `(∃ y₀)` over no atoms is false, and the empty query with no variables is
-- true.
example : conjunctiveBooleanQueryDec
    (bitEncode ((0, [], 1, []) : ConjunctiveBooleanQueryInstance)) = false := by
  classical
  simp only [conjunctiveBooleanQueryDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, σ, hσ, -⟩
  exact absurd (hσ 0 (by decide)) (by simp)

example : conjunctiveBooleanQueryDec
    (bitEncode ((0, [], 0, []) : ConjunctiveBooleanQueryInstance)) = true := by
  classical
  simp only [conjunctiveBooleanQueryDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], fun _ => 0, by simp, by simp⟩

-- A domain element outside `D` makes the instance malformed.
example : conjunctiveBooleanQueryDec
    (bitEncode ((3, [(2, [[0, 1], [1, 2]])], 1, [(0, [(true, 0), (false, 3)])]) :
      ConjunctiveBooleanQueryInstance)) = false := by
  classical
  simp [conjunctiveBooleanQueryDec, WellFormed]

example : conjunctiveBooleanQueryDec [true] = false := by
  have hd : bitDecode (α := ConjunctiveBooleanQueryInstance) [true] = none := rfl
  simp [conjunctiveBooleanQueryDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode loop).length →
      R (bitEncode loop, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := conjunctiveBooleanQuery_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode loop, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [loop_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP
