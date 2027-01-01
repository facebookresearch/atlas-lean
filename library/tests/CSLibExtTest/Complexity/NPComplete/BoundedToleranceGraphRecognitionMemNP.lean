/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedToleranceGraphRecognitionMemNP

/-!
# Tests for BOUNDED TOLERANCE GRAPH RECOGNITION in NP

The check accepts intervals for a path among many isolated vertices. It rejects a repeated edge, a
missing row, a zero tolerance, a tolerance above the length of its interval, and rows that meet
without an edge or miss each other despite one. The five-cycle is not a bounded tolerance graph.
-/

namespace CSLibExtTest.Complexity.NPComplete.BoundedToleranceGraphRecognitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open ToleranceGraphRecognition BoundedToleranceGraphRecognition

example : boundedToleranceGraphRecognitionDec ∈ Cslib.Complexity.NP :=
  boundedToleranceGraphRecognition_mem_NP

/-- The check on an encoded instance and an encoded certificate. -/
private abbrev accepts (i : ToleranceGraphRecognitionInstance) (C : Cert) : Bool :=
  check (bitEncode i) (bitEncode C)

private theorem accepts_iff {i : ToleranceGraphRecognitionInstance} {C : Cert} :
    accepts i C = true ↔ WellFormed i ∧ Valid i.2 C :=
  check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)

/-- The path `0 - 1 - 2` and `1000` isolated vertices. -/
private abbrev path : ToleranceGraphRecognitionInstance := (1003, [(0, 1), (2, 1)])

private abbrev pathRows : Cert := [(0, 0, 2, 1), (1, 1, 4, 3), (2, 3, 5, 1)]

private theorem path_accepted : accepts path pathRows := by
  rw [accepts_iff]
  simp [WellFormed, Valid, Before]

example : boundedToleranceGraphRecognitionDec (bitEncode path) = true := by
  simp only [boundedToleranceGraphRecognitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (accepts_iff.1 path_accepted).imp_right sound

-- The same edge in both orientations.
example : ¬ accepts (2, [(0, 1), (1, 0)]) [(0, 0, 1, 1), (1, 0, 1, 1)] := by
  rw [accepts_iff]
  simp [WellFormed]

-- No row for the vertex `1`.
example : ¬ accepts (2, [(0, 1)]) [(0, 0, 1, 1)] := by
  rw [accepts_iff]
  simp [Valid]

-- A zero tolerance.
example : ¬ accepts (1, []) [(0, 0, 1, 0)] := by
  rw [accepts_iff]
  simp [Valid]

-- The tolerance `2` of an interval of length `1`. The intervals meet in length `1`, the smaller
-- tolerance, so only the bound on tolerances fails.
example : ¬ accepts (2, [(0, 1)]) [(0, 0, 1, 2), (1, 0, 3, 1)] := by
  rw [accepts_iff]
  simp [Valid, Before]

-- Intervals that meet in length `1`, with tolerances `1` and `2`, but no edge.
example : ¬ accepts (2, []) [(0, 0, 2, 1), (1, 1, 4, 2)] := by
  rw [accepts_iff]
  simp [Valid, Before]

-- The same intervals with both tolerances `2`, and an edge.
example : ¬ accepts (2, [(0, 1)]) [(0, 0, 2, 2), (1, 1, 4, 2)] := by
  rw [accepts_iff]
  simp [Valid, Before]

example : boundedToleranceGraphRecognitionDec [true] = false := rfl

/-- The cycle on five vertices. -/
private abbrev fiveCycle : ToleranceGraphRecognitionInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])

-- `Before` is transitive, so it alternates in direction along any path of nonadjacent pairs whose
-- vertices two steps apart are adjacent. The nonadjacent pairs form the odd cycle `0, 2, 4, 1, 3`.
private theorem not_feasible_fiveCycle :
    ¬ BoundedToleranceGraphRecognitionFeasible fiveCycle := by
  rintro ⟨l, r, t, ⟨hlt, hadj⟩, hb⟩
  let B (u v : Fin 5) : Prop := Before (l u, r u, t u) (l v, r v, t v)
  have trans (u v w) (h : B u v) (h' : B v w) : B u w := by
    have := hb v
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨h₃, h₄⟩ := h'
    constructor <;> dsimp only at * <;> linarith
  have hB (u v : Fin 5) (huv : u ≠ v) :
      ((u.val, v.val) ∈ fiveCycle.2 ∨ (v.val, u.val) ∈ fiveCycle.2) ↔ ¬ (B u v ∨ B v u) :=
    ((and_iff_right huv).symm.trans (hadj u v huv)).trans
      (min_le_overlap_iff (hlt u).2 (hlt v).2 (hb u) (hb v))
  have near (u v : Fin 5) (huv : u ≠ v) (h : (u.val, v.val) ∈ fiveCycle.2) : ¬ (B u v ∨ B v u) :=
    (hB u v huv).1 (Or.inl h)
  have far (u v : Fin 5) (huv : u ≠ v)
      (h : ¬ ((u.val, v.val) ∈ fiveCycle.2 ∨ (v.val, u.val) ∈ fiveCycle.2)) : B u v ∨ B v u :=
    not_not.1 (mt (hB u v huv).2 h)
  have := near 0 1 (by decide) (by decide)
  have := near 1 2 (by decide) (by decide)
  have := near 2 3 (by decide) (by decide)
  have := near 3 4 (by decide) (by decide)
  have := near 4 0 (by decide) (by decide)
  have := far 0 2 (by decide) (by decide)
  have := far 2 4 (by decide) (by decide)
  have := far 4 1 (by decide) (by decide)
  have := far 1 3 (by decide) (by decide)
  have := far 3 0 (by decide) (by decide)
  clear hadj hB near far hlt hb
  clear_value B
  grind

example : boundedToleranceGraphRecognitionDec (bitEncode fiveCycle) = false := by
  simp only [boundedToleranceGraphRecognitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => not_feasible_fiveCycle h.2

end CSLibExtTest.Complexity.NPComplete.BoundedToleranceGraphRecognitionMemNP
