/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TriangularSlitherLinkMemNP
import Mathlib.Tactic.IntervalCases

/-!
# TRIANGULAR SLITHER LINK NP membership tests

The tests decide three encoded instances; the first two have two rows of length one. In the
first, the clue entries `4` and `2` ask for all three sides of triangle `0` of row `0` and one side
of triangle `1` of row `0`; the cycle through `(0, 0)`, `(1, 0)` and `(0, 1)` around triangle `0`
meets both, so the instance is accepted. In the second, the clue entry `5` asks for four sides of
a triangle, which has only three, so the instance is rejected. The third has a single row, so it
is malformed and rejected. A further test takes the polynomial and the verifier that NP
membership provides: the verifier accepts some certificate within the polynomial length bound for
the first instance and none within that bound for the second.

The check that the verifier runs, `checkRaw`, accepts the encoded certificate that lists the cycle
`(0, 0)`, `(1, 0)`, `(0, 1)` with the row count `2`, the number `2` of triangles per row and the
indices `0, 1`, both for the first instance and for the instance with two rows of length one and no
clues. For the first instance it rejects the certificate whose third vertex `(1, 1)` is not
adjacent to `(0, 0)`, and the bit string `[true]`, which encodes no certificate; the verifier
rejects `[true]` as well. For the instance without clues it rejects the certificate whose vertex
list visits `(1, 0)` twice.
-/

namespace CSLibExtTest.Complexity.NPComplete.TriangularSlitherLinkMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TriangularSlitherLink

-- Two rows of length one: all three sides of triangle `0` of row `0`, one side of triangle `1`.
private def aroundOne : TriangularSlitherLinkInstance := [[4, 2], [0, 0]]

-- A clue asking for four sides of triangle `0` of row `0`.
private def fourSides : TriangularSlitherLinkInstance := [[5, 0], [0, 0]]

private theorem aroundOne_accepted :
    triangularSlitherLinkDec (bitEncode aroundOne) = true := by
  rw [triangularSlitherLinkDec_eq_true_iff]
  refine ⟨aroundOne, bitDecode_bitEncode _, (wellFormed_iff _).mpr (by decide),
    (triangularSlitherLinkFeasible_iff _).mpr ?_⟩
  have h₁ : (Graph aroundOne).Adj (0, 0) (1, 0) := (graph_adj_iff _ _ _).mpr (by decide)
  have h₂ : (Graph aroundOne).Adj (1, 0) (0, 1) := (graph_adj_iff _ _ _).mpr (by decide)
  have h₃ : (Graph aroundOne).Adj (0, 1) (0, 0) := (graph_adj_iff _ _ _).mpr (by decide)
  refine ⟨(0, 0), .cons h₁ (.cons h₂ (.cons h₃ .nil)), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro y hy k hk hpos
    have he : (SimpleGraph.Walk.cons h₁ (.cons h₂ (.cons h₃ .nil)) :
        (Graph aroundOne).Walk (0, 0) (0, 0)).edges =
        [s((0, 0), (1, 0)), s((1, 0), (0, 1)), s((0, 1), (0, 0))] := rfl
    rw [he]
    have hy' : y < 2 := by simpa [aroundOne] using hy
    have hk' : k < 2 := by simpa [aroundOne] using hk
    interval_cases y <;> interval_cases k <;> simp_all [aroundOne, sides_eq]

private theorem fourSides_rejected :
    triangularSlitherLinkDec (bitEncode fourSides) = false := by
  rw [Bool.eq_false_iff, Ne, triangularSlitherLinkDec_eq_true_iff]
  rintro ⟨i, hi, -, hf⟩
  rw [bitDecode_bitEncode, Option.some.injEq] at hi
  subst hi
  obtain ⟨u, c, -, hclue⟩ := (triangularSlitherLinkFeasible_iff _).mp hf
  have h := hclue 0 (by decide) 0 (by decide) (by decide)
  have h5 : (fourSides.getD 0 []).getD 0 0 = 5 := rfl
  have hlen : (sides 0 0).length = 3 := by
    rw [sides_eq]
    simp
  have hle := List.countP_le_length (p := fun e => decide (e ∈ c.edges)) (l := sides 0 0)
  rw [h5] at h
  rw [hlen] at hle
  omega

example : triangularSlitherLinkDec
    (bitEncode ([[0, 0]] : TriangularSlitherLinkInstance)) = false := by
  rw [Bool.eq_false_iff, Ne, triangularSlitherLinkDec_eq_true_iff]
  rintro ⟨i, hi, hw, -⟩
  rw [bitDecode_bitEncode, Option.some.injEq] at hi
  subst hi
  exact absurd ((wellFormed_iff _).mp hw).1 (by decide)

example : ∃ p : Polynomial ℕ, ∃ V : List Bool × List Bool → Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
      (∃ c : List Bool, c.length ≤ p.eval (bitEncode aroundOne).length ∧
        V (bitEncode aroundOne, c) = true) ∧
      ∀ c : List Bool, c.length ≤ p.eval (bitEncode fourSides).length →
        V (bitEncode fourSides, c) = false := by
  obtain ⟨p, V, hV, hspec⟩ := triangularSlitherLink_mem_NP
  refine ⟨p, V, hV, (hspec _).mp aroundOne_accepted, fun c hc => ?_⟩
  cases hv : V (bitEncode fourSides, c) with
  | false => rfl
  | true => simpa [fourSides_rejected] using (hspec _).mpr ⟨c, hc, hv⟩

/-! ### The check on encoded certificates -/

-- The cycle `(0, 0)`, `(1, 0)`, `(0, 1)` around triangle `0` of row `0`, with the row count, the
-- number of triangles per row and the row and triangle indices.
private def aroundOneCert : ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ) :=
  (2, 2, [0, 1], [0, 1], [(0, 0), (1, 0), (0, 1)])

example : checkRaw (bitEncode aroundOne) (bitEncode aroundOneCert) = true := by decide +kernel

-- The last step, from `(1, 1)` back to `(0, 0)`, is not a side of the grid.
example : checkRaw (bitEncode aroundOne)
    (bitEncode ((2, 2, [0, 1], [0, 1], [(0, 0), (1, 0), (1, 1)]) :
      ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ))) = false := by decide +kernel

example : checkRaw (bitEncode ([[0, 0], [0, 0]] : TriangularSlitherLinkInstance))
    (bitEncode aroundOneCert) = true := by decide +kernel

-- Without clues every step is a side, but the vertex `(1, 0)` occurs twice.
example : checkRaw (bitEncode ([[0, 0], [0, 0]] : TriangularSlitherLinkInstance))
    (bitEncode ((2, 2, [0, 1], [0, 1], [(1, 0), (0, 0), (1, 0), (0, 1)]) :
      ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ))) = false := by decide +kernel

example : checkRaw (bitEncode aroundOne) [true] = false := by decide +kernel

example : verify (bitEncode aroundOne, [true]) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.TriangularSlitherLinkMemNP
