/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingMemNP

/-!
# MULTIPLE CHOICE BRANCHING NP membership tests

The tests take the directed triangle `0 → 1 → 2 → 0` with weights `2`, `3` and `4`, each arc in a
class of its own. With the bound `7` the instance is accepted. With the bound `9` the instance is
well formed and rejected. On the check of the membership proof, the certificate of the solution
for the bound `7` passes with the ranks `0, 1` and fails with the ranks swapped, and the
certificate that chooses all three arcs fails whatever ranks it gives them. On bit strings, the
verifier accepts the encoded instance for the bound `7` with the encoded certificate and the ranks
`0, 1`, rejects it with the ranks swapped, rejects the encoded certificate choosing all three arcs
with the ranks `0, 1, 2` for the bound `9`, and rejects the one-bit string `[true]`, which decodes
to no instance and to no certificate, in place of the instance and in place of the certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipleChoiceBranchingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranching

-- The directed triangle `0 → 1 → 2 → 0` with weights `2`, `3` and `4`, each arc in a class of its
-- own, and the bound `K`.
private abbrev triangle (K : ℕ) : MultipleChoiceBranchingInstance :=
  (3, [(0, 1, 2, 0), (1, 2, 3, 1), (2, 0, 4, 2)], K)

private theorem triangle_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (triangle K) := by
  refine ⟨?_, ?_, hK⟩ <;> dsimp only [triangle] <;> decide

-- The arcs `1 → 2` and `2 → 0`, of total weight `7`, with the heads `2` and `0`.
private theorem accepted : multipleChoiceBranchingDec (bitEncode (triangle 7)) = true := by
  have hf : MultipleChoiceBranchingFeasible (triangle 7) := by
    refine ⟨[(1, 2, 3, 1), (2, 0, 4, 2)], by decide, by decide, by decide, fun v hv => ?_,
      by decide⟩
    -- Each chosen arc raises `(v + 2) % 3`, which is `0`, `1`, `2` at the vertices `1`, `2`, `0`.
    have hstep : ∀ x y, (∃ a ∈ ([(1, 2, 3, 1), (2, 0, 4, 2)] : List (ℕ × ℕ × ℕ × ℕ)),
        a.1 = x ∧ a.2.1 = y) → (x + 2) % 3 < (y + 2) % 3 := by
      rintro x y ⟨a, ha, rfl, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide
    have key : ∀ x y, Relation.TransGen (fun x y => ∃ a ∈ ([(1, 2, 3, 1), (2, 0, 4, 2)] :
        List (ℕ × ℕ × ℕ × ℕ)), a.1 = x ∧ a.2.1 = y) x y → (x + 2) % 3 < (y + 2) % 3 := by
      intro x y h
      induction h with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact ih.trans (hstep _ _ h)
    exact lt_irrefl _ (key v v hv)
  simp [multipleChoiceBranchingDec, bitDecode_bitEncode, triangle_wellFormed 7 (by decide), hf]

-- Total weight `9` needs all three arcs, which form the cycle `0 → 1 → 2 → 0`; the instance is
-- well formed and decodable.
private theorem rejected :
    WellFormed (triangle 9) ∧ multipleChoiceBranchingDec (bitEncode (triangle 9)) = false := by
  have hf : ¬ MultipleChoiceBranchingFeasible (triangle 9) := by
    rintro ⟨A', hsub, hK, -, hacyc, -⟩
    have hall : ∀ B ∈ ([(0, 1, 2, 0), (1, 2, 3, 1), (2, 0, 4, 2)] :
        List (ℕ × ℕ × ℕ × ℕ)).sublists, 9 ≤ (B.map fun a => a.2.2.1).sum →
          B = [(0, 1, 2, 0), (1, 2, 3, 1), (2, 0, 4, 2)] := by decide
    obtain rfl := hall A' (List.mem_sublists.2 hsub) hK
    exact hacyc 0 (.tail (.tail (.single ⟨(0, 1, 2, 0), by simp, rfl, rfl⟩)
      ⟨(1, 2, 3, 1), by simp, rfl, rfl⟩) ⟨(2, 0, 4, 2), by simp, rfl, rfl⟩)
  exact ⟨triangle_wellFormed 9 (by decide),
    by simp [multipleChoiceBranchingDec, bitDecode_bitEncode, hf]⟩

-- The certificate of the solution for the bound `7`: the arcs at the positions `1` and `2`, with
-- the heads `2`, `0`, the classes `1`, `2`, the weights `3`, `4`, total weight `7` and slack `0`.
-- The arc `1 → 2` enters the tail of the arc `2 → 0`, so it needs the lower rank.
example : check (triangle 7)
    ([[0, 1], [1, 2], [2, 0]], [1, 2], [2, 0], [1, 2], [3, 4], [0, 1], 7, 0) = true := by
  decide

example : check (triangle 7)
    ([[0, 1], [1, 2], [2, 0]], [1, 2], [2, 0], [1, 2], [3, 4], [1, 0], 7, 0) = false := by
  decide

-- Choosing all three arcs of the triangle fails the check, whatever ranks the certificate gives
-- them: the ranks would have to increase around the cycle.
example (r₀ r₁ r₂ : ℕ) :
    check (triangle 9) ([[0, 1], [1, 2], [2, 0]], [0, 1, 2], [1, 2, 0], [0, 1, 2], [2, 3, 4],
      [r₀, r₁, r₂], 9, 0) = false := by
  simp [check, rankB, twoB, arcAt]
  omega

/-! ### The verifier on bit strings -/

-- The certificate of the solution for the bound `7`, with the ranks `r₁` and `r₂`.
private abbrev cert₇ (r₁ r₂ : ℕ) : Certificate :=
  ([[0, 1], [1, 2], [2, 0]], [1, 2], [2, 0], [1, 2], [3, 4], [r₁, r₂], 7, 0)

-- The encoded triangle with the bound `7` and the encoded certificate with the ranks `0, 1` are
-- accepted ...
example : verify (bitEncode (triangle 7), bitEncode (cert₇ 0 1)) = true := by
  decide +kernel

-- ... and rejected with the ranks swapped.
example : verify (bitEncode (triangle 7), bitEncode (cert₇ 1 0)) = false := by
  decide +kernel

-- For the bound `9`, the encoded certificate choosing all three arcs with the ranks `0, 1, 2` is
-- rejected.
example : verify (bitEncode (triangle 9), bitEncode (([[0, 1], [1, 2], [2, 0]], [0, 1, 2],
    [1, 2, 0], [0, 1, 2], [2, 3, 4], [0, 1, 2], 9, 0) : Certificate)) = false := by
  decide +kernel

-- The one-bit string `[true]` decodes to no instance and to no certificate ...
example : bitDecode (α := MultipleChoiceBranchingInstance) [true] = none ∧
    bitDecode (α := Certificate) [true] = none := by
  decide +kernel

-- ... and is rejected in place of the instance and in place of the certificate.
example : verify ([true], bitEncode (cert₇ 0 1)) = false := by
  decide +kernel

example : verify (bitEncode (triangle 7), [true]) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.MultipleChoiceBranchingMemNP
