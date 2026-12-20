/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningDefs

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MinimumEdgeLengthRectangularPartitioningInstance) :
    minimumEdgeLengthRectangularPartitioningDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumEdgeLengthRectangularPartitioningFeasible i := by
  simp [minimumEdgeLengthRectangularPartitioningDec, bitDecode_bitEncode]

/-- The rectangle `[0, 2) × [0, 1)` covers exactly the cells `(0, 0)` and `(1, 0)`. -/
private theorem inRect_bar (c : ℕ × ℕ) :
    inRect (0, 0, 2, 1) c = true ↔ c = (0, 0) ∨ c = (1, 0) := by
  obtain ⟨x, y⟩ := c
  simp only [inRect, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  omega

/-- Two cells side by side. -/
private abbrev bar (k : ℕ) : MinimumEdgeLengthRectangularPartitioningInstance :=
  ([(0, 0), (1, 0)], k)

/-- One rectangle covers the bar, so no unit segment is cut. -/
private theorem bar_feasible : MinimumEdgeLengthRectangularPartitioningFeasible (bar 0) := by
  refine ⟨[(0, 0, 2, 1)], ⟨?_, by simp, by decide⟩, by decide⟩
  intro r hr c hc
  rw [List.mem_singleton.mp hr, inRect_bar] at hc
  rcases hc with rfl | rfl <;> decide

/-- The L-shaped figure of three cells. -/
private abbrev ell (k : ℕ) : MinimumEdgeLengthRectangularPartitioningInstance :=
  ([(0, 0), (1, 0), (0, 1)], k)

/-- Without a cut, one rectangle contains `(0, 0)`, `(1, 0)` and `(0, 1)`, hence `(1, 1)`, which is
not a cell of the figure; two different rectangles cannot both contain `(0, 0)`. -/
private theorem ell_infeasible : ¬ MinimumEdgeLengthRectangularPartitioningFeasible (ell 0) := by
  rintro ⟨rs, ⟨hin, hdisj, -⟩, hk⟩
  have hk0 : edgeLength (ell 0).1 rs = 0 := Nat.le_zero.mp hk
  unfold edgeLength at hk0
  have hr := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_right hk0)
  have hu := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_left hk0)
  have h1 := List.filter_eq_nil_iff.mp hr (0, 0) (by simp)
  have h2 := List.filter_eq_nil_iff.mp hu (0, 0) (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
    not_and, not_forall, exists_prop] at h1 h2
  obtain ⟨r₁, hr₁, ha₁, hb₁⟩ := h1 (by simp)
  obtain ⟨r₂, hr₂, ha₂, hb₂⟩ := h2 (by simp)
  by_cases he : r₁ = r₂
  · subst he
    have h11 : inRect r₁ (1, 1) = true := by
      simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at hb₁ hb₂ ⊢
      omega
    have := hin r₁ hr₁ (1, 1) h11
    simp at this
  · have : Std.Symm RectDisjoint := ⟨fun r r' h c hc => h c ⟨hc.2, hc.1⟩⟩
    exact hdisj.forall hr₁ hr₂ he (0, 0) ⟨ha₁, ha₂⟩

/-- The decision problem accepts the encoding of `bar 0`. -/
example : minimumEdgeLengthRectangularPartitioningDec (bitEncode (bar 0)) = true := by
  have hw : WellFormed (bar 0) := ⟨by decide, fun a b => by simp⟩
  simp [minimumEdgeLengthRectangularPartitioningDec, bitDecode_bitEncode, hw, bar_feasible]

/-- It rejects the encoding of the well-formed instance `ell 0`. -/
example : WellFormed (ell 0) ∧
    minimumEdgeLengthRectangularPartitioningDec (bitEncode (ell 0)) = false := by
  refine ⟨⟨by decide, fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩, ?_⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
    omega
  · simp [minimumEdgeLengthRectangularPartitioningDec, bitDecode_bitEncode, ell_infeasible]

/-- Cutting the L once costs `1`: rectangles `[0, 2) × [0, 1)` and `[0, 1) × [1, 2)`. -/
example : edgeLength (ell 0).1 [(0, 0, 2, 1), (0, 1, 1, 1)] = 1 := by decide

/-- Malformed: the cells `(0, 0)` and `(1, 1)` touch only at a corner. Two unit squares
partition them with no shared segment, so the feasibility predicate alone accepts the
instance. -/
example : MinimumEdgeLengthRectangularPartitioningFeasible ([(0, 0), (1, 1)], 0) ∧
    ¬ WellFormed (([(0, 0), (1, 1)], 0) : MinimumEdgeLengthRectangularPartitioningInstance) := by
  refine ⟨⟨[(0, 0, 1, 1), (1, 1, 1, 1)], ⟨?_, ?_, by decide⟩, by decide⟩, ?_⟩
  · intro r hr c hc
    obtain ⟨x, y⟩ := c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at hc <;>
      simp <;> omega
  · refine List.pairwise_pair.mpr fun c hc => ?_
    obtain ⟨x, y⟩ := c
    simp only [inRect, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  · rintro ⟨-, h⟩
    have := (h 0 0).1 ⟨by simp, by simp⟩
    simp at this

/-- Malformed: a cell listed twice. -/
example :
    ¬ WellFormed (([(0, 0), (0, 0)], 0) : MinimumEdgeLengthRectangularPartitioningInstance) :=
  fun h => absurd h.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumEdgeLengthRectangularPartitioningDec [true] = false := by
  have h : bitDecode (α := MinimumEdgeLengthRectangularPartitioningInstance) [true] = none := rfl
  simp [minimumEdgeLengthRectangularPartitioningDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning
