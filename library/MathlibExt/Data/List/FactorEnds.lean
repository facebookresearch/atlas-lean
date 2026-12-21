/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.SplitLengths
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Absolute break boundaries and contiguous factors of a list

A factorization is returned as the cumulative end positions of its factors. Rendering
it subtracts consecutive boundaries and uses the library's length-based splitter. These
coordinates do not depend on equality of the input items.
-/

@[expose] public section
namespace List
variable {α : Type*}

/-- **Original end offsets of consecutive pieces.** Record the offset after each piece,
not the offset before it; the starting boundary is implicit. Empty input has no ends.

Source: list-coordinate convention defined here. -/
def factorEnds (s : ℕ) : List (List α) → List ℕ
  | [] => []
  | l::ls => (s+l.length)::factorEnds (s+l.length) ls

/-- **Convert absolute ends to successive lengths.** Valid increasing offsets give
positive lengths. This operation alone is not an input validator for malformed offsets.

Source: inverse-coordinate calculation for `List.factorEnds`, defined here. -/
def endLengths (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | j::js => (j-s)::endLengths j js

/-- **Decode absolute boundaries on the supplied source list.** No new items are
introduced; repeated items keep their original positions.

Source: original-boundary interface here to Mathlib's `List.splitLengths`. -/
def splitAtEnds (xs : List α) (s : ℕ) (ends : List ℕ) := (endLengths s ends).splitLengths xs

/-- **Rendering the ends of a factorization recovers every original piece.** This is
an inverse on actual factorizations, not a claim that any arbitrary offsets are valid.

Source: proved here by splitting the flattened list at consecutive differences. -/
theorem splitAtEnds_factorEnds (lines : List (List α)) (s : ℕ) :
    splitAtEnds lines.flatten s (factorEnds s lines) = lines := by
  induction lines generalizing s with
  | nil => rfl
  | cons l ls ih =>
    simp only [splitAtEnds,factorEnds,endLengths,Nat.add_sub_cancel_left,List.flatten_cons,
      List.splitLengths_cons,List.take_left,List.drop_left,List.cons.injEq,true_and]
    exact ih _

/-- **Nonempty pieces give strictly increasing original break positions.** The initial
boundary followed by the returned end offsets has no repeated boundary, even when some
items themselves have zero measured width.

Source: elementary consequence proved here for `List.factorEnds`. -/
theorem factorEnds_strict (lines : List (List α)) (s : ℕ) (hne : ∀ l ∈ lines, l ≠ []) :
    (s::factorEnds s lines).Pairwise (· < ·) := by
  induction lines generalizing s with
  | nil => simp [factorEnds]
  | cons l ls ih =>
    have pos := List.length_pos_iff.mpr (hne l (.head _))
    have rest := ih (s+l.length) (fun q m => hne q (.tail _ m))
    rw [factorEnds,List.pairwise_cons]; refine ⟨?_,rest⟩
    intro j m; rcases List.mem_cons.mp m with rfl|h
    · omega
    · have := (List.pairwise_cons.mp rest).1 _ h; omega

end List
