/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.FlatCoins

/-! # Degenerate-input verdicts for the bounded walk

For a decoded instance with no edges, every coin word accepts exactly when the designated labels
are equal and in range. More generally, equal in-range labels give an initial visit regardless
of the edge list.
-/

public section

namespace Cslib.Complexity.USTCON

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.BitstringSpan

private theorem hits_empty {x : List Bool} (hE : edgeCount x = 0) (v : Slot)
    (t : ℕ) (r : Fin t → Fin x.length.size → Bool) :
    slotHits x v t r = fieldEq x (slotSpan x v) (targetSpan x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [slotHits, nextSlot, hE, ih, slotSpan]

/-- **Walk verdict on an empty edge list.** If decoding succeeds with no edges, every coin
word gives the same verdict. The answer is affirmative exactly when both distinguished
labels are in range and equal. -/
theorem runWalk_no_edges {x : List Bool} {n s t : ℕ}
    (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, [], s, t))
    (r : Fin (walkHorizon x.length * x.length.size) → Bool) :
    runWalk x r = decide (s < n ∧ t < n ∧ s = t) := by
  have hw := (of_bitDecode_eq_some hx).1
  have he : edgeCount x = 0 := edgeCount_eq_of_bitDecode hx
  have hs := fieldLt_slotSpan_iff hx (r₁ := .source) (r₂ := .vertexCount) trivial trivial
  have ht := fieldLt_slotSpan_iff hx (r₁ := .target) (r₂ := .vertexCount) trivial trivial
  have heq := fieldEq_slotSpan_iff hx (r₁ := .source) (r₂ := .target) trivial trivial
  simp only [slotSpan, Slot.val] at hs ht heq
  apply Bool.eq_iff_iff.mpr
  simp [runWalk, walkAnswer, hw, hits_empty he, slotSpan, hs, ht, heq, and_assoc]

/-- **Initial visit on valid equal labels.** If decoding succeeds, the two designated labels
are equal, and that label is below the vertex count, the walk accepts every coin word,
independently of the edge list. -/
theorem runWalk_initial_visit {x : List Bool} {n s : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x = some (n, E, s, s)) (hs : s < n)
    (r : Fin (walkHorizon x.length * x.length.size) → Bool) : runWalk x r = true := by
  have hw := (of_bitDecode_eq_some hx).1
  have val₁ := (fieldLt_slotSpan_iff hx (r₁ := .source) (r₂ := .vertexCount) trivial trivial).mpr hs
  have val₂ := (fieldLt_slotSpan_iff hx (r₁ := .target) (r₂ := .vertexCount) trivial trivial).mpr hs
  have eq := (fieldEq_slotSpan_iff hx (r₁ := .source) (r₂ := .target) trivial trivial).mpr rfl
  have initial (t : ℕ) (w : Fin t → Fin x.length.size → Bool) : slotHits x .source t w = true := by
    cases t <;> simp only [slotHits, eq, Bool.true_or]
  simp only [slotSpan] at val₁ val₂
  simp only [runWalk, walkAnswer, hw, initial, slotSpan, val₁, val₂, Bool.true_and]

end Cslib.Complexity.USTCON
