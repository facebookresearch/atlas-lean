/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGridMemNP

/-! # Certificates for disjoint horizontally monotone grid paths -/

namespace MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid

open BitstringEncoding PlanarInterconnectionGrid

private instance instDecidableSame (p q : EncodedPoint) : Decidable (Same p q) := by
  unfold Same
  infer_instance

private instance instDecidableFollows (T : List Row) (l : Step) (p q : EncodedPoint) :
    Decidable (Follows T l p q) := by
  unfold Follows
  exact @instDecidableAnd _ _ inferInstance inferInstance

private instance instDecidableApart (s t : Step) : Decidable (Apart s t) := by
  unfold Apart Sep
  infer_instance

private instance instDecidableAccept (i : PlanarInterconnectionGridInstance) (T : List Row) :
    Decidable (Accept i T) := by
  unfold Accept
  infer_instance

private abbrev pt (x y : ℤ) : EncodedPoint := (enc x, enc y)

/-! ### A pair at distance `2 ^ 40`, and two neighbours on the row between its points -/

private abbrev long : Step := (pt 0 0, pt (2 ^ 40) 0)
private abbrev wall : Step := (pt 5 0, pt 5 1)

-- The long path passes below the wall.
private theorem detour : Accept [long, wall]
    [(long, pt 0 0, pt 0 (-1)), (long, pt 0 (-1), pt (2 ^ 40) 0), (wall, wall)] := by
  decide

private theorem long_wall :
    monotonePlanarInterconnectionGridDec (bitEncode [long, wall]) = true := by
  simp only [monotonePlanarInterconnectionGridDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact sound detour

-- The straight path runs into the wall.
example : ¬ Accept [long, wall] [(long, long), (wall, wall)] := by decide

-- A path may be given from either point of its pair, but it must reach the other one, and it may
-- not step back to the left.
example : Accept [(pt 6 1, pt 5 0)] [((pt 6 1, pt 5 0), pt 5 0, pt 6 1)] := by decide
example : ¬ Accept [long, wall] [(wall, wall)] := by decide
example : ¬ Accept [wall] [(wall, pt 5 0, pt 5 0)] := by decide
example : ¬ Accept [wall] [(wall, pt 5 0, pt 6 1), (wall, pt 6 1, pt 5 1)] := by decide

-- A repeated pair, and a pair of equal points in two encodings.
example : ¬ Accept [wall, wall] [(wall, wall)] := by decide
example : ¬ Accept [(pt 1 0, ((3, 2), (0, 0)))]
    [((pt 1 0, ((3, 2), (0, 0))), pt 1 0, pt 1 0)] := by decide

/-! ### A vertical pair, and a pair with a point between its points -/

private abbrev tall : Step := (pt 0 0, pt 0 2)
private abbrev side : Step := (pt 0 1, pt 1 1)

private theorem tall_side :
    monotonePlanarInterconnectionGridDec (bitEncode [tall, side]) = false := by
  simp only [monotonePlanarInterconnectionGridDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, w, hw, hd⟩
  refine hd 0 1 (by decide) (a := toSite side.1) ?_ (w 1).start_mem_support
  rcases (isHorizontallyMonotone_iff _).1 (hw 0).2 with h | h
  · obtain ⟨-, h₁, h₂, h₃⟩ := level_spec _ h
    refine h₃ _ (by decide) (by decide) ?_
    rw [h₁ _ (by decide), h₂ _ (by decide)]
    exact .inl (by decide)
  · obtain ⟨-, h₁, h₂, h₃⟩ := level_spec _ h
    rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse]
    refine h₃ _ (by decide) (by decide) ?_
    rw [h₁ _ (by decide), h₂ _ (by decide)]
    exact .inr (by decide)

-- The verifier of the membership theorem, on a yes-instance, a no-instance and a malformed input.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode [long, wall]).length ∧
      V (bitEncode [long, wall], w) = true) ∧
    ∀ x ∈ [bitEncode [tall, side], [true]],
      ¬∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true := by
  obtain ⟨p, V, hV, spec⟩ := monotonePlanarInterconnectionGrid_mem_NP
  refine ⟨p, V, hV, (spec _).1 long_wall, fun x hx => ?_⟩
  rw [← spec]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · rw [tall_side]
    exact Bool.false_ne_true
  · have h : bitDecode (α := PlanarInterconnectionGridInstance) [true] = none := rfl
    simp [monotonePlanarInterconnectionGridDec, h]

end MetaMathlibExt.Complexity.NPComplete.MonotonePlanarInterconnectionGrid
