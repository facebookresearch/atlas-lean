/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VertexWeightedMetricGraph.Defs

/-!
# Calculus of finite segment paths

Finite paths concatenate by adding lengths and reverse without changing length when the
segments are reversible. If a map into a pseudometric space has increments bounded by
each segment’s length, the distance between its endpoint values is at most the path length.
-/

namespace WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Travel

variable {X : Type} {P : X → X → ℝ → Prop} {x y z : X} {r s : ℝ}

/-- **Single segment.** An allowed segment gives a path of the same length. -/
public theorem single (h : P x y r) : Travel P x y r := by
  simpa only [add_zero] using cons h (nil y)

/-- **Concatenation.** Lengths of finite paths add under concatenation. -/
public theorem append (h : Travel P x y r) (k : Travel P y z s) : Travel P x z (r + s) := by
  induction h with
  | nil => simpa only [zero_add] using k
  | cons h _ ih => simpa only [add_assoc] using cons h (ih k)

/-- **Reversal.** A path made of reversible segments can be traversed backwards
without changing its total length. -/
public theorem reverse (hs : ∀ {a b l}, P a b l → P b a l) (h : Travel P x y r) :
    Travel P y x r := by
  induction h with
  | nil => exact nil _
  | cons h _ ih => simpa only [add_comm] using ih.append (single (hs h))

/-- **Nonnegative length.** Nonnegative segments have nonnegative total length. -/
public theorem nonneg (hp : ∀ {a b l}, P a b l → 0 ≤ l) (h : Travel P x y r) : 0 ≤ r := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact add_nonneg (hp h) ih

/-- **Path length bound.** A metric distance bounded by each segment length is bounded
by the total length of any segment path. -/
public theorem dist_le {Y : Type*} [PseudoMetricSpace Y] (f : X → Y)
    (hs : ∀ {a b l}, P a b l → dist (f a) (f b) ≤ l) (h : Travel P x y r) :
    dist (f x) (f y) ≤ r := by
  induction h with
  | nil => exact (dist_self _).le
  | cons h _ ih => exact (dist_triangle _ _ _).trans (add_le_add (hs h) ih)

/-- **Uniqueness of valence.** Counts of components of all sufficiently small punctured
balls about one point agree. -/
public theorem _root_.WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.HasValence.unique
    {Y : Type} [MetricSpace Y] {p : Y} {d d' : ℕ} (h : HasValence Y p d)
    (h' : HasValence Y p d') : d = d' := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, h'⟩ := h'
  have hp : 0 < min a b := lt_min ha hb
  have half := half_lt_self hp
  have h₁ := h _ (half_pos hp) (half.trans_le (min_le_left a b))
  have h₂ := h' _ (half_pos hp) (half.trans_le (min_le_right a b))
  exact h₁.2.symm.trans h₂.2

end WantedExt.AlgebraicGeometry.VertexWeightedMetricGraph.Travel
