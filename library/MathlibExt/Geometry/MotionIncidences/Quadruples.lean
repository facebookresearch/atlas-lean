/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MotionIncidences.CommonNeighbors
public import MathlibExt.Geometry.Metric
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Ordered quadruples with equal distances

Each distance contributes the square of an unordered pair count.
Bound it by the number of ordered pairs of ordered segments with that
distance. Regroup the four points by their positions in the two segments.
-/

namespace MathlibExt.Geometry.MotionIncidences

variable {X : Type} [MetricSpace X]

/-- Ordered quadruples `((p,q),(p',q'))` of points of `A` with
`dist p p' = dist q q'`, allowing repetitions and zero distances. -/
@[expose] public noncomputable def quadruples (A : Finset X) :=
  pairs (A ×ˢ A) fun a b => dist a.1 b.1 = dist a.2 b.2

private theorem fiber_le (A : Finset X) (u : ℝ) :
    distanceMultiplicity A u ^ 2 ≤
      ((quadruples A).filter (fun a => dist a.1.1 a.2.1 = u)).card := by
  let T := A.offDiag.filter fun a => dist a.1 a.2 = u
  have h : distanceMultiplicity A u ≤ T.card := Nat.div_le_self _ _
  have hc : distanceMultiplicity A u ^ 2 ≤ (T ×ˢ T).card := by
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul h h
  let f (x : (X × X) × (X × X)) := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  have hf : Function.Involutive f := fun _ => rfl
  refine hc.trans (Finset.card_le_card_of_injOn f ?_ hf.injective.injOn)
  intro x hx
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
  obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, he'⟩ := Finset.mem_filter.mp hb
  obtain ⟨hp, hp', _⟩ := Finset.mem_offDiag.mp ha
  obtain ⟨hq, hq', _⟩ := Finset.mem_offDiag.mp hb
  exact Finset.mem_filter.mpr ⟨mem_pairs.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩,
    Finset.mem_product.mpr ⟨hp', hq'⟩, he.trans he'.symm⟩, he⟩

/-- In any metric space of type `Type`, the sum over the distances in
a finite set of squared unordered multiplicities is at most the count
of ordered equal-distance quadruples, including degenerate ones. -/
public theorem sum_sq_le_quadruples (A : Finset X) :
    ∑ u ∈ distanceSet A, distanceMultiplicity A u ^ 2 ≤ (quadruples A).card := by
  refine (Finset.sum_le_sum (fun u _ => fiber_le A u)).trans ?_
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_filter_le _ _

end MathlibExt.Geometry.MotionIncidences
