/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.NormNum

/-!
# A chord cut cannot increase perimeter

Traverse one arc from $p$ to $q$ and the other in reverse. Replacing either arc by the chord
cannot increase the sum of the two lengths. The argument uses extended nonnegative reals, so
neither boundary needs to be rectifiable.
-/

namespace ChordCut

open Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Traverse $a$ on $[0,1]$ and return along $b$ in reverse on $[1,2]$. At $1$ use $a(1)$.
For arcs with common endpoints this describes a closed traversal. -/
@[expose] public noncomputable def join (a b : ℝ → Plane) (t : ℝ) : Plane :=
  if t ≤ 1 then a t else b (2 - t)

/-- Length of a traversal on $[0,2]$, possibly infinite. On a once-around traversal of a
boundary this is its perimeter. `eVariationOn` takes the supremum of the finite partition
sums of successive Euclidean distances.

Source: [Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry?: curves and
surfaces* (arXiv:2012.11814v7, 2025, §2E, proof of Lemma 2.14,
p. 21)][petruninZamora2025curves] (not read; unverified). -/
@[expose] public noncomputable def per (f : ℝ → Plane) : ℝ≥0∞ := eVariationOn f (Icc 0 2)

/-- The extended length of an arc parametrized on $[0,1]$, using `eVariationOn`. -/
@[expose] public noncomputable def length (a : ℝ → Plane) : ℝ≥0∞ := eVariationOn a (Icc 0 1)

/-- A once-around traversal is continuous on $[0,2]$, has matching endpoints and is injective
on $[0,2)$. Identifying $0$ with $2$ thus gives a continuous injection from the circle. -/
@[expose] public def once (f : ℝ → Plane) : Prop :=
  ContinuousOn f (Icc 0 2) ∧ f 0 = f 2 ∧ InjOn f (Ico 0 2)

/-- A planar Jordan region $F$ with a specified once-around traversal $f$ of its boundary.
The region consists of that boundary and the bounded connected component of its complement.

Source: [Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry?: curves and
surfaces* (arXiv:2012.11814v7, 2025, §2E, proof of Lemma 2.14,
p. 21)][petruninZamora2025curves] (not read; unverified). -/
@[expose] public def jordan (F : Set Plane) (f : ℝ → Plane) : Prop :=
  once f ∧ frontier F = f '' Icc 0 2 ∧
    ∃ x ∈ (frontier F)ᶜ, Bornology.IsBounded (connectedComponentIn (frontier F)ᶜ x) ∧
      F = frontier F ∪ connectedComponentIn (frontier F)ᶜ x

private theorem add (a b : ℝ → Plane) (h : a 1 = b 1) :
    per (join a b) = length a + length b ∧
    join a b '' Icc 0 2 = a '' Icc 0 1 ∪ b '' Icc 0 1 := by
  let r (t : ℝ) := 2 - t
  have dec : AntitoneOn r (Icc 1 2) := fun _ _ _ _ hxy ↦ sub_le_sub_left hxy 2
  have onto : r '' Icc 1 2 = Icc 0 1 := by
    unfold r
    rw [image_const_sub_Icc, sub_self]
    norm_num
  have left : EqOn (join a b) a (Icc 0 1) := fun _ ht ↦ ite_eq_left ht.2
  have right : EqOn (join a b) (b ∘ r) (Icc 1 2) := by
    intro x hx
    rcases hx.1.eq_or_lt with e | e
    · subst x; norm_num [join, r, h]
    · exact ite_eq_right e.not_ge
  have hu := Icc_union_Icc_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1) one_le_two
  constructor
  · rw [per, ← hu, eVariationOn.union _ (isGreatest_Icc zero_le_one) (isLeast_Icc one_le_two),
      eVariationOn.congr left, eVariationOn.congr right, eVariationOn.comp_eq_of_antitoneOn b r dec,
      onto]
    rfl
  · rw [← hu, image_union, left.image_eq, right.image_eq, image_comp, onto]

private theorem straight (p q : Plane) : length (AffineMap.lineMap p q) = edist p q := by
  have unit : eVariationOn id (Icc (0 : ℝ) 1) = 1 := by
    simpa only [univ_inter, id_eq, sub_zero, ENNReal.ofReal_one] using
      monotoneOn_id.eVariationOn_eq (mem_univ (0 : ℝ)) (mem_univ 1)
  apply le_antisymm
  · have h := (lipschitzWith_lineMap (𝕜 := ℝ) p q).lipschitzOnWith.comp_eVariationOn_le
      (mapsTo_id (Icc (0 : ℝ) 1))
    simpa only [length, Function.comp_id, unit, mul_one, edist_nndist] using h
  · simpa only [length, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      eVariationOn.edist_le (AffineMap.lineMap (k := ℝ) p q)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

private theorem cut (a b : ℝ → Plane) {p q : Plane} (ap : a 0 = p) (bp : b 0 = p)
    (aq : a 1 = q) (bq : b 1 = q) :
    per (join a (AffineMap.lineMap p q)) ≤ per (join a b) ∧
    per (join b (AffineMap.lineMap p q)) ≤ per (join a b) := by
  have bound (c : ℝ → Plane) (x : c 0 = p) (y : c 1 = q) : edist p q ≤ length c := by
    rw [← x, ← y]
    exact eVariationOn.edist_le _ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [(add a _ (by simpa using aq)).1, (add b _ (by simpa using bq)).1,
    (add a b (aq.trans bq.symm)).1, straight]
  constructor
  · exact add_le_add le_rfl (bound b bp bq)
  · rw [add_comm (length a)]
    exact add_le_add le_rfl (bound a ap aq)

/-- **A chord cut cannot increase perimeter.** Let $F$ be a planar Jordan region. Its boundary
is traversed once along $a$ from $p$ to $q$ and then along $b$ in reverse, where $a$ and $b$
are parametrized from $p$ to $q$ on $[0,1]$. Assume that $p$ and $q$ are distinct and the
open chord lies in the interior of $F$. Let $F'$ be a Jordan region bounded by either arc
$c$ and the chord, traversed once by returning along the segment from $q$ to $p$.

The two frontiers are the stated unions of arc images, and the perimeter of $F'$ is at most
that of $F$, including infinite lengths. The hypotheses `_ne` and `_inside` specify a genuine
interior chord. The length comparison itself needs only the shared endpoints, since the
cut region and its boundary traversal are given. The variation estimates use
`eVariationOn.union`, `eVariationOn.comp_eq_of_antitoneOn`, `eVariationOn.edist_le`,
`MonotoneOn.eVariationOn_eq` and `LipschitzOnWith.comp_eVariationOn_le`.

Source: [Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry?: curves and
surfaces* (arXiv:2012.11814v7, 2025, §2E, proof of Lemma 2.14,
p. 21)][petruninZamora2025curves] (not read; unverified). -/
public theorem regions (F F' : Set Plane) (a b c : ℝ → Plane) (p q : Plane) (_ne : p ≠ q)
    (ap : a 0 = p) (bp : b 0 = p) (aq : a 1 = q) (bq : b 1 = q)
    (h : jordan F (join a b)) (_inside : openSegment ℝ p q ⊆ interior F)
    (arc : c = a ∨ c = b) (h' : jordan F' (join c (AffineMap.lineMap p q))) :
    frontier F = a '' Icc 0 1 ∪ b '' Icc 0 1 ∧ frontier F' = c '' Icc 0 1 ∪ segment ℝ p q ∧
      per (join c (AffineMap.lineMap p q)) ≤ per (join a b) := by
  have endc : c 1 = q := by rcases arc with rfl | rfl <;> assumption
  refine ⟨h.2.1.trans (add a b (aq.trans bq.symm)).2, ?_, ?_⟩
  · rw [h'.2.1, (add c (AffineMap.lineMap p q) (by simpa using endc)).2, segment_eq_image_lineMap]
  · have k := cut a b ap bp aq bq
    rcases arc with rfl | rfl
    · exact k.1
    · exact k.2

end ChordCut
