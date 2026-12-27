/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Circuits
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Angular scores of sectors

Crossing between incoming and outgoing rays costs a unit. The two units at a vertex
therefore determine the score of a sector as soon as we know the polarity of its ends
and, when these agree, which sector contains a ray of opposite polarity.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Finset Region

variable {V : Type*} [Fintype V] {F : V → V → V → Prop} {c q D : V → V → Prop}
  {x y z w o p r : V} {d : V → V → ℤ}

/-- Nonnegative angular weights with at least one unit for every polarity change. -/
structure Switches (F : V → V → V → Prop) (D : V → V → Prop) (d : V → V → ℤ) (o p r : V)
    : Prop extends Weights F d o p r where
  nonneg : ∀ ⦃x y⦄, Edge F x y → 0 ≤ d x y
  change : ∀ ⦃x y z⦄, F x y z → ¬ (D x y ↔ D x z) → 1 ≤ d x y

namespace Side

variable (A : Side F c q)
include A

omit [Fintype V] in
private theorem forward (h : c x y) (e : Edge F x w) (k : q x w ∨ q w x)
    (n : ¬(D x y ↔ D x w)) :
    ∃ i j, F x i j ∧ q x i ∧ (D x i ↔ D x y) ∧ ¬(D x i ↔ D x j) := by
  by_contra bad
  have g := A.toSphere.spread (P := fun i => q x i ∨ q i x → (D x y ↔ D x i))
    (A.loop.edge h) e (fun _ => Iff.rfl)
  refine n (g (fun i j f nji ih hj => ?_) k)
  have r := (A.turn f).trans (A.turn (A.rot f))
  have hi : q x i := by
    by_contra hn
    have hx : q x j := hj.resolve_right (mt r.mpr hn)
    have u := (A.side x j).mp ⟨A.rev ⟨i, A.rot (A.rot f)⟩, hx, mt r.mpr hn⟩
    exact nji (A.loop.next u h)
  have t := ih (.inl hi)
  exact t.trans (Classical.byContradiction fun hn => bad ⟨i, j, f, hi, t.symm, hn⟩)

omit [Fintype V] in
private theorem backward (h : c z x) (e : Edge F x w) (k : q x w) (n : ¬(D x z ↔ D x w)) :
    ∃ i j, F x i j ∧ q x i ∧ (D x j ↔ D x z) ∧ ¬(D x i ↔ D x j) := by
  by_contra bad
  have g := A.toSphere.back (P := fun i => q x i → (D x z ↔ D x i))
    e (A.rev (A.loop.edge h)) (fun _ => Iff.rfl)
  refine n (g (fun i j f _ ih hi => ?_) k)
  have t : D x z ↔ D x j := by
    by_cases hj : q x j
    · exact ih hj
    have r := (A.turn f).trans (A.turn (A.rot f))
    have u := (A.side j x).mp ⟨⟨i, A.rot (A.rot f)⟩, r.mp hi, hj⟩
    rw [A.loop.prev u h]
  exact t.trans (Classical.byContradiction fun hn => bad ⟨i, j, f, hi, t.symm, mt Iff.symm hn⟩)

private theorem min_weight (W : Switches F D d o p r) (h : c x y) (k : c z x)
    (n : ¬(D x y ↔ D x z)) : 1 ≤ weight F d q x := by
  classical
  have t := (A.side z x).mpr k
  obtain ⟨i, j, f, m, _, n⟩ := A.forward h (A.rev t.1) (.inr t.2.1) n
  unfold weight
  refine le_trans (b := d x i) (W.change f n) ?_
  have hi : Edge F x i ∧ q x i := ⟨⟨j, f⟩, m⟩
  have le := single_le_sum (f := fun y => if Edge F x y ∧ q x y then d x y else 0)
    (s := univ) (fun _ _ => by
      split
      · exact W.nonneg (by grind)
      · exact le_rfl) (mem_univ i)
  rwa [ite_eq_left hi] at le

/-- Opposite polarities on the two bounding rays force one unit on each side. -/
theorem mixed (W : Switches F D d o p r) (h : c x y) (k : c z x)
    (n : ¬(D x y ↔ D x z)) : weight F d q x = 1 := by
  have := A.min_weight W h k n
  have := A.flip.min_weight W k h (mt Iff.symm n)
  have := W.toWeights.split q (show x ∈ support F from ⟨y, A.loop.edge h⟩)
  omega

private theorem both (W : Switches F D d o p r) (h : c x y) (k : c z x)
    (same : D x y ↔ D x z) (e : Edge F x w) (n : ¬(D x y ↔ D x w)) (m : q x w) :
    2 ≤ weight F d q x := by
  classical
  obtain ⟨i, j, f, hi, ey, ni⟩ := A.forward h e (.inl m) n
  obtain ⟨u, v, g, hu, ez, nu⟩ := A.backward k e m (fun eq => n (same.trans eq))
  have ne : i ≠ u := by
    rintro rfl
    have := A.unique f g
    grind
  let L (a : V) := if Edge F x a ∧ q x a then d x a else 0
  have l₁ : L i = d x i := ite_eq_left ⟨⟨j, f⟩, hi⟩
  have l₂ : L u = d x u := ite_eq_left ⟨⟨v, g⟩, hu⟩
  have le : ∑ a ∈ ({i, u} : Finset V), L a ≤ ∑ a, L a := by
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => ?_
    unfold L
    split
    · exact W.nonneg (by grind)
    · exact le_rfl
  rw [sum_pair ne, l₁, l₂] at le
  have := W.change f ni
  have := W.change g nu
  change 2 ≤ ∑ a, L a
  omega

/-- When the boundary rays have the same polarity, the sector containing a ray of
opposite polarity receives both units. -/
theorem same_polarity (W : Switches F D d o p r) (h : c x y) (k : c z x)
    (same : D x y ↔ D x z) (e : Edge F x w) (n : ¬(D x y ↔ D x w)) :
    (q x w → weight F d q x = 2) ∧ (¬q x w → weight F d q x = 0) := by
  have val := W.toWeights.split q (show x ∈ support F from ⟨w, e⟩)
  have nn (p : V → V → Prop) : 0 ≤ weight F d p x := by
    unfold weight
    refine sum_nonneg fun i _ => ?_
    split
    · exact W.nonneg (by grind)
    · exact le_rfl
  constructor
  · intro m
    have := A.both W h k same e n m
    have := nn (fun i j => ¬q i j)
    omega
  · intro m
    have := A.flip.both W k h same.symm e (fun eq => n (same.trans eq)) m
    have := nn q
    omega

end Side

end SimpleGraph.UpwardFaces
