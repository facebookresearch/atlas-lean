/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Counting triangles and darts of a face region

A region is a collection of faces. Its boundary consists of the darts whose reverse
is absent, and an interior vertex has its entire link in the region.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

open Finset

variable {V : Type*} [LinearOrder V]

/-- An oriented triangular map together with a predicate constant on each face. -/
structure Region (F : V → V → V → Prop) (q : V → V → Prop) : Prop extends Sphere F where
  turn : ∀ ⦃x y z⦄, F x y z → (q x y ↔ q y z)

namespace Region

variable {F : V → V → V → Prop} {q : V → V → Prop} (R : Region F q)

/-- A dart belonging only to the indicated side of the boundary. -/
def Border (F : V → V → V → Prop) (q : V → V → Prop) (x y : V) : Prop :=
  Edge F x y ∧ q x y ∧ ¬q y x

section

variable [Fintype V]

open Classical in
/-- Oriented triples in a region, counting each face three times. -/
noncomputable def triples (F : V → V → V → Prop) (q : V → V → Prop) :=
  univ.filter fun t : V × V × V => F t.1 t.2.1 t.2.2 ∧ q t.1 t.2.1

/-- Oriented triples starting at the least vertex, one per selected triangle. -/
noncomputable def faces (F : V → V → V → Prop) (q : V → V → Prop) :=
  (triples F q).filter fun t => t.1 < t.2.1 ∧ t.1 < t.2.2

open Classical in
/-- Ordered pairs representing selected darts. -/
noncomputable def darts (F : V → V → V → Prop) (q : V → V → Prop) :=
  univ.filter fun t : V × V => Edge F t.1 t.2 ∧ q t.1 t.2

open Classical in
/-- Interior edges, listed once in increasing order. -/
noncomputable def edges (F : V → V → V → Prop) (q : V → V → Prop) :=
  (darts F q).filter fun t => q t.2 t.1 ∧ t.1 < t.2

open Classical in
/-- Boundary darts, oriented toward the next boundary vertex. -/
noncomputable def border (F : V → V → V → Prop) (q : V → V → Prop) :=
  univ.filter fun t : V × V => Border F q t.1 t.2

open Classical in
/-- Active vertices whose whole link belongs to the region. -/
noncomputable def inside (F : V → V → V → Prop) (q : V → V → Prop) :=
  univ.filter fun x => x ∈ support F ∧ ∀ y, Edge F x y → q x y

include R

omit [LinearOrder V] in
/-- Sum a function of the first two entries of the oriented triples by summing over darts. -/
theorem sum_darts (g : V → V → ℤ) :
    ∑ t ∈ triples F q, g t.1 t.2.1 = ∑ d ∈ darts F q, g d.1 d.2 := by
  classical
  refine sum_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x, y, z⟩ h
    simp only [triples, mem_filter] at h
    exact mem_filter.mpr ⟨mem_univ _, ⟨z, h.2.1⟩, h.2.2⟩
  · rintro ⟨x, y, z⟩ h ⟨a, b, c⟩ k e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hz : z = c := R.unique (mem_filter.mp h).2.1 (mem_filter.mp k).2.1
    rw [hz]
  · rintro ⟨x, y⟩ h
    obtain ⟨_, ⟨z, e⟩, h⟩ := mem_filter.mp h
    exact ⟨(x, y, z), mem_filter.mpr ⟨mem_univ _, e, h⟩, rfl⟩

/-- Sum a function of an oriented triple by summing all three rotations once per face. -/
theorem sum_faces (g : V → V → V → ℤ) :
    ∑ t ∈ triples F q, g t.1 t.2.1 t.2.2 = ∑ t ∈ faces F q,
      (g t.1 t.2.1 t.2.2 + g t.2.1 t.2.2 t.1 + g t.2.2 t.1 t.2.1) := by
  classical
  let rot (t : V × V × V) := (t.2.1, t.2.2, t.1)
  let T := triples F q
  have mem (t) (ht : t ∈ T) : rot t ∈ T := by
    obtain ⟨_, h, m⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _, R.rot h, (R.turn h).mp m⟩
  have cyc (f : V × V × V → ℤ) : ∑ t ∈ T, f (rot t) = ∑ t ∈ T, f t := by
    refine sum_bij (fun t _ => rot t) mem ?_ ?_ (fun _ _ => rfl)
    · intro t _ u _ h
      exact congrArg (fun z => rot (rot z)) h
    · exact fun t ht => ⟨rot (rot t), mem _ (mem _ ht), rfl⟩
  let G (t : V × V × V) := g t.1 t.2.1 t.2.2
  let head (t : V × V × V) := t.1 < t.2.1 ∧ t.1 < t.2.2
  let f (t) := if head t then G (rot t) else 0
  let f' (t) := if head t then G (rot (rot t)) else 0
  have shift : (∑ t ∈ T, f (rot (rot t))) = ∑ t ∈ T, f t :=
    (cyc (fun t => f (rot t))).trans (cyc f)
  unfold faces
  rw [sum_add_distrib, sum_add_distrib, sum_filter, sum_filter, sum_filter]
  change (∑ t ∈ T, G t) = (∑ t ∈ T, if head t then G t else 0) +
    (∑ t ∈ T, f t) + ∑ t ∈ T, f' t
  rw [← shift, ← cyc f', ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨x, y, z⟩ h
  have e : F x y z := (mem_filter.mp h).2.1
  have := R.ne e
  have := R.ne (R.rot e)
  have := R.ne (R.rot (R.rot e))
  dsimp only [f, f', rot, G, head]
  grind

/-- A dart sum counts both directions of interior edges and one of boundary edges. -/
theorem sum_edges (g : V → V → ℤ) :
    ∑ d ∈ darts F q, g d.1 d.2 = (∑ d ∈ edges F q, (g d.1 d.2 + g d.2 d.1)) +
      ∑ d ∈ border F q, g d.1 d.2 := by
  classical
  let v (t : V × V) := if (Edge F t.1 t.2 ∧ q t.1 t.2) ∧ q t.2 t.1 ∧ t.1 < t.2 then
    g t.2 t.1 else 0
  have swap : ∑ d : V × V, v d.swap = ∑ d : V × V, v d :=
    Fintype.sum_equiv (Equiv.prodComm V V) _ _ fun _ => rfl
  unfold edges darts border
  rw [filter_filter, sum_add_distrib, sum_filter, sum_filter, sum_filter, sum_filter]
  rw [← swap, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨x, y⟩ _
  have rev : Edge F x y ↔ Edge F y x := ⟨fun e => R.rev e, fun e => R.rev e⟩
  have n : Edge F x y → x ≠ y := fun e => R.ne e.choose_spec
  dsimp only [v, Prod.swap, Border]
  grind

/-- Three times the number of triangles equals twice the number of interior edges plus
the number of boundary darts. -/
theorem incidence : 3 * (faces F q).card = 2 * (edges F q).card + (border F q).card := by
  have eq := (R.sum_faces (fun _ _ _ => 1)).symm.trans
    ((R.sum_darts (fun _ _ => 1)).trans (R.sum_edges (fun _ _ => 1)))
  simp at eq
  omega

end

end Region

end SimpleGraph.UpwardFaces
