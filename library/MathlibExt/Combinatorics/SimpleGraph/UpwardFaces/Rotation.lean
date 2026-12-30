/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation

/-!
# Triangular maps

An ordered pair of vertices determines at most one oriented triangle. The triangles at
one vertex form a single cycle. We express the sphere condition by exactness of binary
edge labels: agreement around triangles gives consistent labels at the vertices.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

variable {V : Type*}

/-- A directed edge of an oriented triangle relation. -/
def Edge (F : V → V → V → Prop) (x y : V) := ∃ z, F x y z

/-- A binary edge labeling is flat if it is symmetric on edges and has even disagreement
parity on each oriented triangle. A true label means agreement. -/
def Flat (F : V → V → V → Prop) (l : V → V → Prop) :=
  (∀ ⦃x y⦄, Edge F x y → (l x y ↔ l y x)) ∧
  ∀ ⦃x y z⦄, F x y z → (l x y ↔ (l y z ↔ l z x))

/-- A simple oriented triangulation with cyclic links in which every flat binary edge
labeling comes from vertex labels. Unused vertices are allowed. -/
structure Sphere (F : V → V → V → Prop) : Prop where
  rot : ∀ ⦃x y z⦄, F x y z → F y z x
  ne : ∀ ⦃x y z⦄, F x y z → x ≠ y
  unique : ∀ ⦃x y z w⦄, F x y z → F x y w → z = w
  rev : ∀ ⦃x y⦄, Edge F x y → Edge F y x
  star : ∀ ⦃x y z⦄, Edge F x y → Edge F x z → Relation.ReflTransGen (F x) y z
  label : ∀ l, Flat F l → ∃ p : V → Prop, ∀ ⦃x y⦄, Edge F x y → (l x y ↔ (p x ↔ p y))

/-- One of the three cyclic rotations of an oriented triple. -/
def Cyc (a b c x y z : V) : Prop :=
  (x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b)

/-- The directed boundary of a triangle. -/
def Rim (a b c x y : V) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a)

/-- Membership in the three boundary vertices. -/
def Corner (a b c x : V) : Prop := x = a ∨ x = b ∨ x = c

variable {F : V → V → V → Prop} {a b c x y z w : V}

/-- A ray in the link of `x` has at most one predecessor. -/
theorem Sphere.prev (S : Sphere F) (h : F x y z) (k : F x w z) : y = w := by
  exact S.unique (S.rot (S.rot h)) (S.rot (S.rot k))

/-- A property propagated along a link starting at a neighbor reaches every neighbor.
No step entering the starting neighbor is needed. -/
theorem Sphere.spread (S : Sphere F) (hy : Edge F x y) (hz : Edge F x z)
    {P : V → Prop} (h : P y) (step : ∀ i j, F x i j → j ≠ y → P i → P j) : P z := by
  have path := S.star hy hz
  clear hz
  induction path with
  | refl => exact h
  | @tail i j _ hij ih =>
    by_cases e : j = y
    · exact e.symm ▸ h
    · exact step i j hij e ih

/-- The same propagation rule in reverse order, omitting the step leaving `z`. -/
theorem Sphere.back (S : Sphere F) (hy : Edge F x y) (hz : Edge F x z)
    {P : V → Prop} (h : P z) (step : ∀ i j, F x i j → i ≠ z → P j → P i) : P y := by
  have path := S.star hy hz
  clear hy
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | @head i j hij _ ih =>
    by_cases e : i = z
    · exact e.symm ▸ h
    · exact step i j hij e ih

/-- Two distinct marked rays in a vertex link define a sector. Its value at the first
ray is true and at the second false, and only steps entering these rays change it. -/
theorem Sphere.sector (S : Sphere F) (hy : Edge F x y) (hz : Edge F x z) (hne : y ≠ z) :
    ∃ p : V → Prop, p y ∧ ¬ p z ∧ ∀ i j, F x i j → ((p i ↔ p j) ↔ (j ≠ y ∧ j ≠ z)) := by
  let p := Relation.ReflTransGen (fun i j => F x i j ∧ j ≠ z) y
  have py : p y := .refl
  have pz : ¬ p z := by
    intro h
    rcases h.cases_tail with e | ⟨i, _, _, h⟩
    · exact hne e.symm
    · exact h rfl
  have prev (i j : V) (f : F x i j) (e : j ≠ y) (h : p j) : p i := by
    rcases h.cases_tail with eq | ⟨k, hk, g, _⟩
    · exact (e eq).elim
    · exact S.prev g f ▸ hk
  refine ⟨p, py, pz, fun i j f => ⟨fun eq => ⟨?_, ?_⟩, fun h =>
    ⟨fun hi => hi.tail ⟨f, h.2⟩, prev i j f h.1⟩⟩⟩
  · rintro rfl
    refine pz (S.back hz hy py fun a b g _ hb => ?_)
    by_cases e : b = j
    · subst b
      exact S.prev f g ▸ eq.mpr py
    · exact prev a b g e hb
  · rintro rfl
    have ni : ¬ p i := fun hi => pz (eq.mp hi)
    refine S.back (P := fun a => ¬ p a) hy ⟨j, f⟩ ni (fun a b g ha nb pa => ?_) py
    exact nb (pa.tail ⟨g, fun e => ha (S.prev (e ▸ g) f)⟩)

/-- If both orientations of a triangle occur in a spherical map, the only neighbors
of the first corner are the other two corners. -/
theorem Sphere.two (S : Sphere F) (h : F x y z) (k : F x z y) (e : Edge F x w) :
    w = y ∨ w = z := by
  refine S.spread (P := fun i => i = y ∨ i = z) ⟨z, h⟩ e (.inl rfl) ?_
  rintro i j g _ (rfl | rfl)
  · exact .inr (S.unique g h)
  · exact .inl (S.unique g k)

end SimpleGraph.UpwardFaces
