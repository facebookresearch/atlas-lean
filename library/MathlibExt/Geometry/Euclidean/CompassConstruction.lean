/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Logic.Relation

/-!
# Compass-only point constructions in the Euclidean plane

A configuration records the points already marked and the circles already drawn. A legal move
can draw a circle with a marked center through a different marked point, or mark a point in
the finite intersection of two distinct circles already drawn. Membership of the selected
point witnesses nonemptiness of the intersection. A tangent intersection is allowed.

Reachability from a seed uses a reflexive transitive closure, so only finite sequences of
moves count. There is no line-drawing, arbitrary-point, fixed-opening, or limiting operation.

## References

* Euclid, [*Elements*, Book I, Postulate 3](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/post3.html),
  for drawing the circle determined by a center and a point.
* Uspenskiy and Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1),
  §§2 and 4, for finite construction rules and marking intersections of distinct curves.
-/

@[expose] public section

namespace EuclideanGeometry.CompassConstruction

/-- The real Euclidean plane used by the construction rules. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The marked points and drawn circles available at a stage of a compass construction. -/
structure Configuration where
  /-- The points that can serve as centers or determine a radius. -/
  points : Set Plane
  /-- Circles that can be used in an intersection move. -/
  circles : Set (Sphere Plane)

/-- Start with marked points and no drawn circles. -/
def Configuration.initial (S : Set Plane) : Configuration := ⟨S, ∅⟩

/-- The circle centered at `c` through `p`, with radius equal to their distance. -/
noncomputable def through (c p : Plane) : Sphere Plane := ⟨c, dist c p⟩

/-- One legal compass-only move. Drawing a circle does not mark any new points, and marking
an intersection point does not draw any new circles. -/
inductive Step : Configuration → Configuration → Prop
  | draw (C : Configuration) (c p : Plane) (hc : c ∈ C.points) (hp : p ∈ C.points)
      (hne : c ≠ p) : Step C { C with circles := insert (through c p) C.circles }
  | mark (C : Configuration) (c d : Sphere Plane) (p : Plane)
      (hc : c ∈ C.circles) (hd : d ∈ C.circles) (hne : c ≠ d)
      (hfinite : ((c : Set Plane) ∩ (d : Set Plane)).Finite)
      (hp : p ∈ (c : Set Plane) ∩ (d : Set Plane)) : Step C { C with points := insert p C.points }

/-- A configuration obtainable from `S` by finitely many legal moves, including zero moves. -/
def Reachable (S : Set Plane) (C : Configuration) : Prop :=
  Relation.ReflTransGen Step (Configuration.initial S) C

/-- A point is compass-constructible from `S` when some reachable configuration marks it.
For the planar construction model, the seed is finite and contains two distinct points. -/
def Constructible (S : Set Plane) (p : Plane) : Prop := ∃ C, Reachable S C ∧ p ∈ C.points

/-- No marked points are lost in a move. -/
theorem Step.points_subset {C D : Configuration} (h : Step C D) : C.points ⊆ D.points := by
  cases h with
  | draw => exact fun _ hp ↦ hp
  | mark => exact fun _ hp ↦ Set.mem_insert_of_mem _ hp

/-- No drawn circles are lost in a move. -/
theorem Step.circles_subset {C D : Configuration} (h : Step C D) : C.circles ⊆ D.circles := by
  cases h with
  | draw => exact fun _ hc ↦ Set.mem_insert_of_mem _ hc
  | mark => exact fun _ hc ↦ hc

/-- A legal move preserves finiteness of the marked points and drawn circles. -/
theorem Step.finite {C D : Configuration} (h : Step C D)
    (hp : C.points.Finite) (hc : C.circles.Finite) : D.points.Finite ∧ D.circles.Finite := by
  cases h with
  | draw => exact ⟨hp, hc.insert _⟩
  | mark => exact ⟨hp.insert _, hc⟩

/-- A legal move preserves positivity of the radii of available circles. -/
theorem Step.radius_pos {C D : Configuration} (h : Step C D)
    (hr : ∀ c ∈ C.circles, 0 < c.radius) : ∀ c ∈ D.circles, 0 < c.radius := by
  cases h with
  | draw c p _ _ hne =>
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact dist_pos.mpr hne
    · exact hr e he
  | mark => exact hr

/-- After finitely many moves from a finite seed, the available points and circles are finite. -/
theorem Reachable.finite {S : Set Plane} {C : Configuration} (h : Reachable S C)
    (hS : S.Finite) : C.points.Finite ∧ C.circles.Finite := by
  induction h with
  | refl => exact ⟨hS, Set.finite_empty⟩
  | tail _ hstep ih => exact hstep.finite ih.1 ih.2

/-- Every circle drawn along a construction has positive radius. -/
theorem Reachable.radius_pos {S : Set Plane} {C : Configuration} (h : Reachable S C) :
    ∀ c ∈ C.circles, 0 < c.radius := by
  induction h with
  | refl => exact fun _ hc ↦ (Set.notMem_empty _ hc).elim
  | tail _ hstep ih => exact hstep.radius_pos ih

/-- Initially marked points are constructible without a move. -/
theorem constructible_of_mem {S : Set Plane} {p : Plane} (hp : p ∈ S) : Constructible S p :=
  ⟨Configuration.initial S, Relation.ReflTransGen.refl, hp⟩

end EuclideanGeometry.CompassConstruction
