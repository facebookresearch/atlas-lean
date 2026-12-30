/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UpwardFaces.Circuits

/-!
# Comparing sectors in a vertex link

The value assigned to a third ray depends only on the two ends of a sector. When two
circuits use a common ray in opposite directions, each of the two other rays lies on the
same side of the other circuit.
-/

@[expose] public section

namespace SimpleGraph.UpwardFaces

variable {V : Type*} {F : V → V → V → Prop} {q u c b : V → V → Prop} {x y z w : V}

/-- The sector includes `y`, excludes `z`, and changes value on precisely the link steps
entering one of these two rays. -/
structure Sector (F : V → V → V → Prop) (x y z : V) (g : V → Prop) : Prop where
  start : g y
  stop : ¬g z
  step : ∀ ⦃i j⦄, F x i j → ((g i ↔ g j) ↔ (j ≠ y ∧ j ≠ z))

/-- A circuit side determines the appropriate sector of the link at a boundary vertex. -/
theorem Side.sector (A : Side F c q) (h : c x y) (k : c z x) : Sector F x y z (q x) := by
  refine ⟨((A.side _ _).mpr h).2.1, ((A.side _ _).mpr k).2.2, ?_⟩
  intro i j f
  have r := (A.turn f).trans (A.turn (A.rot f))
  have e : Edge F j x := ⟨i, A.rot (A.rot f)⟩
  have eq₁ : q x j ∧ ¬q j x ↔ j = y := by
    refine ⟨fun p => A.loop.next ((A.side x j).mp ⟨A.rev e, p⟩) h, ?_⟩
    rintro rfl; exact ((A.side _ _).mpr h).2
  have eq₂ : q j x ∧ ¬q x j ↔ j = z := by
    refine ⟨fun p => A.loop.prev ((A.side j x).mp ⟨e, p⟩) k, ?_⟩
    rintro rfl; exact ((A.side _ _).mpr k).2
  grind

/-- In a spherical triangular map, sectors with the same endpoints agree on every
neighbor of the center if their starting endpoint is a neighbor. -/
theorem Sector.same (S : Sphere F) {g h : V → Prop} (a : Sector F x y z g)
    (b : Sector F x y z h) (e : Edge F x y) (f : Edge F x w) : g w ↔ h w := by
  refine S.spread (P := fun i => g i ↔ h i) e f (iff_of_true a.start b.start) ?_
  intro i j k _ ih
  have := a.step k
  have := b.step k
  grind

/-- The reverse sector is the complement. -/
theorem Sector.flip {g : V → Prop} (a : Sector F x y z g) :
    Sector F x z y (fun i => ¬g i) := by
  refine ⟨a.stop, not_not.mpr a.start, fun i j f => ?_⟩
  have := a.step f
  grind

/-- For three distinct neighbors `y`, `z`, `w` of `x` in a spherical triangular map,
the sector from `y` to `z` contains `w` iff the sector from `w` to `y` contains `z`. -/
theorem Sector.cyclic (S : Sphere F) {g h : V → Prop} (a : Sector F x y z g)
    (b : Sector F x w y h) (e : Edge F x y) (f : Edge F x z) (l : Edge F x w)
    (ne : w ≠ z) : g w ↔ h z := by
  have gy := a.start
  have nz := a.stop
  have hw := b.start
  have ny := b.stop
  constructor
  · intro gw
    by_contra hz
    refine nz (S.spread (P := fun i => g i ∧ h i) l f ⟨gw, hw⟩ ?_).1
    intro i j k _ ih
    have := a.step k
    have := b.step k
    grind
  · intro hz
    by_contra gw
    refine nz (S.spread (P := fun i => g i ∧ ¬h i) e f ⟨gy, ny⟩ ?_).1
    intro i j k _ ih
    have := a.step k
    have := b.step k
    grind

end SimpleGraph.UpwardFaces
