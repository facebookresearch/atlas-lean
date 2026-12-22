/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.StableMarkedCurve

/-!
# Tests for prestable and stable marked curves

A scheme smooth over a field has no nodes. For a hypothetical marked curve over an algebraically
closed field: stability gives the special-point bounds on components of genus `0` and `1`, a
prestable curve whose components all have genus at least `2` is stable, a rational component with
two special points makes the curve unstable, and the geometric fibres of a family of stable marked
curves are stable and proper.

A concrete stable curve, such as the projective line with three markings, would need the
cohomology `h¹` of its normalized components, which is not computed here.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.MarkedCurveStabilization
open MathlibExt.AlgebraicGeometry.StableMarkedCurve

namespace MathlibExtTest.AlgebraicGeometry.StableMarkedCurve

universe u

/-- Every point of a scheme smooth over a field is smooth. -/
example {k : Type u} [Field k] (C : Over (Spec (.of k))) [Smooth C.hom] (x : C.left) :
    IsSmoothPoint C x :=
  ⟨⊤, trivial, inferInstance⟩

/-- A scheme smooth over a field has no nodes. -/
example {k : Type u} [Field k] (C : Over (Spec (.of k))) [Smooth C.hom] : nodes C = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => hx.2 ⟨⊤, trivial, inferInstance⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (C : Over (Spec (.of k))) (n g : ℕ)
  (p : Fin n → (Spec (.of k) ⟶ C.left))

/-- A stable marked curve is prestable. -/
example (h : IsStableMarkedCurve C n g p) : IsPrestableMarkedCurve C n g p :=
  h.1

/-- On a stable marked curve, every component of genus `0` carries at least three special
points. -/
example (h : IsStableMarkedCurve C n g p) (Z : irreducibleComponents C.left)
    (hZ : componentGenus C Z = 0) : 3 ≤ specialPointCount C p Z :=
  (((isStableMarkedCurve_iff C n g p).1 h).2 Z).1 hZ

/-- On a stable marked curve, every component of genus `1` carries a special point. -/
example (h : IsStableMarkedCurve C n g p) (Z : irreducibleComponents C.left)
    (hZ : componentGenus C Z = 1) : 1 ≤ specialPointCount C p Z :=
  (((isStableMarkedCurve_iff C n g p).1 h).2 Z).2 hZ

/-- A prestable marked curve whose components all have genus at least `2` is stable. -/
example (h : IsPrestableMarkedCurve C n g p)
    (hZ : ∀ Z : irreducibleComponents C.left, 2 ≤ componentGenus C Z) :
    IsStableMarkedCurve C n g p :=
  (isStableMarkedCurve_iff C n g p).2
    ⟨h, fun Z => ⟨fun h0 => by have := hZ Z; omega, fun h1 => by have := hZ Z; omega⟩⟩

/-- A component of genus `0` with only two special points makes the curve unstable. -/
example (Z : irreducibleComponents C.left) (h0 : componentGenus C Z = 0)
    (h2 : specialPointCount C p Z = 2) : ¬ IsStableMarkedCurve C n g p := fun h => by
  have := (((isStableMarkedCurve_iff C n g p).1 h).2 Z).1 h0
  omega

/-- The geometric fibres of a family of stable marked curves are stable marked curves, and in
particular proper over their field. -/
example {S : Scheme.{u}} (F : StableMarkedFamily S n g) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    IsStableMarkedCurve (fiberCurve F.π s) n g
        (fun i => fiberMark F.π (F.marking i) (F.section_eq i) s) ∧
      IsProper (fiberCurve F.π s).hom :=
  ⟨F.fibers Ω s, (F.fibers Ω s).1.1⟩

end MathlibExtTest.AlgebraicGeometry.StableMarkedCurve
