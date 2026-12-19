/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.Grp.Zero
import MathlibExt.AlgebraicTopology.ReducedCohomologyTheory

/-!
# Tests for based CW complexes and reduced cohomology theories
-/

open CategoryTheory CategoryTheory.Limits Opposite Set Topology Topology.CWComplex
open MathlibExt.Topology.SmashProductWanted (smashProduct)

namespace MathlibExtTest.ReducedCohomologyTheory

open BasedCWComplex

universe u v

-- Morphisms of the based homotopy category are based maps up to homotopy relative to the
-- basepoint.
example {X Y : BasedCWComplex.{u}} (f g : X ⟶ Y) :
    toHomotopyCategory.map f = toHomotopyCategory.map g ↔
      (toContinuousMap f).HomotopicRel (toContinuousMap g) {X.basepoint} :=
  Quotient.functor_map_eq_iff _ _ _

-- The quotient map `X → X / A` is the canonical projection, and the subcomplex inclusion is the
-- inclusion of the subspace.
example (X : BasedCWComplex.{u}) (A : Subcomplex (univ : Set X.Carrier))
    (hA : X.basepoint ∈ A) (x : X.Carrier) :
    toContinuousMap (X.quotientMap A hA) x = Quotient.mk (collapseSetoid (A : Set X.Carrier)) x :=
  rfl

example (X : BasedCWComplex.{u}) (A : Subcomplex (univ : Set X.Carrier))
    (hA : X.basepoint ∈ A) (a : (A : Set X.Carrier)) :
    toContinuousMap (X.subcomplexInclusion A hA) a = a.val :=
  rfl

-- The cells of a subcomplex, as a based CW complex, are the cells of the subcomplex.
example (X : BasedCWComplex.{u}) (A : Subcomplex (univ : Set X.Carrier))
    (hA : X.basepoint ∈ A) (n : ℕ) :
    cell (univ : Set (X.subcomplex A hA).Carrier) n = A.I n :=
  rfl

-- The product cells of `S¹ × X`: `e⁰ × e` for the `(n + 1)`-cells and `e¹ × e` for the
-- `n`-cells of `X`.
example (X : BasedCWComplex.{u}) (n : ℕ) :
    (letI := circleProd (X := X.Carrier)
     cell (univ : Set (TopCat.sphere.{u} 1 × X.Carrier)) (n + 1)) =
      (cell (univ : Set X.Carrier) (n + 1) ⊕ cell (univ : Set X.Carrier) n) :=
  rfl

-- The suspension of a based map acts on representatives coordinatewise.
example {X Y : BasedCWComplex.{u}} (f : X ⟶ Y) (s : TopCat.sphere.{u} 1) (x : X.Carrier) :
    toContinuousMap (suspensionMap f)
        (smashProduct.quotient circleBasedSpace X.toBasedSpace (s, x)) =
      smashProduct.quotient circleBasedSpace Y.toBasedSpace (s, toContinuousMap f x) :=
  smashProduct.map_quotient _ _ _

-- A summand inclusion of a wedge sends a point to its class in the wedge.
example {I : Type u} (X : I → BasedCWComplex.{u}) (i : I) (x : (X i).Carrier) :
    toContinuousMap (wedgeInclusion X i) x =
      Quotient.mk (collapseSetoid (wedgeBase X)) (⟨some i, x⟩ : WedgeSum X) :=
  rfl

-- The zero theory satisfies the axioms, which are therefore consistent.
example : ReducedCohomologyTheory.{u, v} where
  H _ := (Functor.const _).obj (AddCommGrpCat.of PUnit)
  suspensionIso _ _ := Iso.refl _
  suspensionIso_naturality _ _ _ _ := rfl
  isZero_point _ := AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of PUnit)
  exact _ _ _ _ _ := ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  wedge_bijective _ _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩

-- In any theory, the wedge axiom for the empty family makes the groups of the empty wedge
-- trivial.
example (E : BasedCWComplex.ReducedCohomologyTheory.{u, v}) (q : ℤ) :
    Subsingleton ((E.H q).obj (op (toHomotopyCategory.obj
      (wedge (PEmpty.elim : PEmpty.{u + 1} → BasedCWComplex.{u}))))) :=
  ⟨fun _ _ => (E.wedge_bijective q _).1 (funext fun i => i.elim)⟩

end MathlibExtTest.ReducedCohomologyTheory
