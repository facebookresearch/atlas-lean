/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCouplePage
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The finite data of a cohomological exact-couple stage

The arrows are indexed so k_x : E_x → D_x and j_x : D_x → E_{x+a}.
The inclusion has shift s, and its transported opposite-index version maps
D_x to D_{x-s}. The three actual short complexes are required to be exact.
The native page and its homology objects are constructed from these maps.
Derived-stage maps and exactness are separate proof obligations.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- The same inclusion, transported to its source-index form. -/
noncomputable def downMap {κ : Type*} [AddCommGroup κ]
    (s : κ) (D : κ → C) (iUp : ∀ x, D (x + s) ⟶ D x) (x : κ) :
    D x ⟶ D (x - s) :=
  eqToHom ((congrArg D (sub_add_cancel x s)).symm) ≫ iUp (x - s)

/-- A stage is the actual three exact triangles of maps, without a spectral-sequence premise. -/
structure Stage {κ : Type*} [AddCommGroup κ] (s a : κ) where
  D : κ → C
  E : κ → C
  iUp : ∀ x, D (x + s) ⟶ D x
  j : ∀ x, D x ⟶ E (x + a)
  k : ∀ x, E x ⟶ D x
  iUp_j : ∀ x, iUp x ≫ j x = 0
  j_k : ∀ x, j x ≫ k (x + a) = 0
  k_down : ∀ x, k x ≫ downMap s D iUp x = 0
  exact_iUp_j : ∀ x,
    (ShortComplex.mk (iUp x) (j x) (iUp_j x)).Exact
  exact_j_k : ∀ x,
    (ShortComplex.mk (j x) (k (x + a)) (j_k x)).Exact
  exact_k_down : ∀ x,
    (ShortComplex.mk (k x) (downMap s D iUp x) (k_down x)).Exact

/-- The page uses the actual k;j differential and its adjacent zero composition. -/
noncomputable def Stage.page {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) :
    HomologicalComplex C (ComplexShape.up' a) :=
  HomologicalComplex.ofSquareZeroFactorizations a S.E S.D S.k S.j S.j_k

/-- The actual iUp;j short complex supplies the next cycle-object representative. -/
noncomputable def Stage.row {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) : ShortComplex C :=
  ShortComplex.mk (S.iUp x) (S.j x) (S.iUp_j x)

lemma Stage.row_exact {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) : (S.row x).Exact :=
  S.exact_iUp_j x

/-- The next couple object is the cycle object of the original exact row. -/
noncomputable def Stage.nextD {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) : C :=
  (S.row x).cycles

/-- The original inclusion lifts to the actual next cycle-object representatives. -/
noncomputable def Stage.nextIUp {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.nextD (x + s) ⟶ S.nextD x :=
  (S.row x).liftCycles ((S.row (x + s)).iCycles ≫ S.iUp x) (by
    let f : S.nextD (x + s) ⟶ S.D (x + s) := (S.row (x + s)).iCycles
    change (f ≫ S.iUp x) ≫ S.j x = 0
    exact Eq.trans (Category.assoc f (S.iUp x) (S.j x))
      (Eq.trans (congrArg (fun g : S.D (x + s) ⟶ S.E (x + a) => f ≫ g) (S.iUp_j x))
        Limits.comp_zero))

/-- The next page object is the actual homology of the current native page. -/
noncomputable def Stage.nextE {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) : C :=
  S.page.homology x

/-- The original j map has an actual cycle class in the current native page homology. -/
noncomputable def Stage.jCycleClass {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) :
    S.D x ⟶ S.nextE (x + a) :=
  (S.page.liftCycles (S.j x)
    ((ComplexShape.up' a).next (x + a)) rfl (by
      exact HomologicalComplex.ofSquareZeroFactorizations_j_comp_d
        a S.E S.D S.k S.j S.j_k x
          ((ComplexShape.up' a).next (x + a)))) ≫
    S.page.homologyπ (x + a)

@[simp]
lemma Stage.page_X {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (x : κ) : S.page.X x = S.E x := rfl

end CategoryTheory.CohomologicalCouple
