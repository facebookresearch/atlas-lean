/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Modules.ConstantScalars
public import MathlibExt.Algebra.Homology.BarQuasiIso
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Relative bar resolutions on a scheme over a field

Resolve cochain complexes by the comonad of the constant scalar
adjunction. The augmentation is a quasi-isomorphism, every term is
projective on stalks, and resolving before pullback preserves
quasi-isomorphisms. The augmentation at a resolved complex remains a
quasi-isomorphism after pullback.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Limits BarTotal SheafOfModules TopologicalSpace

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (p : Y ⟶ Spec (.of k))

/-- The bar complex for the ground field action, using direct sums in
every total degree. -/
abbrev barComplex (P : CochainComplex Y.Modules ℤ) :=
  bar P (G := freeLayer p) (structureAdjunction p).counit

/-- Restriction of the action to the ground field detects quasi-isomorphisms
of cochain complexes. On stalks this follows from `SheafOfModules.pushStalk`
and `HomologicalComplex.quasiIso_map_iff_of_preservesHomology`. -/
theorem quasiIso_of_forgetStructure {P Q : CochainComplex Y.Modules ℤ}
    (g : P ⟶ Q) [QuasiIso (((forgetStructure p).mapHomologicalComplex _).map g)] :
    QuasiIso g := by
  apply quasiIso_of_stalk
  intro y
  let T := (constantSheaf (Opens.grothendieckTopology Y) CommRingCat.{u}).obj (.of k)
  let V := moduleStalk T y
  let W := ModuleCat.restrictScalars.{u,u,u} (scalarMap p y)
  let e : forgetStructure p ⋙ V ≅ stalk y ⋙ W :=
    pushStalk (𝟙 (Y : TopCat)) Y.sheaf T (structureAction p) y
      (scalarMap p y) (scalarMap_germ p y) Topology.IsInducing.id
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ W).mp
  let E := NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)
  exact quasiIso_of_arrow_mk_iso ((V.mapHomologicalComplex _).map
    (((forgetStructure p).mapHomologicalComplex _).map g)) _
      (Arrow.isoMk (E.app P) (E.app Q) (E.hom.naturality g).symm)

/-- The bar augmentation on a scheme over a field is a quasi-isomorphism
for an arbitrary cochain complex. Apply `BarTotal.quasiIso_first` to
the underlying sheaf of vector spaces, using the scalar adjunction unit. -/
theorem quasiIso_bar (P : CochainComplex Y.Modules ℤ) :
    QuasiIso (augmentation P (G := freeLayer p) (structureAdjunction p).counit) := by
  refine @quasiIso_of_forgetStructure _ _ _ p _ _ _ ?_
  exact quasiIso_first P (G := freeLayer p) (structureAdjunction p).counit (forgetStructure p)
    (CategoryTheory.Functor.whiskerLeft (forgetStructure p) (structureAdjunction p).unit)
    (structureAdjunction p).right_triangle_components

/-- For a cochain complex vanishing above `b`, the bar resolution
vanishes above the same bound. -/
theorem bar_isStrictlyLE (P : CochainComplex Y.Modules ℤ) (b : ℤ) [P.IsStrictlyLE b] :
    (barComplex p P).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  apply (freeLayer p).map_isZero
  rw [IsZero.iff_id_eq_zero]
  apply Sigma.hom_ext (f := fun n => word (freeLayer p) P n i)
  intro n
  have hw : IsZero (word (freeLayer p) P n i) := by
    induction n generalizing i with
    | zero => exact P.isZero_of_isStrictlyLE b i hi
    | succ n ih => exact (freeLayer p).map_isZero (ih (i + 1) (by omega))
  exact hw.eq_of_src _ _

variable (i : X ⟶ Y)

/-- After resolving over the ground field, pullback by any morphism of
schemes preserves quasi-isomorphisms. Apply `BarTotal.quasiIso_barMap`
at each stalk. -/
theorem quasiIso_pullback_bar {P Q : CochainComplex Y.Modules ℤ} (a : P ⟶ Q) [QuasiIso a] :
    QuasiIso (((pullback i).mapHomologicalComplex _).map
      (barMap a (G := freeLayer p) (structureAdjunction p).counit)) := by
  apply quasiIso_of_stalk
  intro x
  exact quasiIso_barMap (G := freeLayer p) (structureAdjunction p).counit a
    (pullback i ⋙ stalk x)

/-- For a bar resolution, applying a second bar augmentation and pulling
back gives a quasi-isomorphism, by `BarTotal.quasiIso_second` and the
comonad laws. -/
theorem quasiIso_pullback_second (P : CochainComplex Y.Modules ℤ) :
    QuasiIso (((pullback i).mapHomologicalComplex _).map
      (augmentation (barComplex p P) (G := freeLayer p) (structureAdjunction p).counit)) := by
  let T := (structureAdjunction p).toComonad
  exact quasiIso_second P (G := freeLayer p) (structureAdjunction p).counit
    (pullback i) T.δ T.left_counit T.right_counit

end AlgebraicGeometry.Scheme.Modules
