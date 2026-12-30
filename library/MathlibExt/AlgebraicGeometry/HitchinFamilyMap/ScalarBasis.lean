/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Basis expansion over a pushout of rings

A basis on one leg of a pushout of commutative rings gives unique finite expansions on the other
side. For rank-one modules, multiplication by compatible generators gives the corresponding
expansion of sections.
-/

open CategoryTheory CategoryTheory.Limits

@[expose] public noncomputable section
namespace AlgebraicGeometry.LineSectionBaseChange

/-- Extending scalars in a pushout of commutative rings carries a basis to a basis. -/
theorem ring_weights {k R A D : CommRingCat.{0}} [Algebra k R] {J : Type}
    (l : k ⟶ A) (i : A ⟶ D) (p : R ⟶ D)
    (h : IsPushout l (CommRingCat.ofHom (algebraMap k R)) i p) (b : Module.Basis J k R) :
    Function.Bijective (Finsupp.liftAddHom (fun j ↦ p (b j) • i.hom.toAddMonoidHom)) := by
  let _kA := l.hom.toAlgebra
  let _AD := i.hom.toAlgebra
  let _RD := p.hom.toAlgebra
  let _kD := (i.hom.comp l.hom).toAlgebra
  have _tA : IsScalarTower k A D := IsScalarTower.of_algebraMap_eq' rfl
  have _tR : IsScalarTower k R D :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have H : Algebra.IsPushout k A R D := CommRingCat.isPushout_iff_isPushout.mp h
  let B := (b.baseChange A).map H.out.equiv
  have hb (j : J) : B j = p (b j) := by
    change H.out.equiv (b.baseChange A j) = _
    rw [Module.Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul]
    rfl
  have eqn : B.repr.symm.toLinearMap.toAddMonoidHom =
      Finsupp.liftAddHom (fun j ↦ p (b j) • i.hom.toAddMonoidHom) := by
    apply Finsupp.addHom_ext
    intro j a
    change B.repr.symm (Finsupp.single j a) = _
    rw [B.repr_symm_single, hb, Finsupp.liftAddHom_apply_single, Algebra.smul_def]
    exact mul_comm _ _
  exact eqn ▸ B.repr.symm.bijective

/-- A generator on each side transfers the bijectivity for regular functions to sections.
The additive pullback intertwines multiplication by local functions. -/
theorem framed_weights {A D M N J : Type} [CommRing A] [CommRing D] [AddCommGroup M]
    [AddCommGroup N] [Module A M] [Module D N] (i : A →+* D) (w : J → D) (f : M →+ N)
    (lin : ∀ a x, f (a • x) = i a • f x) (s : M)
    (hs : Function.Bijective (fun a : A ↦ a • s)) (ht : Function.Bijective (fun a : D ↦ a • f s))
    (hw : Function.Bijective (Finsupp.liftAddHom (fun j ↦ w j • i.toAddMonoidHom))) :
    Function.Bijective (Finsupp.liftAddHom (fun j ↦ w j • f)) := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M s) hs
  let d := LinearEquiv.ofBijective (LinearMap.toSpanSingleton D N (f s)) ht
  let E := Finsupp.mapRange.addEquiv (ι := J) e.toAddEquiv
  have eqn : (Finsupp.liftAddHom (fun j ↦ w j • f)).comp E.toAddMonoidHom =
      d.toAddMonoidHom.comp (Finsupp.liftAddHom (fun j ↦ w j • i.toAddMonoidHom)) := by
    apply Finsupp.addHom_ext
    intro j a
    change Finsupp.liftAddHom (fun j ↦ w j • f)
      (Finsupp.mapRange e.toAddEquiv (map_zero e.toAddEquiv) (Finsupp.single j a)) =
      Finsupp.liftAddHom (fun j ↦ w j • i.toAddMonoidHom) (Finsupp.single j a) • f s
    rw [Finsupp.mapRange_single, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
    change w j • f (a • s) = (w j * i a) • f s
    rw [lin, mul_smul]
  apply (Function.Bijective.of_comp_iff _ E.bijective).mp
  exact (congrArg (fun g : (J →₀ A) →+ N ↦ Function.Bijective g) eqn).mpr (d.bijective.comp hw)

end AlgebraicGeometry.LineSectionBaseChange
