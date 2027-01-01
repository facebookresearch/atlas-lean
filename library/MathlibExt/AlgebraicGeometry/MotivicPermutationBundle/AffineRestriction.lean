/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.InvariantSections
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Local bases of invariant sections

Let `P` be a finite constant `H`-torsor over a smooth quotient over a field `k`, with
`r : H →* Equiv.Perm (Fin n)`. Invariant sections restrict by scalar extension between affine
opens, and every point of the quotient has an affine neighborhood with a basis of `n` sections.
-/

set_option autoImplicit false
noncomputable section

open TensorProduct
open scoped TensorProduct
namespace MotivicPermutationDescent

section Algebra
variable {A E D M N L : Type} [CommRing A] [CommRing E] [CommRing D]
  [Algebra A E] [Algebra E D] [Algebra A D] [IsScalarTower A E D] [Module.FaithfullyFlat E D]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module E N] [IsScalarTower A E N]
  [AddCommGroup L] [Module D L] [Module E L] [Module A L] [IsScalarTower E D L]
  [IsScalarTower A D L] [IsScalarTower A E L]

private lemma descendsBaseChange (f : M →ₗ[A] N) (g : N →ₗ[E] L) (hg : IsBaseChange D g)
    (hgf : IsBaseChange D ((g.restrictScalars A).comp f)) : IsBaseChange E f := by
  let t := f.liftBaseChange E
  let e := AlgebraTensorModule.cancelBaseChange A E D D M ≪≫ₗ hgf.equiv ≪≫ₗ hg.equiv.symm
  have eqn : t.lTensor D = e.toLinearMap.restrictScalars E := by
    ext d a
    apply hg.equiv.injective
    simp [e, t, IsBaseChange.equiv_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
      Algebra.smul_def]
  have bij : Function.Bijective t := (Module.FaithfullyFlat.lTensor_bijective_iff_bijective E D
    t).mp
    (eqn ▸ e.bijective)
  apply IsBaseChange.of_equiv (LinearEquiv.ofBijective t bij)
  intro m
  exact (LinearMap.liftBaseChange_tmul ..).trans (one_smul _ _)

end Algebra

open _root_.CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels

variable {k H : Type} [Field k] [Group H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))

/-- The ring of sections on an open in the quotient. -/
public abbrev downstairs (U : P.base.scheme.left.Opens) := Γ(P.base.scheme.left, U)
/-- The ring of sections on the inverse image of an open in the quotient. -/
public abbrev upstairs (U : P.base.scheme.left.Opens) := Γ(P.total.scheme.left, V P U)
/-- The sections of the invariant module on a quotient open. -/
public abbrev sections (U : P.base.scheme.left.Opens) := Γ(invariantModule P r, U)

/-- The linear map giving the coordinates of an invariant section upstairs. -/
public abbrev coords (U : P.base.scheme.left.Opens) :
    let _ab := (P.projection.left.app U).hom.toAlgebra
    sections P r U →ₗ[downstairs P U] (Fin n → upstairs P U) := by
  let ab := (P.projection.left.app U).hom.toAlgebra
  exact LinearMap.pi fun j ↦ ((invariantCoordinate P r j).val.app (op U)).hom

/-- Coordinates on an affine open exhibit the free tuple module as a base change. -/
public theorem coords_baseChange [Finite H] (U : P.base.scheme.left.Opens) (hU : IsAffineOpen U) :
    let _ab := (P.projection.left.app U).hom.toAlgebra
    IsBaseChange (upstairs P U) (coords P r U) := by
  let ab := (P.projection.left.app U).hom.toAlgebra
  obtain ⟨_, _, _, e, he⟩ := sectionAffineFrame P r U hU
  apply IsBaseChange.of_equiv e
  intro s
  funext j
  exact (he 1 s j).trans (one_mul _)

/-- Module restriction, linear over the ring of sections on the larger open. -/
public abbrev moduleRes {X : Scheme.{0}} (M : X.Modules) {U W : X.Opens} (i : W ⟶ U) :
    let _al := (X.presheaf.map i.op).hom.toAlgebra
    let _m := Module.compHom Γ(M, W) (X.presheaf.map i.op).hom
    Γ(M, U) →ₗ[Γ(X, U)] Γ(M, W) := (M.val.map i.op).hom

/-- Restriction of invariant sections between affine opens is extension of scalars. -/
public theorem affineRes [Finite H] {U W : P.base.scheme.left.Opens} (i : W ⟶ U)
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    let _al := (P.base.scheme.left.presheaf.map i.op).hom.toAlgebra
    let _m := Module.compHom (sections P r W) (P.base.scheme.left.presheaf.map i.op).hom
    let _tower : IsScalarTower (downstairs P U) (downstairs P W) (sections P r W) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange (downstairs P W) (moduleRes (invariantModule P r) i) := by
  let A := downstairs P U
  let B := upstairs P U
  let E := downstairs P W
  let D := upstairs P W
  let v := (TopologicalSpace.Opens.map P.projection.left.base).map i
  let f := P.base.scheme.left.presheaf.map i.op
  let g := P.total.scheme.left.presheaf.map v.op
  let ab := (P.projection.left.app U).hom.toAlgebra
  let ed := (P.projection.left.app W).hom.toAlgebra
  let bd := g.hom.toAlgebra
  let ae := f.hom.toAlgebra
  let ad := (g.hom.comp (P.projection.left.app U).hom).toAlgebra
  have abd : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  have aed : IsScalarTower A E D := IsScalarTower.of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (P.projection.left.c.naturality i.op).symm
  let am := Module.compHom (sections P r W) f.hom
  have aem : IsScalarTower A E (sections P r W) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have fin := (etale_finite P).2
  have ff : Module.FaithfullyFlat E D := chartFaithful P W hW
  apply descendsBaseChange (moduleRes (invariantModule P r) i) (coords P r W)
    (coords_baseChange P r W hW)
  let b := (Algebra.linearMap B D).compLeft (Fin n)
  have hb : IsBaseChange D b := (IsBaseChange.linearMap B D).finitePow _
  have eqn : ((coords P r W).restrictScalars A).comp (moduleRes (invariantModule P r) i) =
      (b.restrictScalars A).comp (coords P r U) := by
    ext s j
    exact PresheafOfModules.naturality_apply (invariantCoordinate P r j).val i.op s
  rw [eqn]
  exact (coords_baseChange P r U hU).comp hb

end MotivicPermutationDescent

open _root_.CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
namespace MotivicPermutationDescent

private lemma free_of_localizedChart {A E M N : Type} [CommRing A] [CommRing E] [Algebra A E]
    (S : Submonoid A) [IsLocalization S E] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module E N] [Module A N] [IsScalarTower A E N]
    (f : M →ₗ[A] N) (hf : IsBaseChange E f) [Module.Free (Localization S) (LocalizedModule S M)] :
    Module.Free E N := by
  let L := Localization S
  let e := IsLocalization.algEquiv S L E
  let al := e.toRingHom.toAlgebra
  have ale : IsScalarTower A L E := IsScalarTower.of_algebraMap_eq (fun a ↦ (e.commutes a).symm)
  let mn := Module.compHom N e.toRingHom
  have len : IsScalarTower L E N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have aln : IsScalarTower A L N := IsScalarTower.to₁₂₄ A L E N
  let c := LocalizedModule.mkLinearMap S M
  have hc : IsBaseChange L c := IsLocalizedModule.isBaseChange S L c
  let l := hc.lift f
  have hcomp : IsBaseChange E ((l.restrictScalars A).comp c) := hc.lift_comp f ▸ hf
  exact Module.Free.of_equiv (IsBaseChange.of_comp hc hcomp).equiv

variable {k H : Type} [Field k] [Group H] [Finite H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))

/-- Each base point has an affine neighborhood with a basis of invariant sections. -/
public theorem basis_near (x : P.base.scheme.left) : ∃ U : P.base.scheme.left.Opens,
    x ∈ U ∧ IsAffineOpen U ∧ Nonempty (Module.Basis (Fin n) (downstairs P U) (sections P r U)) := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by trivial)
  let A := downstairs P U
  let M := sections P r U
  let p := hU.primeIdealOf ⟨x, hx⟩
  let ab := (P.projection.left.app U).hom.toAlgebra
  obtain ⟨hfin, hp, hrank, _⟩ := sectionAffineFrame P r U hU
  obtain ⟨a, ha, fr⟩ := Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M p.asIdeal
    (fun m _ ↦ (hrank ⟨m, inferInstance⟩).trans (hrank p).symm)
  let W := P.base.scheme.left.basicOpen a
  have hW := hU.basicOpen a
  have hxW : x ∈ W := (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ a).mpr ha
  let i : W ⟶ U := homOfLE (P.base.scheme.left.basicOpen_le a)
  let ae := (P.base.scheme.left.presheaf.map i.op).hom.toAlgebra
  let E := downstairs P W
  let N := sections P r W
  let mn := Module.compHom N (P.base.scheme.left.presheaf.map i.op).hom
  have aen : IsScalarTower A E N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have loc : IsLocalization.Away a E := hU.isLocalization_basicOpen a
  have free : Module.Free E N := free_of_localizedChart (.powers a) _ (affineRes P r i hU hW)
  let ed := (P.projection.left.app W).hom.toAlgebra
  obtain ⟨finiteW, _, rankW, _⟩ := sectionAffineFrame P r W hW
  let q := hW.primeIdealOf ⟨x, hxW⟩
  have hnt : Nontrivial E := q.nontrivial
  have rank := rankW q
  rw [Module.rankAtStalk_eq_finrank_of_free] at rank
  exact ⟨W, hxW, hW, ⟨Module.finBasisOfFinrankEq E N rank⟩⟩

end MotivicPermutationDescent
