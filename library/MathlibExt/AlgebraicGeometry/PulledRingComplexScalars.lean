/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PulledBetaRingModels
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Complex scalars on an inverse-image ring sheaf

Let `R` be a ring sheaf on `X` whose section rings are `ℂ`-algebras and whose restrictions
preserve complex scalars. For a continuous map `f : Y ⟶ X`, the pulled-back constants define
a central `ℂ`-action on every section ring of `f⁻¹R`, compatible with restriction on `Y`.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PulledBetaRingModels

open _root_.CategoryTheory Opposite TopologicalSpace RingedComplexCoefficientModels

variable {X Y : TopCat.{0}} (f : Y ⟶ X) (R : TopCat.Sheaf RingCat.{0} X)
  [ComplexRingSheafSource X R]

private abbrev unitMap (U : Opens X) : R.obj.obj (op U) →+*
    (pullbackRing f R).obj.obj (op ((Opens.map f).obj U)) :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{0} f).unit.app R).hom.app (op U)).hom

private def scalarMap (V : Opens Y) : ℂ →+* (pullbackRing f R).obj.obj (op V) :=
  (((pullbackRing f R).obj.map (homOfLE (show V ≤ (Opens.map f).obj ⊤ from
    fun _ _ ↦ trivial)).op).hom.comp (unitMap f R ⊤)).comp (algebraMap ℂ (R.obj.obj (op ⊤)))

private lemma scalarMap_natural {U V : Opens Y} (i : V ⟶ U) (c : ℂ) :
    ((pullbackRing f R).obj.map i.op).hom (scalarMap f R U c) = scalarMap f R V c := by
  unfold scalarMap
  simp only [RingHom.comp_apply]
  exact congrArg (fun m : (pullbackRing f R).obj.obj _ ⟶ (pullbackRing f R).obj.obj (op V) ↦
    m.hom (unitMap f R ⊤ (algebraMap ℂ _ c))) ((pullbackRing f R).obj.map_comp _ i.op).symm

private lemma scalarMap_preimage (U : Opens X) (c : ℂ) :
    scalarMap f R ((Opens.map f).obj U) c = unitMap f R U (algebraMap ℂ _ c) := by
  let i : U ⟶ ⊤ := homOfLE le_top
  have h := ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{0} f).unit.app R).hom.naturality
    i.op
  have hc := congrArg (fun m ↦ RingCat.Hom.hom m (algebraMap ℂ (R.obj.obj (op ⊤)) c)) h
  change unitMap f R U ((R.obj.map i.op).hom (algebraMap ℂ _ c)) = _ at hc
  rw [ComplexRingSheafSource.natural (X := X) (R := R) le_top c] at hc
  exact hc.symm

private def conjugate (c : ℂˣ) : pullbackRing f R ⟶ pullbackRing f R where
  hom :=
    { app := fun V ↦ RingCat.ofHom (MulSemiringAction.toRingHom _ _
        (ConjAct.toConjAct (Units.map (scalarMap f R V.unop).toMonoidHom c)))
      naturality := by
        intro U V i
        ext a
        change scalarMap f R V.unop c * _ * scalarMap f R V.unop (↑c⁻¹ : ℂ) =
          ((pullbackRing f R).obj.map i).hom (scalarMap f R U.unop c * a *
            scalarMap f R U.unop (↑c⁻¹ : ℂ))
        simp only [map_mul]
        rw [← scalarMap_natural f R i.unop (c : ℂ), ← scalarMap_natural f R i.unop (↑c⁻¹ : ℂ)]
        rfl }

private lemma conjugate_eq_id (c : ℂˣ) : conjugate f R c = 𝟙 _ := by
  apply ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{0} f).homEquiv R _).injective
  apply Sheaf.hom_ext
  ext U a
  change scalarMap f R ((Opens.map f).obj U.unop) c * unitMap f R U.unop a *
    scalarMap f R ((Opens.map f).obj U.unop) (↑c⁻¹ : ℂ) = unitMap f R U.unop a
  simp only [scalarMap_preimage, ← map_mul]
  rw [Algebra.commutes, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

private lemma scalarMap_central (V : Opens Y) (c : ℂ) (a : (pullbackRing f R).obj.obj (op V)) :
    scalarMap f R V c * a = a * scalarMap f R V c := by
  by_cases hc : c = 0
  · simp [hc]
  let u := Units.mk0 c hc
  let v := Units.map (scalarMap f R V).toMonoidHom u
  have h := congrArg (fun m : pullbackRing f R ⟶ pullbackRing f R ↦ (m.hom.app (op V)).hom a)
    (conjugate_eq_id f R u)
  change (v : (pullbackRing f R).obj.obj (op V)) * a * ↑v⁻¹ = a at h
  exact (v.inv_mul_cancel_right _).symm.trans (congrArg (· * v.val) h)

/-- The section algebras on the inverse-image ring sheaf, with their scalar maps identified on
all opens as restrictions of the images of the global constants of `R`. -/
def pullbackComplexScalars : {s : ComplexRingSheafSource Y (pullbackRing f R) //
    ∀ (V : Opens Y) (c : ℂ), @algebraMap ℂ _ _ _ (s.algebra V) c =
      pullbackSection f R ⊤ (algebraMap ℂ (R.obj.obj (op ⊤)) c) V (fun _ _ ↦ trivial)} :=
  ⟨{ algebra V := (scalarMap f R V).toAlgebra' (scalarMap_central f R V)
     natural i := scalarMap_natural f R (homOfLE i) }, fun _ _ ↦ rfl⟩

end MathlibExt.AlgebraicGeometry.PulledBetaRingModels
