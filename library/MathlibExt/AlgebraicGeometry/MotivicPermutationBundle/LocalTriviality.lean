/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPermutationBundle.AffineRestriction
import MathlibExt.AlgebraicGeometry.FreeSheafCoordinates
public import MathlibExt.AlgebraicGeometry.Modules.IsFrameOn
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Zariski local trivializations

For a finite constant `H`-torsor `P` over a smooth quotient over a field `k`, the invariant module
of `r : H →* Equiv.Perm (Fin n)` is Zariski locally isomorphic to the trivial bundle of rank `n`.
-/

set_option autoImplicit false
noncomputable section

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.GeneralMotivicBundleFrameMaps
open MathlibExt.AlgebraicGeometry.CurveVectorBundles (trivialBundle)
namespace MotivicPermutationDescent

variable {X : Scheme.{0}} {n : ℕ}
private abbrev freeSum (X : Scheme.{0}) (n : ℕ) (W : X.Opens) (a : Fin n → Γ(X, W)) :
    Γ(trivialBundle X n, W) := ∑ i, (Scheme.Modules.Hom.app (SheafOfModules.ιFree
      (R := X.ringCatSheaf) i) W) (a i)

private lemma freeSum_bijective (W : X.Opens) : Function.Bijective (freeSum X n W) := by
  let v (s : Γ(trivialBundle X n, W)) (i : Fin n) : Γ(X, W) := Scheme.Modules.Hom.app
    (freeCoordinate X n i) W s
  have left : Function.LeftInverse v (freeSum X n W) := by
    intro a
    funext j
    change Scheme.Modules.Hom.app (freeCoordinate X n j) W (∑ _, _) = _
    rw [map_sum]
    let term (i : Fin n) : Γ(X, W) :=
      ((SheafOfModules.ιFree i ≫ freeCoordinate X n j).val.app (op W)).hom (a i)
    change ∑ i : Fin n, term i = a j
    refine (Finset.sum_eq_single (s := Finset.univ) (f := term) j ?_ (by simp)).trans ?_
    · intro i _ hij
      exact congrArg (fun m : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit _ ↦
        (m.val.app (op W)).hom (a i)) ((ιFree_freeCoordinate (X := X) i j).trans (ite_eq_right hij))
    · exact congrArg (fun m : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit _ ↦
        (m.val.app (op W)).hom (a j)) ((ιFree_freeCoordinate (X := X) j j).trans (ite_eq_left rfl))
  have right : Function.RightInverse v (freeSum X n W) := by
    intro s
    let F := SheafOfModules.evaluation X.ringCatSheaf (op W)
    have addF : F.Additive := ⟨rfl⟩
    have h := congrArg (fun f ↦ F.map f) (sum_freeCoordinate_ιFree X n)
    rw [F.map_sum, F.map_id] at h
    exact (LinearMap.sum_apply ..).symm.trans <| LinearMap.congr_fun
      ((ModuleCat.hom_sum ..).symm.trans (congrArg ModuleCat.Hom.hom h)) s
  exact ⟨left.injective, right.surjective⟩

private lemma iso_of_affine {M N : X.Modules} (m : M ⟶ N)
    (h : ∀ W : X.Opens, IsAffineOpen W → IsIso (m.app W)) : IsIso m := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  let g := F.map m
  have hi : IsIso g := TopCat.Sheaf.isIso_iff_isIso_basis
    (B := fun i : X.affineOpens ↦ i.val) (by rw [Subtype.range_coe]; exact X.isBasis_affineOpens)
    (φ := g) (fun i ↦ h i.val i.property)
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  exact inferInstanceAs (IsIso (g.hom.app (op W)))

end MotivicPermutationDescent

open _root_.CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
namespace MotivicPermutationDescent

variable {X : Scheme.{0}} {n : ℕ}

private def basisMap {M : X.Modules} (U : X.Opens) (s : Fin n → Γ(M, U)) :
    trivialBundle U n ⟶ M.restrict U.ι :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan (R := U.toScheme.ringCatSheaf) (Fin n))
    (fun i ↦ Scheme.Modules.smulSectionHom U (s i))

private lemma ι_basisMap {M : X.Modules} (U : X.Opens) (s : Fin n → Γ(M, U)) (i : Fin n) :
    SheafOfModules.ιFree i ≫ basisMap U s = Scheme.Modules.smulSectionHom U (s i) :=
  Sigma.ι_comp_desc _ _

private lemma hom_freeSum {M : X.Modules} (t : trivialBundle X n ⟶ M) (W : X.Opens)
    (a : Fin n → Γ(X, W)) :
    t.app W (freeSum X n W a) = ∑ i, (Scheme.Modules.Hom.app (SheafOfModules.ιFree i ≫ t) W)
      (a i) :=
  map_sum (t.app W).hom _ _

private lemma basisMap_iso {M : X.Modules} (U : X.Opens) (s : Fin n → Γ(M, U))
    (hs : ∀ (W : X.Opens) (_hW : IsAffineOpen W) (h : W ≤ U),
      ∃ b : Module.Basis (Fin n) Γ(X, W) Γ(M, W), ∀ i, b i = M.presheaf.map (homOfLE h).op (s i)) :
    IsIso (basisMap U s) := by
  apply iso_of_affine
  intro W hW
  let A := U.ι ''ᵁ W
  obtain ⟨b, hb⟩ := hs A (hW.image_of_isOpenImmersion U.ι) (U.ι_image_le W)
  let e := M.restrictAppIso U.ι W
  let u := U.ι.appIso W
  have eqn (a : Fin n → Γ(U, W)) : (basisMap U s).app W (freeSum U n W a) =
      e.inv (b.equivFun.symm (fun j ↦ u.inv (a j))) := by
    rw [hom_freeSum, Module.Basis.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (congrArg (fun f : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶ M.restrict U.ι ↦
      Scheme.Modules.Hom.app f W (a j)) (ι_basisMap U s j)).trans
        ((Scheme.Modules.smulSectionHom_app_apply U (s j) W (a j)).trans
          (congrArg (fun w ↦ e.inv (u.inv (a j) • w)) (hb j).symm))
  rw [ConcreteCategory.isIso_iff_bijective]
  apply (Function.Bijective.of_comp_iff _ (freeSum_bijective (X := U.toScheme) (n := n) W)).mp
  let v := (Equiv.piCongrRight fun _ : Fin n ↦ u.symm.commRingCatIsoToRingEquiv.toEquiv)
  exact (show (⇑(ConcreteCategory.hom ((basisMap U s).app W)) ∘ freeSum U n W) =
    (fun a ↦ e.inv (b.equivFun.symm (v a))) from funext eqn) ▸
    (ConcreteCategory.bijective_of_isIso e.inv).comp (b.equivFun.symm.bijective.comp v.bijective)

variable {k H : Type} [Field k] [Group H] [Finite H] [C : ConstantGroupGeometry (k := k) (H := H)]
  (P : FreeQuotient (k := k) (H := H)) (r : H →* Equiv.Perm (Fin n))

private theorem basisMap_chart_iso {U : P.base.scheme.left.Opens} (hU : IsAffineOpen U)
    (b : Module.Basis (Fin n) (downstairs P U) (sections P r U)) : IsIso (basisMap U b) := by
  apply basisMap_iso
  intro W hW h
  let i := homOfLE h
  let ae := (P.base.scheme.left.presheaf.map i.op).hom.toAlgebra
  let am := Module.compHom (sections P r W) (P.base.scheme.left.presheaf.map i.op).hom
  have tw : IsScalarTower (downstairs P U) (downstairs P W) (sections P r W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have t := affineRes P r i hU hW
  exact ⟨t.basis b, t.basis_apply b⟩

/-- The invariant sheaf is Zariski locally free of the specified rank. -/
public theorem locallyFree : MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry.IsBundle
    (invariantModule P r) n := by
  intro x
  obtain ⟨U, hx, hU, ⟨b⟩⟩ := basis_near P r x
  have hi := basisMap_chart_iso P r hU b
  exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app (invariantModule P r) ≪≫
    (asIso (basisMap U b)).symm⟩⟩

end MotivicPermutationDescent
