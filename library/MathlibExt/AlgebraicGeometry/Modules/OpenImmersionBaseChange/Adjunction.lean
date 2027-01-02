/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Modules.OpenImmersionBaseChange.Basic
public import MathlibExt.AlgebraicGeometry.Modules.PullbackRestrictCommute

/-! Naturality and adjunction units of open-immersion module base change. -/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
universe u
namespace AlgebraicGeometry
variable {X Y U V : Scheme.{u}} (i : X ⟶ Y) (i' : U ⟶ V)
  (j : U ⟶ X) (k : V ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
  (H : IsPullback i' j k i)

/-- The open-immersion base-change comparison is natural in the module. -/
theorem openImmersionBaseChange_naturality
    {M N : X.Modules} (f : M ⟶ N) :
    (restrictFunctor k).map ((Scheme.Modules.pushforward i).map f) ≫
      (openImmersionBaseChangeIso i i' j k H N).hom =
    (openImmersionBaseChangeIso i i' j k H M).hom ≫
      (Scheme.Modules.pushforward i').map ((restrictFunctor j).map f) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let a := (eqToHom
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W.unop)).op
  exact (PresheafOfModules.naturality_apply f.val a x).symm

/-- After the pushforward commutation, the composed adjunction unit along `i` and `j` is the
composed unit along `k` and `i'` followed by the inverse pullback-restriction comparison. -/
private theorem openImmersionBaseChangePullbackIso_composed_unit (M : Y.Modules) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
      (Scheme.Modules.restrictAdjunction j)).unit.app M ≫
      (Scheme.pushforwardCommuteIso i j k i' H.w.symm).hom.app
        ((Scheme.Modules.pullback i ⋙ Scheme.Modules.restrictFunctor j).obj M) =
    ((Scheme.Modules.restrictAdjunction k).comp
      (Scheme.Modules.pullbackPushforwardAdjunction i')).unit.app M ≫
      (Scheme.Modules.pushforward i' ⋙ Scheme.Modules.pushforward k).map
        (Scheme.pullbackRestrictCommuteIso i j k i' H.w.symm M).inv :=
  Scheme.pullbackRestrictCommuteIso_unit i j k i' H.w.symm M

/-- The composed adjunction unit along `i` and `j`, followed by the pushforward commutation and
the pullback-restriction comparison, is the composed unit along `k` and `i'`. -/
private theorem openImmersionBaseChangePullbackIso_composed_unit_forward (M : Y.Modules) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
      (Scheme.Modules.restrictAdjunction j)).unit.app M ≫
      (Scheme.pushforwardCommuteIso i j k i' H.w.symm).hom.app
        ((Scheme.Modules.pullback i ⋙ Scheme.Modules.restrictFunctor j).obj M) ≫
      (Scheme.Modules.pushforward i' ⋙ Scheme.Modules.pushforward k).map
        (Scheme.pullbackRestrictCommuteIso i j k i' H.w.symm M).hom =
    ((Scheme.Modules.restrictAdjunction k).comp
      (Scheme.Modules.pullbackPushforwardAdjunction i')).unit.app M := by
  let e := Scheme.pullbackRestrictCommuteIso i j k i' H.w.symm M
  let R := Scheme.Modules.pushforward i' ⋙ Scheme.Modules.pushforward k
  have h := congrArg (fun a => a ≫ R.map e.hom)
    (openImmersionBaseChangePullbackIso_composed_unit i i' j k H M)
  have hcancel : R.map e.inv ≫ R.map e.hom = 𝟙 _ :=
    (R.map_comp _ _).symm.trans ((congrArg R.map e.inv_hom_id).trans (R.map_id _))
  exact h.trans ((Category.assoc _ _ _).trans
    ((congrArg (fun a =>
      ((Scheme.Modules.restrictAdjunction k).comp
        (Scheme.Modules.pullbackPushforwardAdjunction i')).unit.app M ≫ a) hcancel).trans
          (Category.comp_id _)))

/-- The pushforward comparison of the Cartesian square, followed by the pullback-restriction
comparison, carries the restricted adjunction unit of `i` to the adjunction unit of `i'`. -/
theorem openImmersionBaseChangePullbackIso_unit (M : Y.Modules) :
    (restrictFunctor k).map ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) ≫
      (openImmersionBaseChangeIso i i' j k H ((Scheme.Modules.pullback i).obj M)).hom ≫
      (Scheme.Modules.pushforward i').map
        (Scheme.pullbackRestrictCommuteIso i j k i' H.w.symm M).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction i').unit.app ((restrictFunctor k).obj M) := by
  let A := Scheme.Modules.restrictAdjunction k
  let Bi := Scheme.Modules.pullbackPushforwardAdjunction i
  let Bj := Scheme.Modules.restrictAdjunction j
  let Bc := Scheme.Modules.pullbackPushforwardAdjunction i'
  let R := Scheme.Modules.pushforward i'
  let e := Scheme.pullbackRestrictCommuteIso i j k i' H.w.symm M
  let β := openImmersionBaseChangeIso i i' j k H ((Scheme.Modules.pullback i).obj M)
  apply (A.homEquiv M (R.obj ((Scheme.Modules.pullback i').obj ((Scheme.Modules.restrictFunctor k).obj M)))).injective
  rw [Adjunction.homEquiv_unit]
  have h := openImmersionBaseChangePullbackIso_composed_unit_forward i i' j k H M
  have hβ : (Scheme.Modules.pushforward i).map
        (Bj.unit.app ((Scheme.Modules.pullback i).obj M)) ≫
      (Scheme.pushforwardCommuteIso i j k i' H.w.symm).hom.app
        ((Scheme.Modules.restrictFunctor j).obj ((Scheme.Modules.pullback i).obj M)) =
    A.unit.app ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)) ≫
      (Scheme.Modules.pushforward k).map β.hom := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let N := (Scheme.Modules.pullback i).obj M
    let A := (j ''ᵁ (j ⁻¹ᵁ (i ⁻¹ᵁ W.unop)))
    let B := i ⁻¹ᵁ (k ''ᵁ (k ⁻¹ᵁ W.unop))
    let C := j ''ᵁ (i' ⁻¹ᵁ (k ⁻¹ᵁ W.unop))
    let fA : Opposite.op (i ⁻¹ᵁ W.unop) ⟶ Opposite.op A :=
      (homOfLE (j.image_preimage_le (i ⁻¹ᵁ W.unop))).op
    let fB : Opposite.op (i ⁻¹ᵁ W.unop) ⟶ Opposite.op B :=
      (homOfLE (i.preimage_mono (k.image_preimage_le W.unop))).op
    let hBC : C = B := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H (k ⁻¹ᵁ W.unop)
    let fC : Opposite.op B ⟶ Opposite.op C := (eqToHom hBC).op
    have hAC : A = C := by
      apply TopologicalSpace.Opens.ext
      simp only [A, C, ← Scheme.Hom.comp_preimage, H.w]
    have hmap : fA ≫ (eqToHom hAC.symm).op = fB ≫ fC := Subsingleton.elim _ _
    have hmaps := ConcreteCategory.congr_hom
      ((N.presheaf.map_comp fA (eqToHom hAC.symm).op).symm.trans
        ((congrArg N.presheaf.map hmap).trans (N.presheaf.map_comp fB fC))) x
    change N.presheaf.map ((eqToHom hAC.symm).op) (N.presheaf.map fA x) =
      N.presheaf.map fC (N.presheaf.map fB x)
    exact hmaps
  have hn := A.unit.naturality (Bi.unit.app M)
  have hcomp : ((Bi.comp Bj).unit.app M) =
      Bi.unit.app M ≫ (Scheme.Modules.pushforward i).map
        (Bj.unit.app ((Scheme.Modules.pullback i).obj M)) :=
    Adjunction.comp_unit_app Bi Bj M
  have hcomp' : ((A.comp Bc).unit.app M) =
      A.unit.app M ≫ (Scheme.Modules.pushforward k).map
        (Bc.unit.app ((restrictFunctor k).obj M)) :=
    Adjunction.comp_unit_app A Bc M
  have htarget := (congrArg (fun z => z ≫
    (Scheme.pushforwardCommuteIso i j k i' H.w.symm).hom.app
      ((restrictFunctor j).obj ((Scheme.Modules.pullback i).obj M)) ≫
    (Scheme.Modules.pushforward i' ⋙ Scheme.Modules.pushforward k).map e.hom) hcomp).symm
  have hβ' := congrArg (fun z => Bi.unit.app M ≫ z ≫
    (Scheme.Modules.pushforward i' ⋙ Scheme.Modules.pushforward k).map e.hom) hβ
  have hN := congrArg (fun z => z ≫ (Scheme.Modules.pushforward k).map β.hom ≫
    (Scheme.Modules.pushforward k).map ((Scheme.Modules.pushforward i').map e.hom)) hn
  have hfinal : A.unit.app M ≫
      (Scheme.Modules.pushforward k).map ((restrictFunctor k).map (Bi.unit.app M)) ≫
      (Scheme.Modules.pushforward k).map β.hom ≫
      (Scheme.Modules.pushforward k).map ((Scheme.Modules.pushforward i').map e.hom) =
    A.unit.app M ≫ (Scheme.Modules.pushforward k).map
      (Bc.unit.app ((restrictFunctor k).obj M)) := by
    exact hN.symm.trans ((Category.assoc _ _ _).trans
      (hβ'.symm.trans (htarget.trans (h.trans hcomp'))))
  exact hfinal

end AlgebraicGeometry
