/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
public import MathlibExt.AlgebraicGeometry.Modules.IsFrameOn
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.NativeTensorComparisons

/-!
# The algebraic dual of a line bundle

The internal Hom into the structure sheaf represents pairings out of the sheafified tensor
product. On a trivializing open, the functional taking a section to its frame coordinate is a
frame of this internal Hom: a functional is determined by its value on the original frame.
For any dual representing these pairings, each local frame of the line bundle has a dual frame
on the same open whose evaluation on the given frame is `1`.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries LineBundleTaskContracts MetrizedLineOperationModels
open Scheme.Modules

set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

variable {S : Scheme.{0}} {L : S.Modules} {U V W : S.Opens}

private abbrev dualSheaf (L : S.Modules) : S.Modules :=
  ⟨PresheafOfModules.ihom L.val (structureModule S).val,
    PresheafOfModules.isSheaf_ihom _ _ (structureModule S).isSheaf⟩

private abbrev frameAt (s : Γ(L, U)) (h : V ≤ U) : Γ(L, V) :=
  L.presheaf.map (homOfLE h).op s

private lemma map_frameAt (s : Γ(L, U)) (h : V ≤ U) (i : W ⟶ V) :
    L.presheaf.map i.op (frameAt s h) = frameAt s (i.le.trans h) := by
  change (L.presheaf.map _ ≫ L.presheaf.map _) s = _
  rw [← L.presheaf.map_comp]
  rfl

private def coord {s : Γ(L, U)} (hs : IsFrameOn s U) (h : V ≤ U) : Γ(L, V) ≃ₗ[Γ(S, V)] Γ(S, V) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (frameAt s h)) (hs h h)).symm

private lemma coord_smul_frame {s : Γ(L, U)} (hs : IsFrameOn s U) (h : V ≤ U) (a : Γ(S, V)) :
    coord hs h (a • frameAt s h) = a := (coord hs h).apply_symm_apply a

private lemma coord_res {s : Γ(L, U)} (hs : IsFrameOn s U) (h : V ≤ U) (i : W ⟶ V)
    (m : Γ(L, V)) : coord hs (i.le.trans h) (L.presheaf.map i.op m) =
      S.presheaf.map i.op (coord hs h m) := by
  obtain ⟨a, rfl⟩ := (hs h h).surjective m
  change coord hs _ (L.presheaf.map i.op (a • frameAt s h)) =
    S.presheaf.map i.op (coord hs h (a • frameAt s h))
  rw [L.map_smul, map_frameAt, coord_smul_frame, coord_smul_frame]

-- Coordinate extraction on all smaller opens is a section of the internal Hom.
private def dualFrame {s : Γ(L, U)} (hs : IsFrameOn s U) : Γ(dualSheaf L, U) :=
  ⟨{ app := fun Y ↦ AddCommGrpCat.ofHom (coord hs Y.unop.hom.le).toLinearMap.toAddMonoidHom
     naturality := fun {Y Z} f ↦ by
       ext m
       exact coord_res hs Y.unop.hom.le f.unop.left m },
    fun Y a ↦ by
      ext m
      exact (coord hs Y.unop.hom.le).map_smul a m⟩

private lemma dualFrame_isFrame {s : Γ(L, U)} (hs : IsFrameOn s U) :
    IsFrameOn (dualFrame hs) U := by
  intro W hW _
  let ev (θ : Γ(dualSheaf L, W)) : Γ(S, W) :=
    PresheafOfModules.ihomEval θ (frameAt s hW)
  have ev_smul (a : Γ(S, W)) : ev (a • frameAt (dualFrame hs) hW) = a := by
    change coord hs hW (S.presheaf.map (𝟙 W).op a • frameAt s hW) = a
    rw [coord_smul_frame, op_id, S.presheaf.map_id]
    rfl
  refine ⟨fun a b e ↦ (ev_smul a).symm.trans ((congrArg ev e).trans (ev_smul b)), fun θ ↦ ?_⟩
  refine ⟨ev θ, Subtype.ext ?_⟩
  apply NatTrans.ext
  funext Y
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro m
  let i := Y.unop.hom
  let evalY (z : Γ(L, Y.unop.left)) : Γ(S, Y.unop.left) := θ.1.app Y z
  let j : Y.unop ⟶ Over.mk (𝟙 W) := Over.homMk i (by simp [i])
  have hn := ConcreteCategory.congr_hom (θ.1.naturality j.op) (frameAt s hW)
  change evalY (L.presheaf.map i.op (frameAt s hW)) = S.presheaf.map i.op (ev θ) at hn
  rw [map_frameAt] at hn
  obtain ⟨a, rfl⟩ := (hs (i.le.trans hW) (i.le.trans hW)).surjective m
  have hlin := ConcreteCategory.congr_hom (θ.2 Y a) (frameAt s (i.le.trans hW))
  change evalY (a • frameAt s (i.le.trans hW)) = a * evalY (frameAt s (i.le.trans hW)) at hlin
  change coord hs (i.le.trans hW) (S.presheaf.map i.op (ev θ) • (a • frameAt s (i.le.trans hW))) =
    evalY (a • frameAt s (i.le.trans hW))
  rw [smul_smul, coord_smul_frame, hlin, hn, mul_comm]

private lemma dual_isLine (hL : IsLineBundle L) : IsLineBundle (dualSheaf L) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hL x
  obtain ⟨s, hs⟩ := exists_isFrameOn_of_pullback_iso_unit U e
  let t := dualFrame hs
  have ht := dualFrame_isFrame hs
  let f := smulSectionHom U t
  have hf : IsIso f := Hom.isIso_iff_isIso_app.mpr fun V ↦ by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    have eqn : (fun a : Γ(U, V) ↦ f.app V a) = ((dualSheaf L).restrictAppIso U.ι V).inv ∘
        (fun a : Γ(S, U.ι ''ᵁ V) ↦ a • frameAt t (U.ι_image_le V)) ∘ (U.ι.appIso V).inv :=
      funext (smulSectionHom_app_apply U t V)
    change Function.Bijective (fun a : Γ(U, V) ↦ f.app V a)
    rw [eqn]
    exact (ConcreteCategory.bijective_of_isIso _).comp
      ((ht (U.ι_image_le V) (U.ι_image_le V)).comp (ConcreteCategory.bijective_of_isIso _))
  exact ⟨U, hx, ⟨((restrictFunctorIsoPullback U.ι).app _).symm ≪≫ (asIso f).symm⟩⟩

-- Uncurrying on presheaves followed by sheafification gives precisely the tensor pairing.
private def pairingEquiv (L T : S.Modules) :
    (CurvePositivity.moduleTensor S L T ⟶ structureModule S) ≃ (T ⟶ dualSheaf L) :=
  ((NativeTensorComparisons.moduleAdjunction S).homEquiv _ _).trans
    (PresheafOfModules.ihomHomEquiv.trans
      ((SheafOfModules.fullyFaithfulForget S.ringCatSheaf).homEquiv
        (X := T) (Y := dualSheaf L)).symm)

private lemma pairing_natural {T T' : S.Modules} (f : T ⟶ T')
    (b : CurvePositivity.moduleTensor S L T' ⟶ structureModule S) :
    pairingEquiv L T (tensorMap (𝟙 L) f ≫ b) = f ≫ pairingEquiv L T' b := by
  apply (SheafOfModules.forget S.ringCatSheaf).map_injective
  rw [tensorMap_eq, (forgetModules S).map_id L, id_tensorHom]
  let adj := NativeTensorComparisons.moduleAdjunction S
  change PresheafOfModules.curry ((adj.homEquiv _ _) ((sheafifyModules S).map _ ≫ b)) =
    f.val ≫ PresheafOfModules.curry ((adj.homEquiv _ _) b)
  rw [adj.homEquiv_naturality_left]
  exact PresheafOfModules.curry_naturality_left _ _

/-- Every line bundle `P` on a scheme has a line bundle `N` and a pairing of `P` and `N` with values
in the structure sheaf such that every local frame of `P` pairs to `1` with some section of `N` on
the same open. -/
public theorem exists_dualPairing {P : S.Modules} (hP : IsLineBundle P) :
    ∃ (N : S.Modules) (_ : IsLineBundle N)
      (b : CurvePositivity.moduleTensor S P N ⟶ structureModule S),
        ∀ (U : S.Opens) (s : Γ(P, U)), IsFrameOn s U → ∃ t : Γ(N, U),
          b.app U (MetrizedFibrePowerModels.tensorSectionAt P N U s t) = (1 : Γ(S, U)) := by
  let N := dualSheaf P
  let α : P.val ⊗ N.val ⟶ (structureModule S).val := PresheafOfModules.uncurry (𝟙 N.val)
  let e := (NativeTensorComparisons.moduleAdjunction S).homEquiv
    ((forgetModules S).obj P ⊗ (forgetModules S).obj N) (structureModule S)
  refine ⟨N, dual_isLine hP, e.symm α, fun U s hs ↦ ⟨dualFrame hs, ?_⟩⟩
  have hα := e.apply_symm_apply α
  rw [Adjunction.homEquiv_unit] at hα
  refine (congrArg (fun φ : P.val ⊗ N.val ⟶ (structureModule S).val ↦
    φ.app (op U) (s ⊗ₜ dualFrame hs)) hα).trans ?_
  have hs' : (1 : Γ(S, U)) • P.presheaf.map (homOfLE le_rfl).op s = s := by
    rw [one_smul]
    exact congrArg (fun φ ↦ φ s) (P.presheaf.map_id (op U))
  exact (congrArg (coord hs le_rfl) hs'.symm).trans (coord_smul_frame hs le_rfl 1)

/-- The actual algebraic dual is fixed by full module-sheaf evaluation. It needs no norm on `K`. -/
public def lineDual (K : Type) [Field K] (X : Over (Spec (.of K))) (L : X.left.Modules)
    (hL : IsLineBundle L) : DualLine K X L where
  line := dualSheaf L
  isLine := dual_isLine hL
  evaluation := (pairingEquiv L _).symm (𝟙 _)
  universal T := by
    convert (pairingEquiv L T).symm.bijective using 1
    funext f
    apply (pairingEquiv L T).injective
    rw [pairing_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id]

/-- A local frame has a dual frame pairing to one under any representing evaluation. -/
public theorem exists_normalized_dualFrame {K : Type} [Field K] {X : Over (Spec (.of K))}
    {L : X.left.Modules} (D : DualLine K X L) {U : X.left.Opens} {s : Γ(L, U)}
    (hs : IsFrameOn s U) : ∃ t : Γ(D.line, U), IsFrameOn t U ∧
      D.evaluation.app U (MetrizedFibrePowerModels.tensorSectionAt L D.line U s t) =
        (1 : Γ(X.left, U)) := by
  let g := pairingEquiv L D.line D.evaluation
  have hg : IsIso g := isIso_of_yoneda_map_bijective g fun T ↦ by
    have eqn : (fun f : T ⟶ D.line ↦ f ≫ g) =
        pairingEquiv L T ∘ (fun f ↦ tensorMap (𝟙 L) f ≫ D.evaluation) :=
      funext fun f ↦ (pairing_natural f D.evaluation).symm
    rw [eqn]
    exact (pairingEquiv L T).bijective.comp (D.universal T)
  let t := (inv g).app U (dualFrame hs)
  refine ⟨t, ?_, ?_⟩
  · intro W hW _
    have eqn : (fun a : Γ(X.left, W) ↦ a • frameAt t hW) = (inv g).app W ∘
        (fun a : Γ(X.left, W) ↦ a • frameAt (dualFrame hs) hW) := by
      funext a
      rw [Function.comp_apply, Hom.app_smul]
      exact congrArg (a • ·) (NatTrans.naturality_apply (inv g).mapPresheaf (homOfLE hW).op _).symm
    exact eqn ▸ (ConcreteCategory.bijective_of_isIso _).comp ((dualFrame_isFrame hs) hW hW)
  · let b := ((NativeTensorComparisons.moduleAdjunction X.left).homEquiv _ _) D.evaluation
    have h := congrArg (fun q ↦ (q.app (op U)) (s ⊗ₜ[Γ(X.left, U)] t))
      (PresheafOfModules.uncurry_curry b)
    change PresheafOfModules.ihomEval (g.app U t) s = D.evaluation.app U _ at h
    refine h.symm.trans ?_
    have ht : g.app U t = dualFrame hs := by
      change (inv g ≫ g).app U _ = _
      rw [IsIso.inv_hom_id]
      rfl
    rw [ht]
    change coord hs (le_refl U) s = 1
    apply (coord hs (le_refl U)).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    change s = (1 : Γ(X.left, U)) • L.presheaf.map (𝟙 U).op s
    simp

end WantedExt.AlgebraicGeometry.MetrizedLineOperations
