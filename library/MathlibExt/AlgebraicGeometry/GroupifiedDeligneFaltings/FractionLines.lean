/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ParabolicSheafCategories
public import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
public import MathlibExt.AlgebraicGeometry.SchemeModulesIsFrameOn

/-!
# Internal Hom between line bundles and its evaluation pairing

For two line bundles on a scheme, their internal Hom is again a line bundle, and tensoring it
with the source line recovers the target by evaluation.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Scheme.Modules

open MathlibExt.AlgebraicGeometry.GeometricHiggsFamilies (localTensor)
universe u

namespace FractionDescent

noncomputable section

variable {X : Scheme.{u}} {L N : X.Modules} {U V : X.Opens}

/-- The sheaf of local module maps from `L` to `N`, representing the line quotient `N/L`. -/
def quotientModule (L N : X.Modules) : X.Modules :=
  ⟨PresheafOfModules.ihom L.val N.val, PresheafOfModules.isSheaf_ihom _ _ N.isSheaf⟩

/-- Restriction of a module section along an inclusion of opens. -/
abbrev res {M : X.Modules} (h : V ≤ U) (x : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op x

/-- Successive restrictions to smaller opens compose. -/
lemma res_trans {M : X.Modules} {W : X.Opens} (h : V ≤ U) (k : W ≤ V) (s : Γ(M, U)) :
    res k (res h s) = res (k.trans h) s := by
  change (M.presheaf.map _ ≫ M.presheaf.map _) _ = _
  rw [← Functor.map_comp]; rfl

private def coordinates {s : Γ(L, U)} (hs : IsFrameOn s U) (h : V ≤ U) :
    Γ(L, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (res h s)) (hs h h)).symm

private lemma coord_res {s : Γ(L, U)} (hs : IsFrameOn s U) (h : V ≤ U) {W : X.Opens}
    (k : W ≤ V) (x : Γ(L, V)) :
    coordinates hs (k.trans h) (res k x) = X.presheaf.map (homOfLE k).op (coordinates hs h x) := by
  obtain ⟨a, rfl⟩ := (hs h h).2 x
  dsimp only [res]
  rw [L.map_smul]
  change coordinates hs _ (_ • res k (res h s)) = _
  rw [res_trans]
  exact ((coordinates hs _).apply_symm_apply _).trans
    (congrArg (X.presheaf.map (homOfLE k).op) ((coordinates hs h).apply_symm_apply a).symm)

private def sendFrame {s : Γ(L, U)} (hs : IsFrameOn s U) (t : Γ(N, U)) : Γ(quotientModule L N, U) :=
  ⟨{ app := fun Y ↦ AddCommGrpCat.ofHom
       (((LinearMap.toSpanSingleton _ _ (res Y.unop.hom.le t)).comp
         (coordinates hs Y.unop.hom.le).toLinearMap).toAddMonoidHom)
     naturality := fun {Y Z} f ↦ by
       ext x
       change coordinates hs Z.unop.hom.le (res f.unop.left.le x) • res Z.unop.hom.le t =
         N.presheaf.map f.unop.left.op (coordinates hs Y.unop.hom.le x • res Y.unop.hom.le t)
       rw [N.map_smul]
       exact congrArg₂ (fun (a : Γ(X, Z.unop.left)) (n : Γ(N, Z.unop.left)) ↦ a • n)
         (coord_res hs Y.unop.hom.le f.unop.left.le x) (res_trans Y.unop.hom.le f.unop.left.le
           t).symm },
    fun Y r ↦ by
      ext x
      change Γ(X, Y.unop.left) at r
      change Γ(L, Y.unop.left) at x
      change coordinates hs Y.unop.hom.le ((r : Γ(X, Y.unop.left)) • (x : Γ(L, Y.unop.left))) •
        res Y.unop.hom.le t = (r : Γ(X, Y.unop.left)) • (coordinates hs Y.unop.hom.le x • res
          Y.unop.hom.le t)
      exact (congrArg (fun a : Γ(X, Y.unop.left) ↦ a • res Y.unop.hom.le t)
        ((coordinates hs Y.unop.hom.le).map_smul (r : Γ(X, Y.unop.left)) x)).trans
        (mul_smul (r : Γ(X, Y.unop.left)) _ _)⟩

private def app {B M : X.Modules} {W : X.Opens} (θ : Γ(quotientModule B M, W))
    (Y : (Over W)ᵒᵖ) (x : Γ(B, Y.unop.left)) : Γ(M, Y.unop.left) := θ.1.app Y x

private def eval {B M : X.Modules} {W : X.Opens} (θ : Γ(quotientModule B M, W))
    (x : Γ(B, W)) : Γ(M, W) := app θ (op (Over.mk (𝟙 W))) x

private lemma eval_injective {s : Γ(L, U)} (hs : IsFrameOn s U) (h : V ≤ U) :
    Function.Injective (fun θ : Γ(quotientModule L N, V) ↦ eval θ (res h s)) := by
  intro φ ψ heq
  apply Subtype.ext
  apply NatTrans.ext
  funext Y
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  let j := Y.unop.hom
  let i : Y.unop ⟶ Over.mk (𝟙 V) := Over.homMk j (by simp [j])
  have frameImage (θ : Γ(quotientModule L N, V)) :
      app θ Y (res (j.le.trans h) s) = res j.le (eval θ (res h s)) := by
    rw [← res_trans h j.le s]
    exact ConcreteCategory.congr_hom (θ.1.naturality i.op) (res h s)
  obtain ⟨r, rfl⟩ := (hs (j.le.trans h) (j.le.trans h)).2 x
  have linear (θ : Γ(quotientModule L N, V)) :
      app θ Y (r • res (j.le.trans h) s) = r • app θ Y (res (j.le.trans h) s) :=
    ConcreteCategory.congr_hom (θ.2 Y r) (res (j.le.trans h) s)
  change app φ Y (r • res (j.le.trans h) s) = app ψ Y (r • res (j.le.trans h) s)
  rw [linear, linear, frameImage, frameImage]
  exact congrArg (fun n : Γ(N, V) ↦ r • res j.le n) heq

private lemma eval_frame_multiple {s : Γ(L, U)} (hs : IsFrameOn s U) (t : Γ(N, U))
    (h : V ≤ U) (a : Γ(X, V)) :
    eval (a • res h (sendFrame hs t)) (res h s) = a • res h t := by
  change coordinates hs h (X.presheaf.map (𝟙 V).op a • res h s) • res h t = _
  rw [op_id, X.presheaf.map_id]
  exact congrArg (fun c : Γ(X, V) ↦ c • res h t) ((coordinates hs h).apply_symm_apply a)

private lemma isFrame_sendFrame {s : Γ(L, U)} (hs : IsFrameOn s U) {t : Γ(N, U)} (ht : IsFrameOn t
    U) :
    IsFrameOn (sendFrame hs t) U := by
  intro V h _
  constructor
  · intro a b hab
    apply (ht h h).1
    exact (eval_frame_multiple hs t h a).symm.trans ((congrArg (fun θ ↦ eval θ (res h s)) hab).trans
      (eval_frame_multiple hs t h b))
  · intro θ
    obtain ⟨r, hr⟩ := (ht h h).2 (eval θ (res h s))
    exact ⟨r, eval_injective hs h ((eval_frame_multiple hs t h r).trans hr)⟩

/-- The internal Hom between two line bundles is locally free of rank one. -/
lemma isLine_quotient {B M : X.Modules} (hb : IsLineBundle B) (hm : IsLineBundle M) :
    IsLineBundle (quotientModule B M) := by
  intro x
  obtain ⟨U, hU, ⟨e⟩⟩ := hb x
  obtain ⟨V, hV, ⟨e'⟩⟩ := hm x
  obtain ⟨s, hs⟩ := exists_isFrameOn_of_pullback_iso_unit U e
  obtain ⟨t, ht⟩ := exists_isFrameOn_of_pullback_iso_unit V e'
  have hf := isFrame_sendFrame ((hs.map (homOfLE (inf_le_left : U ⊓ V ≤ U))).mono inf_le_left)
    ((ht.map (homOfLE (inf_le_right : U ⊓ V ≤ V))).mono inf_le_right)
  exact ⟨U ⊓ V, ⟨hU, hV⟩, hf.nonempty_pullback_iso_unit _ le_rfl le_rfl⟩

open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies
open MathlibExt.AlgebraicGeometry.NativeTensorComparisons
open CategoryTheory.MonoidalCategory

private lemma locallyIso {B M : X.Modules} (f : B ⟶ M)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W ≤ V, Function.Bijective (f.app W)) : IsIso f := by
  let J := Opens.grothendieckTopology X
  let g := ((SheafOfModules.toSheaf _).map f).hom
  have hi : Presheaf.IsLocallyInjective J g := by
    constructor
    intro W y z hyz x hx
    obtain ⟨V, hv, hh⟩ := h x
    let i : V ⊓ W.unop ⟶ W.unop := homOfLE inf_le_right
    refine ⟨_, i, (hh _ inf_le_left).1 ?_, hv, hx⟩
    exact ((NatTrans.naturality_apply f.mapPresheaf i.op y).trans
      ((congrArg (M.presheaf.map i.op) hyz).trans (NatTrans.naturality_apply f.mapPresheaf i.op
        z).symm))
  have hs : Presheaf.IsLocallySurjective J g := by
    constructor
    intro W y x hx
    obtain ⟨V, hv, hh⟩ := h x
    let i : V ⊓ W ⟶ W := homOfLE inf_le_right
    obtain ⟨z, hz⟩ := (hh _ inf_le_left).2 (M.presheaf.map i.op y)
    exact ⟨_, i, ⟨z, hz⟩, hv, hx⟩
  have hg : IsIso ((SheafOfModules.toSheaf _).map f) :=
    (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨hi, hs⟩
  apply Hom.isIso_iff_isIso_app.mpr
  intro W
  change IsIso (((SheafOfModules.toSheaf _).map f).hom.app (op W))
  infer_instance

/-- Currying a sheafified tensor pairing gives a morphism to the internal Hom. -/
def pairing (B N M : X.Modules) :
    (moduleTensor X B M ⟶ N) ≃ (M ⟶ quotientModule B N) :=
  ((moduleAdjunction X).homEquiv _ _).trans
    (PresheafOfModules.ihomHomEquiv.trans
      ((SheafOfModules.fullyFaithfulForget X.ringCatSheaf).homEquiv
        (X := M) (Y := quotientModule B N)).symm)

/-- Evaluate a local homomorphism on a section of its source. -/
def evaluation (B N : X.Modules) : moduleTensor X B (quotientModule B N) ⟶ N :=
  (pairing B N _).symm (𝟙 _)

private lemma iso_of_maps_frames {B M : X.Modules} (f : B ⟶ M)
    (h : ∀ x : X, ∃ (U : X.Opens) (s : Γ(B, U)), x ∈ U ∧ IsFrameOn s U ∧
      IsFrameOn (f.app U s) U) : IsIso f := by
  apply locallyIso
  intro x
  obtain ⟨U, s, hx, hs, ht⟩ := h x
  refine ⟨U, hx, fun W hW ↦ ?_⟩
  have comp : f.app W ∘ (fun r : Γ(X, W) ↦ r • res hW s) =
      fun r : Γ(X, W) ↦ r • res hW (f.app U s) := by
    funext r
    exact (f.app_smul r (res hW s)).trans (congrArg (r • ·)
      (NatTrans.naturality_apply f.mapPresheaf (homOfLE hW).op s))
  exact (Function.Bijective.of_comp_iff _ (hs hW hW)).1 (comp.symm ▸ ht hW hW)

open scoped TensorProduct

private lemma eval_tensorElem {B M : X.Modules} (s : Γ(B, U)) (t : Γ(quotientModule B M, U)) :
    (evaluation B M).app U (localTensor _ _ _ s t) = eval t s := by
  let F := moduleAdjunction X
  let H := quotientModule B M
  let k : B.val ⊗ H.val ⟶ M.val := PresheafOfModules.uncurry (𝟙 H.val)
  have key : F.unit.app (B.val ⊗ H.val) ≫ (forgetModules X).map (evaluation B M) = k :=
    (F.homEquiv _ _).apply_symm_apply k
  exact congrArg (fun g : B.val ⊗ H.val ⟶ M.val ↦ g.app' (op U) (s ⊗ₜ[Γ(X, U)] t)) key

private lemma tensorSections_eq {B M : X.Modules} (s : Γ(B, U)) (t : Γ(M, U)) :
    tensorSections s t = (moduleTensorIso B M).hom.app U (localTensor _ _ _ s t) := rfl

private lemma res_self {B : X.Modules} (s : Γ(B, U)) : res (le_refl U) s = s :=
  ConcreteCategory.congr_hom (B.presheaf.map_id (op U)) s

private lemma eval_sendFrame {B M : X.Modules} {s : Γ(B, U)} (hs : IsFrameOn s U) (t : Γ(M, U)) :
    eval (sendFrame hs t) s = t := by
  have e := eval_frame_multiple hs t (le_refl U) 1
  simpa only [res_self, one_smul] using e

/-- Evaluation recovers the numerator line after tensoring by the denominator line. -/
lemma evaluation_isIso {B M : X.Modules} (hb : IsLineBundle B) (hm : IsLineBundle M) :
    IsIso (evaluation B M) := by
  let H := quotientModule B M
  let e := moduleTensorIso B H
  let f := e.inv ≫ evaluation B M
  have hIso : IsIso f := by
    apply iso_of_maps_frames
    intro x
    obtain ⟨U, hx, ⟨i⟩⟩ := hb x
    obtain ⟨V, hy, ⟨j⟩⟩ := hm x
    obtain ⟨s, hs⟩ := exists_isFrameOn_of_pullback_iso_unit U i
    obtain ⟨t, ht⟩ := exists_isFrameOn_of_pullback_iso_unit V j
    let W := U ⊓ V
    let s' := res (inf_le_left : W ≤ U) s
    let t' := res (inf_le_right : W ≤ V) t
    have hs' : IsFrameOn s' W := (hs.map (homOfLE inf_le_left)).mono inf_le_left
    have ht' : IsFrameOn t' W := (ht.map (homOfLE inf_le_right)).mono inf_le_right
    let q := sendFrame hs' t'
    refine ⟨W, tensorSections s' q, ⟨hx, hy⟩, hs'.tensorSections (isFrame_sendFrame hs' ht'), ?_⟩
    have h : f.app W (tensorSections s' q) = t' := by
      rw [tensorSections_eq]
      change ((e.hom ≫ e.inv ≫ evaluation B M).app W) (localTensor _ _ _ s' q) = _
      rw [e.hom_inv_id_assoc, eval_tensorElem]
      exact eval_sendFrame hs' t'
    rw [h]; exact ht'
  exact IsIso.of_isIso_comp_left e.inv (evaluation B M)

end
end FractionDescent

end
