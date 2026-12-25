/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SymbolLineDetection
public import MathlibExt.AlgebraicGeometry.GenericSectionMaps

/-!
# Detecting sections via the given open pullback formula

The pullback on sections factors through a map between the two top open
subschemes. Remove those identifications before using field-valued points.
-/

public noncomputable section

open CategoryTheory Opposite
open _root_.AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.GenericSectionMaps

open CoherentCurveLinearSeries LineBundleTaskContracts

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} {M : Y.Modules}

private def onTop (M : Y.Modules) (s : Γ(M, ⊤)) :
    structureModule (⊤ : Y.Opens).toScheme ⟶
      (Scheme.Modules.pullback (⊤ : Y.Opens).ι).obj M :=
  topSectionHom _ _ ((openSectionsIso (Over.mk Y.toSpecΓ) M ⊤).inv s)

private theorem resLE_eq (f : X ⟶ Y) (s t : Γ(M, ⊤))
    (h : localPullbackSection f M ⊤ ⊤ (by simp) s =
      localPullbackSection f M ⊤ ⊤ (by simp) t) :
    (Scheme.Modules.pullback (f.resLE ⊤ ⊤ (by simp))).map (onTop M s) =
      (Scheme.Modules.pullback (f.resLE ⊤ ⊤ (by simp))).map (onTop M t) := by
  let a := f.resLE ⊤ ⊤ (by simp)
  let c := (Scheme.Modules.pullbackComp a (⊤ : Y.Opens).ι).hom.app M ≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι f (by simp))).hom.app M ≫
      (Scheme.Modules.pullbackComp (⊤ : X.Opens).ι f).inv.app M
  let W := (⊤ : X.Opens).toScheme
  let P := (Scheme.Modules.pullback (⊤ : X.Opens).ι).obj ((Scheme.Modules.pullback f).obj M)
  let E := openSectionsIso (Over.mk X.toSpecΓ) ((Scheme.Modules.pullback f).obj M) ⊤
  let ψ (x : Γ(M, ⊤)) : structureModule W ⟶ P := pullbackSection a (onTop M x) ≫ c
  have hu := congrArg E.inv h
  unfold localPullbackSection at hu
  dsimp only [E] at hu
  rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at hu
  change homSection (Over.mk W.toSpecΓ) (ψ s) = homSection (Over.mk W.toSpecΓ) (ψ t) at hu
  have he := congrArg (sectionHom (Over.mk W.toSpecΓ) P) hu
  rw [sectionHom_homSection, sectionHom_homSection] at he
  dsimp only [ψ, pullbackSection] at he
  have : IsIso c := by unfold c; infer_instance
  rw [cancel_mono, cancel_epi] at he
  exact he

private theorem map_eq_of_iso {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (e : F ≅ G) {U V : A} {a b : U ⟶ V} (h : F.map a = F.map b) :
    G.map a = G.map b := by
  rw [← cancel_epi (e.hom.app U), ← e.hom.naturality, ← e.hom.naturality, h]

private theorem map_eq_of_top {A B : Y.Modules} {a b : A ⟶ B} (g : X ⟶ Y)
    (h : (Scheme.Modules.pullback ((⊤ : X.Opens).ι ≫ g)).map a =
      (Scheme.Modules.pullback ((⊤ : X.Opens).ι ≫ g)).map b) :
    (Scheme.Modules.pullback g).map a = (Scheme.Modules.pullback g).map b := by
  have h' := map_eq_of_iso (Scheme.Modules.pullbackComp (⊤ : X.Opens).ι g).symm h
  let H := Scheme.Modules.pullback X.topIso.inv
  let e : Scheme.Modules.pullback (⊤ : X.Opens).ι ⋙ H ≅ 𝟭 _ :=
    Scheme.Modules.pullbackComp _ _ ≪≫ Scheme.Modules.pullbackCongr X.topIso.inv_hom_id ≪≫
      Scheme.Modules.pullbackId X
  exact map_eq_of_iso e (congrArg H.map h')

/-- Two global sections of a line bundle on an integral scheme in universe zero
agree if their open pullbacks on the top open agree at every field point in
the same universe. -/
theorem localPullbackSection_ext_field [IsIntegral Y] (hM : IsLineBundle M)
    {s t : Γ(M, ⊤)}
    (h : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ Y),
      localPullbackSection f M ⊤ ⊤ (by simp) s =
        localPullbackSection f M ⊤ ⊤ (by simp) t) : s = t := by
  let U := (⊤ : Y.Opens)
  have : Nonempty U.toScheme := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have he : onTop M s = onTop M t := by
    apply (hM.pullback U.ι).hom_ext_field
    intro K _ g
    apply map_eq_of_top g
    let f := g ≫ U.ι
    have eq : f.resLE ⊤ ⊤ (by simp) = (⊤ : (Spec (.of K)).Opens).ι ≫ g := by
      rw [← cancel_mono U.ι, Scheme.Hom.resLE_comp_ι, Category.assoc]
    rw [← eq]
    exact resLE_eq f s t (h K f)
  let E := openSectionsIso (Over.mk Y.toSpecΓ) M ⊤
  have hs (x : Γ(M, ⊤)) : E.hom (homSection (Over.mk U.toScheme.toSpecΓ) (onTop M x)) = x := by
    unfold onTop topSectionHom
    rw [homSection_sectionHom]
    exact E.inv_hom_id_apply x
  exact (hs s).symm.trans ((congrArg
    (fun k ↦ E.hom (homSection (Over.mk U.toScheme.toSpecΓ) k)) he).trans (hs t))

end MathlibExt.AlgebraicGeometry.GenericSectionMaps
