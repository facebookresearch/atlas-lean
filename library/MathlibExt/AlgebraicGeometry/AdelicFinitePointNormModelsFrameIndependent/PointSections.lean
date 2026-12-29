/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GenericSectionMaps
import MathlibExt.AlgebraicGeometry.LineBundlePullback

/-!
# Detecting a fibre by a local section

Pulling back a local trivialization to a one-point scheme gives an isomorphism. Its value
at one gives a nonzero section of the pulled-back line.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open GenericSectionMaps CoherentCurveLinearSeries

/-- **A nonzero pullback of a local frame.** If a morphism $f:Z\to Y$ has one-point
source, each line bundle on $Y$ admits a section near the image whose pullback is nonzero.

Source: local consequence of the line bundle definition and functoriality of pullback;
for the metric setting see [Yuan–Zhang, *Adelic line bundles on quasi-projective varieties*
(§3.4)][yuanZhangAdelicV9]. -/
public theorem exists_nonzero_pointSection {Z Y : Scheme.{0}} [Subsingleton Z] (f : Z ⟶ Y)
    (y : Z) {L : Y.Modules} (hL : IsLineBundle L) :
    ∃ (U : Y.Opens) (hx : f y ∈ U) (s : Γ(L, U)),
      localPullbackSection f L U ⊤ (fun z _ ↦ (Subsingleton.elim y z) ▸ hx) s ≠ 0 := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hL (f y)
  let W : Z.Opens := ⊤
  let i : W ≤ f ⁻¹ᵁ U := fun z _ ↦ (Subsingleton.elim y z) ▸ hx
  let a := f.resLE U W i
  let J := openSectionsIso (Over.mk Y.toSpecΓ) L U
  let s := J.hom (homSection (Over.mk U.toScheme.toSpecΓ) e.inv)
  let Q := (Scheme.Modules.pullback f).obj L
  let I := openSectionsIso (Over.mk Z.toSpecΓ) Q W
  let C := (Scheme.Modules.pullbackComp a U.ι).app L ≪≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι f i)).app L ≪≫
      ((Scheme.Modules.pullbackComp W.ι f).app L).symm
  let T := ((pullbackStructureModuleIso a).symm ≪≫ (Scheme.Modules.pullback a).mapIso e.symm) ≪≫ C
  have hs : topSectionHom U.toScheme _ (J.inv s) = e.inv :=
    (congrArg (topSectionHom U.toScheme _) (J.hom_inv_id_apply _)).trans
      (sectionHom_homSection _ _ _)
  have hval : localPullbackSection f L U W i s = I.hom (T.hom.app ⊤ (1 : Γ(W.toScheme, ⊤))) :=
    congrArg (fun q ↦ I.hom ((LineBundleTaskContracts.pullbackSection a q ≫ C.hom).app ⊤
      (1 : Γ(W.toScheme, ⊤)))) hs
  refine ⟨U, hx, s, ?_⟩
  intro hz
  have hzero := (ConcreteCategory.bijective_of_isIso I.hom).1
    (hval.symm.trans (hz.trans (map_zero I.hom.hom).symm))
  have hone : (1 : Γ(W.toScheme, ⊤)) = 0 :=
    (ConcreteCategory.bijective_of_isIso (T.hom.app ⊤)).1
      (hzero.trans (map_zero (T.hom.app ⊤).hom).symm)
  have hn := W.toScheme.evaluation_ne_zero_iff_mem_basicOpen ⟨y, trivial⟩ trivial (1 : Γ(W, ⊤))
  have hmem : (⟨y, trivial⟩ : W.toScheme) ∈ W.toScheme.basicOpen (1 : Γ(W, ⊤)) := by
    rw [Scheme.basicOpen_one]
    exact trivial
  exact (hn.mpr hmem) ((congrArg (W.toScheme.Γevaluation ⟨y, trivial⟩) hone).trans
    (map_zero (W.toScheme.Γevaluation ⟨y, trivial⟩).hom))

end WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels
