/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import MathlibExt.AlgebraicGeometry.CurveVectorBundles
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure

@[expose] public noncomputable section

/-!
# Pullback and quasi-coherence of vector bundles

A sheaf of modules isomorphic to a vector bundle of rank `r` is a vector bundle of rank `r`, the
pullback of a vector bundle is a vector bundle of the same rank, and vector bundles are
quasi-coherent.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.AffineVanishing
open MathlibExt.AlgebraicGeometry.CoherentClosure

universe u

-- The pullback of the trivial bundle of rank `r` is the trivial bundle of rank `r`.
def pullbackTrivialBundleIso {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ) :
    (Scheme.Modules.pullback f).obj (trivialBundle Y r) ≅ trivialBundle X r :=
  PreservesCoproduct.iso (Scheme.Modules.pullback f) _ ≪≫
    Sigma.mapIso fun _ ↦ pullbackStructureModuleIso f

-- A sheaf of modules isomorphic to a vector bundle is a vector bundle.
theorem vb_of_iso {X : Scheme.{u}} {E F : X.Modules} {r : ℕ} (h : IsVectorBundle E r)
    (e : E ≅ F) : IsVectorBundle F r := fun x ↦ by
  obtain ⟨U, hx, ⟨i⟩⟩ := h x
  exact ⟨U, hx, ⟨(Scheme.Modules.pullback U.ι).mapIso e.symm ≪≫ i⟩⟩

-- The trivial bundle is a vector bundle.
theorem isVectorBundle_trivialBundle (X : Scheme.{u}) (r : ℕ) :
    IsVectorBundle (trivialBundle X r) r := fun _ ↦
  ⟨⊤, trivial, ⟨pullbackTrivialBundleIso _ r⟩⟩

-- The pullback of a vector bundle of rank `r` is a vector bundle of rank `r`.
theorem vb_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {E : Y.Modules} {r : ℕ}
    (h : IsVectorBundle E r) : IsVectorBundle ((Scheme.Modules.pullback f).obj E) r := fun x ↦ by
  obtain ⟨U, hx, ⟨i⟩⟩ := h (f x)
  refine ⟨f ⁻¹ᵁ U, hx, ⟨?_⟩⟩
  exact (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app E ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app E ≪≫
    ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app E).symm ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso i ≪≫ pullbackTrivialBundleIso _ r

-- A vector bundle is quasi-coherent.
theorem vb_isQuasicoherent {X : Scheme.{u}} {E : X.Modules} {r : ℕ}
    (h : IsVectorBundle E r) : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) E := by
  have key : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      Nonempty (SheafOfModules.Presentation (SheafOfModules.over E W)) := by
    intro x
    obtain ⟨U, hx, ⟨i⟩⟩ := h x
    obtain ⟨W, hW, hxW, hWU⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hx
    have hW' : IsAffineOpen W := hW
    refine ⟨W, hxW, nonempty_presentation_over E hW' ?_⟩
    have hr : hW'.fromSpec.opensRange ≤ U.ι.opensRange := by
      rw [hW'.opensRange_fromSpec, Scheme.Opens.opensRange_ι]
      exact hWU
    let g := IsOpenImmersion.lift U.ι hW'.fromSpec hr
    have hg : g ≫ U.ι = hW'.fromSpec := IsOpenImmersion.lift_fac _ _ _
    let e : (Scheme.Modules.restrictFunctor hW'.fromSpec).obj E ≅ trivialBundle _ r :=
      (Scheme.Modules.restrictFunctorIsoPullback _).app E ≪≫
        (Scheme.Modules.pullbackCongr hg.symm).app E ≪≫
        ((Scheme.Modules.pullbackComp g U.ι).app E).symm ≪≫
        (Scheme.Modules.pullback g).mapIso i ≪≫ pullbackTrivialBundleIso g r
    have ht : qc _ (trivialBundle (Spec Γ(X, W)) r) := by
      rw [qc_iff]
      have hf : SheafOfModules.IsQuasicoherent.{u} (SheafOfModules.free.{u}
          (R := (Spec Γ(X, W)).ringCatSheaf) (ULift.{u} (Fin r))) := inferInstance
      exact (SheafOfModules.isQuasicoherent.{u} (Spec Γ(X, W)).ringCatSheaf).prop_of_iso
        (Scheme.Modules.freeIsoTrivialBundle.{u} (X := Spec Γ(X, W)) r) hf
    exact (tilde.functor _).essImage.prop_of_iso e.symm ht
  choose W hxW hW using key
  let D : SheafOfModules.QuasicoherentData.{u} (R := X.ringCatSheaf) E :=
    { I := X
      X := W
      coversTop := by
        rw [Opens.coversTop_iff]
        exact top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxW x⟩
      presentation := fun x ↦ (hW x).some }
  exact D.isQuasicoherent

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
