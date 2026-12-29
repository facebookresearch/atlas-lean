/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exactness of extension from an affine open

Let `X` be a separated scheme and `W` an affine open of `X`. The functor that takes a module over
the ring of functions of `W` to the associated quasi-coherent module on `W`, extended to `X` along
the inclusion, takes short exact sequences to short exact sequences. The same holds for the
associated quasi-coherent module on the spectrum of a ring.
-/

public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.AffineModuleExactness

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

/-- An injective linear map induces a monomorphism of associated modules. This is a corollary of
`ModuleCat.mono_iff_injective` and `CoherentClosure.instPreservesFiniteLimitsTildeFunctor`. -/
theorem mono_tilde_map {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Injective f) : Mono (tilde.map f) := by
  have : Mono f := (ModuleCat.mono_iff_injective f).2 hf
  exact inferInstanceAs (Mono ((tilde.functor R).map f))

/-- An injective linear map induces injective maps on sections of the associated modules. This is a
corollary of `mono_tilde_map` and `SectionExt.injective_app_of_mono`. -/
theorem tilde_map_app_injective {R : CommRingCat.{u}} {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Injective f) (U : (Spec R).Opens) :
    Function.Injective ((tilde.map f).app U) := by
  have : Mono (tilde.map f) := mono_tilde_map f hf
  exact SectionExt.injective_app_of_mono (tilde.map f) U

/-- An epimorphism of quasi-coherent modules on the spectrum of a ring is surjective on global
sections. -/
private theorem app_top_surjective {R : CommRingCat.{u}} {F G : (Spec R).Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) [Epi φ] :
    Function.Surjective (φ.app ⊤) := by
  have h := (tilde.adjunction (R := R)).counit.naturality φ
  have : IsIso ((tilde.adjunction (R := R)).counit.app F) :=
    inferInstanceAs (IsIso F.fromTildeΓ)
  have : IsIso ((tilde.adjunction (R := R)).counit.app G) :=
    inferInstanceAs (IsIso G.fromTildeΓ)
  have h₁ : Epi ((tilde.functor R).map (moduleSpecΓFunctor.map φ)) := by
    have h₂ : (tilde.functor R).map (moduleSpecΓFunctor.map φ) =
        (tilde.adjunction (R := R)).counit.app F ≫ φ ≫
          inv ((tilde.adjunction (R := R)).counit.app G) := by
      rw [← Category.assoc, IsIso.eq_comp_inv]
      exact h
    rw [h₂]
    infer_instance
  have h₃ : Epi (moduleSpecΓFunctor.map φ) := (tilde.functor R).epi_of_epi_map h₁
  have h₄ := (ModuleCat.epi_iff_surjective (moduleSpecΓFunctor.map φ)).1 h₃
  exact h₄

/-- An epimorphism of quasi-coherent modules is surjective on the sections over an affine open. -/
theorem app_surjective_of_epi {Y : Scheme.{u}} {F G : Y.Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] (φ : F ⟶ G) [Epi φ] {U : Y.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (φ.app U) := by
  have : Epi ((Scheme.Modules.restrictFunctor hU.fromSpec).map φ) := inferInstance
  have h : Function.Surjective (φ.app (hU.fromSpec ''ᵁ ⊤)) :=
    app_top_surjective ((Scheme.Modules.restrictFunctor hU.fromSpec).map φ)
  rwa [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec] at h

/-- The preimage of an affine open under the inclusion of an affine open is affine. -/
private theorem isAffineOpen_preimage_fromSpec {X : Scheme.{u}} [X.IsSeparated] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (hU.fromSpec ⁻¹ᵁ V) := by
  have h : hU.fromSpec ⁻¹ᵁ V = hU.fromSpec ⁻¹ᵁ (U ⊓ V) := by
    rw [Scheme.Hom.preimage_inf, hU.fromSpec_preimage_self, top_inf_eq]
  rw [h]
  refine (hU.inf hV).preimage_of_isOpenImmersion hU.fromSpec ?_
  rw [hU.opensRange_fromSpec]
  exact inf_le_left

/-- Extension from an affine open of a separated scheme takes short exact sequences of modules to
short exact sequences. -/
theorem shortExact_map_tilde_pushforward {X : Scheme.{u}} [X.IsSeparated] {W : X.Opens}
    (hW : IsAffineOpen W) (S : ShortComplex (ModuleCat.{u} Γ(X, W))) (hS : S.ShortExact) :
    (S.map (tilde.functor _ ⋙ Scheme.Modules.pushforward hW.fromSpec)).ShortExact := by
  have hmono : Mono S.f := hS.mono_f
  have hepi : Epi S.g := hS.epi_g
  have h₁ : Mono (S.map (tilde.functor Γ(X, W))).f :=
    mono_tilde_map S.f ((ModuleCat.mono_iff_injective _).1 hmono)
  have h₂ : Epi (S.map (tilde.functor Γ(X, W))).g :=
    inferInstanceAs (Epi ((tilde.functor Γ(X, W)).map S.g))
  have h₃ : (S.map (tilde.functor Γ(X, W))).Exact :=
    hS.exact.map_of_epi_of_preservesCokernel _ hepi inferInstance
  have h₄ : Epi ((Scheme.Modules.pushforward hW.fromSpec).map
      ((tilde.functor Γ(X, W)).map S.g)) := by
    rw [Scheme.Modules.Hom.epi_iff_locallySurjective]
    intro U s x hx
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨V, hVU, hxV, app_surjective_of_epi ((tilde.functor Γ(X, W)).map S.g)
      (isAffineOpen_preimage_fromSpec hW hV) _⟩
  exact
    { exact := h₃.map_of_mono_of_preservesKernel (Scheme.Modules.pushforward hW.fromSpec) h₁
        inferInstance
      mono_f := inferInstanceAs (Mono ((Scheme.Modules.pushforward hW.fromSpec).map
        (S.map (tilde.functor Γ(X, W))).f))
      epi_g := h₄ }

end MathlibExt.AlgebraicGeometry.AffineModuleExactness
