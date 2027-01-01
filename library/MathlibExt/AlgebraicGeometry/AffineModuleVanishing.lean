/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineModuleExactness
public import MathlibExt.AlgebraicGeometry.InjectiveTilde
public import MathlibExt.Algebra.Category.ModuleCat.Sheaf.FlasqueModules

import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Vanishing of cohomology for modules extended from an affine open

Let `X` be a separated scheme and `W` an affine open of `X` whose ring of functions is Noetherian.
There are no higher extensions of the structure sheaf of `X` by the quasi-coherent module on `W`
associated with a module over that ring, extended to `X` along the inclusion.
-/

public noncomputable section

universe w v₁ v₂ u₁ u₂ u

namespace MathlibExt.AlgebraicGeometry.AffineModuleVanishing

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MathlibExt.Algebra.Category.ModuleCat.FlasqueModules

/-- Let `Φ` be a functor between abelian categories that takes short exact sequences to short exact
sequences, and `A` an object of the target. If morphisms from `A` lift along the images of
epimorphisms, and there are no higher extensions of `A` by the images of injective objects, then
there are no higher extensions of `A` by the objects in the image of `Φ`. -/
theorem subsingleton_ext_of_injective {C : Type u₁} {D : Type u₂} [Category.{v₁} C]
    [Category.{v₂} D] [Abelian C] [Abelian D] [EnoughInjectives C] [HasExt.{w} D] (Φ : C ⥤ D)
    [Φ.PreservesZeroMorphisms] (A : D)
    (hΦ : ∀ S : ShortComplex C, S.ShortExact → (S.map Φ).ShortExact)
    (hinj : ∀ (J : C) [Injective J] (m : ℕ), Subsingleton (Abelian.Ext A (Φ.obj J) (m + 1)))
    (hlift : ∀ {M N : C} (f : M ⟶ N) [Epi f] (g : A ⟶ Φ.obj N),
      ∃ h : A ⟶ Φ.obj M, h ≫ Φ.map f = g) (n : ℕ) (M : C) :
    Subsingleton (Abelian.Ext A (Φ.obj M) (n + 1)) := by
  induction n generalizing M with
  | zero =>
    let S : ShortComplex C :=
      ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ A (hΦ S hS) x
      ((hinj (Injective.under M) 0).elim _ _) rfl
    obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 y
    obtain ⟨g, rfl⟩ := hlift (cokernel.π (Injective.ι M)) f
    have h : Abelian.Ext.mk₀ (g ≫ Φ.map (cokernel.π (Injective.ι M))) =
        (Abelian.Ext.mk₀ g).comp (Abelian.Ext.mk₀ (S.map Φ).g) (add_zero 0) :=
      (Abelian.Ext.mk₀_comp_mk₀ _ _).symm
    rw [h, Abelian.Ext.comp_assoc_of_second_deg_zero, (hΦ S hS).comp_extClass,
      Abelian.Ext.comp_zero]
  | succ n ih =>
    let S : ShortComplex C :=
      ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ A (hΦ S hS) x
      ((hinj (Injective.under M) (n + 1)).elim _ _) rfl
    have := ih (cokernel (Injective.ι M))
    rw [show y = 0 from this.elim _ _, Abelian.Ext.zero_comp]

/-- The extension of an injective module from an affine open with Noetherian ring of functions is
flasque. -/
theorem isFlasque_tilde_pushforward {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)
    [IsNoetherianRing Γ(X, W)] (J : ModuleCat.{u} Γ(X, W)) (hJ : Module.Injective Γ(X, W) J) :
    TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf X.ringCatSheaf).obj
      ((Scheme.Modules.pushforward hW.fromSpec).obj (tilde J))) where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    obtain ⟨x, hx⟩ := InjectiveTilde.toOpen_surjective J hJ (hW.fromSpec ⁻¹ᵁ V.unop) s
    refine ⟨tilde.toOpen J (hW.fromSpec ⁻¹ᵁ U.unop) x, ?_⟩
    exact congr($(tilde.toOpen_res J (hW.fromSpec ⁻¹ᵁ U.unop) (hW.fromSpec ⁻¹ᵁ V.unop)
      ((Opens.map hW.fromSpec.base).map i.unop)) x).trans hx

/-- The structure sheaf of a scheme, as a module over itself. -/
abbrev unitModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- There are no higher extensions of the structure sheaf by a module extended from an affine open
with Noetherian ring of functions. -/
theorem subsingleton_ext_unit_tilde_pushforward {X : Scheme.{u}} [X.IsSeparated] {W : X.Opens}
    (hW : IsAffineOpen W) [IsNoetherianRing Γ(X, W)] [HasExt.{w} X.Modules] (n : ℕ)
    (M : ModuleCat.{u} Γ(X, W)) :
    Subsingleton (Abelian.Ext (unitModule X)
      ((tilde.functor _ ⋙ Scheme.Modules.pushforward hW.fromSpec).obj M) (n + 1)) := by
  refine subsingleton_ext_of_injective (tilde.functor _ ⋙ Scheme.Modules.pushforward hW.fromSpec)
    (unitModule X) (AffineModuleExactness.shortExact_map_tilde_pushforward hW)
    (fun J hJ m ↦ ?_) (fun {M N} f _ g ↦ ?_) n M
  · have hJ' : Module.Injective Γ(X, W) J :=
      @Module.injective_module_of_injective_object Γ(X, W) J _ _ _ hJ
    have : HasExt.{w} (SheafOfModules.{u} X.ringCatSheaf) := ‹HasExt.{w} X.Modules›
    exact subsingleton_ext_unit.{w, u} (R := X.ringCatSheaf) m _
      (isFlasque_tilde_pushforward hW J hJ')
  · have : Epi (tilde.map f) := inferInstanceAs (Epi ((tilde.functor Γ(X, W)).map f))
    exact exists_unit_lift (R := X.ringCatSheaf)
      ((Scheme.Modules.pushforward hW.fromSpec).map (tilde.map f))
      (AffineModuleExactness.app_surjective_of_epi (tilde.map f) (isAffineOpen_top _)) g

end MathlibExt.AlgebraicGeometry.AffineModuleVanishing
