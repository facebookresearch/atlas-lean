/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundleMul
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSectionFacts
public import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
public import Mathlib.RingTheory.OrzechProperty

@[expose] public section

/-!
# Epimorphisms between vector bundles of the same rank

On an integral scheme, an epimorphism between vector bundles of the same rank is an isomorphism.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry

open MathlibExt.AlgebraicGeometry.CoherentClosure (appLin)

universe u

-- **Epimorphisms between vector bundles of the same rank are isomorphisms** on an integral
-- scheme.
theorem isIso_of_epi_of_isVectorBundle {X : Scheme.{u}} [IsIntegral X] {P Q : X.Modules} {r : ℕ}
    (hP : IsVectorBundle P r) (hQ : IsVectorBundle Q r) (ψ : P ⟶ Q) [Epi ψ] : IsIso ψ := by
  suffices Mono ψ from isIso_of_mono_of_epi ψ
  refine AffineVanishing.mono_of_injective_app ψ fun W ↦
    (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  by_cases hW : Nonempty W
  swap
  · have := subsingleton_of_isEmpty_opens P hW
    exact Subsingleton.elim _ _
  obtain ⟨⟨y, hy⟩⟩ := hW
  obtain ⟨Vp, hyVp, e, he⟩ := hP.exists_basis y
  obtain ⟨Vq, hyVq, f, hf⟩ := hQ.exists_basis y
  have hloc := (Scheme.Modules.Hom.epi_iff_locallySurjective ψ).mp inferInstance
  choose N hNle hyN hp using fun l ↦ hloc Vq (f l) y hyVq
  choose p hp using hp
  let O : X.Opens := W ⊓ Vp ⊓ Vq ⊓ ⨅ l, N l
  have hmemI : ∀ z, z ∈ (⨅ l, N l : X.Opens) ↔ ∀ l, z ∈ N l := fun z ↦ by
    change z ∈ (((⨅ l, N l : X.Opens)) : Set X) ↔ _
    rw [Opens.coe_iInf, Set.mem_iInter]
    rfl
  have hyO : y ∈ O := ⟨⟨⟨hy, hyVp⟩, hyVq⟩, (hmemI y).mpr hyN⟩
  have hON : ∀ l, O ≤ N l := fun l z hz ↦ (hmemI z).mp hz.2 l
  have hOVp : O ≤ Vp := fun z hz ↦ hz.1.1.2
  have hOVq : O ≤ Vq := fun z hz ↦ hz.1.2
  have hOW : O ≤ W := fun z hz ↦ hz.1.1.1
  have nat : ∀ {A B : X.Opens} (i : A ≤ B) (t : Γ(P, B)),
      ψ.app A (P.presheaf.map (homOfLE i).op t) = Q.presheaf.map (homOfLE i).op (ψ.app B t) :=
    fun i t ↦ ConcreteCategory.congr_hom (ψ.mapPresheaf.naturality (homOfLE i).op) t
  obtain ⟨bP, -⟩ := he O hOVp
  obtain ⟨bQ, hbQ⟩ := hf O hOVq
  let ψO := appLin ψ O
  have hlift : ∀ l, ψO (P.presheaf.map (homOfLE (hON l)).op (p l)) = bQ l := by
    intro l
    change ψ.app O _ = _
    rw [nat, hp l, hbQ l, ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  have hsurj : Function.Surjective ψO := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← bQ.span_eq, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact ⟨_, hlift l⟩
  have : Module.Finite Γ(X, O) Γ(P, O) := Module.Finite.of_basis bP
  let iso : Γ(Q, O) ≃ₗ[Γ(X, O)] Γ(P, O) := bQ.equiv bP (Equiv.refl _)
  have hinj : Function.Injective ψO := by
    have := OrzechProperty.injective_of_surjective_endomorphism (iso.toLinearMap ∘ₗ ψO)
      (iso.surjective.comp hsurj)
    exact fun a b h ↦ this (by simp [h])
  have hmO : P.presheaf.map (homOfLE hOW).op m = 0 := by
    apply hinj
    change ψ.app O _ = ψ.app O 0
    rw [nat, hm, map_zero, map_zero]
  refine Scheme.Modules.eq_zero_of_germ_eq_zero hP m hy ?_
  rw [← TopCat.Presheaf.germ_res_apply P.presheaf (homOfLE hOW) y hyO, hmO, map_zero]

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
