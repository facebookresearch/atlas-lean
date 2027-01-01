/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Triangulated.HomComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedDevissage

/-!
# From extension groups to morphisms in the derived category

If the comparison maps of extension groups along an exact functor are bijective for the homology
objects of an object of the derived category with finitely many nonzero homology objects, then the
comparison maps of morphism groups are bijective for all shifts of this object (`goodD_of_finite`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace MathlibExt.ExtHomComparison

open ExtComparison MathlibExt.CategoryTheory.Triangulated.HomComparison Abelian

universe w w' v v' u u'

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ]
  (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [HasExt.{w} 𝒜] [HasExt.{w'} ℬ] {B : Type*} {Z : 𝒜} {Z' : ℬ} (τ : B → (Z' ⟶ G.obj Z))

-- The family of morphisms in the derived category.
def tauD (b : B) : (singleFunctor ℬ 0).obj Z' ⟶
    G.mapDerivedCategory.obj ((singleFunctor 𝒜 0).obj Z) :=
  (singleFunctor ℬ 0).map (τ b) ≫ (G.mapDerivedCategorySingleFunctor 0).inv.app Z

-- The comparison of shifted objects in degree zero.
def theta (F : 𝒜) (n : ℤ) : G.mapDerivedCategory.obj (((singleFunctor 𝒜 0).obj F)⟦n⟧) ≅
    ((singleFunctor ℬ 0).obj (G.obj F))⟦n⟧ :=
  (G.mapDerivedCategory.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso ((G.mapDerivedCategorySingleFunctor 0).app F)

lemma term_hom (F : 𝒜) (n : ℕ) (b : B) (e : Ext Z F n) :
    (term G (τ b) F n e).hom = (tauD G τ b ≫ G.mapDerivedCategory.map e.hom) ≫
      (theta G F n).hom := by
  rw [term_apply, Ext.comp_hom, Ext.mk₀_hom, Ext.mapExactFunctor_hom, ShiftedHom.mk₀_comp]
  simp [tauD, theta, ShiftedHom.map]

omit [HasExt.{w} 𝒜] [HasExt.{w'} ℬ] in
lemma bijective_neg (F : 𝒜) (n : ℤ) (hn : n < 0) :
    Function.Bijective (cmp G.mapDerivedCategory (tauD G τ) (((singleFunctor 𝒜 0).obj F)⟦n⟧)) := by
  have h1 : ∀ x : (singleFunctor 𝒜 0).obj Z ⟶ ((singleFunctor 𝒜 0).obj F)⟦n⟧, x = 0 := fun x => by
    have : (((singleFunctor 𝒜 0).obj F)⟦n⟧).IsGE (-n) := TStructure.t.isGE_shift _ 0 n (-n)
    exact TStructure.t.zero x 0 (-n) (by omega)
  have h2 : ∀ x : (singleFunctor ℬ 0).obj Z' ⟶
      G.mapDerivedCategory.obj (((singleFunctor 𝒜 0).obj F)⟦n⟧), x = 0 := fun x => by
    have h3 : (((singleFunctor ℬ 0).obj (G.obj F))⟦n⟧).IsGE (-n) :=
      TStructure.t.isGE_shift _ 0 n (-n)
    rw [← cancel_mono (theta G F n).hom, zero_comp]
    exact TStructure.t.zero _ 0 (-n) (by omega)
  exact ⟨fun x y _ => by ext b; rw [h1 (x b), h1 (y b)], fun y => ⟨0, by rw [map_zero, h2 y]⟩⟩

-- The comparison of extension groups gives the comparison of morphisms.
theorem goodD_single_zero (F : 𝒜) (h : ∀ n, Function.Bijective (psi G τ F n)) :
    goodD G.mapDerivedCategory (tauD G τ) ((singleFunctor 𝒜 0).obj F) := by
  intro n
  obtain ⟨n, rfl⟩ | hn := (le_or_gt 0 n).imp_left Int.eq_ofNat_of_zero_le
  · let ε : (B →₀ Ext Z F n) ≃
        (B →₀ ((singleFunctor 𝒜 0).obj Z ⟶ ((singleFunctor 𝒜 0).obj F)⟦(n : ℤ)⟧)) :=
      Finsupp.mapRange.equiv Ext.homEquiv (Ext.zero_hom _ _ _)
    let ε' : ((singleFunctor ℬ 0).obj Z' ⟶ G.mapDerivedCategory.obj
        (((singleFunctor 𝒜 0).obj F)⟦(n : ℤ)⟧)) ≃ Ext Z' (G.obj F) n :=
      ((theta G F n).homToEquiv).trans Ext.homEquiv.symm
    have h1 : ε' ∘ (cmp G.mapDerivedCategory (tauD G τ)
        (((singleFunctor 𝒜 0).obj F)⟦(n : ℤ)⟧)) ∘ ε = psi G τ F n := by
      funext x
      apply Ext.homEquiv.injective
      have h2 : cmp G.mapDerivedCategory (tauD G τ) (((singleFunctor 𝒜 0).obj F)⟦(n : ℤ)⟧) (ε x) =
          x.sum fun b y => tauD G τ b ≫ G.mapDerivedCategory.map (Ext.homEquiv y) :=
        Finsupp.sum_mapRange_index (hf := Ext.zero_hom _ _ _) (fun b => map_zero _)
      change Ext.homEquiv (Ext.homEquiv.symm (cmp G.mapDerivedCategory (tauD G τ) _ (ε x) ≫
        (theta G F n).hom)) = Ext.homAddEquiv (psi G τ F n x)
      rw [Equiv.apply_symm_apply, h2]
      change _ = Ext.homAddEquiv (x.sum fun b y => term G (τ b) F n y)
      rw [Finsupp.sum, Finsupp.sum, map_sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun b _ => (term_hom G τ F n b (x b)).symm
    have h2 := h n
    rw [← h1] at h2
    exact (Function.Bijective.of_comp_iff _ ε.bijective).1
      ((Function.Bijective.of_comp_iff' ε'.bijective _).1 h2)
  · exact bijective_neg G τ F n hn

theorem goodD_single (F : 𝒜) (h : ∀ n, Function.Bijective (psi G τ F n)) (j : ℤ) :
    goodD G.mapDerivedCategory (tauD G τ) ((singleFunctor 𝒜 j).obj F) :=
  (goodD G.mapDerivedCategory (tauD G τ)).prop_of_iso
    (((singleFunctors 𝒜).shiftIso (-j) j 0 (by omega)).app F)
    (goodD_shift _ _ (goodD_single_zero G τ F h) (-j))

/-- **From extension groups to the derived category.** Let `G : 𝒜 ⥤ ℬ` be an additive exact functor
of abelian categories, `τ b : Z' ⟶ G.obj Z` a family of morphisms and `M` an object of the derived
category of `𝒜` with only finitely many nonzero homology objects. If the comparison maps `psi G τ`
of the extension groups of the homology objects of `M` are bijective in all degrees, then `M` lies
in the class `goodD` for the functor that `G` induces on derived categories and the family of
morphisms that `τ` induces. -/
theorem goodD_of_finite (M : DerivedCategory 𝒜)
    (hM : {n : ℤ | ¬ IsZero ((homologyFunctor 𝒜 n).obj M)}.Finite)
    (h : ∀ j n, Function.Bijective (psi G τ ((homologyFunctor 𝒜 j).obj M) n)) :
    goodD G.mapDerivedCategory (tauD G τ) M :=
  BoundedDevissage.prop_of_finite _ (fun _ hX => goodD_of_isZero _ _ hX)
    (fun _ hT h₁ h₃ => goodD_ext₂ _ _ hT h₁ h₃) M hM (fun n => goodD_single G τ _ (h n) n)

end

end MathlibExt.ExtHomComparison
