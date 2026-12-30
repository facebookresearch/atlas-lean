/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Self-extensions of a complex and maps concentrated in one degree

Let `X` be a cochain complex in an abelian category. If an object splits off from the cohomology of
`X` in two different degrees, up to nonzero scalars of a field, then `X` has a nonzero negative
self-extension in the derived category or the object is zero. If an endomorphism of `X` is zero away
from one degree, then every negative self-extension of `X` becomes zero after composition with this
endomorphism on both sides.
-/

open CategoryTheory CategoryTheory.Limits

universe w v u t

public section

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

-- Let `K` be a field, and let `X` be a cochain complex in a `K`-linear abelian category. Assume
-- that an object `E` maps to the cocycles of `X` in degrees `t` and `s`, and that these maps are
-- split, up to nonzero scalars, by maps that vanish on coboundaries. If every map from `X` to `X⟦s
-- - t⟧` in the derived category is zero, then `E` is zero.
theorem isZero_of_subsingleton_shift {K : Type t} [Field K] [Linear K C]
    {X : CochainComplex C ℤ} {E : C} {s t : ℤ}
    (α : E ⟶ X.X t) (hα : ∀ j, α ≫ X.d t j = 0) (β : X.X t ⟶ E) (hβ : ∀ i, X.d i t ≫ β = 0)
    (γ : E ⟶ X.X s) (hγ : ∀ j, γ ≫ X.d s j = 0) (δ : X.X s ⟶ E) (hδ : ∀ i, X.d i s ≫ δ = 0)
    {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (hαβ : α ≫ β = c • 𝟙 E) (hγδ : γ ≫ δ = c' • 𝟙 E)
    (h : Subsingleton (Q.obj X ⟶ (Q.obj X)⟦s - t⟧)) : IsZero E := by
  let a := HomologicalComplex.mkHomFromSingle α fun j _ => hα j
  let b := HomologicalComplex.mkHomToSingle β fun j _ => hβ j
  let g := HomologicalComplex.mkHomFromSingle γ fun j _ => hγ j
  let d := HomologicalComplex.mkHomToSingle δ fun j _ => hδ j
  have hab : a ≫ b = c • 𝟙 _ := by
    ext
    simp [a, b, reassoc_of% hαβ]
  have hgd : g ≫ d = c' • 𝟙 _ := by
    ext
    simp [g, d, reassoc_of% hγδ]
  let e : ((singleFunctor C s).obj E)⟦s - t⟧ ≅ (singleFunctor C t).obj E :=
    ((singleFunctors C).shiftIso (s - t) t s (by lia)).app E
  have h₁ : Q.map b ≫ e.inv ≫ (Q.map g)⟦s - t⟧' = 0 := h.elim _ _
  have h₂ : (c * c') • e.inv = 0 := by
    have h₂ : Q.map (a ≫ b) ≫ e.inv ≫ (Q.map (g ≫ d))⟦s - t⟧' = 0 := by
      have := congrArg (fun q => Q.map a ≫ q ≫ (Q.map d)⟦s - t⟧') h₁
      simpa only [Functor.map_comp, Category.assoc, zero_comp, comp_zero] using this
    have hab' : Q.map (a ≫ b) = c • 𝟙 _ := by
      rw [hab, Functor.map_smul, CategoryTheory.Functor.map_id]
    have hgd' : (Q.map (g ≫ d))⟦s - t⟧' = c' • 𝟙 _ := by
      rw [hgd, Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_smul]
      exact congrArg (c' • ·) ((shiftFunctor (DerivedCategory C) (s - t)).map_id _)
    rw [hab', hgd', Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.id_comp,
      smul_smul] at h₂
    exact (congrArg (fun q => (c * c') • q) (Category.comp_id e.inv)).symm.trans h₂
  have h₃ : e.inv = 0 := by
    rw [← inv_smul_smul₀ (mul_ne_zero hc hc') e.inv, h₂, smul_zero]
  have h₄ : IsZero ((singleFunctor C t).obj E) := by
    rw [IsZero.iff_id_eq_zero, ← e.inv_hom_id, h₃, zero_comp]
  rw [IsZero.iff_id_eq_zero] at h₄ ⊢
  apply (singleFunctor C t).map_injective
  rw [CategoryTheory.Functor.map_id, h₄, Functor.map_zero]

-- If an endomorphism `ψ` of a cochain complex `X` vanishes in all degrees different from `d`, then
-- the composition of a map from `X` to `X⟦i⟧`, for `i < 0`, in the derived category with `ψ` on
-- both sides is zero.
theorem map_comp_comp_shift_map_eq_zero {X : CochainComplex C ℤ} (ψ : X ⟶ X) (d : ℤ)
    (hψ : ∀ j, j ≠ d → ψ.f j = 0) {i : ℤ} (hi : i < 0) (q : Q.obj X ⟶ (Q.obj X)⟦i⟧) :
    Q.map ψ ≫ q ≫ (Q.map ψ)⟦i⟧' = 0 := by
  have h₁ (j : ℤ) : X.d j d ≫ ψ.f d = 0 := by
    by_cases hj : (ComplexShape.up ℤ).Rel j d
    · have : j ≠ d := by
        rintro rfl
        simp at hj
      rw [← ψ.comm, hψ j this, zero_comp]
    · rw [X.shape _ _ hj, zero_comp]
  have h₂ (j : ℤ) : ψ.f d ≫ X.d d j = 0 := by
    by_cases hj : (ComplexShape.up ℤ).Rel d j
    · have : j ≠ d := by
        rintro rfl
        simp at hj
      rw [ψ.comm, hψ j this, comp_zero]
    · rw [X.shape _ _ hj, comp_zero]
  let a : X ⟶ (HomologicalComplex.single C (.up ℤ) d).obj (kernel (X.d d (d + 1))) :=
    HomologicalComplex.mkHomToSingle (kernel.lift _ (ψ.f d) (h₂ _)) fun j _ => by
      rw [← cancel_mono (kernel.ι _)]
      simp [h₁]
  let b : (HomologicalComplex.single C (.up ℤ) d).obj (kernel (X.d d (d + 1))) ⟶ X :=
    HomologicalComplex.mkHomFromSingle (kernel.ι _) fun j hj => by
      obtain rfl : d + 1 = j := hj
      simp
  let g : X ⟶ (HomologicalComplex.single C (.up ℤ) d).obj (cokernel (X.d (d - 1) d)) :=
    HomologicalComplex.mkHomToSingle (cokernel.π _) fun j hj => by
      obtain rfl : j = d - 1 := by simpa [eq_sub_iff_add_eq] using hj
      simp
  let e : (HomologicalComplex.single C (.up ℤ) d).obj (cokernel (X.d (d - 1) d)) ⟶ X :=
    HomologicalComplex.mkHomFromSingle (cokernel.desc _ (ψ.f d) (h₁ _)) fun j _ => by
      rw [← cancel_epi (cokernel.π _)]
      simp [h₂]
  have hab : a ≫ b = ψ := by
    ext j
    by_cases hj : j = d
    · subst hj
      simp [a, b]
    · rw [hψ j hj]
      simp [a, HomologicalComplex.mkHomToSingle, hj]
  have hge : g ≫ e = ψ := by
    ext j
    by_cases hj : j = d
    · subst hj
      simp [g, e]
    · rw [hψ j hj]
      simp [g, HomologicalComplex.mkHomToSingle, hj]
  have h₃ : Q.map b ≫ q ≫ (Q.map g)⟦i⟧' = 0 := by
    have : (Q.obj ((HomologicalComplex.single C (.up ℤ) d).obj (kernel (X.d d (d + 1))))).IsLE d :=
      inferInstanceAs (((singleFunctor C d).obj _).IsLE d)
    have : (Q.obj ((HomologicalComplex.single C (.up ℤ) d).obj
        (cokernel (X.d (d - 1) d)))).IsGE d :=
      inferInstanceAs (((singleFunctor C d).obj _).IsGE d)
    have := TStructure.t.isGE_shift (Q.obj ((HomologicalComplex.single C (.up ℤ) d).obj
      (cokernel (X.d (d - 1) d)))) d i (d - i)
    exact TStructure.t.zero _ d (d - i)
  have h₄ : Q.map ψ = Q.map a ≫ Q.map b := by rw [← Q.map_comp, hab]
  have h₅ : (Q.map ψ)⟦i⟧' = (Q.map g)⟦i⟧' ≫ (Q.map e)⟦i⟧' := by
    rw [← Functor.map_comp, ← Q.map_comp, hge]
  have h₆ := congrArg (fun q => Q.map a ≫ q ≫ (Q.map e)⟦i⟧') h₃
  simp only [Category.assoc, zero_comp, comp_zero] at h₆
  rw [h₅, h₄, Category.assoc, h₆]

end DerivedCategory
