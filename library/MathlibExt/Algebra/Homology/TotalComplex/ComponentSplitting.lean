/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Componentwise splittings give split terms and short exactness after totalization. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
variable (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
variable {K₀ K₁ K₂ : HomologicalComplex₂ C c₁ c₂}
variable [K₀.HasTotal c₁₂] [K₁.HasTotal c₁₂] [K₂.HasTotal c₁₂]
variable (φ : K₀ ⟶ K₁) (ψ : K₁ ⟶ K₂)
variable (w : ∀ p q, (φ.f p).f q ≫ (ψ.f p).f q = 0)

include w

lemma total_comp_f_eq_zero_of_components (n : I₁₂) :
    (total.map φ c₁₂).f n ≫ (total.map ψ c₁₂).f n = 0 := by
  apply HomologicalComplex₂.total.hom_ext (K := K₀) (c₁₂ := c₁₂)
  intro p q hpq
  rw [← Category.assoc, ιTotal_map, Category.assoc, ιTotal_map,
    ← Category.assoc, w p q, Limits.zero_comp, Limits.comp_zero]

lemma total_comp_eq_zero_of_components : total.map φ c₁₂ ≫ total.map ψ c₁₂ = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  change (total.map φ c₁₂).f n ≫ (total.map ψ c₁₂).f n = 0
  exact total_comp_f_eq_zero_of_components c₁₂ φ ψ w n

noncomputable def componentwiseTotalShortComplex :
    ShortComplex (HomologicalComplex C c₁₂) :=
  ShortComplex.mk (total.map φ c₁₂) (total.map ψ c₁₂)
    (total_comp_eq_zero_of_components c₁₂ φ ψ w)

/-- Every term of the total sequence splits by the given component splittings. -/
noncomputable def componentwiseTotalDegreeSplitting
    (σ : ∀ p q, (ShortComplex.mk ((φ.f p).f q) ((ψ.f p).f q) (w p q)).Splitting)
    (n : I₁₂) :
    ((componentwiseTotalShortComplex c₁₂ φ ψ w).map
      (HomologicalComplex.eval C c₁₂ n)).Splitting := by
  let r : (K₁.total c₁₂).X n ⟶ (K₀.total c₁₂).X n :=
    K₁.totalDesc (c₁₂ := c₁₂)
      (fun p q hpq => (σ p q).r ≫ K₀.ιTotal c₁₂ p q n hpq)
  let s : (K₂.total c₁₂).X n ⟶ (K₁.total c₁₂).X n :=
    K₂.totalDesc (c₁₂ := c₁₂)
      (fun p q hpq => (σ p q).s ≫ K₁.ιTotal c₁₂ p q n hpq)
  refine { r := r, s := s, f_r := ?_, s_g := ?_, id := ?_ }
  · change (total.map φ c₁₂).f n ≫ r = 𝟙 _
    apply HomologicalComplex₂.total.hom_ext (K := K₀) (c₁₂ := c₁₂)
    intro p q hpq
    dsimp only [r]
    rw [← Category.assoc, ιTotal_map, Category.assoc, ι_totalDesc,
      ← Category.assoc, (σ p q).f_r, Category.id_comp, Category.comp_id]
  · change s ≫ (total.map ψ c₁₂).f n = 𝟙 _
    apply HomologicalComplex₂.total.hom_ext (K := K₂) (c₁₂ := c₁₂)
    intro p q hpq
    dsimp only [s]
    rw [← Category.assoc, ι_totalDesc, Category.assoc, ιTotal_map,
      ← Category.assoc, (σ p q).s_g, Category.id_comp, Category.comp_id]
  · change r ≫ (total.map φ c₁₂).f n + (total.map ψ c₁₂).f n ≫ s = 𝟙 _
    apply HomologicalComplex₂.total.hom_ext (K := K₁) (c₁₂ := c₁₂)
    intro p q hpq
    have hr : K₁.ιTotal c₁₂ p q n hpq ≫ r =
        (σ p q).r ≫ K₀.ιTotal c₁₂ p q n hpq := by
      simp only [r, ι_totalDesc]
    have hs : K₂.ιTotal c₁₂ p q n hpq ≫ s =
        (σ p q).s ≫ K₁.ιTotal c₁₂ p q n hpq := by
      simp only [s, ι_totalDesc]
    have hf : K₀.ιTotal c₁₂ p q n hpq ≫ (total.map φ c₁₂).f n =
        (φ.f p).f q ≫ K₁.ιTotal c₁₂ p q n hpq := by
      simp only [ιTotal_map]
    have hg : K₁.ιTotal c₁₂ p q n hpq ≫ (total.map ψ c₁₂).f n =
        (ψ.f p).f q ≫ K₂.ιTotal c₁₂ p q n hpq := by
      simp only [ιTotal_map]
    have hrf : (K₁.ιTotal c₁₂ p q n hpq ≫ r) ≫ (total.map φ c₁₂).f n =
        ((σ p q).r ≫ (φ.f p).f q) ≫ K₁.ιTotal c₁₂ p q n hpq := by
      rw [hr, Category.assoc, hf, ← Category.assoc]
    have hgs : (K₁.ιTotal c₁₂ p q n hpq ≫ (total.map ψ c₁₂).f n) ≫ s =
        ((ψ.f p).f q ≫ (σ p q).s) ≫ K₁.ιTotal c₁₂ p q n hpq := by
      rw [hg, Category.assoc, hs, ← Category.assoc]
    calc
      K₁.ιTotal c₁₂ p q n hpq ≫
          (r ≫ (total.map φ c₁₂).f n + (total.map ψ c₁₂).f n ≫ s) =
          (K₁.ιTotal c₁₂ p q n hpq ≫ r) ≫ (total.map φ c₁₂).f n +
            (K₁.ιTotal c₁₂ p q n hpq ≫ (total.map ψ c₁₂).f n) ≫ s := by
              simp only [Preadditive.comp_add, Category.assoc]
      _ = ((σ p q).r ≫ (φ.f p).f q) ≫ K₁.ιTotal c₁₂ p q n hpq +
            ((ψ.f p).f q ≫ (σ p q).s) ≫ K₁.ιTotal c₁₂ p q n hpq := by
              rw [hrf, hgs]
      _ = ((σ p q).r ≫ (φ.f p).f q + (ψ.f p).f q ≫ (σ p q).s) ≫
            K₁.ιTotal c₁₂ p q n hpq := by
              simp only [Preadditive.add_comp]
      _ = K₁.ιTotal c₁₂ p q n hpq ≫ 𝟙 _ := by
            rw [(σ p q).id, Category.id_comp, Category.comp_id]

/-- Actual component splittings make the total sequence short exact. -/
theorem componentwiseTotalShortComplex_shortExact
    (σ : ∀ p q, (ShortComplex.mk ((φ.f p).f q) ((ψ.f p).f q) (w p q)).Splitting) :
    (componentwiseTotalShortComplex c₁₂ φ ψ w).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact (componentwiseTotalDegreeSplitting c₁₂ φ ψ w σ n).shortExact

end HomologicalComplex₂
