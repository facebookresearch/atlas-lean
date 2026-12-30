/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Dimension shifting along an exact sequence of length three

Let `0 ⟶ P₃ ⟶ P₂ ⟶ P₁ ⟶ P₀ ⟶ X ⟶ 0` be an exact sequence in an abelian category. Bounds on the
projective dimensions of the `Pᵢ` give a bound on the projective dimension of `X`. When the `Pᵢ`
have projective dimension at most one, the vanishing of `Ext⁴(X, Y)` is reflected in the first
extension groups of `P₃` and `P₂`.

## Main results

* `CategoryTheory.Abelian.hasProjectiveDimensionLT_of_exact₃`: the bound on the projective
  dimension of `X`.
* `CategoryTheory.Abelian.ext_one_precomp_surjective_of_ext_four`: if `Ext⁴(X, Y)` vanishes, then
  `Ext¹(P₂, Y) ⟶ Ext¹(P₃, Y)` is surjective.
* `CategoryTheory.Abelian.exists_eq_comp_add_comp_of_ext_four`: the resulting decomposition of the
  morphisms from `P₃` to a quotient by `Y`.
-/

@[expose] public section

open CategoryTheory Limits Abelian

universe w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/- An exact pair `A ⟶ B ⟶ D` gives the short exact sequence `0 ⟶ ker f ⟶ A ⟶ ker g ⟶ 0`. -/
private lemma shortExact_kernel_lift {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk (kernel.ι f) (kernel.lift g f w)
      (by rw [← cancel_mono (kernel.ι g)]; simp)).ShortExact where
  exact := by
    have hk : (ShortComplex.mk (kernel.ι f) f (by simp)).Exact :=
      ShortComplex.exact_kernel f
    let φ : ShortComplex.mk (kernel.ι f) (kernel.lift g f w)
        (by rw [← cancel_mono (kernel.ι g)]; simp) ⟶ ShortComplex.mk (kernel.ι f) f (by simp) :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι g }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hk
  mono_f := inferInstance
  epi_g := h.epi_kernelLift

/- An exact sequence `0 ⟶ A ⟶ B ⟶ D ⟶ E` gives the short exact sequence
`0 ⟶ A ⟶ B ⟶ ker (D ⟶ E) ⟶ 0`. -/
private lemma shortExact_lift_kernel {A B D E : C} (e : A ⟶ B) (f : B ⟶ D) (g : D ⟶ E)
    (w₁ : e ≫ f = 0) (w : f ≫ g = 0) [Mono e] (h₁ : (ShortComplex.mk e f w₁).Exact)
    (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk e (kernel.lift g f w)
      (by rw [← cancel_mono (kernel.ι g)]; simpa using w₁)).ShortExact where
  exact := by
    let φ : ShortComplex.mk e (kernel.lift g f w)
        (by rw [← cancel_mono (kernel.ι g)]; simpa using w₁) ⟶ ShortComplex.mk e f w₁ :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι g }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h₁
  mono_f := inferInstance
  epi_g := h.epi_kernelLift

section Resolution

variable {P₃ P₂ P₁ P₀ X : C} (d₃ : P₃ ⟶ P₂) (d₂ : P₂ ⟶ P₁) (d₁ : P₁ ⟶ P₀) (d₀ : P₀ ⟶ X)
  (w₃ : d₃ ≫ d₂ = 0) (w₂ : d₂ ≫ d₁ = 0) (w₁ : d₁ ≫ d₀ = 0)
  [Mono d₃] [Epi d₀]
  (h₂ : (ShortComplex.mk d₃ d₂ w₃).Exact) (h₁ : (ShortComplex.mk d₂ d₁ w₂).Exact)
  (h₀ : (ShortComplex.mk d₁ d₀ w₁).Exact)

include h₂ h₁ h₀ in
/-- **Projective dimension along an exact sequence of length three.** Let
$0 \to P_3 \to P_2 \to P_1 \to P_0 \to X \to 0$ be an exact sequence in an abelian category, and let
$n$ be a natural number. If every $P_i$ has projective dimension less than $n + 1$, then $X$ has
projective dimension less than $n + 4$. -/
theorem hasProjectiveDimensionLT_of_exact₃ (n : ℕ)
    (p₃ : HasProjectiveDimensionLT P₃ (n + 1)) (p₂ : HasProjectiveDimensionLT P₂ (n + 1))
    (p₁ : HasProjectiveDimensionLT P₁ (n + 1)) (p₀ : HasProjectiveDimensionLT P₀ (n + 1)) :
    HasProjectiveDimensionLT X (n + 4) := by
  have s₂ := shortExact_lift_kernel d₃ d₂ d₁ w₃ w₂ h₂ h₁
  have s₁ := shortExact_kernel_lift d₁ d₀ w₁ h₀
  have s₀ : (ShortComplex.mk (kernel.ι d₀) d₀ (by simp)).ShortExact :=
    { exact := ShortComplex.exact_kernel d₀ }
  have q₂ : HasProjectiveDimensionLT (kernel d₁) (n + 2) :=
    s₂.hasProjectiveDimensionLT_X₃ (n + 1) p₃ (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by lia))
  have q₁ : HasProjectiveDimensionLT (kernel d₀) (n + 3) :=
    s₁.hasProjectiveDimensionLT_X₃ (n + 2) q₂ (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by lia))
  exact s₀.hasProjectiveDimensionLT_X₃ (n + 3) q₁
    (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by lia))

variable [HasExt.{w} C]

include h₂ h₁ h₀ in
/-- **From degree four to degree one.** Let $0 \to P_3 \to P_2 \to P_1 \to P_0 \to X \to 0$ be an
exact sequence in an abelian category in which $P_1$ and $P_0$ have projective dimension less than
$2$, and let $Y$ be an object with $\mathrm{Ext}^4(X, Y) = 0$. Then the map
$\mathrm{Ext}^1(P_2, Y) \to \mathrm{Ext}^1(P_3, Y)$ induced by $P_3 \to P_2$ is surjective. -/
theorem ext_one_precomp_surjective_of_ext_four (Y : C)
    (p₁ : HasProjectiveDimensionLT P₁ 2) (p₀ : HasProjectiveDimensionLT P₀ 2)
    (hX : Subsingleton (Ext X Y 4)) (e : Ext P₃ Y 1) :
    ∃ e' : Ext P₂ Y 1, (Ext.mk₀ d₃).comp e' (zero_add 1) = e := by
  have s₂ := shortExact_lift_kernel d₃ d₂ d₁ w₃ w₂ h₂ h₁
  have s₁ := shortExact_kernel_lift d₁ d₀ w₁ h₀
  have s₀ : (ShortComplex.mk (kernel.ι d₀) d₀ (by simp)).ShortExact :=
    { exact := ShortComplex.exact_kernel d₀ }
  have e₂ : s₂.extClass.comp e (show 1 + 1 = 2 from rfl) = 0 := by
    have e₁ : s₁.extClass.comp (s₂.extClass.comp e (show 1 + 1 = 2 from rfl))
        (show 1 + 2 = 3 from rfl) = 0 := by
      obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ s₀ Y
        (s₁.extClass.comp (s₂.extClass.comp e (show 1 + 1 = 2 from rfl))
          (show 1 + 2 = 3 from rfl)) (show 1 + 3 = 4 from rfl) (Subsingleton.elim _ _)
      rw [← hz, z.eq_zero_of_hasProjectiveDimensionLT 2 (by lia), Ext.comp_zero]
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ s₁ Y _ (show 1 + 2 = 3 from rfl) e₁
    rw [← hz, z.eq_zero_of_hasProjectiveDimensionLT 2 (by lia), Ext.comp_zero]
  exact Ext.contravariant_sequence_exact₁ s₂ Y e (show 1 + 1 = 2 from rfl) e₂

include h₂ h₁ h₀ in
/-- **Morphisms out of the last term of an exact sequence of length three.** Let
$0 \to P_3 \to P_2 \to P_1 \to P_0 \to X \to 0$ be an exact sequence in an abelian category in which
$P_1$ and $P_0$ have projective dimension less than $2$, and let $0 \to Y \to I \to N \to 0$ be a
short exact sequence with $\mathrm{Ext}^4(X, Y) = 0$ and $\mathrm{Ext}^1(P_2, I) = 0$. Then every
morphism $P_3 \to N$ is the sum of a morphism that factors through $P_3 \to P_2$ and a morphism that
factors through $I \to N$. -/
theorem exists_eq_comp_add_comp_of_ext_four {S : ShortComplex C} (hS : S.ShortExact)
    (p₁ : HasProjectiveDimensionLT P₁ 2) (p₀ : HasProjectiveDimensionLT P₀ 2)
    (hX : Subsingleton (Ext X S.X₁ 4)) (hI : Subsingleton (Ext P₂ S.X₂ 1)) (f : P₃ ⟶ S.X₃) :
    ∃ (g : P₂ ⟶ S.X₃) (h : P₃ ⟶ S.X₂), f = d₃ ≫ g + h ≫ S.g := by
  obtain ⟨e', he'⟩ := ext_one_precomp_surjective_of_ext_four d₃ d₂ d₁ d₀ w₃ w₂ w₁ h₂ h₁ h₀ S.X₁
    p₁ p₀ hX ((Ext.mk₀ f).comp hS.extClass (zero_add 1))
  obtain ⟨g₀, hg₀⟩ := Ext.covariant_sequence_exact₁ P₂ hS e' (Subsingleton.elim _ _) (zero_add 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 g₀
  have key : (Ext.mk₀ (f - d₃ ≫ g)).comp hS.extClass (zero_add 1) = 0 := by
    have hsub : Ext.mk₀ (f - d₃ ≫ g) = Ext.mk₀ f - Ext.mk₀ (d₃ ≫ g) :=
      map_sub Ext.addEquiv₀.symm f (d₃ ≫ g)
    rw [hsub, sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, ← he', ← hg₀, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, add_neg_cancel]
  obtain ⟨h₀, hh₀⟩ := Ext.covariant_sequence_exact₃ P₃ hS _ (zero_add 1) key
  obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective _ _).2 h₀
  refine ⟨g, h, ?_⟩
  rw [Ext.mk₀_comp_mk₀] at hh₀
  rw [(Ext.mk₀_bijective _ _).1 hh₀]
  abel

end Resolution

end CategoryTheory.Abelian
