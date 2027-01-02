/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Comparison of extension groups along an exact functor

For an exact functor `G : 𝒜 ⥤ ℬ` and a family of morphisms `Z' ⟶ G.obj Z`, the comparison map from
finitely supported families of classes in `Extⁿ(Z, F)` to `Extⁿ(Z', G F)` (`psi`), and its behaviour
along short exact sequences (`bijective_psi₃`) and biproducts (`bijective_psi_biprod`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExt.ExtComparison

open Abelian

universe w w'

noncomputable section

section Finsupp

variable (B : Type*) {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

-- Componentwise application of an additive map.
def rng (f : M →+ N) : (B →₀ M) →+ (B →₀ N) := Finsupp.mapRange.addMonoidHom f

@[simp] lemma rng_apply (f : M →+ N) (x : B →₀ M) (b : B) : rng B f x b = f (x b) := rfl

lemma exact_rng {f : M →+ N} {g : N →+ P} (h : Function.Exact f g) :
    Function.Exact (rng B f) (rng B g) := by
  classical
  intro x
  constructor
  · intro hx
    have h1 : ∀ b, ∃ y, f y = x b := fun b => (h _).1 (DFunLike.congr_fun hx b)
    choose y hy using h1
    refine ⟨Finsupp.onFinset x.support (fun b => if x b = 0 then 0 else y b) (fun b hb => ?_), ?_⟩
    · rw [Finsupp.mem_support_iff]
      intro h2
      exact hb (by simp [h2])
    · ext b
      by_cases h2 : x b = 0
      · simp [h2]
      · simp [h2, hy]
  · rintro ⟨y, rfl⟩
    ext b
    exact h.apply_apply_eq_zero _

lemma injective_rng {f : M →+ N} (h : Function.Injective f) : Function.Injective (rng B f) :=
  Finsupp.mapRange_injective _ (map_zero f) h

end Finsupp

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*} [Category* ℬ] [Abelian ℬ]
  (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [HasExt.{w} 𝒜] [HasExt.{w'} ℬ] {B : Type*}

-- Apply an exact functor to an extension class and precompose.
def term {Z : 𝒜} {Z' : ℬ} (t : Z' ⟶ G.obj Z) (F : 𝒜) (n : ℕ) :
    Ext Z F n →+ Ext Z' (G.obj F) n :=
  ((Ext.mk₀ t).precomp (G.obj F) (zero_add n)).comp (G.mapExtAddHom Z F n)

lemma term_apply {Z : 𝒜} {Z' : ℬ} (t : Z' ⟶ G.obj Z) (F : 𝒜) (n : ℕ) (x : Ext Z F n) :
    term G t F n x = (Ext.mk₀ t).comp (x.mapExactFunctor G) (zero_add n) := rfl

/-- **Comparison map of extension groups.** Let `G : 𝒜 ⥤ ℬ` be an additive exact functor of abelian
categories, `τ b : Z' ⟶ G.obj Z` a family of morphisms and `F` an object of `𝒜`. The additive map
that sends a finitely supported family of classes `x b` in `Extⁿ(Z, F)` to the sum in
`Extⁿ(Z', G F)` of the pullbacks along `τ b` of the classes `G (x b)`. -/
def psi {Z : 𝒜} {Z' : ℬ} (τ : B → (Z' ⟶ G.obj Z)) (F : 𝒜) (n : ℕ) :
    (B →₀ Ext Z F n) →+ Ext Z' (G.obj F) n :=
  Finsupp.liftAddHom fun b => term G (τ b) F n

lemma psi_single {Z : 𝒜} {Z' : ℬ} (τ : B → (Z' ⟶ G.obj Z)) (F : 𝒜) (n : ℕ) (b : B)
    (x : Ext Z F n) : psi G τ F n (Finsupp.single b x) = term G (τ b) F n x := by
  simp [psi]

lemma term_precomp {Z₁ Z₂ : 𝒜} {Z₁' Z₂' : ℬ} (g : Z₁ ⟶ Z₂) (g' : Z₁' ⟶ Z₂')
    (t₁ : Z₁' ⟶ G.obj Z₁) (t₂ : Z₂' ⟶ G.obj Z₂) (h : g' ≫ t₂ = t₁ ≫ G.map g) (F : 𝒜) (n : ℕ)
    (x : Ext Z₂ F n) : term G t₁ F n ((Ext.mk₀ g).comp x (zero_add n)) =
      (Ext.mk₀ g').comp (term G t₂ F n x) (zero_add n) := by
  rw [term_apply, term_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, h]

lemma psi_precomp {Z₁ Z₂ : 𝒜} {Z₁' Z₂' : ℬ} (g : Z₁ ⟶ Z₂) (g' : Z₁' ⟶ Z₂')
    (t₁ : B → (Z₁' ⟶ G.obj Z₁)) (t₂ : B → (Z₂' ⟶ G.obj Z₂))
    (h : ∀ b, g' ≫ t₂ b = t₁ b ≫ G.map g) (F : 𝒜) (n : ℕ) :
    (psi G t₁ F n).comp (rng B ((Ext.mk₀ g).precomp F (zero_add n))) =
      ((Ext.mk₀ g').precomp (G.obj F) (zero_add n)).comp (psi G t₂ F n) := by
  ext b x
  have h1 : rng B ((Ext.mk₀ g).precomp F (zero_add n)) (Finsupp.single b x) =
      Finsupp.single b ((Ext.mk₀ g).comp x (zero_add n)) :=
    Finsupp.mapRange_single (hf := map_zero _)
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, h1, psi_single]
  exact term_precomp G g g' _ _ (h b) F n x

section Triangle

variable {S : ShortComplex 𝒜} (hS : S.ShortExact) {S' : ShortComplex ℬ} (hS' : S'.ShortExact)
  (φ : B → (S' ⟶ S.map G))

lemma term_ext (b : B) (F : 𝒜) (n m : ℕ) (hm : 1 + n = m) (x : Ext S.X₁ F n) :
    term G (φ b).τ₃ F m (hS.extClass.comp x hm) =
      hS'.extClass.comp (term G (φ b).τ₁ F n x) hm := by
  rw [term_apply, term_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
  have h1 := hS'.extClass_naturality (hS.map_of_exact G) (φ b)
  refine (Ext.comp_assoc (Ext.mk₀ (φ b).τ₃) (hS.map_of_exact G).extClass (x.mapExactFunctor G)
    (zero_add 1) hm (by omega)).symm.trans ?_
  rw [← h1]
  exact Ext.comp_assoc hS'.extClass (Ext.mk₀ (φ b).τ₁) (x.mapExactFunctor G)
    (add_zero 1) (zero_add n) (by omega)

lemma psi_ext (F : 𝒜) (n m : ℕ) (hm : 1 + n = m) :
    (psi G (fun b => (φ b).τ₃) F m).comp (rng B (hS.extClass.precomp F hm)) =
      (hS'.extClass.precomp (G.obj F) hm).comp (psi G (fun b => (φ b).τ₁) F n) := by
  ext b x
  have h1 : rng B (hS.extClass.precomp F hm) (Finsupp.single b x) =
      Finsupp.single b (hS.extClass.comp x hm) :=
    Finsupp.mapRange_single (hf := map_zero _)
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, h1, psi_single]
  exact term_ext G hS hS' φ b F n m hm x

omit [HasExt.{w'} ℬ] in
include hS in
lemma exact₂ (F : 𝒜) (n : ℕ) : Function.Exact ((Ext.mk₀ S.g).precomp F (zero_add n))
    ((Ext.mk₀ S.f).precomp F (zero_add n)) := by
  intro x
  constructor
  · intro hx
    exact Ext.contravariant_sequence_exact₂ hS F x hx
  · rintro ⟨y, rfl⟩
    change (Ext.mk₀ S.f).comp ((Ext.mk₀ S.g).comp y (zero_add n)) (zero_add n) = 0
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.zero_comp]

omit [HasExt.{w'} ℬ] in
lemma exact₁ (F : 𝒜) (n m : ℕ) (hm : 1 + n = m) :
    Function.Exact ((Ext.mk₀ S.f).precomp F (zero_add n)) (hS.extClass.precomp F hm) := by
  intro x
  constructor
  · intro hx
    exact Ext.contravariant_sequence_exact₁ hS F x hm hx
  · rintro ⟨y, rfl⟩
    change hS.extClass.comp ((Ext.mk₀ S.f).comp y (zero_add n)) hm = 0
    rw [← Ext.comp_assoc_of_second_deg_zero, hS.extClass_comp, Ext.zero_comp]

omit [HasExt.{w'} ℬ] in
lemma exact₃ (F : 𝒜) (n m : ℕ) (hm : 1 + n = m) :
    Function.Exact (hS.extClass.precomp F hm) ((Ext.mk₀ S.g).precomp F (zero_add m)) := by
  intro x
  constructor
  · intro hx
    exact Ext.contravariant_sequence_exact₃ hS F x hx hm
  · rintro ⟨y, rfl⟩
    change (Ext.mk₀ S.g).comp (hS.extClass.comp y hm) (zero_add m) = 0
    refine (Ext.comp_assoc (Ext.mk₀ S.g) hS.extClass y (zero_add 1) hm (by omega)).symm.trans ?_
    rw [hS.comp_extClass, Ext.zero_comp]

omit [HasExt.{w'} ℬ] in
include hS in
lemma injective₃ (F : 𝒜) : Function.Injective ((Ext.mk₀ S.g).precomp F (zero_add 0)) := by
  have := hS.epi_g
  exact Ext.precomp_mk₀_injective_of_epi F S.g

include hS hS' in
/-- **Two out of three for comparison maps of extension groups.** Let `G : 𝒜 ⥤ ℬ` be an additive
exact functor of abelian categories, `S` and `S'` short exact sequences in `𝒜` and in `ℬ`, and
`φ b : S' ⟶ S.map G` a family of morphisms of short complexes. Let `F` be an object of `𝒜`. If the
comparison maps (`psi`) `Extⁿ(Sᵢ, F) → Extⁿ(S'ᵢ, G F)` given by the `i`-th components of the `φ b`
are bijective in all degrees `n` for `i = 1` and `i = 2`, then they are bijective in all degrees for
`i = 3`. -/
theorem bijective_psi₃ (F : 𝒜)
    (h₁ : ∀ n, Function.Bijective (psi G (fun b => (φ b).τ₁) F n))
    (h₂ : ∀ n, Function.Bijective (psi G (fun b => (φ b).τ₂) F n)) (n : ℕ) :
    Function.Bijective (psi G (fun b => (φ b).τ₃) F n) := by
  have c₂ : ∀ n, (psi G (fun b => (φ b).τ₂) F n).comp
      (rng B ((Ext.mk₀ S.g).precomp F (zero_add n))) =
      ((Ext.mk₀ S'.g).precomp (G.obj F) (zero_add n)).comp (psi G (fun b => (φ b).τ₃) F n) :=
    fun n => psi_precomp G S.g S'.g _ _ (fun b => (φ b).comm₂₃.symm) F n
  have c₁ : ∀ n, (psi G (fun b => (φ b).τ₁) F n).comp
      (rng B ((Ext.mk₀ S.f).precomp F (zero_add n))) =
      ((Ext.mk₀ S'.f).precomp (G.obj F) (zero_add n)).comp (psi G (fun b => (φ b).τ₂) F n) :=
    fun n => psi_precomp G S.f S'.f _ _ (fun b => (φ b).comm₁₂.symm) F n
  obtain _ | n := n
  · exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact
      (rng B ((Ext.mk₀ S.g).precomp F (zero_add 0))) (rng B ((Ext.mk₀ S.f).precomp F (zero_add 0)))
      ((Ext.mk₀ S'.g).precomp (G.obj F) (zero_add 0))
      ((Ext.mk₀ S'.f).precomp (G.obj F) (zero_add 0)) _ _ _ (c₂ 0).symm (c₁ 0).symm
      (exact_rng B (exact₂ hS F 0)) (exact₂ hS' (G.obj F) 0) (h₂ 0) (h₁ 0).1
      (injective_rng B (injective₃ hS F)) (injective₃ hS' (G.obj F))
  · exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (rng B ((Ext.mk₀ S.f).precomp F (zero_add n)))
      (rng B (hS.extClass.precomp F (add_comm 1 n)))
      (rng B ((Ext.mk₀ S.g).precomp F (zero_add (n + 1))))
      (rng B ((Ext.mk₀ S.f).precomp F (zero_add (n + 1))))
      ((Ext.mk₀ S'.f).precomp (G.obj F) (zero_add n))
      (hS'.extClass.precomp (G.obj F) (add_comm 1 n))
      ((Ext.mk₀ S'.g).precomp (G.obj F) (zero_add (n + 1)))
      ((Ext.mk₀ S'.f).precomp (G.obj F) (zero_add (n + 1))) _ _ _ _ _
      (c₁ n).symm (psi_ext G hS hS' φ F n (n + 1) (add_comm 1 n)).symm (c₂ (n + 1)).symm
      (c₁ (n + 1)).symm (exact_rng B (exact₁ hS F n (n + 1) _))
      (exact_rng B (exact₃ hS F n (n + 1) _))
      (exact_rng B (exact₂ hS F (n + 1))) (exact₁ hS' (G.obj F) n (n + 1) _)
      (exact₃ hS' (G.obj F) n (n + 1) _) (exact₂ hS' (G.obj F) (n + 1))
      (h₂ n).2 (h₁ n) (h₂ (n + 1)) (h₁ (n + 1)).1

end Triangle

section Biprod

variable {Z₁ Z₂ : 𝒜} {Z₁' Z₂' : ℬ} (t₁ : B → (Z₁' ⟶ G.obj Z₁)) (t₂ : B → (Z₂' ⟶ G.obj Z₂))
  (t : B → (Z₁' ⊞ Z₂' ⟶ G.obj (Z₁ ⊞ Z₂)))
  (h₁ : ∀ b, biprod.inl ≫ t b = t₁ b ≫ G.map biprod.inl)
  (h₂ : ∀ b, biprod.inr ≫ t b = t₂ b ≫ G.map biprod.inr)

include h₁ h₂ in
theorem bijective_psi_biprod (F : 𝒜) (n : ℕ) (hb₁ : Function.Bijective (psi G t₁ F n))
    (hb₂ : Function.Bijective (psi G t₂ F n)) : Function.Bijective (psi G t F n) := by
  have e₁ := psi_precomp G biprod.inl biprod.inl t₁ t h₁ F n
  have e₂ := psi_precomp G biprod.inr biprod.inr t₂ t h₂ F n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h3 : rng B ((Ext.mk₀ (biprod.inl : Z₁ ⟶ Z₁ ⊞ Z₂)).precomp F (zero_add n)) x = 0 := by
      apply hb₁.1
      refine (DFunLike.congr_fun e₁ x).trans ?_
      rw [AddMonoidHom.comp_apply, hx, map_zero, map_zero]
    have h4 : rng B ((Ext.mk₀ (biprod.inr : Z₂ ⟶ Z₁ ⊞ Z₂)).precomp F (zero_add n)) x = 0 := by
      apply hb₂.1
      refine (DFunLike.congr_fun e₂ x).trans ?_
      rw [AddMonoidHom.comp_apply, hx, map_zero, map_zero]
    ext b
    apply Ext.biprod_ext
    · exact (DFunLike.congr_fun h3 b).trans (Ext.comp_zero _ _ _ _ _).symm
    · exact (DFunLike.congr_fun h4 b).trans (Ext.comp_zero _ _ _ _ _).symm
  · intro y
    obtain ⟨x₁, hx₁⟩ := hb₁.2 ((Ext.mk₀ biprod.inl).comp y (zero_add n))
    obtain ⟨x₂, hx₂⟩ := hb₂.2 ((Ext.mk₀ biprod.inr).comp y (zero_add n))
    refine ⟨rng B ((Ext.mk₀ biprod.fst).precomp F (zero_add n)) x₁ +
      rng B ((Ext.mk₀ biprod.snd).precomp F (zero_add n)) x₂, ?_⟩
    have key : ∀ {Z Z' Z'' : 𝒜} (a : Z ⟶ Z') (a' : Z' ⟶ Z'') (z : B →₀ Ext Z'' F n),
        rng B ((Ext.mk₀ a).precomp F (zero_add n)) (rng B ((Ext.mk₀ a').precomp F (zero_add n)) z) =
          rng B ((Ext.mk₀ (a ≫ a')).precomp F (zero_add n)) z := by
      intro Z Z' Z'' a a' z
      ext b
      change (Ext.mk₀ a).comp ((Ext.mk₀ a').comp (z b) (zero_add n)) (zero_add n) =
        (Ext.mk₀ (a ≫ a')).comp (z b) (zero_add n)
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    have kid : ∀ {Z : 𝒜} (z : B →₀ Ext Z F n),
        rng B ((Ext.mk₀ (𝟙 Z)).precomp F (zero_add n)) z = z := by
      intro Z z
      ext b
      exact Ext.mk₀_id_comp _
    have kz : ∀ {Z Z' : 𝒜} (z : B →₀ Ext Z' F n),
        rng B ((Ext.mk₀ (0 : Z ⟶ Z')).precomp F (zero_add n)) z = 0 := by
      intro Z Z' z
      ext b
      change (Ext.mk₀ (0 : Z ⟶ Z')).comp (z b) (zero_add n) = 0
      rw [Ext.mk₀_zero, Ext.zero_comp]
    apply Ext.biprod_ext
    · refine (DFunLike.congr_fun e₁ _).symm.trans ?_
      rw [AddMonoidHom.comp_apply, map_add, key, key, biprod.inl_fst, biprod.inl_snd, kid, kz,
        add_zero, hx₁]
    · refine (DFunLike.congr_fun e₂ _).symm.trans ?_
      rw [AddMonoidHom.comp_apply, map_add, key, key, biprod.inr_fst, biprod.inr_snd, kid, kz,
        zero_add, hx₂]

end Biprod

end

end MathlibExt.ExtComparison
