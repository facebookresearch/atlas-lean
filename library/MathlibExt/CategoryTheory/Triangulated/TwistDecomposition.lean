/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Decomposing an object along a finite basis of morphisms

An object whose morphisms from test objects are controlled by the morphisms from finitely many
objects to another object is a direct sum of these objects (`exists_decomp`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExt.CategoryTheory.Triangulated.TwistDecomposition

/-- **Decomposition along a finite family of morphisms.** Let `C` be a category with finite
biproducts that is linear over a field `k`, let `E i` be objects of `C` indexed by the integers, and
let `φ m : (E m ⟶ M) → (E m ⟶ LM)` be linear maps, where every space `E m ⟶ M` is finite-dimensional
and only finitely many of them are nonzero. Let `z v i` be test objects such that a morphism of `C`
is an isomorphism as soon as composition with it is bijective on the morphisms from every `z v i`.
Assume that maps `s v i b` span the space `z v i ⟶ E i`, that every map `z v i ⟶ E j` with `i ≠ j`
is zero, and that every map `z v i ⟶ LM` is `∑ b, s v i b ≫ φ i (y b)` for a unique finitely
supported family `y`. Then there are finitely many maps `e a : E (n a) ⟶ M` and `p a : LM ⟶ E (n a)`
such that `∑ a, p a ≫ φ (n a) (e a)` is the identity of `LM`, `φ (n a) (e a) ≫ p a` is the identity
of `E (n a)`, `φ (n a) (e a) ≫ p b = 0` for `a ≠ b`, and `φ m e' ≫ p a = 0` for every `e' : E m ⟶ M`
with `m ≠ n a`. -/
theorem exists_decomp {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [HasFiniteBiproducts C] (E : ℤ → C) (M LM : C) (φ : ∀ m, (E m ⟶ M) →ₗ[k] (E m ⟶ LM))
    (hfin : ∀ m, Module.Finite k (E m ⟶ M)) (hsupp : {m | Nontrivial (E m ⟶ M)}.Finite)
    {I : Type*} (z : I → ℤ → C)
    (hdet : ∀ {A B : C} (f : A ⟶ B),
      (∀ v i, Function.Bijective (fun t : z v i ⟶ A => t ≫ f)) → IsIso f)
    {B : I → Type*} (s : ∀ v i, B v → (z v i ⟶ E i))
    (h1 : ∀ v i (t : z v i ⟶ E i), t ∈ Submodule.span k (Set.range (s v i)))
    (h2 : ∀ v i j, i ≠ j → ∀ t : z v i ⟶ E j, t = 0)
    (h3 : ∀ v i, Function.Bijective
      (fun x : B v →₀ (E i ⟶ M) => x.sum fun b y => s v i b ≫ φ i y)) :
    ∃ (A : Type) (_ : Fintype A) (n : A → ℤ) (e : ∀ a, E (n a) ⟶ M) (p : ∀ a, LM ⟶ E (n a)),
      (∑ a, p a ≫ φ (n a) (e a) = 𝟙 _) ∧
      (∀ a m (e' : E m ⟶ M), m ≠ n a → φ m e' ≫ p a = 0) ∧
      (∀ a, φ (n a) (e a) ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → φ (n a) (e a) ≫ p b = 0) := by
  classical
  let S : Finset ℤ := hsupp.toFinset
  have hS : ∀ m, m ∉ S → ∀ x : E m ⟶ M, x = 0 := by
    intro m hm x
    have h4 : ¬ Nontrivial (E m ⟶ M) := fun h => hm (by simpa [S] using h)
    exact (not_nontrivial_iff_subsingleton.1 h4).elim _ _
  let bas : ∀ m, Module.Basis (Fin (Module.finrank k (E m ⟶ M))) k (E m ⟶ M) := fun m =>
    Module.finBasis k _
  let A : Type := Σ m : S, Fin (Module.finrank k (E m ⟶ M))
  let n : A → ℤ := fun a => a.1
  let e : ∀ a : A, E (n a) ⟶ M := fun a => bas a.1 a.2
  let W : C := ⨁ fun a : A => E (n a)
  let ι : ∀ a : A, E (n a) ⟶ W := fun a => biproduct.ι (fun a : A => E (n a)) a
  let π : ∀ a : A, W ⟶ E (n a) := fun a => biproduct.π (fun a : A => E (n a)) a
  let Ψ : W ⟶ LM := biproduct.desc fun a => φ (n a) (e a)
  have hΨ : ∀ a, ι a ≫ Ψ = φ (n a) (e a) := fun a => biproduct.ι_desc _ _
  let γ : ∀ m, (E m ⟶ M) →ₗ[k] (E m ⟶ W) := fun m =>
    if hm : m ∈ S then (bas m).constr k fun l => ι ⟨⟨m, hm⟩, l⟩ else 0
  have hγ : ∀ a : A, γ (n a) (e a) = ι a := by
    rintro ⟨⟨m, hm⟩, l⟩
    change γ m (bas m l) = _
    simp only [γ, hm, ↓reduceDIte]
    exact (bas m).constr_basis k _ l
  have hγΨ : ∀ m x, γ m x ≫ Ψ = φ m x := by
    intro m x
    by_cases hm : m ∈ S
    · have h4 : (Linear.rightComp k (E m) Ψ) ∘ₗ γ m = φ m := by
        refine (bas m).ext fun l => ?_
        exact (congrArg (· ≫ Ψ) (hγ ⟨⟨m, hm⟩, l⟩)).trans (hΨ ⟨⟨m, hm⟩, l⟩)
      exact LinearMap.congr_fun h4 x
    · rw [hS m hm x, map_zero, map_zero, zero_comp]
  have hsurj : ∀ v i (t : z v i ⟶ W), ∃ x : B v →₀ (E i ⟶ M),
      (x.sum fun b y => s v i b ≫ γ i y) = t := by
    intro v i t
    let g : (B v →₀ (E i ⟶ M)) →+ (z v i ⟶ W) := Finsupp.liftAddHom fun b =>
      AddMonoidHom.mk' (fun y => s v i b ≫ γ i y) fun y y' => by rw [map_add, Preadditive.comp_add]
    change ∃ x, g x = t
    have hg : ∀ b y, g (Finsupp.single b y) = s v i b ≫ γ i y := by
      intro b y
      simp [g]
    have h4 : t = ∑ a, (t ≫ π a) ≫ ι a := by
      conv_lhs => rw [← Category.comp_id t, ← biproduct.total, Preadditive.comp_sum]
      simp [π, ι]
    change t ∈ Set.range g
    rw [h4]
    change _ ∈ g.range
    refine sum_mem fun a _ => ?_
    generalize t ≫ π a = w
    by_cases hn : i = n a
    · subst hn
      refine Submodule.span_induction (p := fun w _ => w ≫ ι a ∈ g.range) ?_ ?_ ?_ ?_ (h1 v _ w)
      · rintro _ ⟨b, rfl⟩
        exact ⟨Finsupp.single b (e a), by rw [hg, hγ]⟩
      · rw [zero_comp]
        exact zero_mem _
      · intro x y _ _ hx hy
        rw [Preadditive.add_comp]
        exact add_mem hx hy
      · rintro c x _ ⟨y, hy⟩
        refine ⟨c • y, ?_⟩
        rw [Linear.smul_comp, ← hy]
        change (c • y).sum _ = c • y.sum _
        rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        change s v _ b ≫ γ _ (c • y b) = c • (s v _ b ≫ γ _ (y b))
        rw [map_smul, Linear.comp_smul]
    · rw [h2 v i _ hn w, zero_comp]
      exact zero_mem _
  have hiso : IsIso Ψ := by
    refine hdet Ψ fun v i => ?_
    have h5 : ∀ x : B v →₀ (E i ⟶ M), (x.sum fun b y => s v i b ≫ γ i y) ≫ Ψ =
        x.sum fun b y => s v i b ≫ φ i y := by
      intro x
      rw [Finsupp.sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun b _ => by rw [Category.assoc, hγΨ]
    constructor
    · intro t t' htt'
      obtain ⟨x, rfl⟩ := hsurj v i t
      obtain ⟨x', rfl⟩ := hsurj v i t'
      dsimp only at htt'
      rw [h5, h5] at htt'
      rw [(h3 v i).1 htt']
    · intro y
      obtain ⟨x, rfl⟩ := (h3 v i).2 y
      exact ⟨_, h5 x⟩
  have hπ : ∀ a b, a ≠ b → ι a ≫ π b = 0 := fun a b hab => biproduct.ι_π_ne _ hab
  refine ⟨A, inferInstance, n, e, fun a => inv Ψ ≫ π a, ?_, ?_, ?_, ?_⟩
  · have h6 : ∀ a, (inv Ψ ≫ π a) ≫ φ (n a) (e a) = inv Ψ ≫ (π a ≫ ι a) ≫ Ψ := by
      intro a
      rw [← hΨ]
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun a _ => h6 a, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
    have h7 : ∑ a, π a ≫ ι a = 𝟙 W := biproduct.total
    rw [h7, Category.id_comp, IsIso.inv_hom_id]
  · intro a m e' hm
    rw [← hγΨ, Category.assoc, IsIso.hom_inv_id_assoc]
    by_cases hm' : m ∈ S
    · have h4 : (Linear.rightComp k (E m) (π a)) ∘ₗ γ m = 0 := by
        refine (bas m).ext fun l => ?_
        refine (congrArg (· ≫ π a) (hγ ⟨⟨m, hm'⟩, l⟩)).trans ?_
        exact hπ _ _ fun h => hm (by rw [← h])
      exact LinearMap.congr_fun h4 e'
    · rw [hS m hm' e', map_zero, zero_comp]
  · intro a
    rw [← hΨ, Category.assoc, IsIso.hom_inv_id_assoc]
    exact biproduct.ι_π_self _ _
  · intro a b hab
    rw [← hΨ, Category.assoc, IsIso.hom_inv_id_assoc]
    exact hπ a b hab

end MathlibExt.CategoryTheory.Triangulated.TwistDecomposition
