/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Extension groups of at most countable dimension

Let `T` be an exact functor from the modules over a Noetherian ring to a linear abelian category. If
the extension groups of an object by `T` of the ring have at most countable dimension, and the
extension groups by `T` of any module vanish in large degrees, then the extension groups by `T` of
every finitely generated module have at most countable dimension.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Cardinal

universe w w' v u

namespace MathlibExt.CategoryTheory.CountableExt

/-- The middle term of an exact sequence of vector spaces has at most countable dimension if the two
other terms have. -/
theorem rank_le_aleph0_of_exact {k : Type*} [Field k] {V₁ V₂ V₃ : Type w} [AddCommGroup V₁]
    [AddCommGroup V₂] [AddCommGroup V₃] [Module k V₁] [Module k V₂] [Module k V₃]
    (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃) (h : ∀ x, g x = 0 → ∃ y, f y = x)
    (h₁ : Module.rank k V₁ ≤ ℵ₀) (h₃ : Module.rank k V₃ ≤ ℵ₀) : Module.rank k V₂ ≤ ℵ₀ := by
  rw [← g.rank_range_add_rank_ker]
  refine Cardinal.add_le_aleph0.2 ⟨(Submodule.rank_le _).trans h₃, ?_⟩
  have h₂ : g.ker ≤ f.range := fun x hx ↦ h x hx
  exact (Submodule.rank_mono h₂).trans ((rank_range_le f).trans h₁)

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [Linear k C] (A : C)

/-- The map on extension groups induced by a morphism, as a linear map. -/
private noncomputable def postcomp {X Y : C} (f : X ⟶ Y) (n : ℕ) : Ext A X n →ₗ[k] Ext A Y n where
  toFun x := x.comp (Ext.mk₀ f) (add_zero n)
  map_add' _ _ := Ext.add_comp _ _ _ _
  map_smul' _ _ := Ext.smul_comp _ _ _ _

/-- The connecting map of a short exact sequence, as a linear map. -/
private noncomputable def connecting {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    Ext A S.X₃ n →ₗ[k] Ext A S.X₁ (n + 1) where
  toFun x := x.comp hS.extClass rfl
  map_add' _ _ := Ext.add_comp _ _ _ _
  map_smul' _ _ := Ext.smul_comp _ _ _ _

variable {A} in
theorem rank_ext_middle {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (h₁ : Module.rank k (Ext A S.X₁ n) ≤ ℵ₀) (h₃ : Module.rank k (Ext A S.X₃ n) ≤ ℵ₀) :
    Module.rank k (Ext A S.X₂ n) ≤ ℵ₀ :=
  rank_le_aleph0_of_exact (postcomp A S.f n) (postcomp A S.g n)
    (fun x hx ↦ Ext.covariant_sequence_exact₂ A hS x hx) h₁ h₃

variable {A} in
theorem rank_ext_right {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (h₁ : Module.rank k (Ext A S.X₁ (n + 1)) ≤ ℵ₀) (h₂ : Module.rank k (Ext A S.X₂ n) ≤ ℵ₀) :
    Module.rank k (Ext A S.X₃ n) ≤ ℵ₀ :=
  rank_le_aleph0_of_exact (postcomp A S.g n) (connecting A hS n)
    (fun x hx ↦ Ext.covariant_sequence_exact₃ A hS x rfl hx) h₂ h₁

variable {A} in
theorem rank_ext_of_isZero {X : C} (hX : IsZero X) (n : ℕ) : Module.rank k (Ext A X n) ≤ ℵ₀ := by
  have : Subsingleton (Ext A X n) := ⟨fun x y ↦ by
    have h (x : Ext A X n) : x = 0 := by
      rw [← Ext.comp_mk₀_id x, hX.eq_of_src (𝟙 X) 0, Ext.mk₀_zero, Ext.comp_zero]
    rw [h x, h y]⟩
  rw [rank_subsingleton']
  exact zero_le

variable {R : Type w'} [CommRing R] [IsNoetherianRing R] (T : ModuleCat.{w'} R ⥤ C) [T.Additive]

/-- If an exact functor from the modules over a Noetherian ring sends the ring to an object by which
the extension groups of `A` have at most countable dimension, and all extension groups of `A` by its
values vanish in large degrees, then the extension groups of `A` by its values at finitely generated
modules have at most countable dimension. -/
theorem rank_ext_le_aleph0 (hT : ∀ S : ShortComplex (ModuleCat.{w'} R), S.ShortExact →
      (S.map T).ShortExact)
    (h₀ : ∀ n, Module.rank k (Ext A (T.obj (ModuleCat.of R R)) n) ≤ ℵ₀) (N : ℕ)
    (hN : ∀ (M : ModuleCat.{w'} R) (n : ℕ), N ≤ n → Subsingleton (Ext A (T.obj M) n))
    (M : ModuleCat.{w'} R) [Module.Finite R M] (n : ℕ) :
    Module.rank k (Ext A (T.obj M) n) ≤ ℵ₀ := by
  suffices key : ∀ (j n : ℕ), N ≤ n + j → ∀ (M : Type w') [AddCommGroup M] [Module R M]
      [Module.Finite R M], Module.rank k (Ext A (T.obj (ModuleCat.of R M)) n) ≤ ℵ₀ from
    key N n (Nat.le_add_left _ _) M
  intro j
  induction j with
  | zero =>
    intro n hn M _ _ _
    have := hN (ModuleCat.of R M) n hn
    rw [rank_subsingleton']
    exact zero_le
  | succ j ih =>
    intro n hn M _ _ hM
    have ih' := ih (n + 1) (by lia)
    induction hM using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
    | subsingleton M =>
      exact rank_ext_of_isZero (T.map_isZero (ModuleCat.isZero_of_subsingleton _)) n
    | quotient M p e =>
      have h₁ (x : p.asIdeal) : p.asIdeal.mkQ x.1 = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 x.2
      have hfg : Function.Exact p.asIdeal.subtype (e.symm.toLinearMap ∘ₗ p.asIdeal.mkQ) := by
        intro x
        constructor
        · intro hx
          have h₂ : p.asIdeal.mkQ x = 0 := e.symm.map_eq_zero_iff.1 hx
          exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).1 h₂⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact e.symm.map_eq_zero_iff.2 (h₁ x)
      let S : ShortComplex (ModuleCat.{w'} R) :=
        ShortComplex.mk (ModuleCat.ofHom p.asIdeal.subtype)
          (ModuleCat.ofHom (e.symm.toLinearMap ∘ₗ p.asIdeal.mkQ))
          (by ext x; exact hfg.apply_apply_eq_zero x)
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hfg Subtype.val_injective
        (e.symm.surjective.comp (Submodule.mkQ_surjective _))
      exact rank_ext_right (hT S hS) n (ih' p.asIdeal) (h₀ n)
    | exact M₁ M₂ M₃ f g hf hg hfg h₁ h₃ =>
      let S : ShortComplex (ModuleCat.{w'} R) :=
        ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
          (by ext x; exact hfg.apply_apply_eq_zero x)
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hfg hf hg
      exact rank_ext_middle (hT S hS) n h₁ h₃

omit [Linear k C] in
/-- Morphisms in the derived category between an object isomorphic to `U` in degree zero and an
object isomorphic to a shift of `N` embed in the extension groups by `N` of any object of which `U`
is a direct summand, compatibly with endomorphisms of `N`. -/
theorem exists_embedding_ext [HasDerivedCategory.{w'} C] {U V N : C} {q : ℕ}
    {A₀ B : DerivedCategory C} (e₁ : A₀ ≅ (DerivedCategory.singleFunctor C 0).obj U)
    (e₂ : B ≅ ((DerivedCategory.singleFunctor C 0).obj N)⟦(q : ℤ)⟧) (α : U ⟶ V) (β : V ⟶ U)
    (hαβ : α ≫ β = 𝟙 U) : ∃ φ : (A₀ ⟶ B) →+ Ext V N q, Function.Injective φ ∧
      ∀ (θ : B ⟶ B) (g : N ⟶ N), θ ≫ e₂.hom =
        e₂.hom ≫ ((DerivedCategory.singleFunctor C 0).map g)⟦(q : ℤ)⟧' →
          ∀ v, φ (v ≫ θ) = (φ v).comp (Ext.mk₀ g) (add_zero q) := by
  let ψ : (A₀ ⟶ B) →+ Ext U N q :=
    { toFun v := Ext.homAddEquiv.symm (e₁.inv ≫ v ≫ e₂.hom)
      map_zero' := by
        rw [zero_comp, comp_zero]
        exact map_zero _
      map_add' v w := by
        rw [Preadditive.add_comp, Preadditive.comp_add]
        exact map_add _ _ _ }
  have hψ (v : A₀ ⟶ B) : Ext.homAddEquiv (ψ v) = e₁.inv ≫ v ≫ e₂.hom :=
    AddEquiv.apply_symm_apply _ _
  refine ⟨{ toFun := fun v ↦ (Ext.mk₀ β).comp (ψ v) (zero_add q)
            map_zero' := by rw [map_zero, Ext.comp_zero]
            map_add' := fun v w ↦ by rw [map_add, Ext.comp_add] }, fun v w h ↦ ?_,
    fun θ g hθ v ↦ ?_⟩
  · have h₁ : (Ext.mk₀ α).comp ((Ext.mk₀ β).comp (ψ v) (zero_add q)) (zero_add q) =
        (Ext.mk₀ α).comp ((Ext.mk₀ β).comp (ψ w) (zero_add q)) (zero_add q) :=
      congrArg (fun x ↦ (Ext.mk₀ α).comp x (zero_add q)) h
    rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, hαβ, Ext.mk₀_id_comp,
      Ext.mk₀_id_comp] at h₁
    have h₂ := Ext.homAddEquiv.symm.injective h₁
    exact (cancel_mono e₂.hom).1 ((cancel_epi e₁.inv).1 h₂)
  · have h₁ : ψ (v ≫ θ) = (ψ v).comp (Ext.mk₀ g) (add_zero q) := by
      refine Ext.homAddEquiv.injective ?_
      rw [hψ, Ext.homAddEquiv_apply, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀,
        ← Ext.homAddEquiv_apply, hψ, Category.assoc, hθ, Category.assoc, Category.assoc]
    change (Ext.mk₀ β).comp (ψ (v ≫ θ)) (zero_add q) =
      ((Ext.mk₀ β).comp (ψ v) (zero_add q)).comp (Ext.mk₀ g) (add_zero q)
    rw [h₁, Ext.comp_assoc_of_third_deg_zero]

end MathlibExt.CategoryTheory.CountableExt
