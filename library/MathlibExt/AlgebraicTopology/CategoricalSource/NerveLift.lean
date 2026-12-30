/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CategoricalSource.NerveCocones
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import MathlibExt.AlgebraicTopology.CategoricalSource.ConeRetraction
import MathlibExt.AlgebraicTopology.CategoricalSource.NerveRange

/-!
# Extension from the ordinary nerve to the simplicial nerve

Let `C` be a simplicial category with products and equalizers, such that the simplices of the
mapping simplicial sets into every object are representable. A map from the nerve of the underlying
category of `C` to a quasicategory extends to the simplicial nerve of `C`, relatively to an inner
fibration, if it sends to equivalences the morphisms which have a retraction with the right lifting
property against the morphisms inducing fibrations between the mapping simplicial sets
(`CategoryTheory.SimplicialNerve.exists_lift_fromNerve`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open CategoryTheory.Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open MathlibExt.CategoricalSource.HornThickening

universe v u

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

private lemma toFunctor_ofFunctor {J : Type v} [LinearOrder J] (G : J ⥤ C) :
    SimplicialThickening.toFunctor (SimplicialThickening.ofFunctor G) = G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j h ↦ by
    dsimp only [SimplicialThickening.toFunctor]
    rw [SimplicialThickening.ofFunctor_map_eq _ (leOfHom h), comp_toUnit_assoc, toUnit_unit,
      Category.id_comp]
    exact (Equiv.symm_apply_apply _ _).trans (by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact congrArg G.map (Subsingleton.elim _ _))

private instance mono_fromNerve : Mono (SimplicialNerve.fromNerve C) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro G G' h
  rw [SimplicialNerve.fromNerve_app_apply, SimplicialNerve.fromNerve_app_apply] at h
  have h' := congrArg SimplicialThickening.toFunctor h
  rw [toFunctor_ofFunctor, toFunctor_ofFunctor] at h'
  exact congrArg (fun H => (Monotone.functor (f := (ULift.up : Fin (n.unop.len + 1) → ULift.{v} _))
    fun _ _ h ↦ h) ⋙ H) h'

/- A morphism `u` of a simplicial category induces fibrations if precomposition with `u` is a
fibration between the mapping simplicial sets into every object. -/
@[expose]
def InducesFibrations {y y' : C} (u : y ⟶ y') : Prop :=
  ∀ x : C, fibrations _ (eHomWhiskerRight SSet u x)

/- Let `C` be a simplicial category with products and equalizers which satisfies
`LevelwiseRepresentable C`, and `p : U ⟶ V` an inner fibration of quasicategories. A lifting problem
of the map `nerve C ⟶ SimplicialNerve C` against `p`, given by `f : nerve C ⟶ U` and
`g : SimplicialNerve C ⟶ V`, has a solution if `f` sends to an equivalence every morphism
`i : p₀ ⟶ p₁` which has a retraction `r : p₁ ⟶ p₀` with the right lifting property against the
morphisms satisfying `InducesFibrations`. -/
theorem exists_lift_fromNerve [HasProducts.{v} C] [HasEqualizers C] (hC : LevelwiseRepresentable C)
    {U V : SSet.{max u v}} {p : U ⟶ V} [SSet.InnerFibration p] [SSet.Quasicategory V]
    (f : nerve C ⟶ U) (g : SimplicialNerve C ⟶ V)
    (hf : f ≫ p = SimplicialNerve.fromNerve C ≫ g)
    (he : ∀ {p₀ p₁ : C} (i : p₀ ⟶ p₁) (r : p₁ ⟶ p₀), i ≫ r = 𝟙 p₀ →
      (∀ {y y' : C} (u : y ⟶ y') (_ : InducesFibrations u) (g : y ⟶ p₁)
        (e : y' ⟶ p₀), u ≫ e = g ≫ r → ∃ h : y' ⟶ p₁, u ≫ h = g ∧ h ≫ r = e) →
      IsEquivalenceEdge U (f.app (op ⦋1⦌) (ComposableArrows.mk₁ i))) :
    ∃ F : SimplicialNerve C ⟶ U, SimplicialNerve.fromNerve C ≫ F = f ∧ F ≫ p = g := by
  let j := SSet.Subcomplex.toRange (SimplicialNerve.fromNerve C)
  have hj : j ≫ (SSet.Subcomplex.range (SimplicialNerve.fromNerve C)).ι =
      SimplicialNerve.fromNerve C := rfl
  have hj' : inv j ≫ SimplicialNerve.fromNerve C =
      (SSet.Subcomplex.range (SimplicialNerve.fromNerve C)).ι := by
    rw [IsIso.inv_comp_eq]; exact hj.symm
  have hw {n : ℕ} (s : (SimplicialNerve C) _⦋n⦌) (w : (SimplicialNerve C) _⦋1⦌)
      (hw : (SimplicialNerve C).δ 0 w = SSet.initVertex ((nerveCocones hC).cocone s))
      (hw' : (nerveHeadAction C).pre w ((nerveCocones hC).cocone s) = (SimplicialNerve C).σ 0 s)
      (hm : w ∈ (SSet.Subcomplex.range (SimplicialNerve.fromNerve C)).obj (op ⦋1⦌)) :
      IsEquivalenceEdge U ((inv j ≫ f).app _ ⟨w, hm⟩) := by
    obtain ⟨p₀, p₁, i, r, h₁, h₂, h₃⟩ := exists_cocone_retraction (nerveCocones hC) s
    obtain rfl := h₃ w hw hw'
    have e : (inv j).app (op ⦋1⦌) ⟨morEdge i, hm⟩ = ComposableArrows.mk₁ i := by
      have h : j.app (op ⦋1⦌) (ComposableArrows.mk₁ i) = ⟨morEdge i, hm⟩ := rfl
      rw [← h]
      exact ConcreteCategory.congr_hom (congrArg (fun t => t.app (op ⦋1⦌)) (IsIso.hom_inv_id j)) _
    change IsEquivalenceEdge U (f.app (op ⦋1⦌) ((inv j).app (op ⦋1⦌) ⟨morEdge i, hm⟩))
    rw [e]
    exact he i r h₁ h₂
  obtain ⟨F, hF, hF'⟩ := (nerveCocones hC).exists_lift
    (SSet.Subcomplex.range (SimplicialNerve.fromNerve C))
    (fun x => (SimplicialNerve.bijective_fromNerve_app C (n := op ⦋0⦌) zero_le_one).2 x)
    mem_range_succ_iff (p := p) (inv j ≫ f) g
    (by rw [Category.assoc, hf, ← Category.assoc, hj']) hw
  refine ⟨F, ?_, hF'⟩
  exact (Category.assoc j _ F).trans ((congrArg (j ≫ ·) hF).trans (IsIso.hom_inv_id_assoc j f))

end CategoryTheory.SimplicialNerve
