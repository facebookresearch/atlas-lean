/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialEvaluationCylinder.CoreHomotopy
public import MathlibExt.AlgebraicTopology.NativeInitialSectionModels
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# The section and equivalence cylinder of a boundary lift

First split a map using the empty inclusion. Use a second lift,
over the original map, on the nerve of the codiscrete two-point category.
Its nonconstant edge carries the two inverse triangles.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite SSet
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

noncomputable section

namespace MathlibExt.AlgebraicTopology.InitialEvaluationCylinder

open NativeInitialSectionModels QuasicategoricalModels StableInfinityMappingSpaceMaps
open NativeSZeroFoldModels CategoricalCocartesianSections

variable {X Y : SSet.{u}}

private abbrev Ends : SSet.{u} :=
  (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

private abbrev Interval := nerve (Codiscrete (ULift.{u} Bool))

private def embed : Ends.{u} ⟶ Interval.{u} where
  app _ := ↾fun b ↦ Codiscrete.equivFun.symm (fun _ ↦ b)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro b
    apply Codiscrete.equivFun.injective
    rfl

private def endpoints (f g : X ⟶ Y) : X ⊗ Ends.{u} ⟶ Y where
  app n := ↾fun a ↦ if a.2.down then g.app n a.1 else f.app n a.1
  naturality n m l := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨_ | _⟩⟩
    · exact ConcreteCategory.congr_hom (f.naturality l) x
    · exact ConcreteCategory.congr_hom (g.naturality l) x

private def path : Interval.{u} _⦋1⦌ :=
  Codiscrete.equivFun.symm ![ULift.up false, ULift.up true]

private lemma path_equivalence : IsEquivalenceEdge Interval.{u} path := by
  let l : ULift.{u} Bool := ULift.up false
  let r : ULift.{u} Bool := ULift.up true
  refine ⟨Codiscrete.equivFun.symm ![r, l], Codiscrete.equivFun.symm ![l, r, l],
    Codiscrete.equivFun.symm ![r, l, r], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply Codiscrete.equivFun.injective; funext i; fin_cases i <;> rfl

private lemma natural_equivalence (f g : X ⟶ Y) (H : X ⊗ Interval.{u} ⟶ Y)
    (h : X ◁ embed ≫ H = endpoints f g) : NaturallyEquivalentMaps f g := by
  let t : Interval.{u} ⟶ mapping X Y := MonoidalClosed.curry H
  refine ⟨t.app _ path, IsEquivalenceEdge.map t path_equivalence, ?_, ?_⟩
  · rw [← δ_naturality_apply]
    apply (mappingZero X Y).symm.injective
    rw [Equiv.symm_apply_apply]
    ext n x
    exact congrArg (fun a ↦ a (x, ULift.up false)) (congr_app h n)
  · rw [← δ_naturality_apply]
    apply (mappingZero X Y).symm.injective
    rw [Equiv.symm_apply_apply]
    ext n x
    exact congrArg (fun a ↦ a (x, ULift.up true)) (congr_app h n)

/-- A simplicial map lifting against all boundaries admits a strict section,
and its composite with that section is naturally equivalent to the identity
in the full native mapping object. -/
public theorem split (f : X ⟶ Y)
    (hf : ∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι f) :
    ∃ g : Y ⟶ X, g ≫ f = 𝟙 Y ∧ NaturallyEquivalentMaps (f ≫ g) (𝟙 X) := by
  have hr : modelCategoryQuillen.I.rlp f := by
    rintro _ _ _ ⟨n⟩
    exact hf n
  rw [← rlp_monomorphisms] at hr
  have := hr (initial.to Y) (by infer_instance)
  let a : CommSq (initial.to X) (initial.to Y) f (𝟙 Y) := ⟨by simp⟩
  let g := a.lift
  have hg : g ≫ f = 𝟙 Y := a.fac_right
  have := hr (X ◁ embed.{u}) (by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro n
    apply (CategoryTheory.mono_iff_injective _).mpr
    intro a b h
    exact Prod.ext (congrArg (fun z : (X ⊗ Interval).obj n ↦ z.1) h)
      (congrArg (fun z : (X ⊗ Interval).obj n ↦ Codiscrete.equivFun z.2 0) h))
  let b : CommSq (endpoints (f ≫ g) (𝟙 X)) (X ◁ embed.{u}) f
      (CartesianMonoidalCategory.fst _ _ ≫ f) := by
    constructor
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨_ | _⟩⟩
    · exact ConcreteCategory.congr_hom (congr_app (show (f ≫ g) ≫ f = f by
        rw [Category.assoc, hg, Category.comp_id]) n) x
    · rfl
  exact ⟨g, hg, natural_equivalence _ _ b.lift b.fac_left⟩

/-- Complete a normalized fibre evaluation to an initial section comparison
if its actual map lifts against every simplicial boundary. -/
public def comparisonOfLifts {E B A : SSet.{u}} {p : E ⟶ B} {q : A ⟶ B} {x : A _⦋0⦌}
    (ev : SectionFibreEvaluation p q x)
    (h : ∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι ev.map) :
    InitialSectionComparison p q x := by
  let g := (split ev.map h).choose
  have hg : g ≫ ev.map = 𝟙 _ := (split ev.map h).choose_spec.1
  have he : NaturallyEquivalentMaps (ev.map ≫ g) (𝟙 _) := (split ev.map h).choose_spec.2
  refine ⟨ev, g, ?_, he, weak_of_section ev.map g hg he⟩
  rw [hg]
  let a := mappingZero _ _ (𝟙 (SimplicialCovariantModels.fibre p (baseVertex q x)))
  exact ⟨_, identity_edge_isEquivalence _ a,
    (mapping _ _).δ_comp_σ_succ'_apply (j := 1) (i := 0) rfl a,
    (mapping _ _).δ_comp_σ_self'_apply (j := 0) (i := 0) rfl a⟩

end MathlibExt.AlgebraicTopology.InitialEvaluationCylinder
