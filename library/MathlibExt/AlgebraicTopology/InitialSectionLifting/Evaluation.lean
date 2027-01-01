/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialSectionLifting.Parameters
public import MathlibExt.AlgebraicTopology.NativeInitialSectionModels

/-!
# Evaluating families of cocartesian sections

Uncurrying identifies maps into the native section object with families
of maps over the diagram that are cocartesian at each parameter vertex.
Under this identification, evaluation restricts a family along a constant
diagram vertex and the identity of its parameter.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

noncomputable section

namespace MathlibExt.AlgebraicTopology.InitialSectionLifting

open CategoricalCocartesianSections NativeInitialSectionModels

variable {E B A T V : SSet.{u}} {p : E ⟶ B} {q : A ⟶ B}

/-- Apply `MonoidalClosed.uncurry` after including the section subcomplex. -/
@[expose] public def unpack (s : T ⟶ sectionsOver p q) : A ⊗ T ⟶ E :=
  MonoidalClosed.uncurry (s ≫ (sectionSubcomplexOver p q).ι)

/-- Uncurrying detects equality of section families by
`MonoidalClosed.uncurry_injective` and monicity of the inclusion. -/
public lemma unpack_injective : Function.Injective (unpack (T := T) (p := p) (q := q)) :=
  fun _ _ h ↦ (cancel_mono (sectionSubcomplexOver p q).ι).mp (MonoidalClosed.uncurry_injective h)

/-- Change of parameter for a section family by `MonoidalClosed.uncurry_natural_left`. -/
public lemma unpack_comp (f : V ⟶ T) (s : T ⟶ sectionsOver p q) :
    unpack (f ≫ s) = _ ◁ f ≫ unpack s := by
  unfold unpack
  erw [Category.assoc, MonoidalClosed.uncurry_natural_left]

/-- Each parameter simplex of a section family lies over the prescribed diagram. -/
public lemma unpack_over (s : T ⟶ sectionsOver p q) : unpack s ≫ p = fst _ _ ≫ q := by
  ext i x
  exact (s.app i x.2).property.1 i (𝟙 i) x.1

/-- At each parameter vertex a section family is cocartesian along every diagram edge. -/
public lemma unpack_horizontal (s : T ⟶ sectionsOver p q) : Horizontal p (unpack s) := by
  intro r e
  change IsCocartesianEdge p (((s.app _ (T.map (SimplexCategory.σ 0).op r)).val.app _ (𝟙 _)) e)
  rw [NatTrans.naturality_apply]
  change IsCocartesianEdge p (((s.app _ r).val.app _ ((SimplexCategory.σ 0).op ≫ 𝟙 _)) e)
  rw [show (SimplexCategory.σ (0 : Fin 1)).op ≫ 𝟙 _ = vertexParameter (op ⦋0⦌) 0 from
    Subsingleton.elim _ _]
  exact (s.app _ r).property.2 0 e

/-- A family over the diagram that is cocartesian at each parameter vertex
gives a map to the section object, by `MonoidalClosed.curry`. -/
@[expose] public def pack (a : A ⊗ T ⟶ E) (h : a ≫ p = fst _ _ ≫ q)
    (hh : Horizontal p a) : T ⟶ sectionsOver p q :=
  Subcomplex.lift (MonoidalClosed.curry a) (by
    rintro i _ ⟨t, rfl⟩
    constructor
    · intro j f x
      exact congrArg (fun g ↦ g (x, T.map f t)) (congr_app h j)
    · intro r e
      have he := hh (T.map (SimplexCategory.const ⦋0⦌ i.unop r).op t) e
      change IsCocartesianEdge p (a.app _ (e,
        T.map (SimplexCategory.σ 0).op (T.map (SimplexCategory.const ⦋0⦌ i.unop r).op t))) at he
      rw [← Functor.map_comp_apply] at he
      exact he)

/-- Recover the original horizontal family over the diagram by
`MonoidalClosed.uncurry_curry`. -/
public lemma unpack_pack (a : A ⊗ T ⟶ E) (h : a ≫ p = fst _ _ ≫ q) (hh : Horizontal p a) :
    unpack (pack a h hh) = a := MonoidalClosed.uncurry_curry a

variable (p q) (x : A _⦋0⦌)

/-- Every normalized fibre evaluation restricts the uncurried family at the chosen vertex. -/
public lemma evaluation_fst (ev : SectionFibreEvaluation p q x) (s : T ⟶ sectionsOver p q) :
    s ≫ ev.map ≫ pullback.fst p (SSet.const (baseVertex q x) : Δ[0] ⟶ B) =
      lift (SSet.const x) (𝟙 T) ≫ unpack s := by
  rw [ev.normalization]
  rfl

end MathlibExt.AlgebraicTopology.InitialSectionLifting
