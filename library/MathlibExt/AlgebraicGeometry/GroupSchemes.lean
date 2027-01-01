/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Group schemes over a base

`WantedExt.AlgebraicGeometry.GroupSchemes.groupSchemeCharacterization` characterizes group
objects by the group laws on their relative points. It also shows that multiplication-preserving
morphisms of group schemes preserve the unit.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.GroupSchemes

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonObj _root_.AlgebraicGeometry

universe u

/-- Multiplication over the base induces a group law on every set of relative points. -/
def hasGroupLawOnPoints {S : Scheme.{u}} (G : Over S) (m : G ⊗ G ⟶ G) : Prop :=
  ∀ T : Over S, ∃ g : Group (T ⟶ G),
    letI := g
    ∀ a b : T ⟶ G, a * b = lift a b ≫ m

/-- A morphism over the base is compatible with the group-scheme multiplications. -/
def preservesMultiplication {S : Scheme.{u}} (G H : Grp (Over S)) (f : G.X ⟶ H.X) : Prop :=
  μ[G.X] ≫ f = (f ⊗ₘ f) ≫ μ[H.X]

private theorem exists_grpObj_of_groupLawOnPoints {S : Scheme.{u}}
    {G : Over S} {m : G ⊗ G ⟶ G} (h : hasGroupLawOnPoints G m) :
    ∃ g : GrpObj G, g.mul = m := by
  let groups (T : Over S) : Group (T ⟶ G) := Classical.choose (h T)
  have mul_eq (T : Over S) : letI := groups T
      ∀ a b : T ⟶ G, a * b = lift a b ≫ m := Classical.choose_spec (h T)
  let F : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
    { obj T := @GrpCat.of (T.unop ⟶ G) (groups T.unop)
      map {T U} f :=
        letI := groups T.unop
        letI := groups U.unop
        GrpCat.ofHom (MonoidHom.mk' (fun a => f.unop ≫ a) (fun a b => by
          simp only [mul_eq, ← Category.assoc, comp_lift]))
      map_id T := GrpCat.hom_ext (MonoidHom.ext fun a => Category.id_comp a)
      map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun a =>
        Category.assoc g.unop f.unop a) }
  let rep : (F ⋙ forget GrpCat).RepresentableBy G :=
    { homEquiv := Equiv.refl _
      homEquiv_comp _ _ := rfl }
  refine ⟨GrpObj.ofRepresentableBy G F rep, ?_⟩
  let := groups (G ⊗ G)
  change fst G G * snd G G = m
  rw [mul_eq, lift_fst_snd, Category.id_comp]

section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonObj _root_.AlgebraicGeometry

/-- A group scheme is smooth when its structure morphism is smooth. -/
def isSmooth {S : Scheme.{u}} (G : Grp (Over S)) : Prop :=
  Smooth G.X.hom

/-- A group scheme is flat when its structure morphism is flat. -/
def isFlat {S : Scheme.{u}} (G : Grp (Over S)) : Prop :=
  Flat G.X.hom

/-- A group scheme is separated when its structure morphism is separated. -/
def isSeparated {S : Scheme.{u}} (G : Grp (Over S)) : Prop :=
  IsSeparated G.X.hom

/-- Finite type over a field means locally of finite type and quasi-compact over its spectrum. -/
def isFiniteTypeOverField (k : Type u) [Field k]
    (G : Grp (Over (Spec (CommRingCat.of k)))) : Prop :=
  LocallyOfFiniteType G.X.hom ∧ QuasiCompact G.X.hom

end

/-- **Group schemes over a base.** A scheme `G` over an arbitrary scheme `S`, with multiplication
`m : G ×ₛ G → G` over `S`, is a group scheme precisely when the induced multiplication makes
`G(T)` a group for every scheme `T` over `S`. Equivalently, `G` has a group-object structure in
`Over S` with multiplication `m`; bundled group schemes are `Grp (Over S)`.
A morphism over `S` is a group-scheme homomorphism precisely when it preserves multiplication:
identity preservation in `IsMonHom` follows from this condition for group objects.

Source: Stacks Project, Groupoid Schemes, Section 39.4, Tag 022R, Definition 39.4.1 and the
two paragraphs following it, version of 14 July 2026,
commit `4ac4815d5a00dc2eacab7824cf4e4baafe2773ac`.
https://stacks.math.columbia.edu/tag/022R -/
public theorem groupSchemeCharacterization (S : Scheme.{u}) :
    (∀ (G : Over S) (m : G ⊗ G ⟶ G),
      hasGroupLawOnPoints G m ↔ ∃ g : GrpObj G, g.mul = m) ∧
    (∀ (G H : Grp (Over S)) (f : G.X ⟶ H.X),
      IsMonHom f ↔ preservesMultiplication G H f) := by
  constructor
  · intro G m
    constructor
    · exact exists_grpObj_of_groupLawOnPoints
    · rintro ⟨g, rfl⟩ T
      let := g
      exact ⟨Hom.group, fun a b => Hom.mul_def a b⟩
  · intro G H f
    constructor
    · intro hf
      exact hf.mul_hom
    · intro hm
      change μ[G.X] ≫ f = (f ⊗ₘ f) ≫ μ[H.X] at hm
      let postcomp : ((𝟙_ (Over S)) ⟶ G.X) →* ((𝟙_ (Over S)) ⟶ H.X) :=
        MonoidHom.mk' (fun a => a ≫ f) (fun a b => by
          simp only [Hom.mul_def, Category.assoc, hm, lift_map_assoc])
      refine ⟨?_, hm⟩
      have hOne := postcomp.map_one
      change (1 : (𝟙_ (Over S)) ⟶ G.X) ≫ f = (1 : (𝟙_ (Over S)) ⟶ H.X) at hOne
      simpa only [← MonObj.one_eq_one] using hOne

end WantedExt.AlgebraicGeometry.GroupSchemes
