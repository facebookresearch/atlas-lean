/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDisjointCoverSections

/-!
# Small étale sections of a scheme coproduct

The two summands of a scheme coproduct are étale objects over the
coproduct. The product cone on the terminal object's sections uses
the literal left and right coproduct inclusions.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace AlgebraicGeometry.Scheme

variable (S T : Scheme.{u})

/-- The two summands as objects of the small étale site of the coproduct. -/
abbrev coprodEtalePiece : WalkingPair → (S ⨿ T : Scheme.{u}).Etale
  | .left => Etale.mk (coprod.inl : S ⟶ S ⨿ T)
  | .right => Etale.mk (coprod.inr : T ⟶ S ⨿ T)

/-- Each coproduct inclusion is an arrow to the identity étale object. -/
abbrev coprodEtaleι (i : WalkingPair) :
    coprodEtalePiece S T i ⟶ Etale.mk (𝟙 (S ⨿ T : Scheme.{u})) :=
  match i with
  | .left => MorphismProperty.Over.homMk (coprod.inl : S ⟶ S ⨿ T) (Category.comp_id _)
  | .right => MorphismProperty.Over.homMk (coprod.inr : T ⟶ S ⨿ T) (Category.comp_id _)

private theorem etale_mono_of_mono_left {Z : Scheme.{u}} {U V : Z.Etale} (f : U ⟶ V)
    (hf : Mono f.left) : Mono f := by
  have := hf
  constructor
  intro W a b h
  apply MorphismProperty.Over.Hom.ext
  exact (cancel_mono f.left).1 (congrArg (fun k : W ⟶ V => k.left) h)

private theorem coprodEtaleι_mono (i : WalkingPair) : Mono (coprodEtaleι S T i) := by
  cases i
  · exact etale_mono_of_mono_left (coprodEtaleι S T .left)
      (inferInstanceAs (Mono (coprod.inl : S ⟶ S ⨿ T)))
  · exact etale_mono_of_mono_left (coprodEtaleι S T .right)
      (inferInstanceAs (Mono (coprod.inr : T ⟶ S ⨿ T)))

private theorem coprodEtaleι_cover :
    ⋃ i, Set.range (coprodEtaleι S T i).left = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    obtain ⟨p, rfl⟩ := (coprodMk S T).surjective x
    cases p with
    | inl s =>
      have h : coprodMk S T (.inl s) ∈ Set.range (coprod.inl : S ⟶ S ⨿ T) :=
        ⟨s, (coprodMk_inl S T s).symm⟩
      exact Set.mem_iUnion.mpr ⟨.left, h⟩
    | inr t =>
      have h : coprodMk S T (.inr t) ∈ Set.range (coprod.inr : T ⟶ S ⨿ T) :=
        ⟨t, (coprodMk_inr S T t).symm⟩
      exact Set.mem_iUnion.mpr ⟨.right, h⟩

private theorem coprodEtaleι_disjoint :
    Pairwise fun i j =>
      Disjoint (Set.range (coprodEtaleι S T i).left) (Set.range (coprodEtaleι S T j).left) := by
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact (isCompl_range_inl_inr S T).disjoint
  · exact (isCompl_range_inl_inr S T).disjoint.symm
  · exact (hij rfl).elim

variable {A : Type v} [Category.{w} A]
variable (F : Sheaf (S ⨿ T : Scheme.{u}).smallEtaleTopology A)

/-- The sheaf evaluated on the terminal étale object of the coproduct is the product of
its evaluations on the two actual summands. -/
@[no_expose]
def isLimitCoprodEtaleSections :
    IsLimit (Fan.mk (F.obj.obj (op (Etale.mk (𝟙 (S ⨿ T : Scheme.{u})))))
      (fun i => F.obj.map (coprodEtaleι S T i).op)) := by
  have (i : WalkingPair) : Mono (coprodEtaleι S T i) := coprodEtaleι_mono S T i
  exact isLimitSectionsOfDisjointEtaleCover F (coprodEtaleι S T)
    (coprodEtaleι_cover S T) (coprodEtaleι_disjoint S T)

variable {E : A}
variable (a : E ⟶ F.obj.obj (op (coprodEtalePiece S T .left)))
variable (b : E ⟶ F.obj.obj (op (coprodEtalePiece S T .right)))

private def coprodEtaleSectionFamily (i : WalkingPair) :
    E ⟶ F.obj.obj (op (coprodEtalePiece S T i)) :=
  match i with
  | .left => a
  | .right => b

/-- Glue two sections parameterized by the same coefficient object. -/
@[no_expose]
def coprodEtaleSectionsLift : E ⟶ F.obj.obj (op (Etale.mk (𝟙 (S ⨿ T : Scheme.{u})))) :=
  Fan.IsLimit.lift (isLimitCoprodEtaleSections S T F) (coprodEtaleSectionFamily S T F a b)

@[reassoc (attr := simp)]
theorem coprodEtaleSectionsLift_left :
    coprodEtaleSectionsLift S T F a b ≫ F.obj.map (coprodEtaleι S T .left).op = a :=
  Fan.IsLimit.fac (isLimitCoprodEtaleSections S T F) (coprodEtaleSectionFamily S T F a b) .left

@[reassoc (attr := simp)]
theorem coprodEtaleSectionsLift_right :
    coprodEtaleSectionsLift S T F a b ≫ F.obj.map (coprodEtaleι S T .right).op = b :=
  Fan.IsLimit.fac (isLimitCoprodEtaleSections S T F) (coprodEtaleSectionFamily S T F a b) .right

end AlgebraicGeometry.Scheme
