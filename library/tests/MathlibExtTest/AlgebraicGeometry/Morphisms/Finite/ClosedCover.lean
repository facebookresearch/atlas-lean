/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Morphisms.Finite.ClosedCover

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

example {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    {m : ℕ} {Z : Fin m → Scheme.{u}} (i : ∀ j, Z j ⟶ X) [∀ j, IsClosedImmersion (i j)]
    [∀ j, IsFinite (i j ≫ f)] (hcov : ⋃ j, Set.range (i j) = Set.univ) : IsFinite f :=
  IsFinite.of_isClosedImmersion_cover f i hcov

-- A single closed subscheme with full underlying set.
example {X S Z : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ f)]
    (hi : Set.range i = Set.univ) : IsFinite f :=
  IsFinite.of_isClosedImmersion_cover (ι := Unit) f (fun _ ↦ i) (by rw [Set.iUnion_const]; exact hi)

-- Two closed subschemes covering `X`.
example {X S Z₁ Z₂ : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    [IsFinite (i₁ ≫ f)] [IsFinite (i₂ ≫ f)] (h : Set.range i₁ ∪ Set.range i₂ = Set.univ) :
    IsFinite f := by
  let Z : Bool → Scheme.{u} := fun b ↦ bif b then Z₁ else Z₂
  let i : ∀ b, Z b ⟶ X := fun b ↦ match b with
    | true => i₁
    | false => i₂
  have : ∀ b, IsClosedImmersion (i b) := fun b ↦ by cases b <;> assumption
  have : ∀ b, IsFinite (i b ≫ f) := fun b ↦ by cases b <;> assumption
  refine IsFinite.of_isClosedImmersion_cover f i (Set.eq_univ_of_forall fun x ↦ ?_)
  rcases (h ▸ Set.mem_univ x : x ∈ Set.range i₁ ∪ Set.range i₂) with hx | hx
  · exact Set.mem_iUnion.mpr ⟨true, hx⟩
  · exact Set.mem_iUnion.mpr ⟨false, hx⟩
