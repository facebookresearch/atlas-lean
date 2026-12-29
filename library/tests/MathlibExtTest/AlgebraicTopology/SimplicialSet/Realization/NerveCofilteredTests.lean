/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.NerveCofiltered

/-!
# Tests for the nerve of a cofiltered category

The nerves of the opposite of the natural numbers and of a category with an initial object have
contractible realizations. The nerve of a discrete category with two objects, which is not
cofiltered, has a realization which is not contractible.
-/

open CategoryTheory Limits Simplicial SSet Opposite Convexity

universe u v

example : ContractibleSpace (toTop.obj (nerve ℕᵒᵖ)) := contractibleSpace_nerve ℕᵒᵖ

example (𝓔 : Type u) [Category.{v} 𝓔] [HasInitial 𝓔] :
    ContractibleSpace (toTop.obj (nerve 𝓔)) :=
  have : IsCofiltered 𝓔 := IsCofiltered.of_hasInitial 𝓔
  contractibleSpace_nerve 𝓔

/-- The realization of the nerve of a discrete category with two objects is not contractible. -/
example : ¬ ContractibleSpace (toTop.obj (nerve (Discrete Bool))) := by
  intro h
  -- The first object of a simplex is constant on each component.
  obtain ⟨F, hF⟩ := Realization.exists_desc (X := nerve (Discrete Bool)) (Z := TopCat.of Bool)
    (fun σ => .const _ (σ.obj 0).as)
    (fun θ σ a => (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le (θ 0))))).symm)
  let x (b : Bool) : toTop.obj (nerve (Discrete Bool)) := Realization.point (d := ⦋0⦌)
    (ComposableArrows.mk₀ (Discrete.mk b) : (nerve _) _⦋0⦌) default
  have key (b : Bool) : F (x b) = b := hF _ _
  have h1 := (isPreconnected_univ (α := toTop.obj (nerve (Discrete Bool)))).constant
    (f := F) F.hom.continuous.continuousOn (x := x true) (y := x false) trivial trivial
  rw [key, key] at h1
  exact absurd h1 (by decide)
