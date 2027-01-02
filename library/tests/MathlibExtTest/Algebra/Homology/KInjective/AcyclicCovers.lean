/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.AcyclicCovers
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

@[expose] public section

open CategoryTheory CategoryTheory.Abelian MathlibExt.AcyclicCovers

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (I : CochainComplex C ℤ)

-- Projective objects are acyclic for the cohomology of every complex.
private theorem acy_of_projective (P : C) [Projective P] : Acy I P := by
  intro n k hk x
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact x.eq_zero_of_projective

-- With enough projectives, every object is a quotient of an acyclic object, so that morphisms from
-- projective objects to the cohomology of an unbounded K-injective complex lift to the cocycles.
example [EnoughProjectives C] [I.IsKInjective] [∀ n, Injective (I.X n)] (P : C) [Projective P]
    (n : ℤ) (x : P ⟶ I.homology n) : ∃ z : P ⟶ I.cycles n, z ≫ I.homologyπ n = x :=
  exists_lift_homology (fun A => ⟨_, Projective.π A, inferInstance, acy_of_projective I _⟩)
    (acy_of_projective I P) n x
