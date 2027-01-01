/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.Balls
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.WordMachines

/-!
# The word problem for a finite presentation of a group of polynomial growth
-/

open MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68Wanted

example {G : Type} [Group G] {n m : ℕ} (φ : FreeGroup (Fin n) →* G)
    (hφ : Function.Surjective φ) (hrel : φ.ker.IsFinitelyNormallyGenerated)
    (P : Group.Generators G (Fin m)) (hP : P.HasPolynomialGrowth) :
    ComputablePred (fun w : List (Fin n × Bool) => φ (FreeGroup.mk w) = 1) :=
  polynomialGrowthWordProblemSolvable_holds G n φ hφ hrel ⟨m, P, hP⟩

open MathlibExt.GroupTheory.PolynomialGrowth

-- The zero-radius ball and normalized functions at the smallest scale.
example {G : Type} [Group G] {m : ℕ} (P : Group.Generators G (Fin m)) (u : harmonic P) :
    mass P 0 u = 0 := by
  classical
  have h : ball P 0 = {1} := by ext; simp
  simp [mass, h, u.property.1]

-- Both word algorithms compose even if the input alphabet does not generate the ambient group.
example {G : Type} [Group G] {H : Subgroup G} [H.FiniteIndex]
    (f : H →* Multiplicative ℤ) (hf : Function.Surjective f) [Finite f.ker]
    {n m : ℕ} (φ : FreeGroup (Fin n) →* G) (ψ : FreeGroup (Fin m) →* H)
    (hψ : Function.Surjective ψ) :
    ComputablePred (fun w : List (Fin n × Bool) => φ (FreeGroup.mk w) = 1) := by
  obtain ⟨_, ⟨Q⟩⟩ := Group.fg_iff_nonempty_finite_generators.mp (inferInstance : Group.FG f.ker)
  exact coset_words φ H hψ (cyclic_words ψ f hf Q.lift_surjective (finite_words Q.lift))
