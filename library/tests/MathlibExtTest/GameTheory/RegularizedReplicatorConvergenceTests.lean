/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RegularizedReplicatorConvergence

/-! # Tests for `MathlibExt.GameTheory.RegularizedReplicatorConvergence` -/

namespace MathlibExtTest.GameTheory.RegularizedReplicatorConvergence

open MathlibExt.GameTheory.RegularizedReplicator

-- Matching pennies: the row player wins `1` when the actions match and loses `1` otherwise.
private def pennies : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

-- Test section: with uniform references, the uniform pair is an equilibrium of matching pennies
-- for every regularization strength.
theorem uniform_isEquilibrium (η : ℝ) :
    IsEquilibrium pennies (fun _ => 1) (fun _ => 1) η (fun _ => 1 / 2) (fun _ => 1 / 2) := by
  refine ⟨⟨fun _ => by norm_num, by norm_num, -η * Real.log (1 / 2), fun i => ?_⟩,
    ⟨fun _ => by norm_num, by norm_num, -η * Real.log (1 / 2), fun j => ?_⟩⟩
  · fin_cases i <;> simp [rowPayoff, pennies, Fin.sum_univ_two]
  · fin_cases j <;> simp [colPayoff, pennies, Fin.sum_univ_two]

-- Test section: the constant curve at the uniform pair solves the regularized dynamics.
theorem uniform_isSolution (η : ℝ) :
    IsSolution pennies (fun _ => 1) (fun _ => 1) η (fun _ _ => 1 / 2) (fun _ _ => 1 / 2) := by
  intro t _
  refine ⟨⟨fun _ => by norm_num, by norm_num, fun i => ?_⟩,
    ⟨fun _ => by norm_num, by norm_num, fun j => ?_⟩⟩
  · convert hasDerivAt_const t (1 / 2 : ℝ) using 1
    fin_cases i <;> simp [rowPayoff, pennies, Fin.sum_univ_two] <;> ring
  · convert hasDerivAt_const t (1 / 2 : ℝ) using 1
    fin_cases j <;> simp [colPayoff, pennies, Fin.sum_univ_two] <;> ring

-- Test section: for a positive regularization strength, the uniform pair is the only
-- equilibrium of matching pennies with uniform references.
example (η : ℝ) (hη : 0 < η) (xs ys : Fin 2 → ℝ)
    (h : IsEquilibrium pennies (fun _ => 1) (fun _ => 1) η xs ys) :
    xs = (fun _ => 1 / 2) ∧ ys = fun _ => 1 / 2 :=
  Prod.ext_iff.1 ((existsUnique_isEquilibrium pennies (fun _ => one_pos) (fun _ => one_pos)
    hη).unique (y₁ := (xs, ys)) (y₂ := (fun _ => 1 / 2, fun _ => 1 / 2)) h
      (uniform_isEquilibrium η))

-- Test section: for a positive regularization strength, every solution for matching pennies
-- with uniform references converges to the uniform pair.
example (η : ℝ) (hη : 0 < η) (x y : ℝ → Fin 2 → ℝ)
    (hs : IsSolution pennies (fun _ => 1) (fun _ => 1) η x y) :
    Filter.Tendsto x Filter.atTop (nhds fun _ => 1 / 2) ∧
      Filter.Tendsto y Filter.atTop (nhds fun _ => 1 / 2) :=
  (regularizedReplicator_convergence (fun _ => one_pos) (fun _ => one_pos)
    (uniform_isEquilibrium η) hs).2.2 hη

-- Test section: a game whose equilibrium is not given in closed form still has one, for every
-- positive regularization strength.
example (η : ℝ) (hη : 0 < η) :
    ∃ xs ys, IsEquilibrium !![2, 0; 0, 1] (fun _ => 1) (fun _ => 1) η xs ys := by
  obtain ⟨⟨xs, ys⟩, h, -⟩ :=
    existsUnique_isEquilibrium !![2, 0; 0, (1 : ℝ)] (fun _ => one_pos) (fun _ => one_pos) hη
  exact ⟨xs, ys, h⟩

-- Test section: without regularization, the sum of the relative entropies from an equilibrium
-- has derivative zero along every solution.
example {M N : Type*} [Fintype M] [Fintype N] (A : Matrix M N ℝ) (μ : M → ℝ) (ν : N → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) (xs : M → ℝ) (ys : N → ℝ)
    (he : IsEquilibrium A μ ν 0 xs ys) (x : ℝ → M → ℝ) (y : ℝ → N → ℝ)
    (hs : IsSolution A μ ν 0 x y) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => relEntropy xs (x s) + relEntropy ys (y s)) 0 t := by
  simpa using (regularizedReplicator_convergence hμ hν he hs).1 t ht

-- Test section: when each player has a single action, the point masses form an equilibrium,
-- whatever the matrix, the references and the regularization.
example (A : Matrix Unit Unit ℝ) (μ ν : Unit → ℝ) (η : ℝ) :
    IsEquilibrium A μ ν η (fun _ => 1) (fun _ => 1) :=
  ⟨⟨fun _ => one_pos, by simp, rowPayoff A μ η _ _ (), fun _ => rfl⟩,
    ⟨fun _ => one_pos, by simp, colPayoff A ν η _ _ (), fun _ => rfl⟩⟩

end MathlibExtTest.GameTheory.RegularizedReplicatorConvergence
