/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.LagrangeSampling
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation

open Set Polynomial Lagrange LagrangeSampling

-- Jiří Lebl, Basic Analysis II, v6.3, §8.1, Exercise 8.1.7, p. 18, https://www.jirka.org/ra/.
-- Mathlib's degree-bounded submodule is the vector space in the exercise.
example (n : ℕ) : Module.finrank ℝ (degreeLE ℝ (n : WithBot ℕ)) = n + 1 := by
  rw [← degreeLT_succ_eq_degreeLE, (degreeLTEquiv ℝ (n + 1)).finrank_eq, Module.finrank_fin_fun]

private abbrev nodes : Fin 3 → ℝ := ![-1, 0, 1]
private theorem inj : Function.Injective nodes := by
  intro i j h; fin_cases i <;> fin_cases j <;> norm_num [nodes] at *

private theorem off : (1 / 2 : ℝ) ∉ range nodes := by
  rintro ⟨i, hi⟩; fin_cases i <;> norm_num [nodes] at hi

private theorem half_value : lebesgueFunction nodes (1 / 2) = 5 / 4 := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h1 : ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h2 : ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [lebesgueFunction, Fin.sum_univ_three]
  norm_num [evalBasis, Lagrange.basis, hu, h1, h2, basisDivisor, nodes, eval_prod]

-- At the half point any two independent choices in the rectangle are possible. Its upper
-- edge is attainable, but data just outside it are not, even if the true value is zero.
example : (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 1) ∧ f (1 / 2) = -1 ∧
    evalInterpolant nodes f (1 / 2) = 5 / 4) ∧
    ¬ ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 1) ∧ f (1 / 2) = 0 ∧
      evalInterpolant nodes f (1 / 2) = 3 / 2 := by
  rw [joint_range inj off, joint_range inj off, half_value]; norm_num

-- The finite compact set of the three nodes and 1/2 has exact worst error 9/4.
example : IsGreatest {r : ℝ | ∃ f : ℝ → ℝ, ContinuousOn f (insert (1 / 2) (range nodes)) ∧
    (∀ x ∈ insert (1 / 2) (range nodes), |f x| ≤ 1) ∧ ∃ s ∈ insert (1 / 2) (range nodes),
      r = |f s - evalInterpolant nodes f s|} (9 / 4) := by
  let K := insert (1 / 2 : ℝ) (range nodes)
  have hk : IsCompact K := ((finite_range nodes).insert _).isCompact
  obtain ⟨t, ht, hm, he⟩ := compact_error hk inj
    (subset_insert _ _) ⟨1 / 2, mem_insert _ _, off⟩
  have h := hm (1 / 2) (mem_insert _ _); rw [half_value] at h
  have heq : t = 1 / 2 := by
    rcases ht with e | ⟨j, rfl⟩
    · exact e
    · rw [lebesgueFunction_at_node _ inj] at h; norm_num at h
  subst t; rw [half_value] at he; convert he using 1; norm_num

-- Three nodes are necessary for strict amplification everywhere off the nodes.
private theorem two_midpoint : lebesgueFunction ![(0 : ℝ), 1] (1 / 2) = 1 := by
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h1 : ({0, 1} : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [lebesgueFunction, Fin.sum_univ_two]
  norm_num [evalBasis, Lagrange.basis, hu, h1, basisDivisor, eval_prod]

-- For two nodes strict amplification can fail, but the compact error is still attained.
example : let v : Fin 2 → ℝ := ![0, 1]; let K := insert (1 / 2 : ℝ) (range v)
    IsGreatest {r : ℝ | ∃ f : ℝ → ℝ, ContinuousOn f K ∧ (∀ x ∈ K, |f x| ≤ 1) ∧
      ∃ s ∈ K, r = |f s - evalInterpolant v f s|} 2 := by
  let v : Fin 2 → ℝ := ![0, 1]
  let K := insert (1 / 2 : ℝ) (range v)
  have hv : Function.Injective v := by
    intro i j h; fin_cases i <;> fin_cases j <;> norm_num [v] at *
  have hoff : (1 / 2 : ℝ) ∉ range v := by rintro ⟨i, hi⟩; fin_cases i <;> norm_num [v] at hi
  obtain ⟨t, ht, -, he⟩ := compact_error (K := K) (((finite_range v).insert _).isCompact) hv
    (subset_insert _ _) ⟨1 / 2, mem_insert _ _, hoff⟩
  have hL : lebesgueFunction v t = 1 := by
    rcases ht with rfl | ⟨j, rfl⟩
    · exact two_midpoint
    · exact lebesgueFunction_at_node v hv j
  simpa only [hL, one_add_one_eq_two] using he
