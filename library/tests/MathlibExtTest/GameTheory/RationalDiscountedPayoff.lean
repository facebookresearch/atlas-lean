/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RationalDiscountedPayoff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Policy selection, a stochastic path, and a two-discount cycle -/

open Convexity Matrix Polynomial Filter
open scoped Topology
open MathlibExt.GameTheory.DiscountedPolicy

namespace MathlibExtTest.RationalDiscountedPayoff

private def cycle : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private theorem stochastic : cycle ∈ rowStochastic ℝ (Fin 2) := by
  apply mem_rowStochastic_iff_sum.mpr
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [cycle]
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, cycle]

-- Max selects the successor 1 at state 0. Min, not Max, selects 0 at state 1.
private noncomputable def next (_ : Fin 2) (a : Bool) : StdSimplex ℝ (Fin 2) :=
  .single (if a then 1 else 0)

example : policyKernel (fun i : Fin 2 => decide (i = 0)) next (fun _ => true) (fun _ => false) =
    cycle := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [policyKernel, next, cycle, Finsupp.single_apply]

-- The transition probability must multiply the path contribution as well as the discount.
-- With probability 1/2 of going to state 1, a 1/2 continuation factor and terminal reward 4,
-- this one-step path contributes 1, not 2.
example : pathTerm (!![1/2, 1/2; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
    ![1/2, 0] ![0, 4] 1 0 (fun _ => 1) = 1 := by norm_num [pathTerm]

-- Stage rewards normalized by 1-a and 1-b matter. With rewards 0 and 1 the even stages
-- from state 0 contribute nothing, and the first odd-stage contribution is a*(1-b).
example (a b : ℝ) (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1) :
    pathPayoff cycle ![a, b] ![0, 1] 0 = a * (1 - b) / (1 - a * b) := by
  have hd (i : Fin 2) : (![a, b] : Fin 2 → ℝ) i ∈ Set.Ico 0 1 := by
    fin_cases i <;> assumption
  have h := ((hasSum_path_resolvent stochastic hd ![0, 1]).2 0).tsum_eq
  change pathPayoff cycle ![a, b] ![0, 1] 0 = _ at h
  rw [h]
  simp [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two, det_fin_two, mulVec, dotProduct,
    Fin.sum_univ_two, diagonal_mul, cycle, div_eq_mul_inv]
  ring

-- A genuinely rational discount at state 1: the two factors approach one differently.
example (r : Fin 2 → ℝ) : ∃ (N : Fin 2 → ℝ[X]) (D : ℝ[X]), ∀ᶠ t in 𝓝[<] (1 : ℝ),
    D.eval t ≠ 0 ∧ ∀ i, pathPayoff
      (policyKernel (fun s : Fin 2 => decide (s = 0)) next (fun _ => true) (fun _ => false))
      ![t, t / (2 - t)] r i = (N i).eval t / D.eval t := by
  apply rational_pathPayoff (p := fun _ => X) (q := ![1, C 2 - X])
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht₁ := ht.2
  have h : 0 < 2 - t := by linarith
  intro i
  fin_cases i
  · simpa using And.intro ht.1.le ht.2
  · change eval t (C 2 - X) ≠ 0 ∧ t / (2 - t) = X.eval t / eval t (C 2 - X) ∧
      t / (2 - t) ∈ Set.Ico 0 1
    rw [eval_sub, eval_C, eval_X]
    exact ⟨h.ne', rfl, div_nonneg ht.1.le h.le, (div_lt_one h).2 (by linarith)⟩

end MathlibExtTest.RationalDiscountedPayoff
