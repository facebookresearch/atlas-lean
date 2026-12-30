/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GraphicalModels.BayesianDirichletScore
import MathlibExt.Algebra.Polynomial.CharlierLattice

/-! # The rising factorial shared by the Dirichlet score and Charlier weights -/

open Cslib.MachineLearning.GraphicalModels.BayesianDirichlet CharlierLattice

example (b : ℝ) (k : ℕ) : rising b k = (ascPochhammer ℝ k).eval b := rfl

example (b : ℝ) (k : ℕ) : rising b (k + 1) = rising b k * (b + k) :=
  ascPochhammer_succ_eval k b

example (a b : ℝ) (k : ℕ) : weight a b k = a ^ k / (rising b k * k.factorial) := by
  simp [weight, rising]

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    weight a b (-1) = 0 ∧ rising b 0 = 1 ∧
      a * weight a b ((k : ℤ) - 1) = (k : ℝ) * (k + b - 1) * weight a b k :=
  pearson a b ha hb k
