/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SubsampleCountIdentifiability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory

example (N : ℕ) (h : 1<N) :
    ¬∃ f : Fin 2 → ℝ,∀ K : Fin (N+1),
      (∑ j : Fin 2,hypergeometricReal N K.val 1 j.val*f j)=if K.val=N then 1 else 0 := by
  exact (subsample_count_unbiased_estimable N 1 h.le).2.2.2 h
