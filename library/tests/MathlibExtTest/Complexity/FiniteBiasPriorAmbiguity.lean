/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteBiasPriorAmbiguity
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (n : ℕ) (u : Fin (n + 2) → Set.Icc (0 : ℝ) 1) (inj : Function.Injective u)
    (p q : Fin (n + 2) → ℝ) (h : ∀ k ≤ n + 1,
      (∑ i, p i * (u i : ℝ) ^ k) = ∑ i, q i * (u i : ℝ) ^ k) : p = q := by
  have e := (finite_bias_prior_ambiguity n u inj).1 p q
  have z := e.mp (fun k hk => h k (by omega))
  funext i; apply sub_eq_zero.mp; simpa [h (n + 1) le_rfl] using z i
