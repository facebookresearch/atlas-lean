/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomMonotoneDNFSensitivity
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (A : Finset (Fin 5)) (size : A.card = 2) :
    (univ.filter fun x : Fin 2 → Fin 3 → Fin 5 =>
      decide (∃ j, ∀ i, x j i ∈ A) = false).card = 13689 := by
  have h := (random_monotone_dnf_sensitivity 5 3 2 A).1
  simp only [decide_eq_false_iff_not] at h ⊢
  norm_num only [size,Nat.reducePow,Nat.reduceSub] at h
  exact h
