/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.WeightedBox
import Mathlib.Tactic

open Finset Filter MathlibExt.NumberTheory.GapCover

example : score {5} (offsets 2 2) (fun _ n => (n : ℝ)) 13 = 16 := by
  norm_num [score, Fin.sum_univ_succ, offsets, primorial_two]

-- A singleton target is good at equality with the threshold.
example : WeightedBox {3} {5} (offsets 2 1) 5 (1 / 2) (1 / 2) 0
    (fun _ n => if n = 5 then 1 / 2 else 0) where
  nonneg := by intros; split <;> norm_num
  bound := by intros; split <;> norm_num
  row := by intro p hp; norm_num [sum_ite_eq']
  bad := by norm_num [score, offsets]

example : ∃ k w : ℕ, 0 < k ∧ 0 < w ∧ ∀ᶠ R : ℕ in atTop, ∀ (x y : ℕ) (P Q : Finset ℕ),
    R ^ 11 ≤ x → R ^ 11 ≤ y →
    (∀ p ∈ P, p.Prime ∧ R ^ 2 < p ∧ p ≤ x) →
    (∀ q ∈ Q, q.Prime ∧ R ^ 2 < q ∧ w < q ∧ q ≤ y) →
    ((x : ℝ) + 1 ≤ 100 ^ 2 * Real.log ((R : ℝ) ^ 2 + 1) * P.card) →
    ((y : ℝ) + 1 ≤ 100 ^ 2 * Real.log ((R : ℝ) ^ 2 + 1) * Q.card) →
    (∀ q ∈ Q, ∀ p ∈ P, ∀ j, offsets w k j * p ≤ q) →
    ∃ b, WeightedBox P Q (offsets w k) y ((R : ℝ) ^ 6 / y)
      (100 * Real.log R * P.card / (64 * y)) (1 / 10) b :=
  weighted_box (by norm_num) (by norm_num) (by norm_num)
