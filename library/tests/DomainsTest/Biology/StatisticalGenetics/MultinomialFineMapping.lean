/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.MultinomialFineMapping
import Mathlib.Tactic.NormNum

/-!
# Tests for the coupled configuration prior
-/

open Finset Domains.Biology.StatisticalGenetics.MultinomialFineMapping

-- With `n = 4` SNPs and models of sizes `m = 1`, `l = 2`, there are `C(4,1) C(4,2) = 24` pairs, of
-- which `C(4,1) C(3,2) = 12` are disjoint.
example : ∑ A ∈ sized 4 1, ((sized 4 2).filter (fun B => Disjoint A B)).card = 12 := by
  rw [card_disjoint_pairs]; decide

-- With `n = 4`, `m = 1`, `l = 1`, `κ = 2`: the size-1 partner of a size-1 model is disjoint in
-- `C(3,1) = 3` cases and overlapping in `C(4,1) − C(3,1) = 1`, so the denominator is `3 + 2·1 = 5`
-- and `τ = 4/5`; swapping the weights `1` and `κ` would give `2·3 + 1 = 7`.
example : denom 4 1 1 2 = 5 := by unfold denom; norm_num [Nat.choose]

example : tau 4 1 1 2 = 4 / 5 := by unfold tau denom; norm_num [Nat.choose]

example : (2 : ℝ) * (3 : ℕ).choose 1 + 1 * (((4 : ℕ).choose 1 : ℝ) - (3 : ℕ).choose 1) = 7 := by
  norm_num [Nat.choose]

-- A larger size class: `n = 4`, `m = 1`, `l = 2`, `κ = 3` gives `τ = 6/12 = 1/2`.
example : tau 4 1 2 3 = 1 / 2 := by unfold tau denom; norm_num [Nat.choose]

-- No coupling gives `τ = 1`.
example : tau 4 1 2 1 = 1 := tau_one (by norm_num) 1

-- Size-class mass is preserved at `κ = 3`.
example : ∑ A ∈ sized 4 1, ∑ B ∈ sized 4 2,
      (1 / 4 : ℝ) * (1 / 6) * tau 4 1 2 3 * coupleWeight 3 A B =
    ∑ _A ∈ sized 4 1, ∑ _B ∈ sized 4 2, (1 / 4 : ℝ) * (1 / 6) :=
  size_class_mass 4 1 2 (by norm_num) _ _

-- Total mass: uniform priors over the `2^3 = 8` models of `n = 3` SNPs give coupled mass `1`.
example : ∑ A ∈ (univ : Finset (Fin 3)).powerset, ∑ B ∈ (univ : Finset (Fin 3)).powerset,
      (fun _ : ℕ => (1 / 8 : ℝ)) A.card * (fun _ : ℕ => (1 / 8 : ℝ)) B.card *
        tau 3 A.card B.card 5 * coupleWeight 5 A B = 1 := by
  rw [total_mass 3 (by norm_num) (fun _ => (1 / 8 : ℝ)) (fun _ => (1 / 8 : ℝ))]
  simp

-- The actual weight assignment: `κ` on models that share a variant and `1` on disjoint ones.
example : coupleWeight (n := 4) 2 {0} {0} = 2 := by simp [coupleWeight]

example : coupleWeight (n := 4) 2 {0} {1} = 1 := by simp [coupleWeight]

-- Through `sum_coupleWeight` on a concrete singleton: the size-1 partners of `{0}` in `Fin 4` carry
-- total weight `3·1 + 1·2 = 5` (swapping the branches would give `7`).
example : ∑ B ∈ sized 4 1, coupleWeight 2 ({0} : Finset (Fin 4)) B = 5 := by
  rw [sum_coupleWeight (by rfl) 1 2]; unfold denom; norm_num [Nat.choose]
