/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.RoughSandwich
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.PrimeClosure

example : sift {1, 2} {2} = {1} := by
  simp [sift, filter_insert, filter_singleton, Nat.prime_two.primeFactors]

-- Exact local counts up to level k leave just the tilted tail.
example (X S : Finset ℕ) (k : ℕ) {Y C : ℝ} (hy : 1 ≤ Y)
    (hs : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Y) (hc : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ C)
    (h : ∀ t ⊆ S, t.card ≤ k → ((hits X t).card : ℝ) = weight t * X.card) :
    |((sift X S).card : ℝ) - (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * X.card| ≤
      2 * (exp (2 * C) / 2 ^ k * X.card) := by
  have hb := block_sieve X S (fun _ => 1) X.card k (a := 2) (M := X.card) (R := 0) (E := 0)
    hy hs hc (by norm_num) le_rfl le_rfl (by simp) (by simp) (by
      intro t ht hk
      have hh := h t ht hk
      have he := congrArg (fun x : ℝ => (x : ℂ)) hh
      push_cast at he
      simp [he, hh])
  simpa [-Complex.ofReal_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Real.norm_eq_abs] using hb
