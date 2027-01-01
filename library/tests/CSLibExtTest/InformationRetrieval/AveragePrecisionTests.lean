/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.AveragePrecision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for the expected average precision of a uniformly random order

* One relevant document among $N \ge 1$: the expected average precision is $H_N/N$; $3/4$ for
  $N = 2$ and $7381/25200$ for $N = 10$.
* Two relevant documents among $4$: $49/72$.
* All $N \ge 1$ documents relevant: $1$.

The first example takes a relevant document among $N$ documents, so that $N \ge 1$; the last assumes
$N \ge 1$; the others have no hypothesis.
-/

namespace CSLibExtTest.InformationRetrieval.AveragePrecision

open Finset Cslib.InformationRetrieval
open scoped BigOperators

/-- One relevant document among $N \ge 1$: the expected average precision is $H_N/N$. -/
example {N : ℕ} (d₀ : Fin N) :
    𝔼 π : Equiv.Perm (Fin N), averagePrecision (· = d₀) π = harmonic N / N := by
  have h : #{d : Fin N | d = d₀} = 1 := by rw [Finset.filter_eq' Finset.univ d₀]; simp
  rw [expect_averagePrecision _ h.ge, h]
  simp

/-- One relevant document among $2$: $3/4$. -/
example : 𝔼 π : Equiv.Perm (Fin 2), averagePrecision (· = (0 : Fin 2)) π = 3 / 4 := by
  have h : #{d : Fin 2 | d = 0} = 1 := by decide
  rw [expect_averagePrecision _ h.ge, h]
  norm_num [harmonic, Finset.sum_range_succ]

/-- One relevant document among $10$: $7381/25200$. -/
example : 𝔼 π : Equiv.Perm (Fin 10), averagePrecision (· = (0 : Fin 10)) π = 7381 / 25200 := by
  have h : #{d : Fin 10 | d = 0} = 1 := by decide
  rw [expect_averagePrecision _ h.ge, h]
  norm_num [harmonic, Finset.sum_range_succ]

/-- Two relevant documents among $4$: $49/72$. -/
example : 𝔼 π : Equiv.Perm (Fin 4), averagePrecision (fun d : Fin 4 => d.val < 2) π = 49 / 72 := by
  have h : #{d : Fin 4 | d.val < 2} = 2 := by decide
  rw [expect_averagePrecision _ (by rw [h]; norm_num), h]
  norm_num [harmonic, Finset.sum_range_succ]

/-- All $N \ge 1$ documents relevant: $1$. -/
example {N : ℕ} (hN : 1 ≤ N) :
    𝔼 π : Equiv.Perm (Fin N), averagePrecision (fun _ : Fin N => True) π = 1 := by
  have h : #{d : Fin N | True} = N := by simp
  rw [expect_averagePrecision _ (by rw [h]; exact hN), h]
  rcases Nat.lt_or_ge N 2 with h2 | h2
  · have : N = 1 := by omega
    subst this
    norm_num [harmonic]
  · have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast h2
      linarith
    have hN0 : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    field_simp
    ring

end CSLibExtTest.InformationRetrieval.AveragePrecision
