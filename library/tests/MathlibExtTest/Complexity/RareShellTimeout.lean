/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.RareShellTimeout

open ComplexityTheory.RareClock Finset

#guard time 0 0 = 1
#guard time 4 0 = 16 && time 4 1 = 16
#guard time 7 7 = 128 && time 7 8 = 49
#guard time 16 0 = 65536 && time 16 1 = 256
-- At width 32 only the first 128 of 2^32 words are exceptional. Check both boundary words
-- directly; the test does not enumerate that shell.
#guard time 32 127 = 2 ^ 32 && time 32 128 = 32 ^ 2
#guard (univ.filter (fun x : Fin (2 ^ 5) ↦ 5 ^ 2 < time 5 x)).card = 2
#guard (univ.filter (fun x : Fin (2 ^ 8) ↦ 8 ^ 2 < time 8 x)).card = 1

example : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) * (n+1))) * n^3 *
    ((univ.filter (fun x : Fin (2^n) ↦ n^2 < time n x)).card / (2 : ℝ)^n)) :=
  weighted_timeouts 3

example : ¬ Summable (fun n : ℕ ↦ (1 / ((n : ℝ) * (n+1))) *
    ((∑ x : Fin (2^n), (time n x : ℝ) ^ (1 / 100 : ℝ)) / (2:ℝ)^n) / n) :=
  no_positive_moment (by norm_num)

example (k : ℕ) (hk : 4 ≤ k) : let n := 2 ^ k
    ((univ.filter (fun x : Fin (2 ^ n) ↦ n ^ 2 < time n x)).card : ℝ) / (2 : ℝ) ^ n =
      1 / (n : ℝ) ^ k := dyadic_timeout_fraction k hk

example : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) * (n + 1))) *
    ((Polynomial.X ^ 3 + 2 : Polynomial ℝ).eval (n : ℝ)) *
      ((univ.filter (fun x : Fin (2 ^ n) ↦ n ^ 2 < time n x)).card / (2 : ℝ) ^ n)) :=
  polynomial_timeouts _
