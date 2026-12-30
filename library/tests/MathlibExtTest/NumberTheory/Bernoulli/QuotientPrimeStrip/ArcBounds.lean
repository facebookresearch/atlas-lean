/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ArcBounds

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset

example {X L : ℝ} {R : ℕ} {s : Finset ℕ} (a : Scale X L R) (hs : Strip X L s) :
    |(((s.filter Nat.Prime).filter (fun (p : ℕ) => 1/2 ≤ Int.fract (X ^ 2 / p))).card : ℝ) -
      (1 - 1/2) * (s.filter Nat.Prime).card| ≤
      4 / L ^ 4 * (s.filter Nat.Prime).card + X / L ^ 50 :=
  a.arc hs (by norm_num [Set.mem_Icc])

example (n : ℕ) : ((range n).filter (fun (p : ℕ) => 1 ≤ Int.fract (n / (p : ℝ)))) = ∅ :=
  filter_eq_empty_iff.mpr fun _ _ => (Int.fract_lt_one _).not_ge
