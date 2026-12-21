/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PoissonBinomialOddsRoots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial
open scoped Polynomial

example (P : ℝ[X]) (z : ℝ) (root : z∈P.roots) (nonneg : 0≤z) :
    ¬∃ A : Multiset ℝ,(∀ a∈A,0<a) ∧
      (A.map (fun a => C ((1+a)⁻¹)*(1+C a*X))).prod=P := by
  intro rep; have all := (poisson_binomial_odds_roots P).1.mp rep
  exact (not_lt_of_ge nonneg) (all.2.2 z root)
