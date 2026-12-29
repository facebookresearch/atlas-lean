/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UniformKPlusOnePriceVCG

/-!
# Tests for welfare and VCG payments of the uniform (k+1)-st price auction
-/

open Finset MathlibExt.GameTheory.MechanismDesign.UniformPrice
open WantedExt.GameTheory.UniformKPlusOnePriceWanted

example {n : ℕ} (k : ℕ) (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (S : Finset (Fin n)) (hS : S.card ≤ k) :
    ∑ j ∈ S, b j ≤ ∑ j ∈ univ.filter (fun j => Wins k b j), b j :=
  wins_maximize_welfare k b hb S hS

example {n : ℕ} {k : ℕ} (hk : 0 < k) (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j) (i : Fin n) :
    price k b i = vcgPayment k b i :=
  price_eq_vcgPayment hk b hb i

example (b : Fin 3 → ℝ) (hb : ∀ j, 0 ≤ b j) :
    price 2 b 0 = vcgPayment 2 b 0 ∧
      price 2 b 1 = vcgPayment 2 b 1 ∧
      price 2 b 2 = vcgPayment 2 b 2 :=
  ⟨price_eq_vcgPayment (by norm_num) b hb 0,
    price_eq_vcgPayment (by norm_num) b hb 1,
    price_eq_vcgPayment (by norm_num) b hb 2⟩

example (b : Fin 2 → ℝ) (hb : ∀ j, 0 ≤ b j) :
    price 3 b 0 = vcgPayment 3 b 0 :=
  price_eq_vcgPayment (by norm_num) b hb 0
