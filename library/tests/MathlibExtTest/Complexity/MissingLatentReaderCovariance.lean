/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MissingLatentReaderCovariance
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (C : ℝ) :
    let m := (![1/2,2/5,3/5] : Fin 3 → ℝ)
    (∃ (p : ℝ) (l h : Fin 3 → ℝ),p∈Set.Ioo (0:ℝ) 1 ∧
      (∀ i,0≤l i ∧ l i<h i ∧ h i≤1 ∧ (1-p)*l i+p*h i=m i) ∧
      (let c := fun i j => p*(1-p)*(h i-l i)*(h j-l j)
       c 0 1=1/10 ∧ c 0 2=3/25 ∧ c 1 2=C)) ↔ C∈Set.Icc (6/125:ℝ) (4/25) := by
  intro m; have h := missing_latent_reader_covariance m (by intro i; fin_cases i <;> norm_num [m])
    (1/10) (3/25) (by norm_num) (by norm_num) (by norm_num [m]) (by norm_num [m]) C
  convert h using 2; norm_num [m]

-- The covariance used in the feasibility criterion is the actual mixture of two product pairs.
example (p u v U V : ℝ) :
    let E := fun a b : ℝ => (1-p)*a+p*b
    E (u*v) (U*V)-E u U*E v V=p*(1-p)*(U-u)*(V-v) := by
  intro E; dsimp only [E]; ring
