/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoForecastCompatibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b r : Fin 2 → ℝ) (pa : ∀ i,0≤a i) (pb : ∀ i,0≤b i)
    (h : ∀ i,r i∈Set.Icc 0 (a i+b i)) (t v : ℝ) :
    (∃ x y : Fin 2 → ℝ, ((∀ i,x i∈Set.Icc 0 (a i) ∧ y i∈Set.Icc 0 (b i) ∧ x i+y i=r i) ∧
      (∑ i,x i)=t) ∧ x 0=v) ↔
      v∈Set.Icc (max (max 0 (r 0-b 0)) (t-min (a 1) (r 1)))
        (min (min (a 0) (r 0)) (t-max 0 (r 1-b 1))) := by
  have e := (exists_binary_event_row_firstColumn_masses_iff a b r pa pb h t).2 0 v
  have other : (univ : Finset (Fin 2)).erase 0={1} := by decide
  simpa only [other,sum_singleton] using e
