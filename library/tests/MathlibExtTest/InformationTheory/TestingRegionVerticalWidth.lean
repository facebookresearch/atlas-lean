/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TestingRegionVerticalWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset InformationTheory

example :
    let p : Bool → ℝ := fun b => if b then 1 / 4 else 3 / 4
    let q : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4
    let S := fun (r : Bool → ℝ) (u : Bool → Set.Icc (0 : ℝ) 1) =>
      ∑ x, (u x).val * r x
    ∃ t v : Bool → Set.Icc (0 : ℝ) 1,
      S p t = 1 / 2 ∧ S p v = 1 / 2 ∧ S q t - S q v = 2 / 3 ∧
      (∀ a b, S p a = S p b → |S q a - S q b| ≤ 2 / 3) ∧
      (2 / 3 : ℝ) / 2 < (∑ x, |q x - p x|) / 2 := by
  classical
  intro p q S
  have hp (x : Bool) : 0 ≤ p x := by cases x <;> norm_num [p]
  have hq (x : Bool) : 0 ≤ q x := by cases x <;> norm_num [q]
  obtain ⟨k, t, v, _, _, ht, hv, gap, upper, _, highMass, lowMass⟩ :=
    testing_region_vertical_width p q hp hq
      (by norm_num [p, Fintype.sum_bool]) (by norm_num [q, Fintype.sum_bool])
  -- The atom `false` alone has null mass 3/4. It must lie on the median tie.
  have heavy (A : Bool → Prop) [DecidablePred A] (h : A false) :
      (1 / 2 : ℝ) < ∑ b, if A b then p b else 0 := by
    by_cases h' : A true <;> norm_num [Fintype.sum_bool, h, h', p]
  have hk : k = 1 / 3 := by
    rcases lt_trichotomy k (1 / 3 : ℝ) with h | h | h
    · have h₀ : k * p false < q false := by
        change k * (3 / 4) < 1 / 4
        linarith
      exact ((not_lt_of_ge highMass) (heavy (fun b => k * p b < q b) h₀)).elim
    · exact h
    · have h₀ : q false < k * p false := by
        change 1 / 4 < k * (3 / 4)
        linarith
      exact ((not_lt_of_ge lowMass) (heavy (fun b => q b < k * p b) h₀)).elim
  have hd : (∑ x, |q x - k * p x|) = 2 / 3 := by
    norm_num [hk, Fintype.sum_bool, p, q]
  refine ⟨t, v, ht, hv, gap.trans hd, fun a b h => (upper a b h).trans_eq hd, ?_⟩
  norm_num [Fintype.sum_bool, q, p]
