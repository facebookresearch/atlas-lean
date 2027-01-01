/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.AliasMethod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the alias method

* For the law with masses $3/4$ and $1/4$ on two values, the table with $t = (3/4, 1/4)$ and aliases
  $a_0 = 1$, $a_1 = 0$ has this law, and both of its cells use their alias.
* For the same law, the table with $t = (1, 1/2)$ and aliases $a_0 = a_1 = 0$ has this law, and one
  cell uses its alias.
* For the same law, the least number of cells that use their alias, over all tables, is $1$.
* For the law with masses $1/2$, $1/3$ and $1/6$, the table with $t = (1, 1, 1/2)$ and aliases
  $a_0 = 0$, $a_1 = 1$, $a_2 = 0$ has this law, and it has at least one cell that uses its alias,
  since one value has mass below $1/3$.

Every hypothesis is proved.
-/

open Cslib.Algorithms.Lean.Sampling Cslib.MachineLearning.Sampling
open scoped ENNReal

-- A law on finitely many values given by nonnegative real masses of sum one.
private noncomputable def realLaw {K : ℕ} (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h1 : ∑ j, w j = 1) : PMF (Fin K) :=
  PMF.ofFintype (fun j => ENNReal.ofReal (w j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hw j, h1, ENNReal.ofReal_one])

private lemma realLaw_toReal {K : ℕ} (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1)
    (j : Fin K) : (realLaw w hw h1 j).toReal = w j := by
  rw [realLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw j)]

-- The law with masses 3/4 and 1/4.
private noncomputable def p₂ : PMF (Fin 2) :=
  realLaw ![3 / 4, 1 / 4] (by intro j; fin_cases j <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

-- A table for the law with masses 3/4 and 1/4 in which both cells use their alias.
private noncomputable def both : AliasTable 2 where
  keep := ![3 / 4, 1 / 4]
  aliasOf := ![1, 0]
  keep_nonneg := by intro j; fin_cases j <;> norm_num
  keep_le_one := by intro j; fin_cases j <;> norm_num

-- A table for the same law in which only one cell uses its alias.
private noncomputable def one : AliasTable 2 where
  keep := ![1, 1 / 2]
  aliasOf := ![0, 0]
  keep_nonneg := by intro j; fin_cases j <;> norm_num
  keep_le_one := by intro j; fin_cases j <;> norm_num

example : ((PMF.uniformFintype (Fin 2)).bind fun i ↦
    (coin (ENNReal.ofReal (both.keep i)) (ENNReal.ofReal_le_one.2 (both.keep_le_one i))).map
      fun b ↦ cond b i (both.aliasOf i)) = p₂ := by
  apply PMF.ext
  intro j
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    law_aliasTable_apply, p₂, realLaw_toReal]
  fin_cases j <;> simp [Fin.sum_univ_two, both] <;> norm_num

example : (Finset.univ.filter fun i ↦ both.keep i < 1 ∧ both.aliasOf i ≠ i).card = 2 := by
  have : (Finset.univ.filter fun i ↦ both.keep i < 1 ∧ both.aliasOf i ≠ i) = Finset.univ := by
    ext i
    fin_cases i <;> simp [both] <;> norm_num
  rw [this]
  rfl

example : ((PMF.uniformFintype (Fin 2)).bind fun i ↦
    (coin (ENNReal.ofReal (one.keep i)) (ENNReal.ofReal_le_one.2 (one.keep_le_one i))).map
      fun b ↦ cond b i (one.aliasOf i)) = p₂ := by
  apply PMF.ext
  intro j
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    law_aliasTable_apply, p₂, realLaw_toReal]
  fin_cases j <;> simp [Fin.sum_univ_two, one] <;> norm_num

example : (Finset.univ.filter fun i ↦ one.keep i < 1 ∧ one.aliasOf i ≠ i).card = 1 := by
  have : (Finset.univ.filter fun i ↦ one.keep i < 1 ∧ one.aliasOf i ≠ i) = {1} := by
    ext i
    fin_cases i
    · simp [one]
    · simp [one]
      norm_num
  rw [this]
  rfl

-- For the law with masses 3/4 and 1/4, the least number of cells that use their alias, over all
-- tables, is 1.
example : IsLeast {c | ∃ T : AliasTable 2,
    ((PMF.uniformFintype (Fin 2)).bind fun i ↦
        (coin (ENNReal.ofReal (T.keep i)) (ENNReal.ofReal_le_one.2 (T.keep_le_one i))).map
          fun b ↦ cond b i (T.aliasOf i)) = p₂ ∧
    c = (Finset.univ.filter fun i ↦ T.keep i < 1 ∧ T.aliasOf i ≠ i).card} 1 := by
  refine isLeast_card_uses_alias le_rfl p₂ fun j => ?_
  rw [p₂, realLaw_toReal]
  fin_cases j <;> simp <;> norm_num

-- The law with masses 1/2, 1/3 and 1/6.
private noncomputable def p₃ : PMF (Fin 3) :=
  realLaw ![1 / 2, 1 / 3, 1 / 6] (by intro j; fin_cases j <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

-- A table for it in which only the last cell uses its alias, the first value.
private noncomputable def three : AliasTable 3 where
  keep := ![1, 1, 1 / 2]
  aliasOf := ![0, 1, 0]
  keep_nonneg := by intro j; fin_cases j <;> norm_num
  keep_le_one := by intro j; fin_cases j <;> norm_num

private lemma three_law : ((PMF.uniformFintype (Fin 3)).bind fun i ↦
    (coin (ENNReal.ofReal (three.keep i)) (ENNReal.ofReal_le_one.2 (three.keep_le_one i))).map
      fun b ↦ cond b i (three.aliasOf i)) = p₃ := by
  apply PMF.ext
  intro j
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    law_aliasTable_apply, p₃, realLaw_toReal]
  fin_cases j <;> simp [Fin.sum_univ_three, three] <;> norm_num

-- One value has mass below 1/3, so this table has at least one cell that uses its alias.
example : 1 ≤ (Finset.univ.filter fun i ↦ three.keep i < 1 ∧ three.aliasOf i ≠ i).card := by
  have h := (card_uses_alias_ge p₃ three three_law).1
  have : (Finset.univ.filter fun j : Fin 3 ↦ (3 : ℕ) * (p₃ j).toReal < 1) = {2} := by
    ext j
    fin_cases j <;> simp [p₃, realLaw_toReal] <;> norm_num
  rw [this] at h
  simpa using h
