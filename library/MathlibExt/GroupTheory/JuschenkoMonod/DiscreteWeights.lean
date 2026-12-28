/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Square-summable vectors on finite subsets of the integers

The coefficients are products of one-site factors. Expanding finite products over powersets
and bounding them by an exponential gives summability and the infinite product for the
squared norm, without a measure-space representation.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

/-- The positive coefficient `exp(-n exp(-|j|/n))` at integer time `j`. -/
noncomputable def siteCoefficient (n : ℕ) (j : ℤ) : ℝ :=
  Real.exp (-(n : ℝ) * Real.exp (-(j.natAbs : ℝ) / n))

/-- The product weight at a finite subset of the integers associated with `siteCoefficient`. -/
noncomputable def subsetWeight (n : ℕ) (E : Finset ℤ) : ℝ :=
  ∏ j ∈ E, (1 - siteCoefficient n j) / (1 + siteCoefficient n j)

private theorem summable_decay {n : ℕ} (hn : 0 < n) :
    Summable (fun j : ℤ => Real.exp (-(j.natAbs : ℝ) / n)) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hgeom := summable_geometric_of_lt_one (Real.exp_pos (-(1 : ℝ) / n)).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hpos))
  have hnat : Summable (fun i : ℕ => Real.exp (-(i : ℝ) / n)) := by
    refine hgeom.congr fun i => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa using hnat, by simpa using hnat⟩

/-- For positive `n`, the nonnegative individual factors of the subset-weight vector are
summable over the integer sites. -/
theorem siteFactor_summable {n : ℕ} (hn : 0 < n) :
    Summable (fun j : ℤ => (1 - siteCoefficient n j) / (1 + siteCoefficient n j)) := by
  let a := siteCoefficient n
  have ha (j : ℤ) : 0 < a j := Real.exp_pos _
  have hle (j : ℤ) : a j ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  apply ((summable_decay hn).mul_left (n : ℝ)).of_nonneg_of_le
  · exact fun j => div_nonneg (sub_nonneg.mpr (hle j)) (by linarith [ha j])
  intro j
  apply (div_le_self (sub_nonneg.mpr (hle j)) (by linarith [ha j])).trans
  dsimp [a, siteCoefficient]
  linarith [Real.add_one_le_exp (-(n : ℝ) * Real.exp (-(j.natAbs : ℝ) / n))]

private theorem siteFactor_sq_summable {n : ℕ} (hn : 0 < n) :
    Summable (fun j : ℤ => ((1 - siteCoefficient n j) / (1 + siteCoefficient n j)) ^ 2) := by
  refine ((summable_decay hn).mul_left (n : ℝ)).of_nonneg_of_le (fun _ => sq_nonneg _) ?_
  intro j
  let a := siteCoefficient n j
  let b := (n : ℝ) * Real.exp (-(j.natAbs : ℝ) / n)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hab : a = Real.exp (-b) := by simp [a, b, siteCoefficient]
  have hle : a ≤ 1 := hab ▸ Real.exp_le_one_iff.mpr (by linarith)
  have hl : 1 - a ≤ b := by rw [hab]; linarith [Real.add_one_le_exp (-b)]
  have hr : 0 ≤ (1 - a) / (1 + a) := div_nonneg (by linarith) (by linarith)
  have hsmall : (1 - a) / (1 + a) ≤ 1 - a :=
    div_le_self (by linarith) (by linarith)
  change ((1 - a) / (1 + a)) ^ 2 ≤ b
  have hr' : (1 - a) / (1 + a) ≤ 1 := hsmall.trans (by linarith)
  rw [sq]
  exact (mul_le_of_le_one_right hr hr').trans (hsmall.trans hl)

/-- For positive `n`, the squared finite-subset weights sum to a finite real number. -/
theorem subsetWeight_square_summable {n : ℕ} (hn : 0 < n) :
    Summable (fun E : Finset ℤ => subsetWeight n E ^ 2) := by
  simpa only [subsetWeight, Finset.prod_pow] using
    summable_finsetProd_of_summable_nonneg (fun _ => sq_nonneg _) (siteFactor_sq_summable hn)

/-- The squared norm of the finite-subset vector is the product of its one-site squared
norms for every positive `n`. -/
theorem subsetWeight_square_sum {n : ℕ} (hn : 0 < n) :
    ∑' E : Finset ℤ, subsetWeight n E ^ 2 =
      ∏' j : ℤ, 2 * (1 + siteCoefficient n j ^ 2) / (1 + siteCoefficient n j) ^ 2 := by
  have h := (tprod_one_add <|
    summable_finsetProd_of_summable_nonneg (fun _ => sq_nonneg _) (siteFactor_sq_summable hn)).symm
  simp only [Finset.prod_pow] at h
  rw [show (∑' E : Finset ℤ, subsetWeight n E ^ 2) = _ from h]
  apply tprod_congr
  intro j
  have ha : 0 < siteCoefficient n j := Real.exp_pos _
  field_simp
  ring

end MathlibExt.GroupTheory.JuschenkoMonod
