/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Cutting a product sum by an additive cost

A first moment bound for nonnegative costs controls the loss from omitting
expensive terms of a signed product sum. The main term and error use only
the local sums, absolute sums, and first moments.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

variable {I : Type*} [Fintype I] {A : I → Type*} [∀ i, Fintype (A i)]

/-- For a finite product of finite sets with decidable equality on the index type, the first
moment of an additive function against product weights is the sum of the first moments at
individual coordinates times the masses elsewhere. -/
public theorem product_first_moment [DecidableEq I] (w c : ∀ i, A i → ℝ) :
    (∑ s : ∀ i, A i, (∏ i, w i (s i)) * ∑ i, c i (s i)) =
      ∑ i, (∑ a, w i a * c i a) * ∏ j ∈ univ.erase i, ∑ a, w j a := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let f (j : I) (a : A j) := w j a * if j = i then c j a else 1
  have h (j : I) (hj : j ∈ univ.erase i) : ∑ a, f j a = ∑ a, w j a := by
    simp [f, (mem_erase.mp hj).1]
  calc
    _ = ∑ s : ∀ i, A i, ∏ j, f j (s j) := by
      refine sum_congr rfl fun s _ => ?_
      simp only [f, prod_mul_distrib]
      simp
    _ = _ := by
      rw [← Fintype.prod_sum, ← mul_prod_erase _ _ (mem_univ i), prod_congr rfl h]
      simp [f]

private lemma weight_cost_bound [DecidableEq I] (w c : ∀ i, A i → ℝ) (b d : I → ℝ)
    (hc : ∀ i a, 0 ≤ c i a) (hb : ∀ i, 0 ≤ b i)
    (hw : ∀ i, ∑ a, |w i a| ≤ exp (b i))
    (hd : ∀ i, ∑ a, |w i a| * c i a ≤ d i) :
    ∑ s : ∀ i, A i, |∏ i, w i (s i)| * (∑ i, c i (s i)) ≤
      exp (∑ i, b i) * ∑ i, d i := by
  simp only [abs_prod]
  rw [product_first_moment (fun i a => |w i a|) c, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  refine mul_le_mul ?_ (hd i) (sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (hc i a))
    (exp_pos _).le
  calc
    _ ≤ ∏ j ∈ univ.erase i, exp (b j) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hw j)
    _ = exp (∑ j ∈ univ.erase i, b j) := (Real.exp_sum ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun j _ _ => hb j))

/-- On a finite product of finite sets, take signed weights with local sums at least `exp (a i)`,
local absolute sums at most `exp (b i)` for nonnegative `b`, and nonnegative
additive costs whose local absolute first moments are at most `d i`. If every
omitted term has cost at least `T > 0`, the retained sum is at least the product
of the local lower bounds minus `exp (∑ i, b i) * (∑ i, d i) / T`. -/
public theorem product_cut_lower (w c : ∀ i, A i → ℝ) (a b d : I → ℝ)
    (hc : ∀ i x, 0 ≤ c i x) (hb : ∀ i, 0 ≤ b i)
    (ha : ∀ i, exp (a i) ≤ ∑ x, w i x)
    (hw : ∀ i, ∑ x, |w i x| ≤ exp (b i))
    (hd : ∀ i, ∑ x, |w i x| * c i x ≤ d i)
    {T : ℝ} (hT : 0 < T) (S : Finset (∀ i, A i)) (hS : ∀ s ∉ S, T ≤ ∑ i, c i (s i)) :
    exp (∑ i, a i) - exp (∑ i, b i) * (∑ i, d i) / T ≤
      ∑ s ∈ S, ∏ i, w i (s i) := by
  classical
  have h : exp (∑ i, a i) ≤ ∑ s : ∀ i, A i, ∏ i, w i (s i) := by
    rw [exp_sum, ← Fintype.prod_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => ha i)
  rw [← sum_add_sum_compl S] at h
  refine sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl ?_))
  rw [le_div_iff₀ hT, sum_mul]
  refine le_trans ?_ (weight_cost_bound w c b d hc hb hw hd)
  refine le_trans (b := ∑ s ∈ Sᶜ, |∏ i, w i (s i)| * (∑ i, c i (s i))) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ =>
      mul_nonneg (abs_nonneg _) (sum_nonneg fun i _ => hc i _)))
  exact sum_le_sum fun s hs => mul_le_mul (le_abs_self _) (hS s (mem_compl.mp hs))
    hT.le (abs_nonneg _)

end MathlibExt.NumberTheory.GapCover
