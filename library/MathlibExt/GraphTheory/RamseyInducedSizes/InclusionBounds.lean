/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inclusion bounds for a fixed-size sample

The inclusion probability of `j` prescribed elements is at most the `j`th power of the
one-element inclusion probability. Expanding a product with nonnegative increments gives a
product bound in finite counting form.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem choose_ratio {n m j : ℕ} (hm : m ≤ n) (hj : j ≤ m) :
    m.choose j * n ^ j ≤ n.choose j * m ^ j := by
  have hdesc : m.descFactorial j * n ^ j ≤ n.descFactorial j * m ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hx : (m - j) * n ≤ (n - j) * m := by
        have ha : m - j + j = m := Nat.sub_add_cancel (by omega)
        have hb : n - j + j = n := Nat.sub_add_cancel (by omega)
        nlinarith only [congrArg (· * n) ha, congrArg (· * m) hb, Nat.mul_le_mul_right j hm]
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      calc
        _ = ((m - j) * n) * (m.descFactorial j * n ^ j) := by ring
        _ ≤ ((n - j) * m) * (n.descFactorial j * m ^ j) := Nat.mul_le_mul hx (ih (by omega))
        _ = _ := by ring
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc] at hdesc
  exact Nat.le_of_mul_le_mul_left hdesc (Nat.factorial_pos _)

/-- For a nonempty `n`-element set `U` and `m ≤ n`, the fraction of its `m`-subsets containing
a prescribed `J ⊆ U` is at most `(m/n)^J.card`. The inequality is stated in counts. -/
public theorem count_contains_le {V : Type*} [DecidableEq V] (U J : Finset V) {m : ℕ}
    (hU : U.Nonempty) (hm : m ≤ U.card) (hJ : J ⊆ U) :
    (((U.powersetCard m).filter (J ⊆ ·)).card : ℝ) ≤
      (U.powersetCard m).card * ((m : ℝ) / U.card) ^ J.card := by
  by_cases hj : J.card ≤ m
  · rw [card_filter_powersetCard_subset J U m hJ hj, card_powersetCard, div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr hU)) _)).mpr
    have hc := Nat.choose_mul (n := U.card) hj
    have hnat : (U.card - J.card).choose (m - J.card) * U.card ^ J.card ≤
        U.card.choose m * m ^ J.card := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (hj.trans hm))
      calc
        _ = (U.card.choose m * m.choose J.card) * U.card ^ J.card := by
          rw [hc, Nat.mul_assoc]
        _ ≤ U.card.choose m * (U.card.choose J.card * m ^ J.card) := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (choose_ratio hm hj)
        _ = _ := by ring
    exact_mod_cast hnat
  · have he : (U.powersetCard m).filter (J ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hc, hsub⟩ := mem_filter.mp hx
      exact hj ((card_le_card hsub).trans_eq (mem_powersetCard.mp hc).2)
    rw [he, card_empty, Nat.cast_zero]
    positivity

/-- For nonnegative increments `a i` on a nonempty finite set `U`, the average of the product
of `1 + a i` over a uniform `m`-subset (`m ≤ U.card`) is at most the product over `U` of
`1 + (m / U.card) * a i`. The bound is multiplied by the sample-space size. -/
public theorem sum_sample_product_le {V : Type*} (U : Finset V) {m : ℕ} (hU : U.Nonempty)
    (hm : m ≤ U.card) (a : V → ℝ) (ha : ∀ v ∈ U, 0 ≤ a v) :
    (∑ S ∈ U.powersetCard m, ∏ i ∈ S, (1 + a i)) ≤
      (U.powersetCard m).card * ∏ i ∈ U, (1 + (m : ℝ) / U.card * a i) := by
  classical
  let p := (m : ℝ) / U.card
  let A := U.powersetCard m
  let val (T : Finset V) := ∏ i ∈ T, a i
  have hex (S : Finset V) (hS : S ∈ A) : ∏ i ∈ S, (1 + a i) =
      ∑ T ∈ U.powerset, (if T ⊆ S then val T else 0) := by
    rw [prod_one_add, ← sum_filter]
    have hpow : U.powerset.filter (· ⊆ S) = S.powerset := by
      ext T
      simp only [mem_filter, mem_powerset]
      exact ⟨And.right, fun h => ⟨h.trans (mem_powersetCard.mp hS).1, h⟩⟩
    rw [hpow]
  change (∑ S ∈ A, ∏ i ∈ S, (1 + a i)) ≤ (A.card : ℝ) * ∏ i ∈ U, (1 + p * a i)
  rw [sum_congr rfl hex, sum_comm, prod_one_add, mul_sum]
  apply sum_le_sum
  intro T hT
  have hTU := mem_powerset.mp hT
  rw [← sum_filter, sum_const, nsmul_eq_mul, prod_mul_distrib, prod_const]
  calc
    _ ≤ ((A.card : ℝ) * p ^ T.card) * val T := mul_le_mul_of_nonneg_right
      (count_contains_le U T hU hm hTU) (prod_nonneg fun i hi => ha i (hTU hi))
    _ = _ := mul_assoc ..

end MathlibExt.GraphTheory.RamseyInducedSizes
