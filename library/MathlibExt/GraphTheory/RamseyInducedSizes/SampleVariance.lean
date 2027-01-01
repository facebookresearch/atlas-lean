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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Second moments for fixed-size sampling

The one-point and two-point inclusion counts suffice to bound the centered second moment by the
sample size times the squared weight bound. All sums are over finite sets of samples.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem inclusion_one {V : Type*} [DecidableEq V] (U : Finset V) {m : ℕ}
    (hm : 0 < m) (hmn : m ≤ U.card) {v : V} (hv : v ∈ U) :
    (((U.powersetCard m).filter (v ∈ ·)).card : ℝ) =
      (U.powersetCard m).card * ((m : ℝ) / U.card) := by
  have he := card_filter_powersetCard_subset {v} U m (singleton_subset_iff.mpr hv)
    (by rw [card_singleton]; omega)
  simp only [singleton_subset_iff, card_singleton] at he
  rw [he, card_powersetCard, ← mul_div_assoc]
  apply (eq_div_iff (Nat.cast_pos.mpr (hm.trans_le hmn)).ne').mpr
  have h := Nat.choose_mul (n := U.card) hm
  simp only [Nat.choose_one_right] at h
  exact_mod_cast (mul_comm _ _).trans h.symm

private theorem inclusion_two {V : Type*} [DecidableEq V] (U : Finset V) {m : ℕ}
    (hm : 0 < m) (hmn : m < U.card) {u v : V} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
    (((U.powersetCard m).filter fun D => u ∈ D ∧ v ∈ D).card : ℝ) =
      (U.powersetCard m).card * ((m : ℝ) / U.card) * ((m - 1 : ℕ) / ((U.card : ℝ) - 1)) := by
  obtain h1m | hm2 := eq_or_lt_of_le (show 1 ≤ m by omega)
  · subst m
    have he : ((U.powersetCard 1).filter fun D => u ∈ D ∧ v ∈ D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro D hD
      obtain ⟨hs, huD, hvD⟩ := mem_filter.mp hD
      obtain ⟨a, hD'⟩ := card_eq_one.mp (mem_powersetCard.mp hs).2
      simp only [hD', mem_singleton] at huD hvD
      exact hne (huD.trans hvD.symm)
    simp [he]
  have hsize : 2 ≤ m := hm2
  have he := card_filter_powersetCard_subset {u,v} U m
    (insert_subset hu (singleton_subset_iff.mpr hv)) (by simpa only [card_pair hne] using hsize)
  simp only [insert_subset_iff, singleton_subset_iff, card_pair hne] at he
  rw [he, card_powersetCard]
  have h1 := Nat.choose_mul (n := U.card) (k := m) (s := 1) hm
  have h2 := Nat.choose_mul (n := U.card - 1) (k := m - 1) (s := 1) (by omega)
  simp only [Nat.choose_one_right, Nat.sub_sub, one_add_one_eq_two] at h1 h2
  have hnat : (U.card - 2).choose (m - 2) * U.card * (U.card - 1) =
      U.card.choose m * m * (m-1) := by
    rw [h1, mul_assoc U.card, h2]
    ring
  have hn1 : (1 : ℝ) < U.card := by exact_mod_cast (by omega : 1 < U.card)
  have he' := congrArg (Nat.cast : ℕ → ℝ) hnat
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ U.card), Nat.cast_one] at he'
  field_simp
  linarith only [he']

private theorem moments {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ}
    (hm : 0 < m) (hmn : m < U.card) :
    let S := U.powersetCard m
    let p := (m : ℝ) / U.card
    let r := p * ((m - 1 : ℕ) / ((U.card : ℝ) - 1))
    let T := ∑ v ∈ U, w v
    let X (D : Finset V) := ∑ v ∈ D, w v
    (∑ D ∈ S, X D) = S.card * (p * T) ∧
      (∑ D ∈ S, X D ^ 2) = S.card * ((p-r) * (∑ v ∈ U, w v ^ 2) + r * T ^ 2) := by
  classical
  intro S p r T X
  let A (D : Finset V) v : ℝ := if v ∈ D then w v else 0
  have hx (D : Finset V) (hD : D ∈ S) : X D = ∑ v ∈ U, A D v := by
    dsimp only [X,A]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hD).1]
  have hA (v : V) (hv : v ∈ U) : (∑ D ∈ S, A D v) = (S.card * p) * w v := by
    dsimp only [A]
    rw [← sum_filter, sum_const, nsmul_eq_mul, inclusion_one U hm hmn.le hv]
  constructor
  · rw [sum_congr rfl hx, sum_comm, sum_congr rfl hA, ← mul_sum, mul_assoc]
  have hAA (u v : V) (hu : u ∈ U) (hv : v ∈ U) :
      (∑ D ∈ S, A D u * A D v) = S.card * r * w u * w v +
        (if u = v then S.card * (p-r) * w u ^ 2 else 0) := by
    by_cases huv : u = v
    · subst v
      have he (D : Finset V) : A D u * A D u = if u ∈ D then w u ^ 2 else 0 := by
        by_cases h : u ∈ D <;> simp [A,h,sq]
      rw [sum_congr rfl (fun D _ => he D), ← sum_filter, sum_const, nsmul_eq_mul,
        inclusion_one U hm hmn.le hu]
      simp only [ite_true, eq_self]
      change (S.card * p) * w u ^ 2 = _
      ring
    · have he (D : Finset V) : A D u * A D v = if u ∈ D ∧ v ∈ D then w u * w v else 0 := by
        by_cases h : u ∈ D <;> by_cases h' : v ∈ D <;> simp [A,h,h']
      rw [sum_congr rfl (fun D _ => he D), ← sum_filter, sum_const, nsmul_eq_mul,
        inclusion_two U hm hmn hu hv huv, ite_eq_right huv, add_zero]
      dsimp only [S,p,r]
      ring
  calc
    _ = ∑ D ∈ S, ∑ u ∈ U, ∑ v ∈ U, A D u * A D v := by
      apply sum_congr rfl
      intro D hD
      rw [hx D hD, sq, sum_mul_sum]
    _ = ∑ u ∈ U, ∑ v ∈ U, ∑ D ∈ S, A D u * A D v := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ u ∈ U, (S.card * r * w u * T + S.card * (p-r) * w u ^ 2) := by
      apply sum_congr rfl
      intro u hu
      rw [sum_congr rfl (fun v hv => hAA u v hu hv), sum_add_distrib, ← mul_sum,
        sum_ite_eq, ite_eq_left hu]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
      change S.card * r * T * T + _ = _
      ring

/-- For weights with `|w v| ≤ b` on `U`, the variance of their sum in a uniform `m`-subset is
at most `m b²` for `0 < m < U.card`. The centered sum of squares is not normalized. -/
public theorem sample_variance_le {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ}
    (hm : 0 < m) (hmn : m < U.card) {b : ℝ} (hw : ∀ v ∈ U, |w v| ≤ b) :
    let μ := (m : ℝ) / U.card * ∑ i ∈ U, w i
    (∑ D ∈ U.powersetCard m, ((∑ i ∈ D, w i) - μ) ^ 2) ≤
      (U.powersetCard m).card * (m * b ^ 2) := by
  classical
  let S := U.powersetCard m
  let p := (m : ℝ) / U.card
  let r := p * ((m - 1 : ℕ) / ((U.card : ℝ) - 1))
  let T := ∑ v ∈ U, w v
  let X (D : Finset V) := ∑ i ∈ D, w i
  have hn : 1 < (U.card : ℝ) := by exact_mod_cast (by omega : 1 < U.card)
  have hn0 : 0 < (U.card : ℝ) := by linarith
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hn0.le
  have hr : 0 ≤ r := mul_nonneg hp (div_nonneg (Nat.cast_nonneg _) (by linarith))
  have hrp : r ≤ p * p := by
    apply mul_le_mul_of_nonneg_left _ hp
    dsimp only [p]
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, div_le_div_iff₀ (by linarith) hn0]
    nlinarith only [(show (m : ℝ) < U.card by exact_mod_cast hmn)]
  obtain ⟨h1,h2⟩ := moments U w hm hmn
  change (∑ D ∈ S, X D) = S.card * (p*T) at h1
  let ss := ∑ v ∈ U, w v ^ 2
  change (∑ D ∈ S, X D ^ 2) = S.card * ((p-r)*ss + r*T^2) at h2
  have hss : ss ≤ U.card * b ^ 2 := by
    apply le_trans (sum_le_sum fun v hv => ?_) (b := ∑ _v ∈ U, b ^ 2)
    · simp
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w v)) (hw v hv) 2
  change (∑ D ∈ S, (X D - p*T)^2) ≤ _
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, h2, h1]
  have hN : p * U.card = m := div_mul_cancel₀ _ hn0.ne'
  have hbound : (p-r)*ss + (r-p*p)*T^2 ≤ m * b^2 := by
    have hg := mul_le_mul_of_nonneg_left hss hp
    rw [← mul_assoc, hN] at hg
    nlinarith only [hg, mul_nonneg hr (sum_nonneg (s := U) fun i _ => sq_nonneg (w i)),
      mul_nonneg (sub_nonneg.mpr hrp) (sq_nonneg T)]
  nlinarith only [mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) S.card)]

/-- A uniform `m`-subset of `U` has average weight sum `(m / U.card)` times the population
sum, for `0 < m < U.card`. Both sides are multiplied by the number of samples. -/
public theorem sample_sum_mean {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ}
    (hm : 0 < m) (hmn : m < U.card) :
    (∑ D ∈ U.powersetCard m, ∑ v ∈ D, w v) =
      (U.powersetCard m).card * ((m : ℝ) / U.card * ∑ v ∈ U, w v) := (moments U w hm hmn).1

/-- For a uniform `m`-subset `D` of `U`, a statistic `a + ∑ i ∈ D, w i` with `|w| ≤ b` has
second moment at most `m b²` plus the square of its mean (`0 < m < U.card`). -/
public theorem sample_shifted_square_le {V : Type*} (U : Finset V) (w : V → ℝ) {m : ℕ}
    (hm : 0 < m) (hmn : m < U.card) {b : ℝ} (hw : ∀ v ∈ U, |w v| ≤ b) (a : ℝ) :
    (∑ D ∈ U.powersetCard m, (a + ∑ v ∈ D, w v) ^ 2) ≤ (U.powersetCard m).card *
      (m * b ^ 2 + (a + (m : ℝ) / U.card * ∑ v ∈ U, w v) ^ 2) := by
  let S := U.powersetCard m
  let X (D : Finset V) := ∑ v ∈ D, w v
  let μ := (m : ℝ) / U.card * ∑ v ∈ U, w v
  have hmean : (∑ D ∈ S, X D) = S.card * μ := sample_sum_mean U w hm hmn
  have hv : (∑ D ∈ S, (X D - μ)^2) ≤ S.card * (m * b^2) := sample_variance_le U w hm hmn hw
  change (∑ D ∈ S, (a + X D)^2) ≤ (S.card : ℝ) * (m * b^2 + (a + μ)^2)
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    nsmul_eq_mul, hmean] at hv
  simp only [add_sq, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hmean]
  linarith only [hv]

end MathlibExt.GraphTheory.RamseyInducedSizes
