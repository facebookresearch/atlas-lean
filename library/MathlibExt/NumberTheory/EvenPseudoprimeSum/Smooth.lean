/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.BoxBound
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.PrimeSum
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.MiddleAudit
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.SmallAudit
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reciprocal mass with restricted prime factors

For cutoffs in `[1024, 262144)`, take logarithms and use both finite
estimates. From 262144 on include all primes up to the cutoff,
then divide out the contribution of the excluded small primes.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

private theorem small_sum (s : Finset ℕ) (hs : ∀ p ∈ s, Allowed p ∧ p < 1024) :
    (∑ p ∈ s, 1 / ((p : ℝ) - 1)) ≤ 434 / 1000 := by
  let f (p : ℕ) := (10 ^ 8 - 1) / (p - 1) + 1
  have hsub : s ⊆ (Small.table.map Prod.fst).toFinset :=
    fun p hp => List.mem_toFinset.mpr (Small.mem_primes (hs p hp).1 (hs p hp).2)
  have ht : (∑ p ∈ s, f p) < 43400000 :=
    lt_of_le_of_lt (sum_le_sum_of_subset hsub) Small.rounded_sum
  calc
    _ ≤ ∑ p ∈ s, (f p : ℝ) / (↑(10 ^ 8 : ℕ) : ℝ) := by
      apply sum_le_sum
      intro p hp
      have h := (hs p hp).1.gt
      simpa only [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one, f] using
        round_inverse (a := 10 ^ 8) (b := p - 1) (by decide) (by omega)
    _ ≤ _ := by
      rw [← sum_div, ← Nat.cast_sum]
      have h : (↑(∑ p ∈ s, f p) : ℝ) < 43400000 := by exact_mod_cast ht
      push_cast at h ⊢
      linarith

private theorem short_product (t : Finset ℕ) (ht : ∀ p ∈ t, Allowed p ∧ p < 262144) :
    (∏ p ∈ t, (p : ℝ) / (p - 1)) ≤ 2 := by
  have hp (p) (h : p ∈ t) : (1 : ℝ) < p := by exact_mod_cast (ht p h).1.prime.one_lt
  have hpos (p) (h : p ∈ t) : 0 < (p : ℝ) / (p - 1) :=
    div_pos (by linarith [hp p h]) (by linarith [hp p h])
  rw [← log_le_log_iff (prod_pos hpos) (by norm_num), log_prod (fun p h => (hpos p h).ne')]
  calc
    _ ≤ ∑ p ∈ t, 1 / ((p : ℝ) - 1) := by
      apply sum_le_sum
      intro p h
      refine (log_le_sub_one_of_pos (hpos p h)).trans_eq ?_
      have : 0 < (p : ℝ) - 1 := by linarith [hp p h]
      field_simp
      ring
    _ ≤ log 2 := by
      rw [← sum_filter_add_sum_filter_not t (fun p => p < 1024)]
      have h₁ := small_sum (t.filter (· < 1024)) fun p h =>
        ⟨(ht p (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
      have h₂ := (middle_bounds (t.filter (fun p => ¬p < 1024)) fun p h =>
        ⟨(ht p (mem_filter.mp h).1).1, le_of_not_gt (mem_filter.mp h).2,
          (ht p (mem_filter.mp h).1).2⟩).2
      linarith only [h₁, h₂, Real.log_two_gt_d9]

private theorem excluded_lower :
    8 ≤ ∏ p ∈ Small.excluded, (p : ℝ) / (p - 1) := by
  have hp (p) (h : p ∈ Small.excluded) : (1 : ℝ) < p := by
    exact_mod_cast (Small.excluded_spec h).1.one_lt
  rw [prod_div_distrib, le_div_iff₀ (prod_pos fun p h => sub_pos.mpr (hp p h))]
  have he : (∏ p ∈ Small.excluded, ((p : ℝ) - 1)) =
      ∏ p ∈ Small.excluded, (↑(p - 1 : ℕ) : ℝ) := by
    exact prod_congr rfl fun p h => by rw [Nat.cast_sub (Small.excluded_spec h).1.one_lt.le,
      Nat.cast_one]
  rw [he, ← Nat.cast_prod, ← Nat.cast_prod]
  exact_mod_cast Small.excluded_product

private theorem long_product {p : ℕ} (hp : 1024 ≤ p) (t : Finset ℕ)
    (ht : ∀ q ∈ t, Allowed q ∧ q ≤ p) :
    (∏ q ∈ t, (q : ℝ) / (q - 1)) ≤ (log p + 5) / 4 := by
  have hsub : Small.excluded ∪ t ⊆ p.primesLE := by
    intro q h
    rcases mem_union.mp h with he | ht'
    · obtain ⟨h₁, h₂, _⟩ := Small.excluded_spec he
      exact Nat.mem_primesLE.mpr ⟨by omega, h₁⟩
    exact Nat.mem_primesLE.mpr ⟨(ht q ht').2, (ht q ht').1.prime⟩
  have hd : Disjoint Small.excluded t := disjoint_left.mpr fun q h h' =>
    (Small.excluded_spec h).2.2 (ht q h').1
  have ho (q) (h : q ∈ p.primesLE) : 1 ≤ (q : ℝ) / (q - 1) := by
    have : (1 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primesLE h).one_lt
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h := prod_le_prod_of_subset_of_one_le₀ hsub
    (fun q h => zero_le_one.trans (ho q (hsub h))) (fun q h _ => ho q h)
  rw [prod_union hd] at h
  have ht' : 0 ≤ ∏ q ∈ t, (q : ℝ) / (q - 1) := prod_nonneg fun q h =>
    zero_le_one.trans (ho q (hsub (mem_union_right _ h)))
  have h' := (mul_le_mul_of_nonneg_right excluded_lower ht').trans
    (h.trans (product_bound fun _ h => Nat.prime_of_mem_primesLE h))
  linarith only [h', prime_sum (n := p) (by omega)]

/-- Bound used for the reciprocal sum at prime-factor cutoff `p`. -/
def smoothCap (p : ℕ) : ℝ := if p < 262144 then 2 else (log p + 5) / 4

/-- For a cutoff at least 1024, the reciprocals of any finite set of
positive integers with allowed prime factors at most the cutoff sum
to at most `smoothCap` at that cutoff. -/
theorem smooth_bound {p : ℕ} (hp : 1024 ≤ p) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 0 < a ∧ ∀ q ∈ a.primeFactors, Allowed q ∧ q ≤ p) :
    (∑ a ∈ s, 1 / (a : ℝ)) ≤ smoothCap p := by
  classical
  let t := p.primesLE.filter Allowed
  have ht (q) (h : q ∈ t) : Allowed q ∧ q ≤ p :=
    ⟨(mem_filter.mp h).2, (Nat.mem_primesLE.mp (mem_filter.mp h).1).1⟩
  have he : (∏ q ∈ t, (q : ℝ) / (q - 1)) ≤ smoothCap p := by
    unfold smoothCap
    split
    · exact short_product t fun q h => ⟨(ht q h).1, by have := (ht q h).2; omega⟩
    · exact long_product hp t ht
  apply (product_iff (fun q h => (ht q h).1.prime) _).mp he s
  intro a h
  refine Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨(hs a h).1.ne', ?_⟩
  intro q hq
  obtain ⟨ha, hle⟩ := (hs a h).2 q hq
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, ha.prime⟩, ha⟩

end MathlibExt.NumberTheory.EvenPseudoprimeSum
