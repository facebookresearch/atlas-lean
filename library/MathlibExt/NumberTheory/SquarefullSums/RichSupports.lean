/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquarefullSums.SupportHeight
public import MathlibExt.NumberTheory.SquarefullSums.MatchedProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Retaining supports subject to finitely many frequency conditions

Halving the weight at primes in a prescribed set makes the ratio
of Euler products small when its reciprocal sums are unbounded.
A support with few occurrences loses little under the change of weight.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset Real Filter

private def thin (t : Finset ℕ) (q : ℕ) : ℝ :=
  if q ∈ t then 1 / (4 * (q : ℝ)) else 1 / (2 * (q : ℝ))

private theorem thin_nonneg (t : Finset ℕ) (q : ℕ) : 0 ≤ thin t q := by
  unfold thin
  split <;> positivity

private theorem thin_weight (t U : Finset ℕ) :
    weight U = 2 ^ #{q ∈ U | q ∈ t} * ∏ q ∈ U, thin t q := by
  rw [← prod_const, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  by_cases h : q ∈ t
  · simp only [thin, h, ↓reduceIte]
    rw [show 4 * (q : ℝ) = 2 * (2 * (q : ℝ)) by ring, div_mul_eq_div_div]
    ring
  · simp [thin, h]

private theorem thin_factor {x : ℝ} (hx : 2 ≤ x) :
    1 + 1 / (4 * x) ≤ (1 + 1 / (2 * x)) * exp (-(x⁻¹ / 6)) := by
  have hx' : 0 < x := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  field_simp
  linarith

private theorem thin_sum {p T : ℕ} {t : Finset ℕ} (ht : t ⊆ splitPrimes p T) :
    (∏ q ∈ splitPrimes p T, (1 + thin t q)) ≤
      splitMass p T * exp (-((∑ q ∈ t, (q : ℝ)⁻¹) / 6)) := by
  rw [sum_div, ← sum_neg_distrib, exp_sum]
  have he : t = (splitPrimes p T).filter (fun q => q ∈ t) := by
    ext q
    simp only [mem_filter, iff_and_self]
    exact fun h => ht h
  conv_rhs => arg 2; lhs; rw [he]
  rw [prod_filter, splitMass, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun q _ => add_nonneg zero_le_one (thin_nonneg _ q)) fun q hq => ?_
  by_cases h : q ∈ t
  · simp only [thin, h, ↓reduceIte]
    exact thin_factor (by exact_mod_cast (mem_filter.mp hq).2.1.two_le)
  · simp [thin, h]

open Classical in
private theorem few_hits {p k : ℕ} {S : Set ℕ} (hS : Rich S) (hs : ∀ q ∈ S, Split p q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∑ U ∈ (splitPrimes p T).powerset with #{q ∈ U | q ∈ S} < k,
      weight U ≤ ε * splitMass p T := by
  classical
  obtain ⟨t, ht, hsum⟩ := hS (-6 * log (ε / 2 ^ k))
  have himp : 2 ^ k * exp (-((∑ q ∈ t, (q : ℝ)⁻¹) / 6)) ≤ ε := by
    rw [mul_comm, ← le_div_iff₀ (by positivity), ← le_log_iff_exp_le (by positivity)]
    linarith
  filter_upwards [eventually_ge_atTop (t.sup id)] with T hT
  have ht' : t ⊆ splitPrimes p T := by
    intro q hq
    have h := hs q (ht hq)
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(le_sup (f := id) hq).trans hT, h.1⟩, h⟩
  let F := (splitPrimes p T).powerset.filter fun U => #{q ∈ U | q ∈ S} < k
  calc
    _ ≤ ∑ U ∈ F, 2 ^ k * ∏ q ∈ U, thin t q := by
      apply sum_le_sum
      intro U hu
      rw [thin_weight t]
      have hle : #{q ∈ U | q ∈ t} ≤ #{q ∈ U | q ∈ S} :=
        card_le_card fun _ h =>
          mem_filter.mpr ⟨(mem_filter.mp h).1, ht (mem_filter.mp h).2⟩
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (hle.trans (mem_filter.mp hu).2.le))
        (prod_nonneg fun q _ => thin_nonneg _ q)
    _ ≤ ∑ U ∈ (splitPrimes p T).powerset, 2 ^ k * ∏ q ∈ U, thin t q :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        mul_nonneg (by positivity) (prod_nonneg fun q _ => thin_nonneg _ q)
    _ ≤ _ := by
      rw [← mul_sum, ← prod_one_add]
      refine (mul_le_mul_of_nonneg_left (thin_sum ht') (by positivity)).trans ?_
      rw [mul_left_comm, mul_comm ε]
      exact mul_le_mul_of_nonneg_left himp (prod_nonneg fun _ _ => by positivity)

open Classical in
private theorem miss_family {p : ℕ} (k : ℕ) (A : Finset (Set ℕ))
    (ha : ∀ S ∈ A, Rich S ∧ ∀ q ∈ S, Split p q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∑ U ∈ (splitPrimes p T).powerset with ¬meets A k U,
      weight U ≤ ε * splitMass p T := by
  classical
  induction A using Finset.induction_on generalizing ε with
  | empty =>
    filter_upwards with T
    simpa [meets] using mul_nonneg hε.le
      (show 0 ≤ splitMass p T from prod_nonneg fun _ _ => by positivity)
  | @insert S A _ ih =>
    obtain ⟨hS, hs⟩ := ha S (mem_insert_self _ _)
    filter_upwards [few_hits (k := k) hS hs (half_pos hε),
      ih (fun R hr => ha R (mem_insert_of_mem hr)) (half_pos hε)] with T h₁ h₂
    rw [show ε * splitMass p T = ε / 2 * splitMass p T + ε / 2 * splitMass p T by ring]
    refine le_trans ?_ (add_le_add h₁ h₂)
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro U _
    have h0 := weight_nonneg U
    have he : meets (insert S A) k U ↔ k ≤ #{q ∈ U | q ∈ S} ∧ meets A k U := by
      simp [meets]
    by_cases h₁ : k ≤ #{q ∈ U | q ∈ S} <;> by_cases h₂ : meets A k U <;>
      simp [he, ← not_le, h₁, h₂, h0]

/-- Given p, k and a finite family of rich sets of split primes, for all
sufficiently large T there is a family of split supports at most T prime by
prime, with product at most T^32, meeting every requirement at least k
times and retaining at least half of `splitMass p T`. -/
theorem retained_supports {p : ℕ} (k : ℕ) (A : Finset (Set ℕ))
    (ha : ∀ S ∈ A, Rich S ∧ ∀ q ∈ S, Split p q) :
    ∀ᶠ T in atTop, ∃ F : Finset (Finset ℕ), splitMass p T / 2 ≤ ∑ U ∈ F, weight U ∧
      ∀ U ∈ F, U ⊆ splitPrimes p T ∧ (∏ q ∈ U, q) ≤ T ^ 32 ∧ meets A k U := by
  classical
  filter_upwards [eventually_gt_atTop 1, miss_family k A ha (show (0 : ℝ) < 1/4 by norm_num)]
    with T hT hm
  let F := (splitPrimes p T).powerset.filter fun U => (∏ q ∈ U, q) ≤ T ^ 32 ∧ meets A k U
  refine ⟨F, ?_, fun U hu => ⟨mem_powerset.mp (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩⟩
  have h : splitMass p T ≤ (∑ U ∈ F, weight U) + (splitMass p T / 4 +
      1 / 4 * splitMass p T) := by
    refine le_trans ?_ (add_le_add le_rfl (add_le_add (large_supports_le p T hT) hm))
    rw [← sum_weight]
    unfold F
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro U _
    have h0 := weight_nonneg U
    by_cases h₁ : (∏ q ∈ U, q) ≤ T ^ 32 <;> by_cases h₂ : meets A k U <;>
      simp [← not_le, h₁, h₂, h0]
  linarith

end MathlibExt.NumberTheory.SquarefullSums
