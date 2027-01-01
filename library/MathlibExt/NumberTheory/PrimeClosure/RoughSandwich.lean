/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Truncating a block of sieve primes

For a finite set `S` of primes, expand `∏ p ∈ S, (1 - 1/p)` by inclusion-exclusion. Compare
its terms with sums of complex weights of norm at most one over simultaneous hits. The last
retained layer controls the truncation error on the sample, and a tilted product bounds the
tails of the expansion.
-/

open Finset Real

namespace MathlibExt.NumberTheory.PrimeClosure

/-- Elements of the finite sample `X` whose prime factor set contains `t`. -/
@[expose] public def hits (X t : Finset ℕ) : Finset ℕ :=
  X.filter fun x => t ⊆ x.primeFactors

/-- Elements of `X` whose prime factor set is disjoint from `S`. -/
@[expose] public def sift (X S : Finset ℕ) : Finset ℕ :=
  X.filter fun x => S ∩ x.primeFactors = ∅

/-- The product `∏ p ∈ t, 1/p` of real reciprocals on the finite set `t` of naturals. -/
@[expose] public noncomputable def weight (t : Finset ℕ) : ℝ :=
  ∏ p ∈ t, (p : ℝ)⁻¹

private def layers (S : Finset ℕ) (k : ℕ) := S.powerset.filter fun t => t.card ≤ k

private theorem layers_sum (S : Finset ℕ) (k : ℕ) :
    (∑ t ∈ layers S k, (-1 : ℂ) ^ t.card) =
      ∑ i ∈ range (k + 1), (-1 : ℂ) ^ i * S.card.choose i := by
  have hm : ∀ t ∈ layers S k, t.card ∈ range (k + 1) :=
    fun _ ht => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp ht).2)
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun i hi => ?_
  have h : (layers S k).filter (fun t => t.card = i) = powersetCard i S := by
    ext t
    have : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [layers, mem_filter, mem_powerset, mem_powersetCard]
    grind
  rw [h]
  trans ∑ _t ∈ powersetCard i S, (-1 : ℂ) ^ i
  · exact sum_congr rfl fun _ ht => by rw [(mem_powersetCard.mp ht).2]
  rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_comm]

/-- For any finite set and truncation order `k`,
`Int.alternating_sum_range_choose_eq_choose` bounds the inclusion-exclusion
error in norm by the cardinality of layer `k`. -/
private theorem trunc_error (S : Finset ℕ) (k : ℕ) :
    ‖(if S = ∅ then (1 : ℂ) else 0) - ∑ t ∈ layers S k, (-1 : ℂ) ^ t.card‖ ≤
      (S.card.choose k : ℝ) := by
  by_cases h : S = ∅
  · subst S
    simp [layers, sum_filter]
  rw [layers_sum, ite_eq_right h, zero_sub, norm_neg]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
  have he := congrArg (Int.cast : ℤ → ℂ)
    (Int.alternating_sum_range_choose_eq_choose (n := n) (m := k))
  push_cast at he
  rw [hn, he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  exact_mod_cast Nat.choose_le_choose k (Nat.le_succ n)

private theorem restrict_layers (S : Finset ℕ) (k x : ℕ) :
    ((layers S k).filter fun t => t ⊆ x.primeFactors) = layers (S ∩ x.primeFactors) k := by
  ext t
  simp only [layers, mem_filter, mem_powerset, subset_inter_iff]
  tauto

private theorem sample_error (X S : Finset ℕ) (k : ℕ) (f : ℕ → ℂ)
    (hf : ∀ x ∈ X, ‖f x‖ ≤ 1) :
    ‖(∑ x ∈ sift X S, f x) -
      ∑ t ∈ layers S k, (-1 : ℂ) ^ t.card * ∑ x ∈ hits X t, f x‖ ≤
      ∑ t ∈ layers S k, if t.card = k then ((hits X t).card : ℝ) else 0 := by
  have hr : (∑ t ∈ layers S k, if t.card = k then ((hits X t).card : ℝ) else 0) =
      ∑ x ∈ X, ((S ∩ x.primeFactors).card.choose k : ℝ) := by
    trans ∑ t ∈ layers S k, ∑ x ∈ X, if t ⊆ x.primeFactors then
      (if t.card = k then (1 : ℝ) else 0) else 0
    · refine sum_congr rfl fun t _ => ?_
      rw [← sum_filter]
      by_cases h : t.card = k <;> simp [h, hits]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter, restrict_layers, ← sum_filter]
    have h : ((layers (S ∩ x.primeFactors) k).filter fun t => t.card = k) =
        powersetCard k (S ∩ x.primeFactors) := by
      ext t
      simp only [layers, mem_filter, mem_powerset, mem_powersetCard]
      grind
    simp [h]
  rw [hr, sift, sum_filter]
  simp_rw [hits, sum_filter, mul_sum]
  rw [sum_comm (s := layers S k), ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun x hx => ?_
  simp_rw [mul_ite, mul_zero, ← sum_filter, restrict_layers, ← sum_mul]
  rw [show (if S ∩ x.primeFactors = ∅ then f x else 0) =
    (if S ∩ x.primeFactors = ∅ then (1 : ℂ) else 0) * f x by simp [ite_mul],
    ← sub_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf x hx) |>.trans (trunc_error _ _)

private theorem weight_nonneg (t : Finset ℕ) : 0 ≤ weight t := by
  unfold weight
  positivity

private theorem tilted_sum (S : Finset ℕ) {C a : ℝ}
    (hc : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ C) (ha : 0 ≤ a) :
    ∑ t ∈ S.powerset, a ^ t.card * weight t ≤ exp (a * C) := by
  calc
    _ = ∏ p ∈ S, (1 + a * (p : ℝ)⁻¹) := by
      simp [prod_one_add, prod_mul_distrib, weight]
    _ ≤ ∏ p ∈ S, exp (a * (p : ℝ)⁻¹) := by
      refine prod_le_prod₀ (fun p _ => by positivity) fun p _ => ?_
      rw [add_comm]
      exact add_one_le_exp _
    _ ≤ _ := by rw [← Real.exp_sum, ← mul_sum]; gcongr

private theorem tail (S T : Finset (Finset ℕ)) {a C : ℝ} {k : ℕ}
    (ha : 1 ≤ a) (h : T ⊆ S) (hk : ∀ t ∈ T, k ≤ t.card)
    (hs : ∑ t ∈ S, a ^ t.card * weight t ≤ C) :
    ∑ t ∈ T, weight t ≤ C / a ^ k := by
  have ha' : 0 < a := by linarith
  rw [le_div_iff₀ (by positivity), mul_comm, mul_sum]
  refine le_trans ?_ hs
  refine (sum_le_sum (s := T) (f := fun t => a ^ k * weight t)
    (g := fun t => a ^ t.card * weight t) ?_).trans
    (sum_le_sum_of_subset_of_nonneg h fun t _ _ => mul_nonneg (by positivity) (weight_nonneg t))
  exact fun t ht => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (hk t ht)) (weight_nonneg t)

private theorem model_error (S : Finset ℕ) (k : ℕ) (z : ℂ) {C a M : ℝ}
    (hc : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ C) (ha : 1 ≤ a) (hz : ‖z‖ ≤ M) :
    ‖(∑ t ∈ layers S k, (-1 : ℂ) ^ t.card * ((weight t : ℂ) * z)) -
      Complex.ofReal (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * z‖ ≤ exp (a * C) / a ^ k * M := by
  let F (t : Finset ℕ) := (-1 : ℂ) ^ t.card * ((weight t : ℂ) * z)
  have he : Complex.ofReal (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * z = ∑ t ∈ S.powerset, F t := by
    rw [prod_sub (fun _ => (1 : ℝ)) (fun p : ℕ => (p : ℝ)⁻¹) S]
    push_cast
    simp [F, weight, sum_mul, mul_assoc]
  let T := S.powerset \ layers S k
  have ht : ∑ t ∈ T, weight t ≤ exp (a * C) / a ^ k :=
    tail _ _ ha sdiff_subset (fun t ht => by
      obtain ⟨hm, hn⟩ := mem_sdiff.mp ht
      exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨hm, h⟩)) (tilted_sum S hc (by linarith))
  rw [norm_sub_rev, he, ← sum_sdiff_eq_sub (show layers S k ⊆ S.powerset from filter_subset _ _)]
  refine (norm_sum_le _ _).trans ?_
  simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _), ← sum_mul]
  exact mul_le_mul ht hz (norm_nonneg _) (le_trans (sum_nonneg fun t _ => weight_nonneg t) ht)

private theorem layer_size (S : Finset ℕ) (k : ℕ) {Y : ℝ} (hy : 1 ≤ Y)
    (h : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Y) : ((layers S k).card : ℝ) ≤ Y ^ k := by
  let f (t : Finset ℕ) := ∏ p ∈ t, p
  have hp (t) (ht : t ∈ layers S k) (p) (hpt : p ∈ t) :=
    h p (mem_powerset.mp (mem_filter.mp ht).1 hpt)
  have hi : Set.InjOn f (layers S k) := by
    intro t ht u hu he
    exact (Nat.primeFactors_prod (fun p hpt => (hp t ht p hpt).1)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod fun p hpu => (hp u hu p hpu).1))
  have hs : (layers S k).image f ⊆ Icc 1 ⌊Y ^ k⌋₊ := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    refine mem_Icc.mpr ⟨prod_pos fun p hpt => (hp t ht p hpt).1.pos, Nat.le_floor ?_⟩
    unfold f
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _p ∈ t, Y := prod_le_prod₀ (fun p _ => by positivity) fun p hpt => (hp t ht p hpt).2
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hy (mem_filter.mp ht).2
  have hc := card_le_card hs
  rw [card_image_of_injOn hi, Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (pow_nonneg (by linarith) k))

/-- Let `S` consist of primes at most `Y ≥ 1` whose reciprocals sum to at most `C`.
On a finite sample `X`, let `f` have norm at most one and let `‖z‖ ≤ M`.
For subsets `t` of at most `k` primes, assume that the sum over simultaneous hits
differs from `weight t * z` by at most `R * weight t + E`, with `R,E ≥ 0`, and
that their count is at most `weight t * M` plus the same error. Then for
every tilt `a ≥ 1` the sifted sum differs from `(∏ p ∈ S, (1 - 1/p)) * z` by the
following bound, including a tail proportional to `a⁻ᵏ`. -/
public theorem block_sieve (X S : Finset ℕ) (f : ℕ → ℂ) (z : ℂ) (k : ℕ) {Y C a R E M : ℝ}
    (hy : 1 ≤ Y) (hs : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Y)
    (hc : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ C) (ha : 1 ≤ a) (hr : 0 ≤ R) (he : 0 ≤ E)
    (hz : ‖z‖ ≤ M) (hf : ∀ x ∈ X, ‖f x‖ ≤ 1)
    (hm : ∀ t ⊆ S, t.card ≤ k →
      ‖(∑ x ∈ hits X t, f x) - (weight t : ℂ) * z‖ ≤ R * weight t + E ∧
      ((hits X t).card : ℝ) ≤ weight t * M + (R * weight t + E)) :
    ‖(∑ x ∈ sift X S, f x) - Complex.ofReal (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * z‖ ≤
      2 * (exp C * R + Y ^ k * E + exp (a * C) / a ^ k * M) := by
  let U := layers S k
  have hu (t) (ht : t ∈ U) :=
    hm t (mem_powerset.mp (mem_filter.mp ht).1) (mem_filter.mp ht).2
  have hw : ∑ t ∈ U, weight t ≤ exp C := by
    have h := tilted_sum S hc zero_le_one
    simp only [one_pow, one_mul] at h
    exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun t _ _ => weight_nonneg t) h
  have hE : ∑ t ∈ U, (R * weight t + E) ≤ exp C * R + Y ^ k * E := by
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm R]
    exact add_le_add (mul_le_mul_of_nonneg_right hw hr)
      (mul_le_mul_of_nonneg_right (layer_size S k hy hs) he)
  have hT : ∑ t ∈ U, (if t.card = k then weight t * M else 0) ≤ exp (a * C) / a ^ k * M := by
    rw [← sum_filter, ← sum_mul]
    refine mul_le_mul_of_nonneg_right (tail _ _ ha ?_ ?_ (tilted_sum S hc (by linarith)))
      ((norm_nonneg _).trans hz)
    · exact (filter_subset _ _).trans (filter_subset _ _)
    · exact fun t ht => (mem_filter.mp ht).2.ge
  let A := ∑ t ∈ U, (-1 : ℂ) ^ t.card * ∑ x ∈ hits X t, f x
  let B := ∑ t ∈ U, (-1 : ℂ) ^ t.card * ((weight t : ℂ) * z)
  have h₁ : ‖(∑ x ∈ sift X S, f x) - A‖ ≤
      exp C * R + Y ^ k * E + exp (a * C) / a ^ k * M := by
    refine (sample_error X S k f hf).trans (le_trans ?_ (add_le_add hE hT))
    rw [← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    split
    · exact (hu t ht).2.trans_eq (add_comm _ _)
    · exact add_nonneg (add_nonneg (mul_nonneg hr (weight_nonneg t)) he) le_rfl
  have h₂ : ‖A - B‖ ≤ exp C * R + Y ^ k * E := by
    unfold A B
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ ?_).trans hE
    intro t ht
    rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (hu t ht).1
  refine (norm_sub_le_norm_sub_add_norm_sub _ A _).trans ?_
  have h₃ : ‖B - Complex.ofReal (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) * z‖ ≤ exp (a * C) / a ^ k * M :=
    model_error _ _ _ hc ha hz
  exact (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ B _).trans
    (add_le_add h₂ h₃))).trans_eq (by ring)

end MathlibExt.NumberTheory.PrimeClosure
