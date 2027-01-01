/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Expansion
public import MathlibExt.NumberTheory.SmoothPrimePairsEH.SieveBounds
import Mathlib.Tactic

/-!
# Local factors for ordinary and translated prime averages

The ordinary average is diagonal because the weight is centered. In a translated
prime average the five remaining hit residues have density `5/(p-1)` among units,
so the first moments are positive as well.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset

noncomputable section

variable {W v d e : ℕ} {X : ℝ}

private theorem large (H : Presieve W v) (hd : d ∈ sift W X) {p : ℕ} (hp : p ∈ d.primeFactors) :
    (6 : ℝ) < p := by
  have hc := (mem_reduced.mp (mem_filter.mp hd).1).2.2
  have hb := H.large (Nat.prime_of_mem_primeFactors hp)
    (hc.of_dvd_right (Nat.dvd_of_mem_primeFactors hp))
  exact_mod_cast (show 6 < p by omega)

private theorem mixed (hd : d ∈ sift W X) (he : e ∈ sift W X) (hne : d ≠ e) :
    average d e (fun p => 6 / p) = 0 := by
  have hne' : d.primeFactors ≠ e.primeFactors := by
    intro heq
    apply hne
    exact (Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2).symm.trans
      (heq ▸ Nat.prod_primeFactors_of_squarefree (mem_filter.mp he).2)
  have h : ∃ p ∈ d.primeFactors ∪ e.primeFactors, p ∉ d.primeFactors ∩ e.primeFactors := by
    by_contra! h
    apply hne'
    ext p
    exact ⟨fun hp => (mem_inter.mp (h p (mem_union_left _ hp))).2,
      fun hp => (mem_inter.mp (h p (mem_union_right _ hp))).1⟩
  obtain ⟨p, hp, hnot⟩ := h
  exact prod_eq_zero hp (by rw [ite_eq_right hnot, sub_self])

private theorem diagonal (H : Presieve W v) (hd : d ∈ sift W X) :
    average d d (fun p => 6 / p) ≤ 6 ^ d.primeFactors.card / (d : ℝ) := by
  rw [average, union_idempotent, inter_self]
  apply le_trans (b := ∏ p ∈ d.primeFactors, (6 : ℝ) / p)
  · have hh (p) (hp : p ∈ d.primeFactors) :
        0 ≤ (6 / (p : ℝ)) ^ 2 + (1 - 12 / (p : ℝ)) * (6 / p) ∧
          (6 / (p : ℝ)) ^ 2 + (1 - 12 / (p : ℝ)) * (6 / p) ≤ 6 / p := by
      have h := large H hd hp
      have h0 : 0 ≤ (6 : ℝ) / p := by positivity
      have h1 := (div_le_one (by linarith : (0 : ℝ) < p)).mpr h.le
      rw [show 12 / (p : ℝ) = 2 * (6 / p) by ring]
      constructor <;> nlinarith
    apply prod_le_prod₀
    · intro p hp
      rw [ite_eq_left hp]
      exact (hh p hp).1
    · intro p hp
      rw [ite_eq_left hp]
      exact (hh p hp).2
  · rw [prod_div_distrib, prod_const, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2]

/-- For a presieve, the ordinary main sum is bounded above by the six-coordinate box
sum of the squared profile. -/
public theorem ordinary_main (H : Presieve W v) (X : ℝ) :
    mainSum W X (fun p => 6 / p) ≤ box W X 6 (fun d => profile W X d ^ 2) := by
  apply le_trans _ (ordinary_colors W X)
  apply sum_le_sum
  intro d hd
  rw [sum_eq_single_of_mem d hd]
  · rw [← sq]
    exact (mul_le_mul_of_nonneg_left (diagonal H hd) (sq_nonneg _)).trans (le_of_eq (by ring))
  · intro e he hne
    rw [mixed hd he (Ne.symm hne), mul_zero]

private theorem local_prime {p : ℝ} (hp : 6 < p) :
    (1 - 6 / p) ^ 2 / p ≤ 6 / p - 5 / (p - 1) ∧
    5 * ((1 - 6 / p) ^ 2 / p) ≤ (6 / p) ^ 2 + (1 - 12 / p) * (5 / (p - 1)) := by
  have h0 : 0 < p := by linarith
  have h1 : 0 < p - 1 := by linarith
  constructor
  · have hc : 6 / p < 1 := (div_lt_one h0).mpr hp
    have hl : 0 ≤ 6 / p := by positivity
    apply le_trans (div_le_div_of_nonneg_right (by nlinarith : (1 - 6 / p) ^ 2 ≤ 1 - 6 / p) h0.le)
    field_simp
    linarith
  · have he : (6 / p) ^ 2 + (1 - 12 / p) * (5 / (p - 1)) =
        5 / (p - 1) * (1 - 6 / p) ^ 2 + (1 - 5 / (p - 1)) * (6 / p) ^ 2 := by ring
    rw [he, ← mul_div_assoc, mul_comm (5 : ℝ), mul_div_assoc, mul_comm (5 / (p - 1))]
    apply le_add_of_le_of_nonneg
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) h1
        (by linarith)) (sq_nonneg _)
    · exact mul_nonneg (sub_nonneg.mpr ((div_le_one h1).2 (by linarith))) (sq_nonneg _)

private theorem shared_le (H : Presieve W v) (hd : d ∈ sift W X) (he : e ∈ sift W X) :
    shared d e ≤ average d e (fun p => 5 / ((p : ℝ) - 1)) := by
  let s := d.primeFactors ∪ e.primeFactors
  let u := d.primeFactors ∩ e.primeFactors
  have hf : s.filter (· ∈ u) = u := by ext; simp [s, u]; tauto
  have hc : (5 : ℝ) ^ u.card = ∏ p ∈ s, if p ∈ u then (5 : ℝ) else 1 := by
    rw [← prod_filter, hf, prod_const]
  rw [shared, hc, ← prod_mul_distrib, average]
  apply prod_le_prod₀
  · intro p _
    split <;> positivity
  · intro p hp
    have hb : (6 : ℝ) < p := (mem_union.mp hp).elim (large H hd) (large H he)
    unfold u
    split
    · exact (local_prime hb).2
    · rw [one_mul]
      exact (local_prime hb).1

/-- For a presieve and `X > 1`, the translated main sum at densities `5/(p-1)`
is bounded below by the seven-coordinate approximation. -/
public theorem prime_main (H : Presieve W v) (hx : 1 < X) :
    lower W X ≤ mainSum W X (fun p => 5 / ((p : ℝ) - 1)) := by
  apply (lower_le H hx).trans
  apply sum_le_sum
  intro d hd
  apply sum_le_sum
  intro e he
  exact mul_le_mul_of_nonneg_left (shared_le H hd he)
    (mul_nonneg (profile_bounds hx W d).1 (profile_bounds hx W e).1)

end

end MetaMathlibExt.SmoothPrimePairsEH
