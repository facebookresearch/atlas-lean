/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Estimates
import MathlibExt.NumberTheory.ErdosKacTruncation
import Mathlib.Tactic

/-!
# Removing higher prime powers after averaging

Keep the omitted-hit weight on all nonprimes. Let `P` be the product of the six
translated values. For each inactive divisor and each subset of the prime factors
of `P`, there is at most one squarefree sieve divisor with those data.
-/

namespace MetaMathlibExt.SmoothPrimePairsEH

open Finset Real Filter Topology DirichletPolynomial
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

noncomputable section

variable {W v N n d P : ℕ} {X : ℝ}

private def rest (P d : ℕ) := ∏ p ∈ d.primeFactors \ P.primeFactors, p

private theorem rest_bound (H : Presieve W v) (hd : d ∈ sift W X) (K : Finset (Fin 6))
    (b n : ℕ) (hp : 0 < P) (hh : ∀ p : ℕ, p.Prime → hit K b n p ≠ 0 → p ∣ P) :
    |∏ p ∈ d.primeFactors, (6 / (p : ℝ) - hit K b n p)| ≤
      ((rest P d).divisors.card : ℝ) ^ 3 / rest P d := by
  let s := d.primeFactors \ P.primeFactors
  have hco := (mem_reduced.mp (mem_filter.mp hd).1).2.2
  have he (p) (h : p ∈ d.primeFactors) : 6 / (p : ℝ) ≤ 1 := by
    have hb := H.large (Nat.prime_of_mem_primeFactors h)
      (hco.of_dvd_right (Nat.dvd_of_mem_primeFactors h))
    exact (div_le_one (by exact_mod_cast Nat.pos_of_mem_primeFactors h)).mpr
      (by exact_mod_cast (show 6 ≤ p by omega))
  rw [abs_prod, ← prod_inter_mul_prod_sdiff d.primeFactors P.primeFactors]
  have h0 (p : ℕ) : 0 ≤ 6 / (p : ℝ) := by positivity
  apply le_trans (b := ∏ p ∈ s, 6 / (p : ℝ))
  · apply le_trans (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) ?_)
    · apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro p h
      obtain ⟨hd', hP⟩ := mem_sdiff.mp h
      have hpr := Nat.prime_of_mem_primeFactors hd'
      have hz : hit K b n p = 0 := by
        by_contra hne
        exact hP (Nat.mem_primeFactors.mpr ⟨hpr, hh p hpr hne, hp.ne'⟩)
      rw [hz, sub_zero, abs_of_nonneg (h0 p)]
    · apply prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro p h
      have h' := he p (mem_inter.mp h).1
      rw [abs_le]
      unfold hit
      split <;> constructor <;> linarith [h0 p]
  · rw [prod_div_distrib, prod_const, ← Nat.cast_prod]
    exact div_le_div_of_nonneg_right (six_pow_le fun _ h =>
      Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1) (by positivity)

private theorem rest_sum (W P : ℕ) (X : ℝ) :
    (∑ d ∈ sift W X, ((rest P d).divisors.card : ℝ) ^ 3 / rest P d) ≤
      2 ^ P.primeFactors.card * (1 + log ⌊X⌋₊) ^ 8 := by
  let f (d : ℕ) := (d.primeFactors ∩ P.primeFactors, rest P d)
  have hfact (d) (hd : d ∈ sift W X) : (∏ p ∈ (f d).1, p) * (f d).2 = d := by
    dsimp only [f, rest]
    rw [prod_inter_mul_prod_sdiff, Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2]
  apply le_trans (b := ∑ z ∈ P.primeFactors.powerset ×ˢ Icc 1 ⌊X⌋₊,
    (z.2.divisors.card : ℝ) ^ 3 / z.2)
  · refine sum_le_sum_of_injOn f ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
    · intro a ha b hb he
      exact (hfact a ha).symm.trans (by rw [he, hfact b hb])
    · intro z hz
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
      have hr := reduced_dvd (mem_filter.mp hd).1
        (show (f d).2 ∣ d from ⟨∏ p ∈ (f d).1, p, by rw [mul_comm, hfact d hd]⟩)
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, (mem_filter.mp hr).1⟩
  · rw [sum_product]
    dsimp only
    rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (sum_divisor_pow_div_le 3 _) (by positivity)

private theorem amplitude_bound (H : Presieve W v) (hx : 1 < X) (K : Finset (Fin 6))
    (b n : ℕ) (hp : 0 < P) (hh : ∀ p : ℕ, p.Prime → hit K b n p ≠ 0 → p ∣ P) :
    |amplitude W X K b n| ≤ 13 * (2 ^ P.primeFactors.card * (1 + log ⌊X⌋₊) ^ 8) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (rest_sum W P X) (by norm_num : (0 : ℝ) ≤ 13))
  rw [amplitude, Finset.mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  obtain ⟨h0, h1⟩ := profile_bounds hx W d
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul h1 (rest_bound H hd K b n hp hh) (abs_nonneg _) (by norm_num)

private theorem distinct_bound : ∃ C : ℝ, 0 < C ∧ ∀ P N : ℕ, 0 < P → P ≤ (3 * N) ^ 6 →
    (2 : ℝ) ^ P.primeFactors.card ≤ C * (N : ℝ) ^ (6 / 100 : ℝ) := by
  let B : ℕ := 2 ^ 100
  let c : ℝ := 2 ^ B
  have hc : 0 < c := pow_pos (by norm_num) _
  refine ⟨c * 3, by positivity, ?_⟩
  intro P N hp hn
  let s := P.primeFactors \ range B
  have h1 : B ^ s.card ≤ P := by
    have ht := Nat.threshold_pow_card_large_primeFactors hp (T := (B : ℝ)) (by positivity)
    simpa only [show s = P.primeFactors.filter (fun p => B ≤ p) by
      ext p; simp [s, not_lt], Nat.cast_le, ← Nat.cast_pow, Nat.cast_le] using ht
  have h2 : (2 : ℝ) ^ s.card ≤ 3 * (N : ℝ) ^ (6 / 100 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by positivity)
    rw [← pow_mul, mul_comm s.card, pow_mul, mul_pow, ← rpow_mul_natCast (Nat.cast_nonneg N),
      show (6 / 100 : ℝ) * ↑(100 : ℕ) = ↑(6 : ℕ) by norm_num, rpow_natCast]
    have h : ((2 ^ 100 : ℝ) ^ s.card) ≤ (3 * (N : ℝ)) ^ 6 := by exact_mod_cast h1.trans hn
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have h3 : (P.primeFactors ∩ range B).card ≤ B :=
    (card_le_card inter_subset_right).trans (card_range _).le
  have h4 : (2 : ℝ) ^ (P.primeFactors ∩ range B).card ≤ c :=
    pow_le_pow_right₀ (by norm_num) h3
  rw [← card_inter_add_card_sdiff P.primeFactors (range B), pow_add, mul_assoc c]
  exact mul_le_mul h4 h2 (by positivity) hc.le

private theorem translated_weight (H : Presieve W v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, ∀ m ∈ Icc N (2 * N),
      weight W v (radius N) (univ.erase i) (shift i) m ≤
        C * (N : ℝ) ^ (12 / 100 : ℝ) * log N ^ 16 := by
  obtain ⟨C, hc, hb⟩ := distinct_bound
  refine ⟨(13 * C) ^ 2, by positivity, ?_⟩
  filter_upwards [log_bounds, eventually_gt_atTop 150] with N hl hn
  intro i m hm
  obtain ⟨h0, h1⟩ := mem_Icc.mp hm
  let f (j : Fin 6) := m + shift j - shift i
  let P := ∏ j, f j
  have hp : 0 < P := prod_pos fun j _ => by unfold f shift; omega
  have hP : P ≤ (3 * N) ^ 6 := by
    simpa using prod_le_prod₀ (s := univ) (f := f) (g := fun _ => 3 * N)
      (fun _ _ => Nat.zero_le _) (fun j _ => by unfold f shift; omega)
  have hh (p : ℕ) (_ : p.Prime) (h : hit (univ.erase i) (shift i) m p ≠ 0) : p ∣ P := by
    unfold hit at h
    split_ifs at h with he
    · obtain ⟨j, _, hj⟩ := he
      have hd : p ∣ f j := (Nat.modEq_iff_dvd' (by unfold shift; omega :
        shift i ≤ m + shift j)).mp hj.symm
      exact hd.trans (dvd_prod_of_mem f (mem_univ j))
    · exact (h rfl).elim
  have he := amplitude_bound H hl.1 (univ.erase i) (shift i) m hp hh
  have hr := log_pos hl.1
  have hf : (1 : ℝ) ≤ ⌊radius N⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr hl.1.le)
  have hlog := log_le_log (by positivity : (0 : ℝ) < ⌊radius N⌋₊)
    (Nat.floor_le (by linarith [hl.1] : 0 ≤ radius N))
  have hs : (1 + log ⌊radius N⌋₊) ^ 8 ≤ log N ^ 8 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hf)) (by linarith [hl.2.2.1]) 8
  have ht := he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb P N hp hP) hs (by positivity) (by positivity)) (by norm_num))
  unfold weight
  apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (by unfold residue; split <;> norm_num))
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans
  rw [show (12 / 100 : ℝ) = 6 / 100 * ↑(2 : ℕ) by norm_num,
    Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  exact le_of_eq (by ring)

/-- The nonprime part of the dyadic von Mangoldt sum with the translated weight, divided
by `N`, tends to zero for each of the six omitted shifts and every fixed presieve. -/
public theorem nonprime_limit (H : Presieve W v) (i : Fin 6) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc N (2 * N) with ¬n.Prime,
      vonMangoldt n * weight W v (radius N) (univ.erase i) (shift i) n) / N) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := translated_weight H
  apply squeeze_zero' _ _ (log_error_limit (4 * √2 * C) 17 (show (31 / 50 : ℝ) < 1 by norm_num))
  · apply Eventually.of_forall
    intro N
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro n _
    exact mul_nonneg vonMangoldt_nonneg (mul_nonneg
      (by unfold residue; split <;> norm_num) (sq_nonneg _))
  filter_upwards [hb, powerLoss_bound, eventually_gt_atTop 0] with N hn hp hN
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let B := C * (N : ℝ) ^ (12 / 100 : ℝ) * log N ^ 16
  have hB : 0 ≤ B := by unfold B; positivity
  apply le_trans (b := (∑ n ∈ Icc N (2 * N) with ¬n.Prime, vonMangoldt n) * B)
  · rw [sum_mul]
    exact sum_le_sum fun n h => mul_le_mul_of_nonneg_left (hn i n (mem_filter.mp h).1)
      vonMangoldt_nonneg
  apply (mul_le_mul_of_nonneg_right ((nonprime_le hN).trans hp) hB).trans
  rw [show (31 / 50 : ℝ) = 1 / 2 + 12 / 100 by norm_num, rpow_add (by positivity : (0 : ℝ) < N)]
  unfold B
  exact le_of_eq (by ring)

end

end MetaMathlibExt.SmoothPrimePairsEH
