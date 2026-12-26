/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Central
public import MathlibExt.Data.Set.Density
public import MathlibExt.NumberTheory.Padics.FactorialQuotient
public import MathlibExt.NumberTheory.Padics.ShortRunValuationDensity
public import MathlibExt.NumberTheory.Padics.ShortRunValuations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

open Nat Filter Topology

section Helpers

/-- Elementary upper bound `e ^ (-u) ≤ 1 - u + u ^ 2 / 2` for `0 ≤ u`. -/
private lemma exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have h1 : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at h
    norm_num at h
    linarith
  have hpos : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have hprod : 1 ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) := by
    nlinarith [sq_nonneg (u ^ 2)]
  have hmul : 1 ≤ (1 - u + u ^ 2 / 2) * Real.exp u :=
    hprod.trans (mul_le_mul_of_nonneg_left h1 hpos.le)
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos u)).mpr (by linarith)

/-- Product factorization for the exponential moment of a sum of base-`q` digit functions
over `Finset.range (q ^ B)`. -/
private lemma sum_exp_neg_digit_sum (q : ℕ) (hq : 0 < q) (f : ℕ → ℝ) (t : ℝ) (B : ℕ) :
    ∑ m ∈ Finset.range (q ^ B),
        Real.exp (-t * ∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) =
      (∑ r ∈ Finset.range q, Real.exp (-t * f r)) ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [pow_succ']
    have hbij : ∑ m ∈ Finset.range (q * q ^ B),
          Real.exp (-t * ∑ i ∈ Finset.range (B + 1), f ((m / q ^ i) % q)) =
        ∑ p ∈ Finset.range q ×ˢ Finset.range (q ^ B),
          Real.exp (-t * f p.1) *
            Real.exp (-t * ∑ i ∈ Finset.range B, f ((p.2 / q ^ i) % q)) := by
      refine Finset.sum_nbij (fun m => (m % q, m / q)) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.mod_lt m hq, (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [mul_comm] using hm)⟩
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        have ha := Nat.div_add_mod a q
        have hb := Nat.div_add_mod b q
        rw [← ha, ← hb, hab.1, hab.2]
      · rintro ⟨r, m₁⟩ hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨r + q * m₁, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_range]
          have : q * m₁ + r < q * q ^ B := by
            have h1 : m₁ + 1 ≤ q ^ B := hp.2
            nlinarith [hp.1]
          omega
        · simp only [Prod.mk.injEq]
          exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1],
            by rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hp.1, zero_add]⟩
      · intro m _
        rw [Finset.sum_range_succ', pow_zero, Nat.div_one, mul_add, Real.exp_add, mul_comm]
        congr 2
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.pow_succ', Nat.div_div_eq_div_mul]
    rw [hbij, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ih]
    rw [← _root_.pow_succ']

/-- Chernoff upper bound on `Finset.range (q ^ B)` for a sum of base-`q` digit functions. -/
private lemma card_range_digit_sum_le_chernoff (q B : ℕ) (hq : 0 < q) (f : ℕ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    (((Finset.range (q ^ B)).filter fun m =>
        (∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) ≤ θ).card : ℝ) ≤
      Real.exp (t * θ) * (∑ r ∈ Finset.range q, Real.exp (-t * f r)) ^ B := by
  have h1 :
      (((Finset.range (q ^ B)).filter fun m =>
          (∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) ≤ θ).card : ℝ) *
        Real.exp (-t * θ) ≤
      ∑ m ∈ Finset.range (q ^ B),
        Real.exp (-t * ∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) := by
    calc
      _ = ∑ _m ∈ (Finset.range (q ^ B)).filter (fun m =>
            (∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) ≤ θ), Real.exp (-t * θ) := by
          simp
      _ ≤ ∑ m ∈ (Finset.range (q ^ B)).filter (fun m =>
            (∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) ≤ θ),
            Real.exp (-t * ∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hle := (Finset.mem_filter.mp hm).2
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ ∑ m ∈ Finset.range (q ^ B),
            Real.exp (-t * ∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  rw [sum_exp_neg_digit_sum q hq f t B] at h1
  have hpos : 0 < Real.exp (t * θ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
  have hcancel : Real.exp (t * θ) * Real.exp (-t * θ) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    _ = Real.exp (t * θ) * Real.exp (-t * θ) * _ := by rw [hcancel, one_mul]
    _ = Real.exp (t * θ) * (_ * Real.exp (-t * θ)) := by ring
    _ ≤ _ := hmul

/-- The lowest `B` base-`q` digits of `m` depend only on `m % q ^ B`. -/
private lemma digit_sum_mod_pow (q B m : ℕ) (hq : 0 < q) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range B, f (((m % q ^ B) / q ^ i) % q)) =
      ∑ i ∈ Finset.range B, f ((m / q ^ i) % q) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < B := Finset.mem_range.mp hi
  congr 1
  have hdiv : q ^ i * q ∣ q ^ B := by
    rw [← pow_succ]
    exact pow_dvd_pow q hi'
  rcases hdiv with ⟨c, hc⟩
  have hm : m = m % q ^ B + q ^ i * (q * (c * (m / q ^ B))) := by
    have h1 := (Nat.mod_add_div m (q ^ B)).symm
    rw [hc] at h1 ⊢
    linarith
  conv_rhs => rw [hm]
  rw [Nat.add_mul_div_left _ _ (pow_pos hq i), Nat.add_mul_mod_self_left]

/-- Chernoff bound on `Finset.Icc 1 x` (and `Finset.range x`) by covering with `x / q ^ B + 1`
blocks of length `q ^ B`. -/
private lemma card_Icc_digit_sum_le_chernoff (q B x : ℕ) (hq : 0 < q) (hx : q ^ B ≤ x)
    (f : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    (((Finset.Icc 1 x).filter fun m =>
        (∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) ≤ θ).card : ℝ) ≤
      2 * (x : ℝ) * Real.exp (t * θ) *
        ((∑ r ∈ Finset.range q, Real.exp (-t * f r)) / (q : ℝ)) ^ B := by
  set M := q ^ B
  have hM : 0 < M := pow_pos hq B
  set bad := (Finset.range M).filter fun r =>
    (∑ i ∈ Finset.range B, f ((r / q ^ i) % q)) ≤ θ
  have hsub : ((Finset.Icc 1 x).filter fun m =>
      (∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) ≤ θ) ⊆
      (Finset.range (x / M + 1) ×ˢ bad).image (fun p => p.1 * M + p.2) := by
    intro m hm
    obtain ⟨hmI, hmf⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_Icc] at hmI
    rw [Finset.mem_image]
    refine ⟨(m / M, m % M), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hmI.2), Nat.mod_lt m hM, ?_⟩
      rwa [digit_sum_mod_pow q B m hq]
    · rw [mul_comm, Nat.div_add_mod]
  have hcard : (((Finset.Icc 1 x).filter fun m =>
      (∑ i ∈ Finset.range B, f ((m / q ^ i) % q)) ≤ θ).card : ℝ) ≤
      ((x / M + 1 : ℕ) : ℝ) * (bad.card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product, Finset.card_range] at h1
    exact_mod_cast h1
  have hqB_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hblk : ((x / M + 1 : ℕ) : ℝ) ≤ 2 * (x : ℝ) / (M : ℝ) := by
    have h1 : ((x / M : ℕ) : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hqB_pos]
      exact_mod_cast Nat.div_mul_le_self x M
    have h2 : (1 : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hqB_pos, one_mul]
      exact_mod_cast hx
    have h3 : ((x / M + 1 : ℕ) : ℝ) = ((x / M : ℕ) : ℝ) + 1 := Nat.cast_add_one (x / M)
    have h4 : 2 * (x : ℝ) / (M : ℝ) = (x : ℝ) / (M : ℝ) + (x : ℝ) / (M : ℝ) := by ring
    linarith
  have hbad := card_range_digit_sum_le_chernoff q B hq f ht θ
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  calc
    _ ≤ ((x / M + 1 : ℕ) : ℝ) * (bad.card : ℝ) := hcard
    _ ≤ (2 * (x : ℝ) / (M : ℝ)) *
          (Real.exp (t * θ) * (∑ r ∈ Finset.range q, Real.exp (-t * f r)) ^ B) :=
        mul_le_mul hblk hbad (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (x : ℝ) * Real.exp (t * θ) *
          ((∑ r ∈ Finset.range q, Real.exp (-t * f r)) / (q : ℝ)) ^ B := by
        dsimp [M]
        rw [Nat.cast_pow, div_pow]
        field_simp [hqR.ne']

/-- Kummer's theorem specialized to `centralBinom m`. -/
private lemma padicValNat_centralBinom_eq_card_carries {p m b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * m) < b) :
    padicValNat p (centralBinom m) =
      ((Finset.Ico 1 b).filter fun i => p ^ i ≤ m % p ^ i + m % p ^ i).card := by
  have : Fact p.Prime := ⟨hp⟩
  rw [centralBinom_eq_two_mul_choose, two_mul, padicValNat_def, multiplicity_choose']
  simpa only [two_mul] using hb

/-- Single-digit carry lower bound on `padicValNat p (centralBinom m)`. -/
private lemma digit_carry_le_padicValNat_centralBinom {p m B : ℕ} (hp : p.Prime) :
    (∑ j ∈ Finset.range B, if p ≤ 2 * ((m / p ^ j) % p) then 1 else 0) ≤
      padicValNat p (centralBinom m) := by
  set b := max (Nat.log p (2 * m) + 1) (B + 1)
  have hb : Nat.log p (2 * m) < b := by omega
  rw [padicValNat_centralBinom_eq_card_carries hp hb]
  rw [← Finset.card_filter]
  refine Finset.card_le_card_of_injOn (fun j => j + 1) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hmod_ge : ((m / p ^ j) % p) * p ^ j ≤ m % p ^ (j + 1) := by
      rw [pow_succ, ← Nat.mod_mul_right_div_self]
      exact Nat.div_mul_le_self (m % (p ^ j * p)) (p ^ j)
    rw [_root_.pow_succ'] at hmod_ge ⊢
    have hmul : p * p ^ j ≤ 2 * (m / p ^ j % p) * p ^ j :=
      Nat.mul_le_mul_right (p ^ j) hj.2
    rw [Nat.mul_assoc] at hmul
    omega
  · intro a _ b _ hab
    dsimp only at hab
    omega

/-- For `p = 2` and `m < 2 ^ (B + 1)`, `padicValNat 2 (centralBinom m)` is at most
the sum of the lowest `B` binary digits plus `1`. -/
private lemma padicValNat_two_centralBinom_le_digit_sum_add_one {m B : ℕ} (hm : m < 2 ^ (B + 1)) :
    padicValNat 2 (centralBinom m) ≤
      (∑ j ∈ Finset.range B, if 2 ≤ 2 * ((m / 2 ^ j) % 2) then 1 else 0) + 1 := by
  have hb : Nat.log 2 (2 * m) < B + 2 := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · exact Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ']; omega)
  rw [padicValNat_centralBinom_eq_card_carries Nat.prime_two hb]
  have hsplit : Finset.Ico 1 (B + 2) = insert (B + 1) (Finset.Ico 1 (B + 1)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit]
  have hle1 : ((insert (B + 1) (Finset.Ico 1 (B + 1))).filter
      fun i => 2 ^ i ≤ m % 2 ^ i + m % 2 ^ i).card ≤
      ((Finset.Ico 1 (B + 1)).filter fun i => 2 ^ i ≤ m % 2 ^ i + m % 2 ^ i).card + 1 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans le_rfl
    · omega
  refine hle1.trans (Nat.add_le_add_right ?_ 1)
  rw [← Finset.card_filter]
  refine Finset.card_le_card_of_injOn (fun i => i - 1) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hi_eq : i = (i - 1) + 1 := by omega
    have hcar := hi.2
    rw [hi_eq, pow_succ] at hcar
    have hmod : m % (2 ^ (i - 1) * 2) = m % 2 ^ (i - 1) + 2 ^ (i - 1) * (m / 2 ^ (i - 1) % 2) := by
      have h1 := (Nat.mod_add_div (m % (2 ^ (i - 1) * 2)) (2 ^ (i - 1))).symm
      rw [Nat.mod_mod_of_dvd m (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at h1
      exact h1
    have hlt : m % 2 ^ (i - 1) < 2 ^ (i - 1) := Nat.mod_lt m (by positivity)
    rw [hmod] at hcar
    have hdig : 1 ≤ m / 2 ^ (i - 1) % 2 := by
      by_contra h0
      have h0' : m / 2 ^ (i - 1) % 2 = 0 := by omega
      rw [h0', mul_zero, add_zero] at hcar
      omega
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ha hb
    dsimp only at hab
    omega

/-- Number of base-3 carries inside a 3-digit block `r ∈ {0, ..., 26}` (assuming carry-in 0). -/
private def block3Carries (r : ℕ) : ℕ :=
  (if 3 ≤ 2 * (r % 3) then 1 else 0) +
  (if 9 ≤ 2 * (r % 9) then 1 else 0) +
  (if 27 ≤ 2 * (r % 27) then 1 else 0)

private lemma sum_block3Carries : ∑ r ∈ Finset.range 27, block3Carries r = 34 := by decide

private lemma block3Carries_le_three (r : ℕ) : block3Carries r ≤ 3 := by
  unfold block3Carries
  split_ifs <;> omega

/-- Non-overlapping 3-digit base-3 block carry lower bound on `padicValNat 3 (centralBinom m)`. -/
private lemma block3_carry_le_padicValNat_three_centralBinom (m B : ℕ) :
    (∑ i ∈ Finset.range B, block3Carries ((m / 27 ^ i) % 27)) ≤
      padicValNat 3 (centralBinom m) := by
  set b := max (Nat.log 3 (2 * m) + 1) (3 * B + 1)
  have hb : Nat.log 3 (2 * m) < b := by omega
  rw [padicValNat_centralBinom_eq_card_carries Nat.prime_three hb]
  -- Count pairs `(i, d) ∈ range B × range 3` with `3^(d+1) ≤ 2 * (((m / 27^i) % 27) % 3^(d+1))`.
  have hsum_eq : (∑ i ∈ Finset.range B, block3Carries ((m / 27 ^ i) % 27)) =
      ((Finset.range B ×ˢ Finset.range 3).filter fun p =>
        3 ^ (p.2 + 1) ≤ 2 * (((m / 27 ^ p.1) % 27) % 3 ^ (p.2 + 1))).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      block3Carries]
    norm_num
  rw [hsum_eq]
  refine Finset.card_le_card_of_injOn (fun p => 3 * p.1 + p.2 + 1) ?_ ?_
  · rintro ⟨i, d⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hpow27 : 27 ^ i = 3 ^ (3 * i) := by rw [pow_mul]; norm_num
    have hdvd : 3 ^ (d + 1) ∣ 27 := by
      have : d + 1 ≤ 3 := by omega
      exact (pow_dvd_pow 3 this).trans (by norm_num)
    have hmod_eq : ((m / 27 ^ i) % 27) % 3 ^ (d + 1) = (m / 3 ^ (3 * i)) % 3 ^ (d + 1) := by
      rw [hpow27, Nat.mod_mod_of_dvd _ hdvd]
    have hcar := hp.2
    rw [hmod_eq] at hcar
    have hmod_ge : ((m / 3 ^ (3 * i)) % 3 ^ (d + 1)) * 3 ^ (3 * i) ≤ m % 3 ^ (3 * i + d + 1) := by
      have h1 : 3 ^ (3 * i + d + 1) = 3 ^ (3 * i) * 3 ^ (d + 1) := by
        rw [← pow_add]; congr 1
      rw [h1, ← Nat.mod_mul_right_div_self]
      exact Nat.div_mul_le_self (m % (3 ^ (3 * i) * 3 ^ (d + 1))) (3 ^ (3 * i))
    have hpow_eq : 3 ^ (3 * i + d + 1) = 3 ^ (d + 1) * 3 ^ (3 * i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_eq] at hmod_ge ⊢
    have hmul : 3 ^ (d + 1) * 3 ^ (3 * i) ≤ 2 * (m / 3 ^ (3 * i) % 3 ^ (d + 1)) * 3 ^ (3 * i) :=
      Nat.mul_le_mul_right (3 ^ (3 * i)) hcar
    rw [Nat.mul_assoc] at hmul
    omega
  · rintro ⟨i₁, d₁⟩ h₁ ⟨i₂, d₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h₁ h₂
    dsimp only at heq
    simp only [Prod.mk.injEq]
    omega

/-- Deterministic Kummer bound: if `p` is prime and `2 * k < p`, then for every `1 ≤ i ≤ k`,
`padicValNat p (m + i) ≤ padicValNat p (centralBinom m)`. -/
private lemma padicValNat_add_le_padicValNat_centralBinom_of_two_mul_lt
    {p m k i : ℕ} (hp : p.Prime) (hi1 : 1 ≤ i) (hik : i ≤ k) (hpk : 2 * k < p) :
    padicValNat p (m + i) ≤ padicValNat p (centralBinom m) := by
  set a := padicValNat p (m + i)
  by_cases ha : a = 0
  · omega
  have hdvd : p ^ a ∣ m + i := by
    dsimp [a]; rw [padicValNat_def]; exact pow_multiplicity_dvd p (m + i)
  have hb : Nat.log p (2 * m) < max (Nat.log p (2 * m) + 1) (a + 1) := by omega
  rw [padicValNat_centralBinom_eq_card_carries hp hb]
  have hsub : Finset.Icc 1 a ⊆
      (Finset.Ico 1 (max (Nat.log p (2 * m) + 1) (a + 1))).filter
        (fun j => p ^ j ≤ m % p ^ j + m % p ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj.1, by omega⟩, ?_⟩
    have hpj_dvd : p ^ j ∣ m + i := (pow_dvd_pow p hj.2).trans hdvd
    have hp_le_pj : p ≤ p ^ j := le_self_pow₀ hp.one_lt.le (by omega)
    have h2i_lt : 2 * i < p ^ j := by omega
    have hmod_i : (m + i) % p ^ j = 0 := Nat.mod_eq_zero_of_dvd hpj_dvd
    have hmod_m : m % p ^ j = p ^ j - i := by
      have h1 : (m % p ^ j + i) % p ^ j = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact hmod_i
      have h2 : m % p ^ j < p ^ j := Nat.mod_lt m (pow_pos hp.pos j)
      have h3 : m % p ^ j + i = p ^ j := by
        rcases Nat.dvd_iff_mod_eq_zero.mpr h1 with ⟨q, hq⟩
        have hq0 : 0 < q := by
          by_contra h0; have : q = 0 := by omega
          rw [this, mul_zero] at hq
          exact absurd (Nat.eq_zero_of_add_eq_zero_left hq) (by omega)
        have hq2 : q < 2 := by
          by_contra hge
          have h2le : 2 ≤ q := by omega
          have hmul : 2 * p ^ j ≤ p ^ j * q := by nlinarith
          have hi_lt : i < p ^ j := by omega
          linarith
        have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at hq
        exact hq
      omega
    omega
  calc
    a = (Finset.Icc 1 a).card := by simp
    _ ≤ _ := Finset.card_le_card hsub

/-- Legendre's upper bound `padicValNat p k! ≤ k / (p - 1)`. -/
private lemma padicValNat_factorial_le_div {p k : ℕ} (hp : p.Prime) :
    (padicValNat p k ! : ℝ) ≤ (k : ℝ) / ((p : ℝ) - 1) := by
  have h1 : (p - 1) * multiplicity p k ! = k - (p.digits k).sum :=
    hp.sub_one_mul_multiplicity_factorial
  have hle : (p - 1) * padicValNat p k ! ≤ k := by
    rw [padicValNat_def]
    omega
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  rw [le_div_iff₀ hp1]
  have hleR : ((p - 1 : ℕ) : ℝ) * (padicValNat p k ! : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hleR
  linarith

/-- Divisibility criterion via `padicValNat` at all primes. -/
private lemma dvd_of_padicValNat_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → padicValNat p a ≤ padicValNat p b) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def a hp, Nat.factorization_def b hp]
    simpa only [padicValNat_def] using h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Density 1 from little-o of the exceptional count on `Icc 1 x`. -/
private lemma hasDensity_one_of_Icc_compl_isLittleO {P : ℕ → Prop} [DecidablePred P]
    (ho : (fun x : ℕ => (((Finset.Icc 1 x).filter fun m => ¬ P m).card : ℝ)) =o[atTop]
      fun x : ℕ => (x : ℝ)) :
    {m : ℕ | P m}.HasDensity 1 := by
  simp only [Set.HasDensity, Set.partialDensity, Set.univ_inter, Set.inter_univ, Set.ncard_Iio_nat]
  have hlim : Tendsto (fun x : ℕ =>
      (((Finset.range x).filter fun m => ¬ P m).card : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ho' := Asymptotics.isLittleO_iff.mp ho (show (0 : ℝ) < ε / 2 by positivity)
    rw [Filter.eventually_atTop] at ho'
    obtain ⟨N₁, hN₁⟩ := ho'
    refine ⟨max N₁ (⌈2 / ε⌉₊ + 1), fun x hx => ?_⟩
    have hx1 : N₁ ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : ⌈2 / ε⌉₊ + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hsub : ((Finset.range x).filter fun m => ¬ P m) ⊆
        insert 0 ((Finset.Icc 1 x).filter fun m => ¬ P m) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      by_cases hm0 : m = 0
      · subst hm0; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm.1.le⟩, hm.2⟩)
    have hcard : (((Finset.range x).filter fun m => ¬ P m).card : ℝ) ≤
        (((Finset.Icc 1 x).filter fun m => ¬ P m).card : ℝ) + 1 := by
      have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      exact_mod_cast this
    have hbound := hN₁ x hx1
    simp only [Real.norm_natCast] at hbound
    have hinv : (1 : ℝ) / (x : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hxpos]
      have hceil : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hxR : (⌈2 / ε⌉₊ : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx2
      have : 2 / ε < (x : ℝ) := by linarith
      have := (div_lt_iff₀ hε).mp this
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc
      (((Finset.range x).filter fun m => ¬ P m).card : ℝ) / (x : ℝ) ≤
          ((((Finset.Icc 1 x).filter fun m => ¬ P m).card : ℝ) + 1) / (x : ℝ) :=
        div_le_div_of_nonneg_right hcard hxpos.le
      _ = (((Finset.Icc 1 x).filter fun m => ¬ P m).card : ℝ) / (x : ℝ) + 1 / (x : ℝ) :=
        add_div _ _ _
      _ < ε / 2 + ε / 2 := by
        have hdiv : (((Finset.Icc 1 x).filter fun m => ¬ P m).card : ℝ) / (x : ℝ) ≤ ε / 2 :=
          (div_le_iff₀ hxpos).mpr hbound
        linarith
      _ = ε := add_halves ε
  have h1 := tendsto_const_nhds.sub hlim (a := (1 : ℝ))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hset : {m | P m} ∩ Set.Iio x = ↑((Finset.range x).filter P) := by
    ext m; simp [and_comm]
  rw [hset, Set.ncard_coe_finset]
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.range x) P
  rw [Finset.card_range] at htot
  have hxne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hxne]
  rw [sub_eq_iff_eq_add]
  exact_mod_cast htot.symm

/-- Intersection of two density-1 sets of natural numbers has density 1. -/
private lemma hasDensity_one_inter {A B : Set ℕ} (hA : A.HasDensity 1) (hB : B.HasDensity 1) :
    (A ∩ B).HasDensity 1 := by
  classical
  simp only [Set.HasDensity, Set.partialDensity, Set.univ_inter, Set.inter_univ,
    Set.ncard_Iio_nat] at hA hB ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (hA.add hB).sub_const 1)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hA_eq : A ∩ Set.Iio x = ↑((Finset.range x).filter (· ∈ A)) := by ext m; simp [and_comm]
    have hB_eq : B ∩ Set.Iio x = ↑((Finset.range x).filter (· ∈ B)) := by ext m; simp [and_comm]
    have hAB_eq : (A ∩ B) ∩ Set.Iio x = ↑((Finset.range x).filter (fun m => m ∈ A ∧ m ∈ B)) := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_range]; tauto
    rw [hA_eq, hB_eq, hAB_eq, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have hu := Finset.card_union_add_card_inter
      ((Finset.range x).filter (· ∈ A)) ((Finset.range x).filter (· ∈ B))
    have hle : (((Finset.range x).filter (· ∈ A)) ∪ ((Finset.range x).filter (· ∈ B))).card ≤ x :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))).trans (by simp)
    have hint : ((Finset.range x).filter (· ∈ A)) ∩ ((Finset.range x).filter (· ∈ B)) =
        (Finset.range x).filter (fun m => m ∈ A ∧ m ∈ B) := by
      ext m; simp [and_assoc, and_left_comm]
    rw [hint] at hu
    have hnat : ((Finset.range x).filter (· ∈ A)).card +
        ((Finset.range x).filter (· ∈ B)).card ≤
        x + ((Finset.range x).filter (fun m => m ∈ A ∧ m ∈ B)).card := by omega
    have hR : (((Finset.range x).filter (· ∈ A)).card : ℝ) +
        (((Finset.range x).filter (· ∈ B)).card : ℝ) ≤
        (x : ℝ) + (((Finset.range x).filter (fun m => m ∈ A ∧ m ∈ B)).card : ℝ) := by
      exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hR hxpos.le
    rw [add_div, add_div, div_self hxpos.ne'] at hdiv
    linarith
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hAB_eq : (A ∩ B) ∩ Set.Iio x = ↑((Finset.range x).filter (fun m => m ∈ A ∧ m ∈ B)) := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_range]; tauto
    rw [hAB_eq, Set.ncard_coe_finset, div_le_one hxpos]
    exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp))

/-- A set containing a density-1 set up to finitely many exceptions has density 1. -/
private lemma hasDensity_one_of_eventually_subset {S T : Set ℕ} (hS : S.HasDensity 1)
    (hsub : ∀ᶠ m in atTop, m ∈ S → m ∈ T) : T.HasDensity 1 := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsub
  simp only [Set.HasDensity, Set.partialDensity, Set.univ_inter, Set.inter_univ,
    Set.ncard_Iio_nat] at hS ⊢
  have hlow : Tendsto (fun x : ℕ => ((S ∩ Set.Iio x).ncard : ℝ) / (x : ℝ) - (N : ℝ) / (x : ℝ))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℕ => (N : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using hS.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hS_eq : S ∩ Set.Iio x = ↑((Finset.range x).filter (· ∈ S)) := by ext m; simp [and_comm]
    have hT_eq : T ∩ Set.Iio x = ↑((Finset.range x).filter (· ∈ T)) := by ext m; simp [and_comm]
    rw [hS_eq, hT_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
    have hinc : (Finset.range x).filter (· ∈ S) ⊆
        Finset.range N ∪ (Finset.range x).filter (· ∈ T) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      by_cases hmN : m < N
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hmN)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.1, hN m (by omega) hm.2⟩)
    have hcard : ((Finset.range x).filter (· ∈ S)).card ≤
        N + ((Finset.range x).filter (· ∈ T)).card :=
      (Finset.card_le_card hinc).trans ((Finset.card_union_le _ _).trans (by simp))
    have hR : (((Finset.range x).filter (· ∈ S)).card : ℝ) ≤
        (N : ℝ) + (((Finset.range x).filter (· ∈ T)).card : ℝ) := by exact_mod_cast hcard
    have hdiv := div_le_div_of_nonneg_right hR hxpos.le
    rw [add_div] at hdiv
    linarith
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hT_eq : T ∩ Set.Iio x = ↑((Finset.range x).filter (· ∈ T)) := by ext m; simp [and_comm]
    rw [hT_eq, Set.ncard_coe_finset, div_le_one hxpos]
    exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp))

/-- `Real.log (x : ℝ)` tends to `atTop`. -/
private lemma tendsto_log_nat : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- `Real.sqrt (Real.log (x : ℝ))` tends to `atTop`. -/
private lemma tendsto_sqrt_log_nat :
    Tendsto (fun x : ℕ => Real.sqrt (Real.log (x : ℝ))) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [tendsto_log_nat.eventually_ge_atTop ((max b 0) ^ 2)] with x hx
    have h1 : max b 0 ≤ Real.sqrt (Real.log (x : ℝ)) := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt hx
    exact (le_max_left b 0).trans h1

/-- `Real.sqrt (Real.sqrt (Real.log (x : ℝ)))` tends to `atTop`. -/
private lemma tendsto_fourth_root_log_nat :
    Tendsto (fun x : ℕ => Real.sqrt (Real.sqrt (Real.log (x : ℝ)))) atTop atTop :=
  Filter.tendsto_atTop.mpr fun b => by
    filter_upwards [tendsto_sqrt_log_nat.eventually_ge_atTop ((max b 0) ^ 2)] with x hx
    have h1 : max b 0 ≤ Real.sqrt (Real.sqrt (Real.log (x : ℝ))) := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt hx
    exact (le_max_left b 0).trans h1

/-- `Real.log (Real.log x) / Real.sqrt (Real.log x) → 0`. -/
private lemma tendsto_log_log_div_sqrt_log :
    Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.sqrt (Real.log (x : ℝ)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℕ => 2 * (Real.log (Real.sqrt (Real.log (x : ℝ))) /
      Real.sqrt (Real.log (x : ℝ)))) atTop (𝓝 0) := by
    simpa using (h1.comp tendsto_sqrt_log_nat).const_mul (2 : ℝ)
  refine h2.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_ge_atTop 1] with x hx
  rw [Real.log_sqrt (by linarith)]
  ring

/-- `Real.log y / Real.sqrt y` is eventually smaller than any positive constant. -/
private lemma eventually_log_div_sqrt_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, Real.log y ≤ c * Real.sqrt y := by
  have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun y : ℝ => 2 * (Real.log (Real.sqrt y) / Real.sqrt y)) atTop (𝓝 0) := by
    have hsq : Tendsto Real.sqrt atTop atTop := Filter.tendsto_atTop.mpr fun b =>
      Filter.eventually_atTop.mpr ⟨(max b 0) ^ 2, fun y hy => by
        have : max b 0 ≤ Real.sqrt y := by
          rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt hy
        exact (le_max_left b 0).trans this⟩
    simpa using (h1.comp hsq).const_mul (2 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h2.eventually_le_const hc] with y hy hle
  have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  rw [Real.log_sqrt (by linarith)] at hle
  have hle' : Real.log y / Real.sqrt y ≤ c := by
    have : 2 * (Real.log y / 2 / Real.sqrt y) = Real.log y / Real.sqrt y := by ring
    linarith
  exact (div_le_iff₀ hsq_pos).mp hle'

open scoped Classical in
/-- Splitting `Finset.Icc 1 x` at `⌊x / log x⌋₊`: the low part has cardinality `o(x)`. -/
private lemma card_Icc_le_div_log_isLittleO :
    (fun x : ℕ => (((Finset.Icc 1 x).filter fun m : ℕ =>
        (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)).card : ℝ)) =o[atTop]
      fun x : ℕ => (x : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [tendsto_log_nat.eventually_ge_atTop (1 / c)] with x hx
  have hlog_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (by positivity) hx
  have hsub : ((Finset.Icc 1 x).filter fun m : ℕ => (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)) ⊆
      Finset.Icc 1 ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ := by
    intro m hm
    obtain ⟨hmI, hlt⟩ := Finset.mem_filter.mp hm
    rw [Finset.mem_Icc] at hmI ⊢
    exact ⟨hmI.1, Nat.le_floor hlt.le⟩
  have hcard : (((Finset.Icc 1 x).filter fun m : ℕ =>
      (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)).card : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) := by
    have h1 : ((Finset.Icc 1 x).filter fun m : ℕ => (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)).card ≤
        ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ :=
      (Finset.card_le_card hsub).trans (by simp)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  simp only [Real.norm_natCast]
  calc
    _ ≤ (x : ℝ) / Real.log (x : ℝ) := hcard
    _ ≤ c * (x : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      have h1 : 1 ≤ c * Real.log (x : ℝ) := by
        have := (div_le_iff₀ hc).mp hx
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) x]

/-- Pointwise splitting of the `p = 2` exceptional set on `[1, x]` into low `m` and two
Chernoff tails. -/
private lemma density_one_p2_split_bad {x B : ℕ} (hx100 : 100 ≤ x)
    (hlog100 : 100 ≤ Real.log (x : ℝ))
    (h4root : 16 ≤ Real.sqrt (Real.sqrt (Real.log (x : ℝ))))
    (hll : Real.log (Real.log (x : ℝ)) / Real.sqrt (Real.log (x : ℝ)) ≤ 1 / 16)
    (hB_le : (B : ℝ) ≤ Real.log (x : ℝ) / Real.log 2)
    (hB_gt : Real.log (x : ℝ) / Real.log 2 - 1 < (B : ℝ))
    (hx_lt_2B1 : x < 2 ^ (B + 1)) :
    let δ : ℝ := 1 / (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ))))
    let f1 : ℕ → ℝ := fun r => if 2 ≤ 2 * r then 1 else 0
    let f0 : ℕ → ℝ := fun r => if 2 ≤ 2 * r then 0 else 1
    ((Finset.Icc 1 x).filter fun m : ℕ =>
      ¬ (2 ≤ m ∧ |(padicValNat 2 (centralBinom m) : ℝ) / (Real.log (m : ℝ) / Real.log 2) - 1 / 2| ≤
          1 / Real.sqrt (Real.sqrt (Real.log (m : ℝ))))) ⊆
    ((Finset.Icc 1 x).filter fun m : ℕ => (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)) ∪
    (((Finset.Icc 1 x).filter fun m : ℕ =>
        (∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2)) ≤ (1 / 2 - δ) * B) ∪
     ((Finset.Icc 1 x).filter fun m : ℕ =>
        (∑ i ∈ Finset.range B, f0 ((m / 2 ^ i) % 2)) ≤ (1 / 2 - δ) * B)) := by
  classical
  intro δ f1 f0 m hm
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 32 := by
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hmI, hfail⟩ := Finset.mem_filter.mp hm
  by_cases hml : (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hml⟩)
  · push Not at hml
    apply Finset.mem_union_right
    have hm_le_x : m ≤ x := (Finset.mem_Icc.mp hmI).2
    have hm_ge2 : 2 ≤ m := by
      have h1 : (2 : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        have hlog_le_x : Real.log (x : ℝ) ≤ (x : ℝ) / 2 := by
          have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (x : ℝ) / 2)
          rw [Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by norm_num)] at h2
          linarith
        linarith
      exact_mod_cast (h1.trans hml)
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm_le_x)
    have hlogm_ge : Real.log (x : ℝ) - Real.log (Real.log (x : ℝ)) ≤ Real.log (m : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hml
      rwa [Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) hlog_pos.ne'] at h1
    have hll_le : Real.log (Real.log (x : ℝ)) ≤ Real.sqrt (Real.log (x : ℝ)) / 16 := by
      have hsq_pos : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have := (div_le_iff₀ hsq_pos).mp hll
      linarith
    have hsq_le : Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) / 10 := by
      have h1 : (10 : ℝ) ≤ Real.sqrt (Real.log (x : ℝ)) := by
        rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have h2 : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) =
          Real.log (x : ℝ) := Real.mul_self_sqrt hlog_pos.le
      nlinarith
    have hlogm_pos : Real.log (x : ℝ) / 2 ≤ Real.log (m : ℝ) := by linarith
    have hlogm_gt0 : 0 < Real.log (m : ℝ) := by linarith
    have hD_pos : 0 < Real.log (m : ℝ) / Real.log 2 := by positivity
    have hS1_le : (∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2)) ≤
        (padicValNat 2 (centralBinom m) : ℝ) := by
      have h := digit_carry_le_padicValNat_centralBinom (p := 2) (m := m) (B := B) Nat.prime_two
      have hR : ((∑ i ∈ Finset.range B, if 2 ≤ 2 * ((m / 2 ^ i) % 2) then 1 else 0 : ℕ) : ℝ) ≤
          (padicValNat 2 (centralBinom m) : ℝ) := by exact_mod_cast h
      convert hR using 1; simp [f1]
    have hV_le : (padicValNat 2 (centralBinom m) : ℝ) ≤
        (∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2)) + 1 := by
      have h := padicValNat_two_centralBinom_le_digit_sum_add_one
        (lt_of_le_of_lt hm_le_x hx_lt_2B1)
      have hR : (padicValNat 2 (centralBinom m) : ℝ) ≤
          ((∑ i ∈ Finset.range B, if 2 ≤ 2 * ((m / 2 ^ i) % 2) then 1 else 0 : ℕ) : ℝ) + 1 := by
        exact_mod_cast h
      convert hR using 1; simp [f1]
    have hS01 : (∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2)) +
        (∑ i ∈ Finset.range B, f0 ((m / 2 ^ i) % 2)) = (B : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i, f1 ((m / 2 ^ i) % 2) + f0 ((m / 2 ^ i) % 2) = 1 := by
        intro i; dsimp [f1, f0]; split_ifs <;> norm_num
      simp [this]
    have h4_le : 1 / Real.sqrt (Real.sqrt (Real.log (x : ℝ))) ≤
        1 / Real.sqrt (Real.sqrt (Real.log (m : ℝ))) :=
      one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlogm_le))
    have hBD_err : |(B : ℝ) - Real.log (m : ℝ) / Real.log 2| ≤
        Real.log (Real.log (x : ℝ)) / Real.log 2 + 1 := by
      rw [abs_le]
      constructor
      · have : Real.log (m : ℝ) / Real.log 2 ≤ Real.log (x : ℝ) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogm_le hlog2_pos.le
        have hll_nn : 0 ≤ Real.log (Real.log (x : ℝ)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
        linarith
      · have : (Real.log (x : ℝ) - Real.log (Real.log (x : ℝ))) / Real.log 2 ≤
            Real.log (m : ℝ) / Real.log 2 :=
          div_le_div_of_nonneg_right hlogm_ge hlog2_pos.le
        rw [sub_div] at this; linarith
    have h4sq : Real.sqrt (Real.sqrt (Real.log (x : ℝ))) *
        Real.sqrt (Real.sqrt (Real.log (x : ℝ))) = Real.sqrt (Real.log (x : ℝ)) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have herr_small : Real.log (Real.log (x : ℝ)) / Real.log 2 + 2 ≤
        δ * (Real.log (m : ℝ) / Real.log 2) := by
      have h1 : Real.log (Real.log (x : ℝ)) / Real.log 2 ≤
          Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2) := by
        rw [div_le_div_iff₀ hlog2_pos (by positivity)]
        nlinarith [hll_le, hlog2_pos]
      have h2 : (2 : ℝ) ≤ Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]
        have : (10 : ℝ) ≤ Real.sqrt (Real.log (x : ℝ)) := by
          rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num; linarith)
        nlinarith
      have h3 : Real.sqrt (Real.log (x : ℝ)) / (8 * Real.log 2) ≤
          δ * (Real.log (m : ℝ) / Real.log 2) := by
        dsimp [δ]
        have h4_pos : 0 < Real.sqrt (Real.sqrt (Real.log (x : ℝ))) := by positivity
        have hsq4 : Real.sqrt (Real.sqrt (Real.log (x : ℝ))) ≤
            Real.sqrt (Real.log (x : ℝ)) / 16 := by nlinarith [h4root, h4sq]
        have hsq_sq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) =
            Real.log (x : ℝ) := Real.mul_self_sqrt hlog_pos.le
        have hnum : Real.sqrt (Real.log (x : ℝ)) *
            (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ)))) ≤ 8 * Real.log (m : ℝ) := by
          have hstep1 : 2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ))) ≤
              Real.sqrt (Real.log (x : ℝ)) / 8 := by linarith [hsq4]
          have hstep2 : Real.sqrt (Real.log (x : ℝ)) *
              (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ)))) ≤
              Real.sqrt (Real.log (x : ℝ)) * (Real.sqrt (Real.log (x : ℝ)) / 8) :=
            mul_le_mul_of_nonneg_left hstep1 (Real.sqrt_nonneg _)
          have hstep3 : Real.sqrt (Real.log (x : ℝ)) * (Real.sqrt (Real.log (x : ℝ)) / 8) =
              Real.log (x : ℝ) / 8 := by linarith [hsq_sq]
          linarith [hlogm_pos]
        have hrew : 1 / (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ)))) *
            (Real.log (m : ℝ) / Real.log 2) =
            Real.log (m : ℝ) /
              (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ))) * Real.log 2) := by ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul2 := mul_le_mul_of_nonneg_right hnum hlog2_pos.le
        linarith
      have hsum_eq : Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2) +
          Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2) =
          Real.sqrt (Real.log (x : ℝ)) / (8 * Real.log 2) := by ring
      linarith
    by_contra hneither
    rw [Finset.mem_union, not_or] at hneither
    have hgt1 : (1 / 2 - δ) * (B : ℝ) < ∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2) := by
      by_contra hle; push Not at hle
      exact hneither.1 (Finset.mem_filter.mpr ⟨hmI, hle⟩)
    have hgt0 : (1 / 2 - δ) * (B : ℝ) < ∑ i ∈ Finset.range B, f0 ((m / 2 ^ i) % 2) := by
      by_contra hle; push Not at hle
      exact hneither.2 (Finset.mem_filter.mpr ⟨hmI, hle⟩)
    have hlt1 : ∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2) < (1 / 2 + δ) * (B : ℝ) := by
      linarith
    have hB_le_D : (B : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 +
        (Real.log (Real.log (x : ℝ)) / Real.log 2 + 1) := by linarith [(abs_le.mp hBD_err).2]
    have hD_le_B : Real.log (m : ℝ) / Real.log 2 ≤ (B : ℝ) +
        (Real.log (Real.log (x : ℝ)) / Real.log 2 + 1) := by linarith [(abs_le.mp hBD_err).1]
    apply hfail
    refine ⟨hm_ge2, le_trans ?_ h4_le⟩
    have h2δ : 1 / Real.sqrt (Real.sqrt (Real.log (x : ℝ))) = 2 * δ := by dsimp [δ]; ring
    rw [h2δ, abs_le]
    have hnn : 0 ≤ Real.log (Real.log (x : ℝ)) / Real.log 2 + 1 :=
      add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le) (by norm_num)
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hD_pos]
      have h1 : (1 / 2 - δ) * (Real.log (m : ℝ) / Real.log 2) ≤
          (1 / 2 - δ) * ((B : ℝ) + (Real.log (Real.log (x : ℝ)) / Real.log 2 + 1)) :=
        mul_le_mul_of_nonneg_left hD_le_B (by linarith)
      have h3 : (1 / 2 - δ) * (Real.log (Real.log (x : ℝ)) / Real.log 2 + 1) ≤
          1 * (Real.log (Real.log (x : ℝ)) / Real.log 2 + 2) :=
        mul_le_mul (by linarith) (by linarith) hnn (by norm_num)
      linarith [herr_small]
    · rw [sub_le_iff_le_add, div_le_iff₀ hD_pos]
      have h1 : (1 / 2 + δ) * (B : ℝ) ≤
          (1 / 2 + δ) * (Real.log (m : ℝ) / Real.log 2 +
            (Real.log (Real.log (x : ℝ)) / Real.log 2 + 1)) :=
        mul_le_mul_of_nonneg_left hB_le_D (by positivity)
      have h3 : (1 / 2 + δ) * (Real.log (Real.log (x : ℝ)) / Real.log 2 + 1) ≤
          1 * (Real.log (Real.log (x : ℝ)) / Real.log 2 + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
      linarith [herr_small]

/-- Density 1 for the `p = 2` condition in Lemma 1. -/
private lemma density_one_p2 :
    ({m : ℕ | 2 ≤ m ∧
        |(padicValNat 2 (centralBinom m) : ℝ) / (Real.log m / Real.log 2) - 1 / 2| ≤
          1 / Real.sqrt (Real.sqrt (Real.log m))} : Set ℕ).HasDensity 1 := by
  classical
  apply hasDensity_one_of_Icc_compl_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlow := Asymptotics.isLittleO_iff.mp card_Icc_le_div_log_isLittleO
    (show (0 : ℝ) < c / 3 by positivity)
  have hexp_zero : Tendsto (fun x : ℕ =>
      4 * Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℕ => -Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2))
        atTop atBot := by
      have hpos : 0 < 16 * Real.log 2 := by positivity
      have h2 := tendsto_neg_atTop_atBot.comp (tendsto_sqrt_log_nat.atTop_div_const hpos)
      exact h2.congr fun x => by dsimp only [Function.comp_apply]; ring
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 : ℝ)
  filter_upwards [hlow, eventually_ge_atTop 100,
    tendsto_log_nat.eventually_ge_atTop 100,
    tendsto_fourth_root_log_nat.eventually_ge_atTop 16,
    tendsto_log_log_div_sqrt_log.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 16),
    hexp_zero.eventually_le_const (show (0 : ℝ) < c / 3 by positivity)]
    with x hxlow hx100 hlog100 h4root hll hexp_le
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  set B : ℕ := ⌊Real.log (x : ℝ) / Real.log 2⌋₊
  have hB_le : (B : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
  have hB_gt : Real.log (x : ℝ) / Real.log 2 - 1 < (B : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (x : ℝ) / Real.log 2)
    linarith
  have h2B_le : 2 ^ B ≤ x := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have h1 : (2 : ℝ) ^ B ≤ (x : ℝ) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ B), ← Real.exp_log hx_pos]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      exact (le_div_iff₀ hlog2_pos).mp hB_le
    exact_mod_cast h1
  have hx_lt_2B1 : x < 2 ^ (B + 1) := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have h1 : (x : ℝ) < (2 : ℝ) ^ (B + 1) := by
      rw [← Real.exp_log hx_pos, ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (B + 1))]
      apply Real.exp_lt_exp.mpr
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      have := (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one (Real.log (x : ℝ) / Real.log 2))
      linarith
    exact_mod_cast h1
  set δ : ℝ := 1 / (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ))))
  have hδ_pos : 0 < δ := by positivity
  let f1 : ℕ → ℝ := fun r => if 2 ≤ 2 * r then 1 else 0
  let f0 : ℕ → ℝ := fun r => if 2 ≤ 2 * r then 0 else 1
  have hsplit_bad := density_one_p2_split_bad hx100 hlog100 h4root hll hB_le hB_gt hx_lt_2B1
  -- Apply Chernoff bound with `t = 2 * δ` to both `f1` and `f0`.
  set t : ℝ := 2 * δ
  have ht_nn : 0 ≤ t := by positivity
  have hmgf_bound (f : ℕ → ℝ) (hsum : ∑ r ∈ Finset.range 2, Real.exp (-t * f r) =
      1 + Real.exp (-t)) :
      Real.exp (t * ((1 / 2 - δ) * (B : ℝ))) *
        ((∑ r ∈ Finset.range 2, Real.exp (-t * f r)) / 2) ^ B ≤
      Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2)) := by
    rw [hsum]
    have h1 : (1 + Real.exp (-t)) / 2 ≤ Real.exp (-t / 2 + t ^ 2 / 4) := by
      have hex := exp_neg_le_one_sub_add_sq_div_two ht_nn
      have hexp := Real.add_one_le_exp (-t / 2 + t ^ 2 / 4)
      linarith
    have hpow : ((1 + Real.exp (-t)) / 2) ^ B ≤ Real.exp ((-t / 2 + t ^ 2 / 4) * (B : ℝ)) := by
      calc
        ((1 + Real.exp (-t)) / 2) ^ B ≤ (Real.exp (-t / 2 + t ^ 2 / 4)) ^ B :=
          pow_le_pow_left₀ (by positivity) h1 B
        _ = Real.exp ((B : ℝ) * (-t / 2 + t ^ 2 / 4)) := (Real.exp_natCast_mul B _).symm
        _ = Real.exp ((-t / 2 + t ^ 2 / 4) * (B : ℝ)) := by ring_nf
    calc
      Real.exp (t * ((1 / 2 - δ) * (B : ℝ))) * ((1 + Real.exp (-t)) / 2) ^ B ≤
          Real.exp (t * ((1 / 2 - δ) * (B : ℝ))) *
            Real.exp ((-t / 2 + t ^ 2 / 4) * (B : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp ((-δ ^ 2) * (B : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [t]; ring
      _ ≤ Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2)) := by
        apply Real.exp_le_exp.mpr
        have hδsq : δ ^ 2 = 1 / (4 * Real.sqrt (Real.log (x : ℝ))) := by
          dsimp [δ]
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
          ring
        have hB_half : Real.log (x : ℝ) / (2 * Real.log 2) ≤ (B : ℝ) := by
          have h1 : 1 ≤ Real.log (x : ℝ) / (2 * Real.log 2) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have h2 : Real.log (x : ℝ) / Real.log 2 =
              Real.log (x : ℝ) / (2 * Real.log 2) + Real.log (x : ℝ) / (2 * Real.log 2) := by ring
          linarith
        have hsq_sq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) =
            Real.log (x : ℝ) := Real.mul_self_sqrt hlog_pos.le
        rw [hδsq]
        have hsq_pos : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.mpr hlog_pos
        have h1 : Real.log (x : ℝ) ≤ (B : ℝ) * (2 * Real.log 2) :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hB_half
        have hmul : Real.sqrt (Real.log (x : ℝ)) / (8 * Real.log 2) ≤
            (1 / (4 * Real.sqrt (Real.log (x : ℝ)))) * (B : ℝ) := by
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hsq_sq, h1]
        have hpos_rhs : 0 ≤ Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2) := by positivity
        have hhalf_eq : Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2) +
            Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2) =
            Real.sqrt (Real.log (x : ℝ)) / (8 * Real.log 2) := by ring
        rw [neg_mul, neg_div]
        linarith
  have hsum_f1 : ∑ r ∈ Finset.range 2, Real.exp (-t * f1 r) = 1 + Real.exp (-t) := by
    simp [Finset.sum_range_succ, f1]
  have hsum_f0 : ∑ r ∈ Finset.range 2, Real.exp (-t * f0 r) = 1 + Real.exp (-t) := by
    simp [Finset.sum_range_succ, f0, add_comm]
  have hch1 := card_Icc_digit_sum_le_chernoff 2 B x (by omega) h2B_le f1 ht_nn ((1 / 2 - δ) * B)
  have hch0 := card_Icc_digit_sum_le_chernoff 2 B x (by omega) h2B_le f0 ht_nn ((1 / 2 - δ) * B)
  have hb1 : (((Finset.Icc 1 x).filter fun m =>
      (∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2)) ≤ (1 / 2 - δ) * B).card : ℝ) ≤
      2 * (x : ℝ) * Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2)) := by
    calc
      _ ≤ 2 * (x : ℝ) * (Real.exp (t * ((1 / 2 - δ) * B)) *
            ((∑ r ∈ Finset.range 2, Real.exp (-t * f1 r)) / 2) ^ B) := by
        simpa [mul_assoc] using hch1
      _ ≤ 2 * (x : ℝ) * Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (hmgf_bound f1 hsum_f1) (by positivity)
  have hb0 : (((Finset.Icc 1 x).filter fun m =>
      (∑ i ∈ Finset.range B, f0 ((m / 2 ^ i) % 2)) ≤ (1 / 2 - δ) * B).card : ℝ) ≤
      2 * (x : ℝ) * Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2)) := by
    calc
      _ ≤ 2 * (x : ℝ) * (Real.exp (t * ((1 / 2 - δ) * B)) *
            ((∑ r ∈ Finset.range 2, Real.exp (-t * f0 r)) / 2) ^ B) := by
        simpa [mul_assoc] using hch0
      _ ≤ 2 * (x : ℝ) * Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (hmgf_bound f0 hsum_f0) (by positivity)
  have htot_card : (((Finset.Icc 1 x).filter fun m =>
      ¬ (2 ≤ m ∧ |(padicValNat 2 (centralBinom m) : ℝ) / (Real.log m / Real.log 2) - 1 / 2| ≤
          1 / Real.sqrt (Real.sqrt (Real.log m)))).card : ℝ) ≤
      (((Finset.Icc 1 x).filter fun m : ℕ => (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)).card : ℝ) +
      (((Finset.Icc 1 x).filter fun m =>
          (∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2)) ≤ (1 / 2 - δ) * B).card : ℝ) +
      (((Finset.Icc 1 x).filter fun m =>
          (∑ i ∈ Finset.range B, f0 ((m / 2 ^ i) % 2)) ≤ (1 / 2 - δ) * B).card : ℝ) := by
    have h1 := (Finset.card_le_card hsplit_bad).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le
      ((Finset.Icc 1 x).filter fun m =>
          (∑ i ∈ Finset.range B, f1 ((m / 2 ^ i) % 2)) ≤ (1 / 2 - δ) * B)
      ((Finset.Icc 1 x).filter fun m =>
          (∑ i ∈ Finset.range B, f0 ((m / 2 ^ i) % 2)) ≤ (1 / 2 - δ) * B)
    have h3 : _ ≤ _ := h1.trans (Nat.add_le_add_left h2 _)
    have h3R := Nat.cast_le (α := ℝ).mpr h3
    push_cast at h3R
    linarith
  simp only [Real.norm_natCast] at hxlow ⊢
  nlinarith [htot_card, hxlow, hb1, hb0, hexp_le, Nat.cast_nonneg (α := ℝ) x]

/-- Density 1 for the `p = 3` condition (`34 / 81`) in Lemma 1. -/
private lemma density_one_p3 :
    ({m : ℕ | 2 ≤ m ∧
        (34 / 81 : ℝ) - 1 / Real.sqrt (Real.sqrt (Real.log m)) ≤
          (padicValNat 3 (centralBinom m) : ℝ) / (Real.log m / Real.log 3)} :
        Set ℕ).HasDensity 1 := by
  classical
  apply hasDensity_one_of_Icc_compl_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlow := Asymptotics.isLittleO_iff.mp card_Icc_le_div_log_isLittleO
    (show (0 : ℝ) < c / 2 by positivity)
  have hexp_zero : Tendsto (fun x : ℕ =>
      2 * Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (100 * Real.log 27))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℕ => -Real.sqrt (Real.log (x : ℝ)) / (100 * Real.log 27))
        atTop atBot := by
      have hpos : 0 < 100 * Real.log 27 := by positivity
      have h2 := tendsto_neg_atTop_atBot.comp (tendsto_sqrt_log_nat.atTop_div_const hpos)
      exact h2.congr fun x => by dsimp only [Function.comp_apply]; ring
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 : ℝ)
  filter_upwards [hlow, eventually_ge_atTop 100,
    tendsto_log_nat.eventually_ge_atTop 100,
    tendsto_fourth_root_log_nat.eventually_ge_atTop 16,
    hexp_zero.eventually_le_const (show (0 : ℝ) < c / 2 by positivity)]
    with x hxlow hx100 hlog100 h4root hexp_le
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog27_eq : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; ring
  have hlog27_pos : 0 < Real.log 27 := by positivity
  have hlog27_lt : Real.log 27 < 4 := by
    have h1 : Real.log 3 < 4 / 3 := by
      have : (3 : ℝ) < Real.exp (4 / 3) := by
        have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial] at h2
        norm_num at h2
        linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
    linarith
  set B : ℕ := ⌊Real.log (x : ℝ) / Real.log 27⌋₊
  have hB_le : (B : ℝ) ≤ Real.log (x : ℝ) / Real.log 27 := Nat.floor_le (by positivity)
  have hB_gt : Real.log (x : ℝ) / Real.log 27 - 1 < (B : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (x : ℝ) / Real.log 27)
    linarith
  have h27B_le : 27 ^ B ≤ x := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have h1 : (27 : ℝ) ^ B ≤ (x : ℝ) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 27 ^ B), ← Real.exp_log hx_pos]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      exact (le_div_iff₀ hlog27_pos).mp hB_le
    exact_mod_cast h1
  set δ : ℝ := 1 / (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ))))
  have hδ_pos : 0 < δ := by positivity
  let f3 : ℕ → ℝ := fun r => (block3Carries r : ℝ)
  have hsplit_bad :
      ((Finset.Icc 1 x).filter fun m : ℕ =>
        ¬ (2 ≤ m ∧ (34 / 81 : ℝ) - 1 / Real.sqrt (Real.sqrt (Real.log (m : ℝ))) ≤
            (padicValNat 3 (centralBinom m) : ℝ) / (Real.log (m : ℝ) / Real.log 3))) ⊆
      ((Finset.Icc 1 x).filter fun m : ℕ => (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)) ∪
      ((Finset.Icc 1 x).filter fun m : ℕ =>
          (∑ i ∈ Finset.range B, f3 ((m / 27 ^ i) % 27)) ≤ (34 / 27 - 3 * δ) * B) := by
    intro m hm
    obtain ⟨hmI, hfail⟩ := Finset.mem_filter.mp hm
    by_cases hml : (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, hml⟩)
    · push Not at hml
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
      have hm_le_x : m ≤ x := (Finset.mem_Icc.mp hmI).2
      have hm_ge2 : 2 ≤ m := by
        have h1 : (2 : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) := by
          rw [le_div_iff₀ hlog_pos]
          have hlog_le_x : Real.log (x : ℝ) ≤ (x : ℝ) / 2 := by
            have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (x : ℝ) / 2)
            rw [Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by norm_num)] at h2
            linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
          linarith
        exact_mod_cast (h1.trans hml)
      have hlogm_le : Real.log (m : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm_le_x)
      have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hD_pos : 0 < Real.log (m : ℝ) / Real.log 3 := by positivity
      have hS3_le : (∑ i ∈ Finset.range B, f3 ((m / 27 ^ i) % 27)) ≤
          (padicValNat 3 (centralBinom m) : ℝ) := by
        have h := block3_carry_le_padicValNat_three_centralBinom m B
        have hR : ((∑ i ∈ Finset.range B, block3Carries ((m / 27 ^ i) % 27) : ℕ) : ℝ) ≤
            (padicValNat 3 (centralBinom m) : ℝ) := by exact_mod_cast h
        simpa [f3] using hR
      have h4_le : 1 / Real.sqrt (Real.sqrt (Real.log (x : ℝ))) ≤
          1 / Real.sqrt (Real.sqrt (Real.log (m : ℝ))) :=
        one_div_le_one_div_of_le (by positivity)
          (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hlogm_le))
      by_contra hgt
      push Not at hgt
      apply hfail
      refine ⟨hm_ge2, ?_⟩
      have h2δ : 1 / Real.sqrt (Real.sqrt (Real.log (x : ℝ))) = 2 * δ := by
        dsimp [δ]; ring
      refine le_trans
        (show (34 / 81 : ℝ) - 1 / Real.sqrt (Real.sqrt (Real.log (m : ℝ))) ≤
          (34 / 81 : ℝ) - 1 / Real.sqrt (Real.sqrt (Real.log (x : ℝ))) by linarith [h4_le]) ?_
      rw [h2δ, le_div_iff₀ hD_pos]
      have h3B_ge : Real.log (m : ℝ) / Real.log 3 - 3 ≤ 3 * (B : ℝ) := by
        have h1 : Real.log (m : ℝ) / Real.log 3 ≤ Real.log (x : ℝ) / Real.log 3 :=
          div_le_div_of_nonneg_right hlogm_le hlog3_pos.le
        have h2 : Real.log (x : ℝ) / Real.log 27 = (Real.log (x : ℝ) / Real.log 3) / 3 := by
          rw [hlog27_eq]; ring
        linarith
      have h3B_le : 3 * (B : ℝ) ≤ Real.log (x : ℝ) / Real.log 3 := by
        have h2 : Real.log (x : ℝ) / Real.log 27 = (Real.log (x : ℝ) / Real.log 3) / 3 := by
          rw [hlog27_eq]; ring
        linarith
      have h3_le : (3 : ℝ) ≤ δ * (Real.log (x : ℝ) / Real.log 3) := by
        have h4sq : Real.sqrt (Real.sqrt (Real.log (x : ℝ))) *
            Real.sqrt (Real.sqrt (Real.log (x : ℝ))) = Real.sqrt (Real.log (x : ℝ)) :=
          Real.mul_self_sqrt (Real.sqrt_nonneg _)
        have hsq_sq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) =
            Real.log (x : ℝ) := Real.mul_self_sqrt hlog_pos.le
        have h1 : (10 : ℝ) ≤ Real.sqrt (Real.log (x : ℝ)) := by
          rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num; linarith)
        dsimp [δ]
        rw [show 1 / (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ)))) *
            (Real.log (x : ℝ) / Real.log 3) =
            Real.log (x : ℝ) / (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ))) * Real.log 3) by ring]
        rw [le_div_iff₀ (by positivity)]
        have h4le : Real.sqrt (Real.sqrt (Real.log (x : ℝ))) ≤ Real.sqrt (Real.log (x : ℝ)) := by
          nlinarith [h4root, h4sq]
        have hlog3_lt : Real.log 3 < 4 / 3 := by linarith
        have hprod1 : 3 * (2 * Real.sqrt (Real.sqrt (Real.log (x : ℝ))) * Real.log 3) ≤
            8 * Real.sqrt (Real.log (x : ℝ)) := by
          have h6 : 6 * Real.log 3 ≤ 8 := by linarith
          have hmul := mul_le_mul h6 h4le (Real.sqrt_nonneg _) (by norm_num)
          linarith
        nlinarith [h1, hsq_sq]
      have hcalc : (34 / 81 - 2 * δ) * (Real.log (m : ℝ) / Real.log 3) ≤
          (34 / 27 - 3 * δ) * (B : ℝ) := by
        have h1 : (34 / 81 - 2 * δ) * (Real.log (m : ℝ) / Real.log 3) ≤
            (34 / 81 - 2 * δ) * (3 * (B : ℝ) + 3) := by
          apply mul_le_mul_of_nonneg_left (by linarith)
          have : δ ≤ 1 / 32 := by
            dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        have h2 : 3 * (34 / 81 - 2 * δ) ≤ δ * (3 * (B : ℝ)) := by
          have hB_ge : Real.log (x : ℝ) / (2 * Real.log 27) ≤ (B : ℝ) := by
            have h1' : 1 ≤ Real.log (x : ℝ) / (2 * Real.log 27) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            have h2' : Real.log (x : ℝ) / Real.log 27 =
                Real.log (x : ℝ) / (2 * Real.log 27) +
                  Real.log (x : ℝ) / (2 * Real.log 27) := by ring
            linarith
          have h3B_half : Real.log (x : ℝ) / (2 * Real.log 3) ≤ 3 * (B : ℝ) := by
            have h3eq : Real.log (x : ℝ) / (2 * Real.log 27) * 3 =
                Real.log (x : ℝ) / (2 * Real.log 3) := by
              rw [hlog27_eq]; ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left h3B_half hδ_pos.le
          have heq : δ * (Real.log (x : ℝ) / (2 * Real.log 3)) =
              (δ * (Real.log (x : ℝ) / Real.log 3)) / 2 := by ring
          linarith
        linarith
      linarith
  -- Apply Chernoff with `t = δ / 3` (`f3 r ∈ [0, 3]`, `E[f3] = 34/27`).
  set t : ℝ := δ / 3
  have ht_nn : 0 ≤ t := by positivity
  have hmgf : Real.exp (t * ((34 / 27 - 3 * δ) * (B : ℝ))) *
      ((∑ r ∈ Finset.range 27, Real.exp (-t * f3 r)) / 27) ^ B ≤
      Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (100 * Real.log 27)) := by
    have hsum_le : (∑ r ∈ Finset.range 27, Real.exp (-t * f3 r)) / 27 ≤
        Real.exp (-t * (34 / 27) + 9 / 2 * t ^ 2) := by
      have hterm : ∀ r ∈ Finset.range 27,
          Real.exp (-t * f3 r) ≤ 1 - t * f3 r + (9 / 2) * t ^ 2 := by
        intro r _
        have hf_nn : 0 ≤ f3 r := Nat.cast_nonneg _
        have hf_le : f3 r ≤ 3 := Nat.cast_le.mpr (block3Carries_le_three r)
        have hex := exp_neg_le_one_sub_add_sq_div_two (mul_nonneg ht_nn hf_nn)
        have hsq : (t * f3 r) ^ 2 / 2 ≤ (9 / 2) * t ^ 2 := by
          have hf2 : (f3 r) ^ 2 ≤ 9 := by nlinarith
          rw [mul_pow]
          nlinarith [sq_nonneg t]
        have hneg : -(t * f3 r) = -t * f3 r := by ring
        rw [hneg] at hex
        linarith
      have hsum_f3 : (∑ r ∈ Finset.range 27, f3 r) = 34 := by
        have h : (∑ r ∈ Finset.range 27, block3Carries r) = 34 := sum_block3Carries
        have hR : ((∑ r ∈ Finset.range 27, block3Carries r : ℕ) : ℝ) = 34 := by exact_mod_cast h
        simpa [f3] using hR
      have htot := Finset.sum_le_sum hterm
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, hsum_f3] at htot
      have hlin : (∑ r ∈ Finset.range 27, Real.exp (-t * f3 r)) / 27 ≤
          1 + (-t * (34 / 27) + 9 / 2 * t ^ 2) := by linarith
      have hexp := Real.add_one_le_exp (-t * (34 / 27) + 9 / 2 * t ^ 2)
      linarith
    have hpow : ((∑ r ∈ Finset.range 27, Real.exp (-t * f3 r)) / 27) ^ B ≤
        Real.exp ((-t * (34 / 27) + 9 / 2 * t ^ 2) * (B : ℝ)) := by
      calc
        _ ≤ (Real.exp (-t * (34 / 27) + 9 / 2 * t ^ 2)) ^ B :=
          pow_le_pow_left₀ (by positivity) hsum_le B
        _ = Real.exp ((B : ℝ) * (-t * (34 / 27) + 9 / 2 * t ^ 2)) := (Real.exp_natCast_mul B _).symm
        _ = Real.exp ((-t * (34 / 27) + 9 / 2 * t ^ 2) * (B : ℝ)) := by ring_nf
    calc
      _ ≤ Real.exp (t * ((34 / 27 - 3 * δ) * (B : ℝ))) *
            Real.exp ((-t * (34 / 27) + 9 / 2 * t ^ 2) * (B : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp ((-(1 / 2) * δ ^ 2) * (B : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp [t]; ring
      _ ≤ Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (100 * Real.log 27)) := by
        apply Real.exp_le_exp.mpr
        have hδsq : δ ^ 2 = 1 / (4 * Real.sqrt (Real.log (x : ℝ))) := by
          dsimp [δ]
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
          ring
        have hB_half : Real.log (x : ℝ) / (2 * Real.log 27) ≤ (B : ℝ) := by
          have h1 : 1 ≤ Real.log (x : ℝ) / (2 * Real.log 27) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have h2 : Real.log (x : ℝ) / Real.log 27 =
              Real.log (x : ℝ) / (2 * Real.log 27) + Real.log (x : ℝ) / (2 * Real.log 27) := by ring
          linarith
        have hsq_sq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) =
            Real.log (x : ℝ) := Real.mul_self_sqrt hlog_pos.le
        rw [hδsq]
        have hsq_pos : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.mpr hlog_pos
        have hmul : Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 27) ≤
            (1 / 2 * (1 / (4 * Real.sqrt (Real.log (x : ℝ))))) * (B : ℝ) := by
          have h1 : Real.log (x : ℝ) ≤ (B : ℝ) * (2 * Real.log 27) := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 27)).mp hB_half
            linarith
          field_simp [hsq_pos.ne', hlog27_pos.ne']
          nlinarith [hsq_sq, h1]
        have h16_100 : Real.sqrt (Real.log (x : ℝ)) / (100 * Real.log 27) ≤
            Real.sqrt (Real.log (x : ℝ)) / (16 * Real.log 27) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
        rw [neg_div, neg_mul, neg_mul]
        linarith
  have hch := card_Icc_digit_sum_le_chernoff 27 B x (by omega) h27B_le f3 ht_nn
    ((34 / 27 - 3 * δ) * B)
  have hb3 : (((Finset.Icc 1 x).filter fun m : ℕ =>
      (∑ i ∈ Finset.range B, f3 ((m / 27 ^ i) % 27)) ≤ (34 / 27 - 3 * δ) * B).card : ℝ) ≤
      2 * (x : ℝ) * Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (100 * Real.log 27)) := by
    calc
      _ ≤ 2 * (x : ℝ) * (Real.exp (t * ((34 / 27 - 3 * δ) * B)) *
            ((∑ r ∈ Finset.range 27, Real.exp (-t * f3 r)) / 27) ^ B) := by
        simpa [mul_assoc] using hch
      _ ≤ 2 * (x : ℝ) * Real.exp (-Real.sqrt (Real.log (x : ℝ)) / (100 * Real.log 27)) :=
        mul_le_mul_of_nonneg_left hmgf (by positivity)
  have htot_card : (((Finset.Icc 1 x).filter fun m : ℕ =>
      ¬ (2 ≤ m ∧ (34 / 81 : ℝ) - 1 / Real.sqrt (Real.sqrt (Real.log (m : ℝ))) ≤
          (padicValNat 3 (centralBinom m) : ℝ) / (Real.log (m : ℝ) / Real.log 3))).card : ℝ) ≤
      (((Finset.Icc 1 x).filter fun m : ℕ => (m : ℝ) < (x : ℝ) / Real.log (x : ℝ)).card : ℝ) +
      (((Finset.Icc 1 x).filter fun m : ℕ =>
          (∑ i ∈ Finset.range B, f3 ((m / 27 ^ i) % 27)) ≤ (34 / 27 - 3 * δ) * B).card : ℝ) := by
    have h1 := (Finset.card_le_card hsplit_bad).trans (Finset.card_union_le _ _)
    exact_mod_cast h1
  simp only [Real.norm_natCast] at hxlow ⊢
  nlinarith [htot_card, hxlow, hb3, hexp_le, Nat.cast_nonneg (α := ℝ) x]

/-- For an odd prime `p`, the fraction of digits `r < p` with `p ≤ 2 * r` is `(p - 1) / (2 * p)`. -/
private lemma sum_exp_odd_prime_digits {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (t : ℝ) :
    (∑ r ∈ Finset.range p, Real.exp (-t * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ) =
      ((p : ℝ) + 1) / (2 * (p : ℝ)) + ((p : ℝ) - 1) / (2 * (p : ℝ)) * Real.exp (-t) := by
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd
    omega
  have hcnt : ((Finset.range p).filter fun r => p ≤ 2 * r).card = (p - 1) / 2 := by
    have heq : ((Finset.range p).filter fun r => p ≤ 2 * r) = Finset.Ico ((p + 1) / 2) p := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [heq, Nat.card_Ico]; omega
  have hcnt_not : ((Finset.range p).filter fun r => ¬ p ≤ 2 * r).card = (p + 1) / 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range p) (fun r => p ≤ 2 * r)
    rw [Finset.card_range, hcnt] at h
    omega
  have hsplit : ∑ r ∈ Finset.range p, Real.exp (-t * (if p ≤ 2 * r then 1 else 0)) =
      ∑ r ∈ (Finset.range p).filter (fun r => p ≤ 2 * r), Real.exp (-t) +
      ∑ r ∈ (Finset.range p).filter (fun r => ¬ p ≤ 2 * r), (1 : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range p) (fun r => p ≤ 2 * r)]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      simp [(Finset.mem_filter.mp hr).2]
    · refine Finset.sum_congr rfl fun r hr => ?_
      simp [(Finset.mem_filter.mp hr).2]
  rw [hsplit]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcnt, hcnt_not]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
    have : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hR : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hR
    linarith
  have h2 : (((p + 1) / 2 : ℕ) : ℝ) = ((p : ℝ) + 1) / 2 := by
    have : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hR : (2 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hR
    linarith
  rw [h1, h2]
  field_simp [hp0]
  ring

/-- Density 1 for the `3 < p < 2 log m` (`0.39`) condition in Lemma 1. -/
private lemma density_one_p_gt3 :
    ({m : ℕ | ∀ p : ℕ, p.Prime → 3 < p → (p : ℝ) < 2 * Real.log m →
        (0.39 : ℝ) ≤ (padicValNat p (centralBinom m) : ℝ) / (Real.log m / Real.log p)} :
      Set ℕ).HasDensity 1 := by
  classical
  apply hasDensity_one_of_Icc_compl_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Concrete Chernoff constant at `t = 0.02`, `θ = 0.395 * B`, `ρ ≥ 0.4`:
  -- `exp(0.02 * 0.395) * (0.6 + 0.4 * exp(-0.02)) ≤ 0.99999 < 1`.
  have hchernoff_const :
      Real.exp (0.02 * 0.395) * (0.6 + 0.4 * Real.exp (-0.02)) ≤ 0.99999 := by
    have h1 : Real.exp (0.02 : ℝ) ≥ 1 + 0.02 + 0.02 ^ 2 / 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.02) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at h
      norm_num at h ⊢
      linarith
    have hexp_neg : Real.exp (-0.02 : ℝ) ≤ 1 / 1.0202 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    have hexp_pos : Real.exp (0.02 * 0.395 : ℝ) ≤ 1 / (1 - 0.02 * 0.395) := by
      have h2 := Real.add_one_le_exp (-(0.02 * 0.395) : ℝ)
      rw [Real.exp_neg] at h2
      have h3 : 1 - 0.02 * 0.395 ≤ (Real.exp (0.02 * 0.395))⁻¹ := by linarith
      rw [one_div]
      simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 0.02 * 0.395) h3
    have hmul := mul_le_mul hexp_pos
      (show 0.6 + 0.4 * Real.exp (-0.02) ≤ 0.6 + 0.4 * (1 / 1.0202) by linarith)
      (by positivity) (by positivity)
    norm_num at hmul ⊢
    linarith
  -- `4 * log x * (0.99999) ^ (√(log x)) → 0` as `x → ∞`.
  have hdecay : Tendsto (fun x : ℕ =>
      4 * Real.log (x : ℝ) * (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊) atTop (𝓝 0) := by
    have hr_pos : 0 < -Real.log 0.99999 := by
      have : Real.log 0.99999 < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_sqrt_log_nat.const_mul_atTop hr_pos)
    have hlim' : Tendsto (fun x : ℕ =>
        (4 / (0.99999 * (-Real.log 0.99999) ^ 2)) *
          (((-Real.log 0.99999) * Real.sqrt (Real.log (x : ℝ))) ^ 2 *
            Real.exp (-((-Real.log 0.99999) * Real.sqrt (Real.log (x : ℝ)))))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        hlim.const_mul (4 / (0.99999 * (-Real.log 0.99999) ^ 2))
    refine squeeze_zero' ?_ ?_ hlim'
    · filter_upwards [tendsto_log_nat.eventually_ge_atTop 1] with x hx
      positivity
    · filter_upwards [tendsto_log_nat.eventually_ge_atTop 1] with x hx
      have hsq_sq : Real.sqrt (Real.log (x : ℝ)) ^ 2 = Real.log (x : ℝ) :=
        Real.sq_sqrt (by linarith)
      have hfl : Real.sqrt (Real.log (x : ℝ)) - 1 ≤
          (⌊Real.sqrt (Real.log (x : ℝ))⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.sqrt (Real.log (x : ℝ)))]
      have hpow : (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ ≤
          Real.exp (-((-Real.log 0.99999) * Real.sqrt (Real.log (x : ℝ)))) / 0.99999 := by
        rw [le_div_iff₀ (by norm_num)]
        have h1 : (0.99999 : ℝ) ^ (⌊Real.sqrt (Real.log (x : ℝ))⌋₊ + 1) ≤
            Real.exp (-((-Real.log 0.99999) * Real.sqrt (Real.log (x : ℝ)))) := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < 0.99999 ^ _), Real.log_pow]
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [hr_pos, hfl]
        rw [pow_succ] at h1
        exact h1
      have heq : (4 / (0.99999 * (-Real.log 0.99999) ^ 2)) *
          (((-Real.log 0.99999) * Real.sqrt (Real.log (x : ℝ))) ^ 2 *
            Real.exp (-((-Real.log 0.99999) * Real.sqrt (Real.log (x : ℝ))))) =
          4 * Real.log (x : ℝ) *
            (Real.exp (-((-Real.log 0.99999) * Real.sqrt (Real.log (x : ℝ)))) / 0.99999) := by
        rw [mul_pow, hsq_sq]
        field_simp [hr_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpow (by linarith)
  have hlog2log : ∀ᶠ x : ℕ in atTop,
      Real.log (2 * Real.log (x : ℝ)) ≤ (1 / 2) * Real.sqrt (Real.log (x : ℝ)) := by
    have h1 := (tendsto_log_nat.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually
      (eventually_log_div_sqrt_le (1 / (2 * Real.sqrt 2)) (by positivity))
    filter_upwards [h1, tendsto_log_nat.eventually_ge_atTop 1] with x hx hlog
    change Real.log (2 * Real.log (x : ℝ)) ≤
      (1 / (2 * Real.sqrt 2)) * Real.sqrt (2 * Real.log (x : ℝ)) at hx
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hx
    have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    have hsimp : (1 / (2 * Real.sqrt 2)) * (Real.sqrt 2 * Real.sqrt (Real.log (x : ℝ))) =
        (1 / 2) * Real.sqrt (Real.log (x : ℝ)) := by field_simp [hsq2]
    linarith
  filter_upwards [eventually_ge_atTop 10, tendsto_log_nat.eventually_ge_atTop 100,
    tendsto_sqrt_log_nat.eventually_ge_atTop 1000, hlog2log,
    hdecay.eventually_le_const hc] with x hx10 hlog100 hsqrt1000 h2log hdec
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  -- Union bound over all primes `3 < p < 2 * log x`.
  set Pset := (Finset.Icc 4 ⌊2 * Real.log (x : ℝ)⌋₊).filter Nat.Prime
  have hsub : ((Finset.Icc 1 x).filter fun m : ℕ =>
      ¬ ∀ p : ℕ, p.Prime → 3 < p → (p : ℝ) < 2 * Real.log (m : ℝ) →
          (0.39 : ℝ) ≤ (padicValNat p (centralBinom m) : ℝ) / (Real.log (m : ℝ) / Real.log p)) ⊆
      Pset.biUnion fun p =>
        (Finset.Icc 1 x).filter fun m : ℕ =>
          (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
            (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
          0.395 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ) := by
    intro m hm
    obtain ⟨hmI, hfail⟩ := Finset.mem_filter.mp hm
    push Not at hfail
    obtain ⟨p, hp, hp3, hp_lt, hv_lt⟩ := hfail
    rw [Finset.mem_biUnion]
    have hm_le_x : m ≤ x := (Finset.mem_Icc.mp hmI).2
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hmI).1
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le_x)
    have hp_lt_x : (p : ℝ) < 2 * Real.log (x : ℝ) := lt_of_lt_of_le hp_lt (by linarith)
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, Nat.le_floor hp_lt_x.le⟩, hp⟩
    · rw [Finset.mem_filter]
      refine ⟨hmI, ?_⟩
      set Bp := ⌊Real.log (x : ℝ) / Real.log (p : ℝ)⌋₊
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      have hlogp_le : Real.log (p : ℝ) ≤ (1 / 2) * Real.sqrt (Real.log (x : ℝ)) :=
        (Real.log_le_log (by positivity) hp_lt_x.le).trans h2log
      have hBp_ge : Real.sqrt (Real.log (x : ℝ)) ≤ (Bp : ℝ) := by
        have h1 : 2 * Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) / Real.log (p : ℝ) := by
          rw [le_div_iff₀ hlogp_pos]
          have hsq := Real.mul_self_sqrt hlog_pos.le
          nlinarith
        have h2 := Nat.lt_floor_add_one (Real.log (x : ℝ) / Real.log (p : ℝ))
        linarith
      have hlogm_pos : 0 < Real.log (m : ℝ) := by
        have : (0 : ℝ) < (p : ℝ) := by positivity
        linarith
      have hD_le : Real.log (m : ℝ) / Real.log (p : ℝ) ≤ (Bp : ℝ) + 1 := by
        have h1 : Real.log (m : ℝ) / Real.log (p : ℝ) ≤ Real.log (x : ℝ) / Real.log (p : ℝ) :=
          div_le_div_of_nonneg_right hlogm_le hlogp_pos.le
        linarith [Nat.lt_floor_add_one (Real.log (x : ℝ) / Real.log (p : ℝ))]
      have hdig_le : (∑ j ∈ Finset.range Bp,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
          (padicValNat p (centralBinom m) : ℝ) := by
        have h := digit_carry_le_padicValNat_centralBinom (p := p) (m := m) (B := Bp) hp
        have hR : ((∑ j ∈ Finset.range Bp, if p ≤ 2 * ((m / p ^ j) % p) then 1 else 0 : ℕ) : ℝ) ≤
            (padicValNat p (centralBinom m) : ℝ) := by exact_mod_cast h
        convert hR using 1
        simp
      have hv_lt' : (padicValNat p (centralBinom m) : ℝ) <
          0.39 * (Real.log (m : ℝ) / Real.log (p : ℝ)) :=
        (div_lt_iff₀ (by positivity)).mp hv_lt
      linarith
  have hcard_union :
      (((Finset.Icc 1 x).filter fun m : ℕ =>
        ¬ ∀ p : ℕ, p.Prime → 3 < p → (p : ℝ) < 2 * Real.log (m : ℝ) →
            (0.39 : ℝ) ≤ (padicValNat p (centralBinom m) : ℝ) /
              (Real.log (m : ℝ) / Real.log p)).card : ℝ) ≤
      ∑ p ∈ Pset, (((Finset.Icc 1 x).filter fun m : ℕ =>
        (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
        0.395 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ)).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hterm : ∀ p ∈ Pset,
      (((Finset.Icc 1 x).filter fun m =>
        (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
        0.395 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ)).card : ℝ) ≤
      2 * (x : ℝ) * (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ := by
    intro p hp_mem
    obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hp_mem
    rw [Finset.mem_Icc] at hpI
    have hp5 : 5 ≤ p := by
      have : p ≠ 4 := by intro h; rw [h] at hp; exact absurd hp (by decide)
      omega
    set Bp := ⌊Real.log (x : ℝ) / Real.log (p : ℝ)⌋₊
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hpB_le : p ^ Bp ≤ x := by
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have h1 : (p : ℝ) ^ Bp ≤ (x : ℝ) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ) ^ Bp), ← Real.exp_log hx_pos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow]
        exact (le_div_iff₀ hlogp_pos).mp (Nat.floor_le (by positivity))
      exact_mod_cast h1
    have hch := card_Icc_digit_sum_le_chernoff p Bp x hp.pos hpB_le
      (fun r => if p ≤ 2 * r then 1 else 0) (by norm_num : (0 : ℝ) ≤ 0.02) (0.395 * Bp)
    have hmgf_p :
        (∑ r ∈ Finset.range p, Real.exp (-0.02 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ) ≤
        0.6 + 0.4 * Real.exp (-0.02) := by
      rw [sum_exp_odd_prime_digits hp (by omega) 0.02]
      have hle_exp : Real.exp (-0.02 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hrho : (0.4 : ℝ) ≤ ((p : ℝ) - 1) / (2 * (p : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hsum1 : ((p : ℝ) + 1) / (2 * (p : ℝ)) + ((p : ℝ) - 1) / (2 * (p : ℝ)) = 1 := by
        field_simp [hp_pos.ne']; ring
      nlinarith
    have hBp_ge_fl : ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ ≤ Bp := by
      apply Nat.floor_mono
      have hp_le_2log : (p : ℝ) ≤ 2 * Real.log (x : ℝ) :=
        (Nat.cast_le.mpr hpI.2).trans (Nat.floor_le (by positivity))
      have hlogp_le : Real.log (p : ℝ) ≤ (1 / 2) * Real.sqrt (Real.log (x : ℝ)) :=
        (Real.log_le_log (by positivity) hp_le_2log).trans h2log
      rw [le_div_iff₀ hlogp_pos]
      have hsq := Real.mul_self_sqrt hlog_pos.le
      nlinarith
    have hpow_le : Real.exp (0.02 * (0.395 * (Bp : ℝ))) *
        ((∑ r ∈ Finset.range p, Real.exp (-0.02 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ)) ^ Bp ≤
        (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ := by
      calc
        _ = (Real.exp (0.02 * 0.395) *
              ((∑ r ∈ Finset.range p,
                Real.exp (-0.02 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ))) ^ Bp := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (Real.exp (0.02 * 0.395) * (0.6 + 0.4 * Real.exp (-0.02))) ^ Bp :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hmgf_p (Real.exp_pos _).le) Bp
        _ ≤ (0.99999 : ℝ) ^ Bp := pow_le_pow_left₀ (by positivity) hchernoff_const Bp
        _ ≤ (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hBp_ge_fl
    calc
      _ ≤ 2 * (x : ℝ) * (Real.exp (0.02 * (0.395 * (Bp : ℝ))) *
            ((∑ r ∈ Finset.range p,
              Real.exp (-0.02 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ)) ^ Bp) := by
        simpa [mul_assoc] using hch
      _ ≤ 2 * (x : ℝ) * (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hPcard : (Pset.card : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    have h1 : Pset.card ≤ ⌊2 * Real.log (x : ℝ)⌋₊ :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  simp only [Real.norm_natCast]
  calc
    _ ≤ ∑ _p ∈ Pset, (2 * (x : ℝ) * (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊) :=
      hcard_union.trans (Finset.sum_le_sum hterm)
    _ = (Pset.card : ℝ) * (2 * (x : ℝ) * (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊) := by
      simp
    _ ≤ (2 * Real.log (x : ℝ)) * (2 * (x : ℝ) * (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊) :=
      mul_le_mul_of_nonneg_right hPcard (by positivity)
    _ = (4 * Real.log (x : ℝ) * (0.99999 : ℝ) ^ ⌊Real.sqrt (Real.log (x : ℝ))⌋₊) * (x : ℝ) := by
      ring
    _ ≤ c * (x : ℝ) := mul_le_mul_of_nonneg_right hdec (Nat.cast_nonneg x)

end Helpers

@[expose] public section

/-- **Valuations of the middle binomial coefficient on a set of density one.** Write $v_p(n)$ for
the exponent of a prime $p$ in a positive integer $n$, and for $m \ge 2$ let
$\alpha_p(m) = v_p\bigl(\binom{2m}{m}\bigr) / (\log m / \log p)$. There is a set $S$ of natural
numbers of natural density $1$ such that: $\alpha_2(m) \to 1/2$ as $m \to \infty$ within $S$; for
every $\varepsilon > 0$, $\alpha_3(m) \ge 34/81 - \varepsilon$ for all sufficiently large
$m \in S$; and $\alpha_p(m) \ge 0.39$ for every $m \in S$ and every prime $p$ with
$3 < p < 2 \log m$.

Source: Carl Pomerance, *Remarks on the Middle Binomial Coefficient*, INTEGERS 26 (2026),
Article A47, Lemma 1 (`integers-2026-A47-lem-1`). -/
public theorem exists_density_one_padicValNat_centralBinom_bounds :
    ∃ S : Set ℕ, S.HasDensity 1 ∧
      Tendsto (fun m : ℕ => (padicValNat 2 (centralBinom m) : ℝ) / (Real.log m / Real.log 2))
        (atTop ⊓ 𝓟 S) (𝓝 (1 / 2)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop ⊓ 𝓟 S,
        (34 / 81 : ℝ) - ε ≤ (padicValNat 3 (centralBinom m) : ℝ) / (Real.log m / Real.log 3)) ∧
      ∀ m ∈ S, ∀ p : ℕ, p.Prime → 3 < p → (p : ℝ) < 2 * Real.log m →
        (0.39 : ℝ) ≤ (padicValNat p (centralBinom m) : ℝ) / (Real.log m / Real.log p) := by
  let S2 : Set ℕ := {m : ℕ | 2 ≤ m ∧
    |(padicValNat 2 (centralBinom m) : ℝ) / (Real.log m / Real.log 2) - 1 / 2| ≤
      1 / Real.sqrt (Real.sqrt (Real.log m))}
  let S3 : Set ℕ := {m : ℕ | 2 ≤ m ∧
    (34 / 81 : ℝ) - 1 / Real.sqrt (Real.sqrt (Real.log m)) ≤
      (padicValNat 3 (centralBinom m) : ℝ) / (Real.log m / Real.log 3)}
  let Sgt3 : Set ℕ := {m : ℕ | ∀ p : ℕ, p.Prime → 3 < p → (p : ℝ) < 2 * Real.log m →
    (0.39 : ℝ) ≤ (padicValNat p (centralBinom m) : ℝ) / (Real.log m / Real.log p)}
  refine ⟨(S2 ∩ S3) ∩ Sgt3,
    hasDensity_one_inter (hasDensity_one_inter density_one_p2 density_one_p3)
    density_one_p_gt3, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h4 : ∀ᶠ m : ℕ in atTop, 1 / Real.sqrt (Real.sqrt (Real.log m)) < ε := by
      filter_upwards [tendsto_fourth_root_log_nat.eventually_gt_atTop (1 / ε)] with m hm
      have hpos : 0 < Real.sqrt (Real.sqrt (Real.log m)) := lt_trans (by positivity) hm
      rw [div_lt_iff₀ hpos]
      have := (div_lt_iff₀ hε).mp hm
      linarith
    exact Filter.eventually_inf_principal.mpr (h4.mono fun m hm hmem => by
      rw [Real.dist_eq]; exact lt_of_le_of_lt hmem.1.1.2 hm)
  · intro ε hε
    have h4 : ∀ᶠ m : ℕ in atTop, 1 / Real.sqrt (Real.sqrt (Real.log m)) ≤ ε := by
      filter_upwards [tendsto_fourth_root_log_nat.eventually_ge_atTop (1 / ε)] with m hm
      have hpos : 0 < Real.sqrt (Real.sqrt (Real.log m)) := lt_of_lt_of_le (by positivity) hm
      rw [div_le_iff₀ hpos]
      have := (div_le_iff₀ hε).mp hm
      linarith
    exact Filter.eventually_inf_principal.mpr (h4.mono fun m hm hmem => by
      linarith [hmem.1.2.2])
  · intro m hm
    exact hm.2

/-- **Products of consecutive integers dividing the middle binomial coefficient.** Let $\eta$ be
a real number with $\eta < 1 / \log 4$. The set of natural numbers $m$ such that
$(m+k)!/m! = (m+1)(m+2) \cdots (m+k)$ divides $\binom{2m}{m}$ for every integer $k$ with
$1 \le k \le \eta \log m$ has natural density $1$.

The constant $1 / \log 4$ is the threshold imposed by the prime $2$.

Source: Carl Pomerance, *Remarks on the Middle Binomial Coefficient*, INTEGERS 26 (2026),
Article A47, Theorem 1 (`integers-2026-A47-thm-1`). -/
public theorem factorial_div_factorial_dvd_centralBinom_density_one (η : ℝ)
    (hη : η < 1 / Real.log 4) :
    ({m : ℕ | ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ η * Real.log m → (m + k)! / m ! ∣ centralBinom m} :
      Set ℕ).HasDensity 1 := by
  by_cases hη0 : η ≤ 0
  · refine hasDensity_one_of_eventually_subset Set.HasDensity.univ_nat_hasDensity_one ?_
    filter_upwards [eventually_ge_atTop 1] with m hm _ k hk1 hkη
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  push Not at hη0
  obtain ⟨S₁, hS₁_dens, hS₁_2, hS₁_3, hS₁_gt3⟩ := exists_density_one_padicValNat_centralBinom_bounds
  let S₂ : Set ℕ := {m : ℕ | ∀ k : ℕ, Real.log m / 2 < k → (k : ℝ) < Real.log m →
    ∀ p : ℕ, p.Prime → p ≤ 2 * k →
      (((Finset.Icc 1 k).sup fun i => padicValNat p (m + i) : ℕ) : ℝ) ≤
        3 * Real.log k / Real.log p}
  have hS₂_dens : S₂.HasDensity 1 := max_padicValNat_add_le_density_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog4_pos : 0 < Real.log 4 := by positivity
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- Key numerical gaps:
  have hgap2 : η * Real.log 2 < 1 / 2 := by
    rw [hlog4_eq] at hη
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hη
    linarith
  have hgap3 : η * Real.log 3 / 2 < 34 / 81 := by
    -- `log 3 / log 4 < 68 / 81`, i.e., `3 ^ 81 < 4 ^ 68`!
    have h34 : Real.log 3 / Real.log 4 < 68 / 81 := by
      rw [div_lt_iff₀ hlog4_pos]
      have hnat : (3 : ℝ) ^ 81 < (4 : ℝ) ^ 68 := by norm_num
      have hlog := Real.log_lt_log (by positivity) hnat
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have h1 : η * Real.log 3 < (1 / Real.log 4) * Real.log 3 :=
      mul_lt_mul_of_pos_right hη hlog3_pos
    rw [one_div_mul_eq_div] at h1
    linarith
  have hη_lt1 : η < 0.75 := by
    -- `1 / log 4 < 0.75`, i.e. `4 / 3 < log 4`, i.e. `exp (4 / 3) < 4`!
    have h4 : (4 / 3 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h1 : Real.exp (4 / 3 : ℝ) ^ 3 < 4 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
        have he10 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
          have h2 := Real.add_one_le_exp (-(1 / 20 : ℝ))
          rw [Real.exp_neg] at h2
          have h3 : (19 / 20 : ℝ) ≤ (Real.exp (1 / 20))⁻¹ := by linarith
          simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 19 / 20) h3
        have he : Real.exp 1 < 2.8 := by
          calc
            Real.exp 1 = (Real.exp (1 / 20 : ℝ)) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (20 / 19 : ℝ) ^ 20 := pow_le_pow_left₀ (Real.exp_pos _).le he10 20
            _ < 2.8 := by norm_num
        calc
          Real.exp 4 = Real.exp ((4 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ 4 := Real.exp_natCast_mul 4 1
          _ < (2.8 : ℝ) ^ 4 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          _ < 64 := by norm_num
      nlinarith [Real.exp_pos (4 / 3 : ℝ), sq_nonneg (Real.exp (4 / 3 : ℝ) - 4)]
    have : 1 / Real.log 4 < 0.75 := by
      rw [div_lt_iff₀ hlog4_pos]; linarith
    linarith
  have hlogp_bound : ∀ p : ℕ, 5 ≤ p → Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 0.45 := by
    intro p hp5
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hp1, Real.log_le_iff_le_exp (by positivity)]
    have hx_nn : 0 ≤ 0.45 * ((p : ℝ) - 1) := by positivity
    have hexp := Real.sum_le_exp_of_nonneg hx_nn 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hexp
    norm_num at hexp
    nlinarith [sq_nonneg ((p : ℝ) - 5)]
  -- Choose margins `δ2, δ3 > 0`.
  set δ2 : ℝ := (1 / 2 - η * Real.log 2) / 2
  have hδ2 : 0 < δ2 := by positivity
  set δ3 : ℝ := (34 / 81 - η * Real.log 3 / 2) / 2
  have hδ3 : 0 < δ3 := by positivity
  have h2_ev : ∀ᶠ m in atTop ⊓ 𝓟 S₁,
      1 / 2 - δ2 ≤ (padicValNat 2 (centralBinom m) : ℝ) / (Real.log m / Real.log 2) := by
    have h := Metric.tendsto_nhds.mp hS₁_2 δ2 hδ2
    filter_upwards [h] with m hm
    rw [Real.dist_eq] at hm
    linarith [(abs_lt.mp hm).1]
  have h3_ev : ∀ᶠ m in atTop ⊓ 𝓟 S₁,
      34 / 81 - δ3 ≤ (padicValNat 3 (centralBinom m) : ℝ) / (Real.log m / Real.log 3) :=
    hS₁_3 δ3 hδ3
  have hloglog_small : ∀ᶠ m : ℕ in atTop,
      3 * Real.log (Real.log (m : ℝ)) ≤ min δ2 (min δ3 0.05) * Real.log (m : ℝ) := by
    have hmin_pos : 0 < min δ2 (min δ3 0.05) := lt_min hδ2 (lt_min hδ3 (by norm_num))
    have h1 :
        Tendsto (fun m : ℕ => Real.log (Real.log (m : ℝ)) / Real.log (m : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa only [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      exact h.comp tendsto_log_nat
    filter_upwards [tendsto_log_nat.eventually_ge_atTop 2,
      h1.eventually_le_const (show (0 : ℝ) < min δ2 (min δ3 0.05) / 3 by positivity)]
      with m hlog hle
    have := (div_le_iff₀ (by linarith : 0 < Real.log (m : ℝ))).mp hle
    linarith
  refine hasDensity_one_of_eventually_subset (hasDensity_one_inter hS₁_dens hS₂_dens) ?_
  rw [Filter.eventually_inf_principal] at h2_ev h3_ev
  filter_upwards [eventually_ge_atTop 10, tendsto_log_nat.eventually_ge_atTop 20,
    h2_ev, h3_ev, hloglog_small] with m hm10 hlog20 hm2 hm3 hll ⟨hmS₁, hmS₂⟩
  intro k hk1 hkη
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hnum_ne : (m + k)! / m ! ≠ 0 := by
    rw [← Nat.ascFactorial_eq_div, Nat.ascFactorial_eq_factorial_mul_choose]
    exact mul_ne_zero (Nat.factorial_ne_zero k) (Nat.choose_ne_zero (Nat.le_add_left k m))
  apply dvd_of_padicValNat_le hnum_ne (Nat.centralBinom_ne_zero m)
  intro p hp
  by_cases hpk : 2 * k < p
  · -- Case `p > 2 * k`: deterministic Kummer bound!
    have h1 := padicValNat_factorial_div_factorial_le m k p hp
    have hfac0 : padicValNat p k ! = 0 := by
      rw [padicValNat_def]
      apply multiplicity_eq_zero_of_not_dvd
      rw [Nat.Prime.dvd_factorial hp]
      omega
    rw [hfac0, zero_add] at h1
    refine h1.trans (Finset.sup_le fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    exact padicValNat_add_le_padicValNat_centralBinom_of_two_mul_lt hp hi.1 hi.2 hpk
  · -- Case `p ≤ 2 * k`: use Lemma 3 + Lemma 2 (at `k₀ = ⌊0.8 * log m⌋₊`) + Lemma 1!
    push Not at hpk
    set k₀ : ℕ := ⌊0.8 * Real.log (m : ℝ)⌋₊
    have hk₀_gt : Real.log (m : ℝ) / 2 < (k₀ : ℝ) := by
      have hfl := Nat.lt_floor_add_one (0.8 * Real.log (m : ℝ))
      change 0.8 * Real.log (m : ℝ) < (k₀ : ℝ) + 1 at hfl
      linarith
    have hk₀_lt : (k₀ : ℝ) < Real.log (m : ℝ) := by
      have hfl : (k₀ : ℝ) ≤ 0.8 * Real.log (m : ℝ) :=
        Nat.floor_le (by positivity : 0 ≤ 0.8 * Real.log (m : ℝ))
      linarith
    have hk_le_k₀ : k ≤ k₀ := Nat.le_floor (by nlinarith)
    have hp_le_2k₀ : p ≤ 2 * k₀ := by omega
    have hsup_le : (((Finset.Icc 1 k).sup fun i => padicValNat p (m + i) : ℕ) : ℝ) ≤
        3 * Real.log (Real.log (m : ℝ)) / Real.log (p : ℝ) := by
      have hmono : ((Finset.Icc 1 k).sup fun i => padicValNat p (m + i)) ≤
          ((Finset.Icc 1 k₀).sup fun i => padicValNat p (m + i)) :=
        Finset.sup_mono (Finset.Icc_subset_Icc_right hk_le_k₀)
      have hS2_bound := hmS₂ k₀ hk₀_gt hk₀_lt p hp hp_le_2k₀
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      have hlogk₀_le : Real.log (k₀ : ℝ) ≤ Real.log (Real.log (m : ℝ)) :=
        Real.log_le_log (by linarith) hk₀_lt.le
      have h1 : (((Finset.Icc 1 k).sup fun i => padicValNat p (m + i) : ℕ) : ℝ) ≤
          3 * Real.log (k₀ : ℝ) / Real.log (p : ℝ) :=
        (Nat.cast_le.mpr hmono).trans hS2_bound
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hlogp_pos.le)
    have hlem3 : (padicValNat p ((m + k)! / m !) : ℝ) ≤
        (k : ℝ) / ((p : ℝ) - 1) + 3 * Real.log (Real.log (m : ℝ)) / Real.log (p : ℝ) := by
      have h1 : (padicValNat p ((m + k)! / m !) : ℝ) ≤
          (padicValNat p k ! : ℝ) +
            (((Finset.Icc 1 k).sup fun i => padicValNat p (m + i) : ℕ) : ℝ) := by
        exact_mod_cast padicValNat_factorial_div_factorial_le m k p hp
      linarith [padicValNat_factorial_le_div (k := k) hp, hsup_le]
    -- Split into `p = 2`, `p = 3`, `p ≥ 5`.
    have hgoalR : (padicValNat p ((m + k)! / m !) : ℝ) ≤
        (padicValNat p (centralBinom m) : ℝ) := by
      by_cases hp2 : p = 2
      · subst hp2
        have hv2 := (le_div_iff₀ (by positivity : 0 < Real.log (m : ℝ) / Real.log 2)).mp (hm2 hmS₁)
        have hll2 : 3 * Real.log (Real.log (m : ℝ)) ≤ δ2 * Real.log (m : ℝ) :=
          hll.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogm_pos.le)
        have hdiv2 : 3 * Real.log (Real.log (m : ℝ)) / Real.log 2 ≤
            δ2 * (Real.log (m : ℝ) / Real.log 2) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hll2 hlog2_pos.le
        have hterm1 : (k : ℝ) / ((2 : ℝ) - 1) ≤
            (η * Real.log 2) * (Real.log (m : ℝ) / Real.log 2) := by
          have : (η * Real.log 2) * (Real.log (m : ℝ) / Real.log 2) = η * Real.log (m : ℝ) := by
            field_simp [hlog2_pos.ne']
          rw [this]
          linarith
        have hcomb : (η * Real.log 2 + δ2) * (Real.log (m : ℝ) / Real.log 2) ≤
            (1 / 2 - δ2) * (Real.log (m : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_right (by dsimp [δ2]; linarith) (by positivity)
        linarith
      · by_cases hp3 : p = 3
        · subst hp3
          have hv3 :=
            (le_div_iff₀ (by positivity : 0 < Real.log (m : ℝ) / Real.log 3)).mp (hm3 hmS₁)
          have hll3 : 3 * Real.log (Real.log (m : ℝ)) ≤ δ3 * Real.log (m : ℝ) :=
            hll.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
              hlogm_pos.le)
          have hdiv3 : 3 * Real.log (Real.log (m : ℝ)) / Real.log 3 ≤
              δ3 * (Real.log (m : ℝ) / Real.log 3) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hll3 hlog3_pos.le
          have hterm1 : (k : ℝ) / ((3 : ℝ) - 1) ≤
              (η * Real.log 3 / 2) * (Real.log (m : ℝ) / Real.log 3) := by
            have : (η * Real.log 3 / 2) * (Real.log (m : ℝ) / Real.log 3) =
                η * Real.log (m : ℝ) / 2 := by field_simp [hlog3_pos.ne']
            rw [this]
            linarith
          have hcomb : (η * Real.log 3 / 2 + δ3) * (Real.log (m : ℝ) / Real.log 3) ≤
              (34 / 81 - δ3) * (Real.log (m : ℝ) / Real.log 3) :=
            mul_le_mul_of_nonneg_right (by dsimp [δ3]; linarith) (by positivity)
          linarith
        · have hp5 : 5 ≤ p := by
            have := hp.two_le
            have : p ≠ 4 := by intro h; rw [h] at hp; exact absurd hp (by decide)
            omega
          have hp_lt_2log : (p : ℝ) < 2 * Real.log (m : ℝ) := by
            have : (p : ℝ) ≤ 2 * (k₀ : ℝ) := by exact_mod_cast hp_le_2k₀
            linarith
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
          have hvp := (le_div_iff₀ (by positivity : 0 < Real.log (m : ℝ) / Real.log (p : ℝ))).mp
            (hS₁_gt3 m hmS₁ p hp (by omega) hp_lt_2log)
          have hll5 : 3 * Real.log (Real.log (m : ℝ)) ≤ 0.05 * Real.log (m : ℝ) :=
            hll.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
              hlogm_pos.le)
          have hdiv5 : 3 * Real.log (Real.log (m : ℝ)) / Real.log (p : ℝ) ≤
              0.05 * (Real.log (m : ℝ) / Real.log (p : ℝ)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hll5 hlogp_pos.le
          have hterm1 : (k : ℝ) / ((p : ℝ) - 1) ≤
              0.34 * (Real.log (m : ℝ) / Real.log (p : ℝ)) := by
            have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            have h1 : (k : ℝ) / ((p : ℝ) - 1) ≤ (η * Real.log (m : ℝ)) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right hkη hp1.le
            have h2 : (η * Real.log (m : ℝ)) / ((p : ℝ) - 1) =
                (η * (Real.log (p : ℝ) / ((p : ℝ) - 1))) *
                  (Real.log (m : ℝ) / Real.log (p : ℝ)) := by
              field_simp [hlogp_pos.ne', hp1.ne']
            rw [h2] at h1
            have h3 : η * (Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤ 0.34 := by
              have hb := hlogp_bound p hp5
              nlinarith [hη0, hη_lt1]
            exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
          linarith
    exact_mod_cast hgoalR

/-- Pointwise reduction for `card_padicValNat_centralBinom_le_isLittleO`: if `p ≤ 2 K` has
`v_p(centralBinom m) ≤ D_p / log D_p`, then the first `B_p` base-`p` carry indicators sum to at
most `0.002 * B_p`. -/
private lemma card_padicValNat_centralBinom_le_pointwise {x m p : ℕ}
    (hlog100 : (100 : ℝ) ≤ Real.log (x : ℝ))
    (hsqrt10000 : (10000 : ℝ) ≤ Real.sqrt (Real.log (x : ℝ)))
    (hD1000 : (1000 : ℝ) ≤ Real.log (1 + (⌊Real.sqrt (Real.log (x : ℝ))⌋₊ : ℝ)))
    (hp : p.Prime)
    (hpK : p ≤ 2 * ⌊Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ)))⌋₊)
    (hv_le : (padicValNat p (centralBinom m) : ℝ) ≤
      ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
        Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ)) :
    (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
      (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
      0.002 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ) := by
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  have hsq_sq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) =
      Real.log (x : ℝ) := Real.mul_self_sqrt hlog_pos.le
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  set Bp := ⌊Real.log (x : ℝ) / Real.log (p : ℝ)⌋₊
  set Dp := 1 + Bp
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hp_le_exp : (p : ℝ) ≤ 2 * Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ))) := by
    have h1 : (p : ℝ) ≤ 2 * (⌊Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ)))⌋₊ : ℝ) := by
      exact_mod_cast hpK
    have h2 : (⌊Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ)))⌋₊ : ℝ) ≤
        Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ))) :=
      Nat.floor_le (Real.exp_pos _).le
    linarith
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log 2 + 0.8 * Real.sqrt (Real.log (x : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hp_le_exp
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    exact h1
  have hlog2_lt1 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hBp_ge_sq : Real.sqrt (Real.log (x : ℝ)) ≤ (Bp : ℝ) := by
    have h1 : 1.24 * Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) / Real.log (p : ℝ) := by
      rw [le_div_iff₀ hlogp_pos]
      nlinarith [hlogp_le, hlog2_lt1, hsq_sq, hsqrt10000]
    linarith [Nat.lt_floor_add_one (Real.log (x : ℝ) / Real.log (p : ℝ))]
  have hlogDp_ge : (1000 : ℝ) ≤ Real.log (Dp : ℝ) := by
    have h1 : 1 + (⌊Real.sqrt (Real.log (x : ℝ))⌋₊ : ℝ) ≤ (Dp : ℝ) := by
      have hfl : ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ ≤ Bp :=
        Nat.floor_le_of_le (by exact_mod_cast hBp_ge_sq)
      dsimp [Dp]; push_cast
      exact_mod_cast (by omega : 1 + ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ ≤ 1 + Bp)
    exact hD1000.trans (Real.log_le_log (by positivity) h1)
  have hDp_div_le : (Dp : ℝ) / Real.log (Dp : ℝ) ≤ 0.002 * (Bp : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have hDp_eq : (Dp : ℝ) = 1 + (Bp : ℝ) := by dsimp [Dp]; push_cast; ring
    nlinarith [hBp_ge_sq, hsqrt10000, hlogDp_ge]
  have hdig_le : (∑ j ∈ Finset.range Bp,
      (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
      (padicValNat p (centralBinom m) : ℝ) := by
    have h := digit_carry_le_padicValNat_centralBinom (p := p) (m := m) (B := Bp) hp
    have hR : ((∑ j ∈ Finset.range Bp, if p ≤ 2 * ((m / p ^ j) % p) then 1 else 0 : ℕ) : ℝ) ≤
        (padicValNat p (centralBinom m) : ℝ) := by exact_mod_cast h
    convert hR using 1; simp
  linarith

open scoped Classical in
/-- **Small valuations of the middle binomial coefficient are rare.** For a natural number $x$
let $K = \lfloor \exp(0.8 \sqrt{\log x}) \rfloor$ and, for a prime $p$, let
$D_p = 1 + \lfloor \log x / \log p \rfloor$. Write $v_p(n)$ for the exponent of $p$ in a
positive integer $n$. Then the number of integers $m$ with $1 \le m \le x$ for which some prime
$p \le 2K$ satisfies $v_p\bigl(\binom{2m}{m}\bigr) \le D_p / \log D_p$ is $o(x)$ as $x \to \infty$.

For large $x$ every prime $p \le 2K$ is at most $x$, so $D_p \ge 2$ and $\log D_p > 0$.

Source: Carl Pomerance, *Remarks on the Middle Binomial Coefficient*, INTEGERS 26 (2026),
Article A47, Lemma 4 (`integers-2026-A47-lem-4`). -/
public theorem card_padicValNat_centralBinom_le_isLittleO :
    (fun x : ℕ => ((((Finset.Icc 1 x).filter fun m => ∃ p : ℕ, p.Prime ∧
        p ≤ 2 * ⌊Real.exp (0.8 * Real.sqrt (Real.log x))⌋₊ ∧
          (padicValNat p (centralBinom m) : ℝ) ≤
            ((1 + ⌊Real.log x / Real.log p⌋₊ : ℕ) : ℝ) /
              Real.log ((1 + ⌊Real.log x / Real.log p⌋₊ : ℕ) : ℝ)).card : ℕ) : ℝ))
      =o[atTop] fun x : ℕ => (x : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Two regimes of primes `p ≤ 2 K`:
  -- (A) Small primes `p ≤ 100`: `B_p ≥ log x / 5`, Chernoff at `t = 1` gives
  --     `≤ 200 * x * (11/12)^{B_p}`.
  -- (B) Large primes `100 < p ≤ 2 K`: `1 - ρ_p ≤ 0.505`, Chernoff at `t = 7` gives
  --     `exp(7 * 0.002) * (0.505 + 0.5 * exp(-7)) ≤ 0.515`, and `-log 0.515 > 0.66`,
  --     while `B_p ≥ 1.24 * √(log x)`, so `0.66 * 1.24 = 0.8184 > 0.8` beats `2K`!
  have hsmall_const : Real.exp (1 * 0.05) * (2 / 3 + 1 / 3 * Real.exp (-1)) ≤ 11 / 12 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hexp_neg : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he1
    have hexp_pos : Real.exp (0.05 : ℝ) ≤ 1 / 0.95 := by
      have h := Real.add_one_le_exp (-0.05 : ℝ)
      rw [Real.exp_neg] at h
      have h1 : (0.95 : ℝ) ≤ (Real.exp 0.05)⁻¹ := by linarith
      rw [one_div]
      simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 0.95) h1
    have hmul := mul_le_mul hexp_pos
      (by linarith : 2 / 3 + 1 / 3 * Real.exp (-1) ≤ 2 / 3 + 1 / 3 * (1 / 2))
      (by positivity) (by positivity)
    norm_num at hmul ⊢
    linarith
  have hlarge_const : Real.exp (7 * 0.002) * (0.505 + 0.5 * Real.exp (-7)) ≤ 0.515 := by
    have he7 : (1000 : ℝ) ≤ Real.exp 7 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial] at this
        norm_num at this; linarith
      calc
        (1000 : ℝ) ≤ (2.7 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h1 7
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_neg : Real.exp (-7 : ℝ) ≤ 1 / 1000 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he7
    have hexp_pos : Real.exp (7 * 0.002 : ℝ) ≤ 1 / (1 - 0.014) := by
      have h := Real.add_one_le_exp (-0.014 : ℝ)
      rw [Real.exp_neg] at h
      have h1 : (1 - 0.014 : ℝ) ≤ (Real.exp (7 * 0.002))⁻¹ := by norm_num at h ⊢; linarith
      rw [one_div]
      simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 0.014) h1
    have hmul := mul_le_mul hexp_pos
      (by linarith : 0.505 + 0.5 * Real.exp (-7) ≤ 0.505 + 0.5 * (1 / 1000))
      (by positivity) (by positivity)
    norm_num at hmul ⊢
    linarith
  have hlog515 : (0.66 : ℝ) < -Real.log 0.515 := by
    have h : Real.log 0.515 < -0.66 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 : Real.exp 0.66 < 1 / 0.515 := by
        have hstep : Real.exp (0.01 : ℝ) ≤ 1 / 0.99 := by
          have h2 := Real.add_one_le_exp (-0.01 : ℝ)
          rw [Real.exp_neg] at h2
          have h3 : (0.99 : ℝ) ≤ (Real.exp 0.01)⁻¹ := by linarith
          rw [one_div]
          simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 0.99) h3
        calc
          Real.exp 0.66 = (Real.exp 0.01) ^ 66 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (1 / 0.99 : ℝ) ^ 66 := pow_le_pow_left₀ (Real.exp_pos _).le hstep 66
          _ < 1 / 0.515 := by norm_num
      have hpos : 0 < Real.exp 0.66 := Real.exp_pos _
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ hpos]
      have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 0.515)).mp h1
      linarith
    linarith
  have hsmall_decay : Tendsto (fun x : ℕ =>
      200 * (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 11 / 12)
      (by norm_num : (11 / 12 : ℝ) < 1)).comp
      (tendsto_nat_floor_atTop.comp (tendsto_log_nat.atTop_div_const (by norm_num : (0 : ℝ) < 5)))
    simpa using h1.const_mul (200 : ℝ)
  have hlarge_decay : Tendsto (fun x : ℕ =>
      4 * Real.exp (-0.01 * Real.sqrt (Real.log (x : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℕ => -0.01 * Real.sqrt (Real.log (x : ℝ))) atTop atBot := by
      have h2 := tendsto_neg_atTop_atBot.comp
        (tendsto_sqrt_log_nat.const_mul_atTop (by norm_num : (0 : ℝ) < 0.01))
      exact h2.congr fun x => by dsimp only [Function.comp_apply]; ring
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 : ℝ)
  have hD_large : ∀ᶠ x : ℕ in atTop,
      Real.log (1 + ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ : ℝ) ≥ 1000 := by
    have h1 : Tendsto (fun x : ℕ => Real.log (1 + ⌊Real.sqrt (Real.log (x : ℝ))⌋₊ : ℝ))
        atTop atTop :=
      Real.tendsto_log_atTop.comp (by
        have hfl := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp
          (tendsto_nat_floor_atTop.comp tendsto_sqrt_log_nat)
        exact Filter.tendsto_atTop.mpr fun b => by
          filter_upwards [hfl.eventually_ge_atTop b] with x hx
          change b ≤ (⌊Real.sqrt (Real.log (x : ℝ))⌋₊ : ℝ) at hx
          linarith)
    exact h1.eventually_ge_atTop 1000
  filter_upwards [eventually_ge_atTop 100, tendsto_log_nat.eventually_ge_atTop 100,
    tendsto_sqrt_log_nat.eventually_ge_atTop 10000, hD_large,
    hsmall_decay.eventually_le_const (show (0 : ℝ) < c / 2 by positivity),
    hlarge_decay.eventually_le_const (show (0 : ℝ) < c / 2 by positivity)]
    with x hx100 hlog100 hsqrt10000 hD1000 hsm_le hlg_le
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  have hsq_sq : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ)) =
      Real.log (x : ℝ) := Real.mul_self_sqrt hlog_pos.le
  set K : ℕ := ⌊Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ)))⌋₊
  set Psmall := (Finset.Icc 2 100).filter Nat.Prime
  set Plarge := (Finset.Icc 101 (2 * K)).filter Nat.Prime
  have hsub : ((Finset.Icc 1 x).filter fun m => ∃ p : ℕ, p.Prime ∧ p ≤ 2 * K ∧
      (padicValNat p (centralBinom m) : ℝ) ≤
        ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
          Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ)) ⊆
      (Psmall.biUnion fun p =>
        (Finset.Icc 1 x).filter fun m =>
          (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
            (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
          0.05 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ)) ∪
      (Plarge.biUnion fun p =>
        (Finset.Icc 1 x).filter fun m =>
          (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
            (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
          0.002 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ)) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
      Psmall, Plarge] at hm ⊢
    obtain ⟨hmI, p, hp, hpK, hv_le⟩ := hm
    have hdig := card_padicValNat_centralBinom_le_pointwise hlog100 hsqrt10000 hD1000 hp hpK hv_le
    by_cases hp100 : p ≤ 100
    · exact Or.inl ⟨p, ⟨⟨hp.two_le, hp100⟩, hp⟩, hmI, by
        have hnn : (0 : ℝ) ≤ (⌊Real.log (x : ℝ) / Real.log (p : ℝ)⌋₊ : ℝ) := by positivity
        linarith⟩
    · exact Or.inr ⟨p, ⟨⟨by omega, hpK⟩, hp⟩, hmI, hdig⟩
  -- Bound the small-prime union:
  have hsmall_term : ∀ p ∈ Psmall,
      (((Finset.Icc 1 x).filter fun m =>
        (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
        0.05 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ)).card : ℝ) ≤
      2 * (x : ℝ) * (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊ := by
    intro p hp_mem
    obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hp_mem
    rw [Finset.mem_Icc] at hpI
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    set Bp := ⌊Real.log (x : ℝ) / Real.log (p : ℝ)⌋₊
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hpB_le : p ^ Bp ≤ x := by
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have h1 : (p : ℝ) ^ Bp ≤ (x : ℝ) := by
        rw [← Real.exp_log (pow_pos hp_pos Bp), ← Real.exp_log hx_pos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow]
        exact (le_div_iff₀ hlogp_pos).mp (Nat.floor_le (by positivity))
      exact_mod_cast h1
    have hch := card_Icc_digit_sum_le_chernoff p Bp x hp.pos hpB_le
      (fun r => if p ≤ 2 * r then 1 else 0) (by norm_num : (0 : ℝ) ≤ 1) (0.05 * Bp)
    have hmgf : (∑ r ∈ Finset.range p, Real.exp (-1 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ) ≤
        2 / 3 + 1 / 3 * Real.exp (-1) := by
      by_cases hp2 : p = 2
      · subst hp2
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        norm_num
        linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
      · rw [sum_exp_odd_prime_digits hp (by have := hp.two_le; omega) 1]
        have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
        have hle1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have hrho : (1 / 3 : ℝ) ≤ ((p : ℝ) - 1) / (2 * (p : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hsum1 : ((p : ℝ) + 1) / (2 * (p : ℝ)) + ((p : ℝ) - 1) / (2 * (p : ℝ)) = 1 := by
          field_simp [hp_pos.ne']; ring
        nlinarith
    have hBp_ge : ⌊Real.log (x : ℝ) / 5⌋₊ ≤ Bp := by
      apply Nat.floor_mono
      have hlogp_lt5 : Real.log (p : ℝ) ≤ 5 := by
        have h1 : (p : ℝ) ≤ 100 := by exact_mod_cast hpI.2
        have h2 : (100 : ℝ) ≤ Real.exp 5 := by
          have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              Nat.factorial] at this
            norm_num at this; linarith
          calc
            (100 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_log hp_pos (h1.trans h2)).trans (by rw [Real.log_exp])
      exact div_le_div_of_nonneg_left hlog_pos.le hlogp_pos hlogp_lt5
    have hsum_nn :
        0 ≤ (∑ r ∈ Finset.range p, Real.exp (-1 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hp_pos.le
    have hpow : Real.exp (1 * (0.05 * (Bp : ℝ))) *
        ((∑ r ∈ Finset.range p, Real.exp (-1 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ)) ^ Bp ≤
        (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊ := by
      calc
        _ = (Real.exp (1 * 0.05) *
              ((∑ r ∈ Finset.range p,
                Real.exp (-1 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ))) ^ Bp := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (Real.exp (1 * 0.05) * (2 / 3 + 1 / 3 * Real.exp (-1))) ^ Bp :=
            pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hsum_nn)
              (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le) Bp
        _ ≤ (11 / 12 : ℝ) ^ Bp := pow_le_pow_left₀ (by positivity) hsmall_const Bp
        _ ≤ (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊ :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hBp_ge
    calc
      _ ≤ 2 * (x : ℝ) * (Real.exp (1 * (0.05 * (Bp : ℝ))) *
            ((∑ r ∈ Finset.range p,
              Real.exp (-1 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ)) ^ Bp) := by
        simpa [mul_assoc] using hch
      _ ≤ 2 * (x : ℝ) * (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  -- Bound the large-prime union:
  have hlarge_term : ∀ p ∈ Plarge,
      (((Finset.Icc 1 x).filter fun m =>
        (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
        0.002 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ)).card : ℝ) ≤
      2 * (x : ℝ) * Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ))) := by
    intro p hp_mem
    obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hp_mem
    rw [Finset.mem_Icc] at hpI
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    set Bp := ⌊Real.log (x : ℝ) / Real.log (p : ℝ)⌋₊
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hpB_le : p ^ Bp ≤ x := by
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have h1 : (p : ℝ) ^ Bp ≤ (x : ℝ) := by
        rw [← Real.exp_log (pow_pos hp_pos Bp), ← Real.exp_log hx_pos]
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow]
        exact (le_div_iff₀ hlogp_pos).mp (Nat.floor_le (by positivity))
      exact_mod_cast h1
    have hch := card_Icc_digit_sum_le_chernoff p Bp x hp.pos hpB_le
      (fun r => if p ≤ 2 * r then 1 else 0) (by norm_num : (0 : ℝ) ≤ 7) (0.002 * Bp)
    have hmgf : (∑ r ∈ Finset.range p, Real.exp (-7 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ) ≤
        0.505 + 0.5 * Real.exp (-7) := by
      rw [sum_exp_odd_prime_digits hp (by omega) 7]
      have hp101R : (101 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpI.1
      have h1 : ((p : ℝ) + 1) / (2 * (p : ℝ)) ≤ 0.505 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : ((p : ℝ) - 1) / (2 * (p : ℝ)) ≤ 0.5 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith [Real.exp_pos (-7 : ℝ)]
    have hp_le_exp : (p : ℝ) ≤ 2 * Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ))) := by
      have h1 : (p : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hpI.2
      have h2 : (K : ℝ) ≤ Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ))) :=
        Nat.floor_le (Real.exp_pos _).le
      linarith
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log 2 + 0.8 * Real.sqrt (Real.log (x : ℝ)) := by
      have h1 := Real.log_le_log hp_pos hp_le_exp
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      exact h1
    have hlog2_lt1 : Real.log 2 < 1 := by
      linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
    have hBp_ge : 1.23 * Real.sqrt (Real.log (x : ℝ)) ≤ (Bp : ℝ) := by
      have h1 : 1.24 * Real.sqrt (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) / Real.log (p : ℝ) := by
        rw [le_div_iff₀ hlogp_pos]
        nlinarith [hlogp_le, hlog2_lt1, hsq_sq, hsqrt10000]
      linarith [Nat.lt_floor_add_one (Real.log (x : ℝ) / Real.log (p : ℝ))]
    have hsum_nn :
        0 ≤ (∑ r ∈ Finset.range p, Real.exp (-7 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hp_pos.le
    have hpow : Real.exp (7 * (0.002 * (Bp : ℝ))) *
        ((∑ r ∈ Finset.range p, Real.exp (-7 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ)) ^ Bp ≤
        Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ))) := by
      calc
        _ = (Real.exp (7 * 0.002) *
              ((∑ r ∈ Finset.range p,
                Real.exp (-7 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ))) ^ Bp := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (Real.exp (7 * 0.002) * (0.505 + 0.5 * Real.exp (-7))) ^ Bp :=
            pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hsum_nn)
              (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le) Bp
        _ ≤ (0.515 : ℝ) ^ Bp := pow_le_pow_left₀ (by positivity) hlarge_const Bp
        _ = Real.exp ((Bp : ℝ) * Real.log 0.515) := by
            rw [← Real.exp_log (by positivity : (0 : ℝ) < 0.515 ^ Bp), Real.log_pow]
        _ ≤ Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ))) := by
            apply Real.exp_le_exp.mpr
            nlinarith [hlog515, hBp_ge]
    calc
      _ ≤ 2 * (x : ℝ) * (Real.exp (7 * (0.002 * (Bp : ℝ))) *
            ((∑ r ∈ Finset.range p,
              Real.exp (-7 * (if p ≤ 2 * r then 1 else 0))) / (p : ℝ)) ^ Bp) := by
        simpa [mul_assoc] using hch
      _ ≤ 2 * (x : ℝ) * Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  have hcard_tot : (((Finset.Icc 1 x).filter fun m => ∃ p : ℕ, p.Prime ∧ p ≤ 2 * K ∧
      (padicValNat p (centralBinom m) : ℝ) ≤
        ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
          Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ)).card : ℝ) ≤
      (Psmall.card : ℝ) * (2 * (x : ℝ) * (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊) +
      (Plarge.card : ℝ) * (2 * (x : ℝ) * Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ)))) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := Psmall) (t := fun p =>
      (Finset.Icc 1 x).filter fun m =>
        (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
        0.05 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ))
    have h3 := Finset.card_biUnion_le (s := Plarge) (t := fun p =>
      (Finset.Icc 1 x).filter fun m =>
        (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
        0.002 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ))
    have h4 := Nat.cast_le (α := ℝ).mpr (h1.trans (Nat.add_le_add h2 h3))
    have h5 : (∑ p ∈ Psmall, (((Finset.Icc 1 x).filter fun m =>
        (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
        0.05 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ)).card : ℝ)) ≤
        (Psmall.card : ℝ) * (2 * (x : ℝ) * (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊) := by
      simpa using Finset.sum_le_sum hsmall_term
    have h6 : (∑ p ∈ Plarge, (((Finset.Icc 1 x).filter fun m =>
        (∑ j ∈ Finset.range ⌊Real.log (x : ℝ) / Real.log p⌋₊,
          (if p ≤ 2 * ((m / p ^ j) % p) then (1 : ℝ) else 0)) ≤
        0.002 * (⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℝ)).card : ℝ)) ≤
        (Plarge.card : ℝ) * (2 * (x : ℝ) * Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ)))) := by
      simpa using Finset.sum_le_sum hlarge_term
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at h4
    linarith
  have hPsm : (Psmall.card : ℝ) ≤ 100 := by
    have : Psmall.card ≤ 100 := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hPlg : (Plarge.card : ℝ) ≤ 2 * Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ))) := by
    have h1 : Plarge.card ≤ 2 * K := (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (K : ℝ) ≤ Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ))) :=
      Nat.floor_le (Real.exp_pos _).le
    have h1R : (Plarge.card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast h1
    linarith
  have hprod_lg :
      (Plarge.card : ℝ) * (2 * (x : ℝ) * Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ)))) ≤
      4 * Real.exp (-0.01 * Real.sqrt (Real.log (x : ℝ))) * (x : ℝ) := by
    calc
      _ ≤ (2 * Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ)))) *
            (2 * (x : ℝ) * Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ)))) :=
        mul_le_mul_of_nonneg_right hPlg (by positivity)
      _ = 4 * (Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ))) *
            Real.exp (-0.81 * Real.sqrt (Real.log (x : ℝ)))) * (x : ℝ) := by ring
      _ = 4 * Real.exp (-0.01 * Real.sqrt (Real.log (x : ℝ))) * (x : ℝ) := by
        rw [← Real.exp_add]
        have hadd : 0.8 * Real.sqrt (Real.log (x : ℝ)) + -0.81 * Real.sqrt (Real.log (x : ℝ)) =
            -0.01 * Real.sqrt (Real.log (x : ℝ)) := by ring
        rw [hadd]
  have hprod_sm :
      (Psmall.card : ℝ) * (2 * (x : ℝ) * (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊) ≤
      (200 * (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊) * (x : ℝ) := by
    have := mul_le_mul_of_nonneg_right hPsm (by positivity :
      0 ≤ 2 * (x : ℝ) * (11 / 12 : ℝ) ^ ⌊Real.log (x : ℝ) / 5⌋₊)
    linarith
  simp only [Real.norm_natCast]
  nlinarith [hcard_tot, hprod_sm, hprod_lg, hsm_le, hlg_le, Nat.cast_nonneg (α := ℝ) x]

/-- **Binomial coefficients dividing the middle binomial coefficient.** The set of natural
numbers $m$ such that $\binom{m+k}{k}$ divides $\binom{2m}{m}$ for every integer $k$ with
$1 \le k \le \exp(0.8 \sqrt{\log m})$ has natural density $1$.

Source: Carl Pomerance, *Remarks on the Middle Binomial Coefficient*, INTEGERS 26 (2026),
Article A47, Theorem 2 (`integers-2026-A47-thm-2`). -/
public theorem choose_dvd_centralBinom_density_one :
    ({m : ℕ | ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.exp (0.8 * Real.sqrt (Real.log m)) →
        (m + k).choose k ∣ centralBinom m} : Set ℕ).HasDensity 1 := by
  classical
  apply hasDensity_one_of_Icc_compl_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h4 := Asymptotics.isLittleO_iff.mp card_padicValNat_centralBinom_le_isLittleO
    (show (0 : ℝ) < c / 2 by positivity)
  have h5 := Asymptotics.isLittleO_iff.mp card_max_padicValNat_add_gt_isLittleO
    (show (0 : ℝ) < c / 2 by positivity)
  filter_upwards [h4, h5, tendsto_sqrt_log_nat.eventually_ge_atTop 2] with x hx4 hx5 hsq2
  set K : ℕ := ⌊Real.exp (0.8 * Real.sqrt (Real.log (x : ℝ)))⌋₊
  have hK2 : 2 ≤ K := by
    apply Nat.le_floor
    have h1 : (2 : ℝ) ≤ 1 + 0.8 * Real.sqrt (Real.log (x : ℝ)) := by linarith
    exact h1.trans (by
      simpa [add_comm] using Real.add_one_le_exp (0.8 * Real.sqrt (Real.log (x : ℝ))))
  have hsub : ((Finset.Icc 1 x).filter fun m : ℕ =>
      ¬ ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.exp (0.8 * Real.sqrt (Real.log (m : ℝ))) →
          (m + k).choose k ∣ centralBinom m) ⊆
      ((Finset.Icc 1 x).filter fun m : ℕ => ∃ p : ℕ, p.Prime ∧ p ≤ 2 * K ∧
        (padicValNat p (centralBinom m) : ℝ) ≤
          ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
            Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ)) ∪
      ((Finset.Icc 1 x).filter fun m : ℕ => ∃ p : ℕ, p.Prime ∧ p < 2 * K ∧
        ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
            Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) <
          (((Finset.Icc 1 K).sup fun i => padicValNat p (m + i) : ℕ) : ℝ)) := by
    intro m hm
    obtain ⟨hmI, hfail⟩ := Finset.mem_filter.mp hm
    by_contra hneither
    rw [Finset.mem_union, not_or] at hneither
    apply hfail
    intro k hk1 hkm
    have hm_le_x : m ≤ x := (Finset.mem_Icc.mp hmI).2
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hmI).1
    have hk_le_K : k ≤ K := by
      apply Nat.le_floor
      have hlog : Real.log (m : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le_x)
      exact hkm.trans (Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_le_sqrt hlog]))
    apply dvd_of_padicValNat_le (Nat.choose_ne_zero (Nat.le_add_left k m))
      (Nat.centralBinom_ne_zero m)
    intro p hp
    -- From Lemma 3 and `(m + k)! / m! = k! * (m + k).choose k`:
    -- `padicValNat p ((m + k).choose k) ≤ sup_{1 ≤ i ≤ k} padicValNat p (m + i)`.
    have hchoose_le : padicValNat p ((m + k).choose k) ≤
        (Finset.Icc 1 k).sup fun i => padicValNat p (m + i) := by
      have : Fact p.Prime := ⟨hp⟩
      have h1 := padicValNat_factorial_div_factorial_le m k p hp
      rw [← Nat.ascFactorial_eq_div, Nat.ascFactorial_eq_factorial_mul_choose] at h1
      simp only [padicValNat_def] at h1 ⊢
      rw [Nat.multiplicity_mul (Nat.factorial_ne_zero k)
        (Nat.choose_ne_zero (Nat.le_add_left k m))] at h1
      omega
    by_cases hpk : 2 * k < p
    · refine hchoose_le.trans (Finset.sup_le fun i hi => ?_)
      rw [Finset.mem_Icc] at hi
      exact padicValNat_add_le_padicValNat_centralBinom_of_two_mul_lt hp hi.1 hi.2 hpk
    · push Not at hpk
      have hp_le_2K : p ≤ 2 * K := by omega
      have hp_lt_2K : p < 2 * K := by
        by_contra hge
        have heq : p = 2 * K := by omega
        have hdvd2 : 2 ∣ p := ⟨K, heq⟩
        have := hp.eq_one_or_self_of_dvd 2 hdvd2
        omega
      have hnot4 : ¬ (padicValNat p (centralBinom m) : ℝ) ≤
          ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
            Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) := fun h =>
        hneither.1 (Finset.mem_filter.mpr ⟨hmI, ⟨p, hp, hp_le_2K, h⟩⟩)
      have hnot5 : ¬ ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
          Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) <
          (((Finset.Icc 1 K).sup fun i => padicValNat p (m + i) : ℕ) : ℝ) := fun h =>
        hneither.2 (Finset.mem_filter.mpr ⟨hmI, ⟨p, hp, hp_lt_2K, h⟩⟩)
      push Not at hnot4 hnot5
      have hsup_mono : ((Finset.Icc 1 k).sup fun i => padicValNat p (m + i)) ≤
          ((Finset.Icc 1 K).sup fun i => padicValNat p (m + i)) :=
        Finset.sup_mono (Finset.Icc_subset_Icc_right hk_le_K)
      have hR : (padicValNat p ((m + k).choose k) : ℝ) ≤ (padicValNat p (centralBinom m) : ℝ) := by
        have h1 : (padicValNat p ((m + k).choose k) : ℝ) ≤
            (((Finset.Icc 1 K).sup fun i => padicValNat p (m + i) : ℕ) : ℝ) := by
          exact_mod_cast hchoose_le.trans hsup_mono
        linarith
      exact_mod_cast hR
  have hcard : (((Finset.Icc 1 x).filter fun m : ℕ =>
      ¬ ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ Real.exp (0.8 * Real.sqrt (Real.log (m : ℝ))) →
          (m + k).choose k ∣ centralBinom m).card : ℝ) ≤
      (((Finset.Icc 1 x).filter fun m : ℕ => ∃ p : ℕ, p.Prime ∧ p ≤ 2 * K ∧
        (padicValNat p (centralBinom m) : ℝ) ≤
          ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
            Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ)).card : ℝ) +
      (((Finset.Icc 1 x).filter fun m : ℕ => ∃ p : ℕ, p.Prime ∧ p < 2 * K ∧
        ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) /
            Real.log ((1 + ⌊Real.log (x : ℝ) / Real.log p⌋₊ : ℕ) : ℝ) <
          (((Finset.Icc 1 K).sup fun i => padicValNat p (m + i) : ℕ) : ℝ)).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    exact_mod_cast h1
  simp only [Real.norm_natCast] at hx4 hx5 ⊢
  linarith

end

end MetaMathlibExt
