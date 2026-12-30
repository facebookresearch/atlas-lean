/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.BourgainErgodic.Cyclic

/-! # Sparse grids of rational frequencies -/

@[expose] public noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace PolynomialAverages

def powers (A t p : ℕ) := p ^ Nat.log p (t ^ A)

abbrev primes := Nat.primesLE

def period (e A t : ℕ) := ∏ p ∈ primes (t ^ e), powers A t p

def widthDen (e t : ℕ) := 2 ^ (t ^ (e + 1))

def Fits (e A t L : ℕ) := period A A t ∣ L ∧ widthDen e t ∣ L

variable {L : ℕ} [NeZero L]

def degree (e A t : ℕ) (b : ZMod L) : ℕ :=
  ((primes (t ^ A) \ primes (t ^ e)).filter fun p =>
    (period A A t / powers A t p) • b ≠ 0).card

def grid (e A t u : ℕ) (L : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun b => period A A t • b = 0 ∧ degree e A t b ≤ u

theorem gap_add (x y : ℝ) : gap (x + y) ≤ gap x + gap y := by
  refine (round_le _ (round x + round y)).trans ?_
  rw [Int.cast_add, add_sub_add_comm]
  exact abs_add_le _ _

private theorem gap_neg (x : ℝ) : gap (-x) = gap x := by
  have h (u : ℝ) : gap (-u) ≤ gap u := by
    refine (round_le _ (-round u)).trans ?_
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
    exact le_rfl
  exact le_antisymm (h _) (by simpa using h (-x))

theorem freq_add (b c : ZMod L) : gap (freq (b + c)) = gap (freq b + freq c) := by
  let n := (b.val + c.val) / L
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hv : freq (b + c) = freq b + freq c - n := by
    have h : ((b + c).val : ℝ) + L * (n : ℝ) = b.val + (c.val : ℝ) := by
      rw [ZMod.val_add]
      exact_mod_cast Nat.mod_add_div (b.val + c.val) L
    unfold freq
    field_simp
    linarith
  rw [hv, gap, round_sub_natCast, Int.cast_sub, Int.cast_natCast, sub_sub_sub_cancel_right]
  rfl

theorem freq_neg (b : ZMod L) : gap (freq (-b)) = gap (freq b) := by
  by_cases h : b = 0
  · simp [h]
  have : NeZero b := ⟨h⟩
  have he : freq (-b) = -freq b + 1 := by
    rw [freq, ZMod.val_neg_of_ne_zero b, Nat.cast_sub (ZMod.val_lt b).le, freq, sub_div,
      div_self (by exact_mod_cast NeZero.ne L : (L : ℝ) ≠ 0)]
    ring
  rw [he, gap, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
  exact gap_neg _

def mask (e t : ℕ) (b : ZMod L) : ℝ := max 0 (1 - widthDen e t * gap (freq b))

theorem period_dvd (e A t : ℕ) : period e A t ∣ period e A (2 * t) := by
  have ht : t ≤ 2 * t := by omega
  refine dvd_trans (prod_dvd_prod_of_dvd _ (powers A (2 * t)) fun p _ =>
    pow_dvd_pow p (Nat.log_mono_right (Nat.pow_le_pow_left ht A))) ?_
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans_le
    (Nat.succ_le_succ (Nat.pow_le_pow_left ht e))), h₂⟩

theorem period_pos (e A t : ℕ) : 0 < period e A t :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.pos _

private theorem polynomial_lt (c : ℕ) : ∀ᶠ t : ℕ in atTop, t ^ c < 2 ^ t := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt c
    (by norm_num : (1 : ℝ) < 2)).eventually (gt_mem_nhds zero_lt_one)] with t h
  exact_mod_cast (div_lt_one (by positivity : 0 < (2 : ℝ) ^ t)).mp h

private theorem period_bound {t : ℕ} (ht : 0 < t) (e A : ℕ) :
    period e A t ≤ (t ^ A) ^ (t ^ e) := by
  have hc : (primes (t ^ e)).card ≤ t ^ e := by
    have hs : primes (t ^ e) ⊆ Ico 1 (t ^ e + 1) := by
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
      exact mem_Ico.mpr ⟨hp₂.pos, mem_range.mp hp₁⟩
    simpa using card_le_card hs
  calc
    _ ≤ ∏ _p ∈ primes (t ^ e), t ^ A :=
      Finset.prod_le_prod fun p _ =>
        Nat.pow_log_le_self p (pow_ne_zero _ ht.ne')
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by positivity) hc

theorem period_small (e A m b : ℕ) :
    ∀ᶠ t : ℕ in atTop, period e A (2 * t) * t ^ b < widthDen e t ∧
      widthDen e t * t ^ b < scale m (t ^ (e + 2)) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2 * (m + 1)),
    polynomial_lt (2 * A * 2 ^ e + b), polynomial_lt b] with t ht hm h₁ h₂
  have ht' : 0 < t := by omega
  have he : 0 < t ^ e := by positivity
  constructor
  · calc
      _ ≤ ((2 * t) ^ A) ^ ((2 * t) ^ e) * t ^ b :=
        Nat.mul_le_mul_right _ (period_bound (by omega) _ _)
      _ ≤ ((t ^ 2) ^ A) ^ ((2 * t) ^ e) * (t ^ b) ^ (t ^ e) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _)
          (Nat.le_self_pow he.ne' _)
      _ = (t ^ (2 * A * 2 ^ e + b)) ^ (t ^ e) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, add_mul]
        ring_nf
      _ < (2 ^ t) ^ (t ^ e) := Nat.pow_lt_pow_left h₁ he.ne'
      _ = _ := by rw [widthDen, pow_succ' t, pow_mul]
  · have hle : t ≤ t ^ (e + 1) := Nat.le_self_pow (by omega) _
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₂ (show 0 < widthDen e t by
      unfold widthDen; positivity))
    apply Nat.le_floor
    rw [widthDen, ← pow_add, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m + 1 : ℝ))]
    exact_mod_cast (show (t ^ (e + 1) + t) * (m + 1) ≤ t ^ (e + 2) by
      rw [pow_succ t (e + 1)]; nlinarith)

private theorem power_dvd_period {p t e A : ℕ} (hp : p ∈ primes (t ^ e)) :
    powers A t p ∣ period e A t := dvd_prod_of_mem _ hp

private theorem factor_full {p t A n : ℕ} (hp : p ∈ primes (t ^ A))
    (hn : p ^ n ∣ period A A t) : p ^ n ∣ powers A t p := by
  have hprime := (mem_filter.mp hp).2
  have hv : (period A A t).factorization p = Nat.log p (t ^ A) := by
    unfold period
    rw [Nat.factorization_prod_apply (S := primes (t ^ A)) (g := powers A t)
      (fun q hq => pow_ne_zero _ (mem_filter.mp hq).2.ne_zero), sum_eq_single_of_mem p hp]
    · exact Nat.factorization_pow_self hprime
    · intro q hq hne
      exact Nat.factorization_eq_zero_of_not_dvd fun h =>
        hne ((Nat.prime_dvd_prime_iff_eq hprime (mem_filter.mp hq).2).mp
          (hprime.dvd_of_dvd_pow h)).symm
  apply Nat.pow_dvd_pow
  rw [← hv]
  exact (hprime.pow_dvd_iff_le_factorization (period_pos _ _ _).ne').mp hn

private theorem small_dvd {q A t : ℕ} (hq : 0 < q) (h : q ≤ t ^ A) : q ∣ period A A t := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p j hp hj => ?_
  by_cases hzero : j = 0
  · simp [hzero]
  have h' := (Nat.le_of_dvd hq hj).trans h
  have hm : p ∈ primes (t ^ A) := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow hzero p).trans h')), hp⟩
  exact dvd_trans (Nat.pow_dvd_pow p ((Nat.le_log_iff_pow_le hp.one_lt
    (hq.trans_le h).ne').mpr h')) (power_dvd_period hm)

private theorem prime_mem {p e A t : ℕ} (hp : p.Prime) (hd : p ∣ period e A t) :
    p ∈ primes (t ^ e) := by
  obtain ⟨q, hq, hh⟩ := (hp.prime.dvd_finsetProd_iff (powers A t)).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hq).2).mp (hp.dvd_of_dvd_pow hh)
  exact he.symm ▸ hq

omit [NeZero L] in
private theorem detects {p A t : ℕ} (hp : p ∈ primes (t ^ A)) {b : ZMod L}
    (hb : period A A t • b = 0) :
    (period A A t / powers A t p) • b ≠ 0 ↔ p ∣ addOrderOf b := by
  have hpr := (mem_filter.mp hp).2
  have hdiv := power_dvd_period (A := A) hp
  constructor
  · intro hn
    by_contra hd
    have hc := (hpr.coprime_iff_not_dvd.mpr hd).pow_left (Nat.log p (t ^ A))
    exact hn (addOrderOf_dvd_iff_nsmul_eq_zero.mp ((Nat.dvd_div_iff_mul_dvd hdiv).mpr
      (hc.mul_dvd_of_dvd_of_dvd hdiv (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb))))
  · intro hd h
    have he : period A A t / powers A t p =
        ∏ q ∈ (primes (t ^ A)).erase p, powers A t q :=
      Nat.div_eq_of_eq_mul_left (pow_pos hpr.pos _)
        (prod_erase_mul _ (powers A t) hp).symm
    rw [he] at h
    obtain ⟨q, hq, hh⟩ := (hpr.prime.dvd_finsetProd_iff (powers A t)).mp
      (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h))
    obtain ⟨hne, hq'⟩ := mem_erase.mp hq
    exact hne ((Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hq').2).mp
      (hpr.dvd_of_dvd_pow hh)).symm

private theorem degree_eq {e A t : ℕ} {b : ZMod L} (hb : period A A t • b = 0) :
    degree e A t b = ((addOrderOf b).primeFactors \ primes (t ^ e)).card := by
  unfold degree
  congr 1
  ext p
  simp only [mem_filter, Finset.mem_sdiff, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hne⟩, h⟩
    exact ⟨⟨(mem_filter.mp hp).2, (detects hp hb).mp h, (addOrderOf_pos b).ne'⟩, hne⟩
  · rintro ⟨⟨hp, hd, _⟩, hne⟩
    have hm := prime_mem hp (hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb))
    exact ⟨⟨hm, hne⟩, (detects hm hb).mpr hd⟩

theorem period_dvd_full {e A t : ℕ} (ht : 0 < t) (he : e ≤ A) :
    period e A t ∣ period A A t := by
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp₁).trans_le
    (Nat.succ_le_succ (Nat.pow_le_pow_right ht he))), hp₂⟩

theorem small_dvd_period {q e A t : ℕ} (ht : 0 < t) (he : e ≤ A) (hq : 0 < q)
    (h : q ≤ t ^ e) : q ∣ period e A t := by
  have hm := small_dvd hq (h.trans (Nat.pow_le_pow_right ht he))
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hk => ?_
  by_cases h₀ : k = 0
  · simp [h₀]
  have hle : p ≤ t ^ e := (Nat.le_self_pow h₀ p).trans ((Nat.le_of_dvd hq hk).trans h)
  have hmem : p ∈ primes (t ^ e) := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hp⟩
  exact dvd_trans (factor_full (prime_mem hp ((dvd_trans (dvd_pow_self p h₀) hk).trans hm))
    (hk.trans hm)) (power_dvd_period hmem)

theorem grid_zero {e A t : ℕ} {b : ZMod L} (ht : 0 < t) (he : e ≤ A) :
    b ∈ grid e A t 0 L ↔ addOrderOf b ∣ period e A t := by
  let q := addOrderOf b
  rw [grid, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨hD, h⟩
    rw [degree_eq hD, Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset] at h
    have hq : q ∣ period A A t := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hD
    have hn : q ≠ 0 := (addOrderOf_pos b).ne'
    rw [show addOrderOf b = ∏ p ∈ q.primeFactors, p ^ q.factorization p from
      Nat.prod_primeFactors_pow_factorization hn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (powers A t) h)
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨hp', hpd, h₀⟩ := Nat.mem_primeFactors.mp hp
    exact factor_full (prime_mem hp' (hpd.trans hq))
      (((hp'.pow_dvd_iff_le_factorization h₀).mpr le_rfl).trans hq)
  · intro h
    have hD := addOrderOf_dvd_iff_nsmul_eq_zero.mp (h.trans (period_dvd_full ht he))
    refine ⟨hD, ?_⟩
    rw [degree_eq hD, Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset]
    intro p hp
    obtain ⟨h₁, h₂, _⟩ := Nat.mem_primeFactors.mp hp
    exact prime_mem h₁ (h₂.trans h)

theorem grid_order {e A t u : ℕ} {b : ZMod L} (ht : 0 < t) (hb : b ∈ grid e A t u L) :
    addOrderOf b ≤ period e A t * t ^ (A * u) := by
  obtain ⟨hD, hd⟩ := (mem_filter.mp hb).2
  rw [degree_eq hD] at hd
  let q := addOrderOf b
  let S := q.primeFactors \ primes (t ^ e)
  have hq : q ∣ period A A t := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hD
  have hq' : q ∣ period e A t * ∏ p ∈ S, powers A t p := by
    have hj : q ∣ ∏ p ∈ q.primeFactors, powers A t p := by
      have hn : q ≠ 0 := (addOrderOf_pos b).ne'
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
      refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      obtain ⟨hp', hpd, h₀⟩ := Nat.mem_primeFactors.mp hp
      exact factor_full (prime_mem hp' (hpd.trans hq))
        (((hp'.pow_dvd_iff_le_factorization h₀).mpr le_rfl).trans hq)
    have hs : q.primeFactors ⊆ primes (t ^ e) ∪ S := by
      intro p hp
      by_cases he : p ∈ primes (t ^ e)
      · exact mem_union_left _ he
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hp, he⟩)
    refine hj.trans ((prod_dvd_prod_of_subset _ _ (powers A t) hs).trans ?_)
    rw [prod_union (Finset.disjoint_left.mpr fun p hp hp' => (mem_sdiff.mp hp').2 hp)]
    exact dvd_refl _
  have bound : ∏ p ∈ S, powers A t p ≤ (t ^ A) ^ u := by
    apply le_trans (b := ∏ _p ∈ S, t ^ A)
    · exact Finset.prod_le_prod fun p _ =>
        Nat.pow_log_le_self p (pow_ne_zero _ ht.ne')
    · rw [prod_const]; exact Nat.pow_le_pow_right (by positivity) hd
  rw [pow_mul]
  exact (Nat.le_of_dvd (Nat.mul_pos (period_pos _ _ _) (prod_pos fun p hp =>
    pow_pos (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1.pos _)) hq').trans
      (Nat.mul_le_mul_left _ bound)

theorem rational_center (r : ℚ) (hd : r.den ∣ L) :
    ∃ b : ZMod L, addOrderOf b ∣ r.den ∧ gap (freq b - r) = 0 := by
  have heq := Nat.mul_div_cancel' hd
  let z : ℤ := r.num * (L / r.den : ℕ)
  let b : ZMod L := z
  have hb : r.den • b = 0 := by
    have he : (r.den : ℤ) * z = r.num * L := by
      unfold z
      rw [mul_left_comm, ← Nat.cast_mul, heq]
    rw [nsmul_eq_mul]
    change (r.den : ZMod L) * (z : ZMod L) = 0
    simpa using congrArg (fun n : ℤ => (n : ZMod L)) he
  refine ⟨b, addOrderOf_dvd_iff_nsmul_eq_zero.mpr hb, ?_⟩
  · have h : ((z : ℤ) : ZMod L) = ((b.val : ℤ) : ZMod L) := by simp [b]
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp h)
    have hv : (b.val : ℝ) - z = (L : ℝ) * m := by exact_mod_cast hm
    have h' : (r.den : ℝ) * ((L / r.den : ℕ) : ℝ) = L := by exact_mod_cast heq
    have hz : (z : ℝ) = r * (L : ℝ) := by
      rw [Rat.cast_def, ← h']
      simp only [z, Int.cast_mul, Int.cast_natCast]
      have := r.den_pos
      field_simp
    have hl : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    have hh : freq b - r = m := by unfold freq; field_simp; linarith
    rw [hh]; simp [gap]

theorem grid_cover {e A t : ℕ} (he : 0 < e) (ht : 2 ≤ t)
    (hL : Fits e A t L) (r : ℚ) (hr : r.den ≤ t ^ A) :
    ∃ b ∈ grid e A t A L, gap (freq b - r) = 0 := by
  have hd := small_dvd r.den_pos hr
  obtain ⟨b, hq, hg⟩ := rational_center r (hd.trans hL.1)
  have hD := addOrderOf_dvd_iff_nsmul_eq_zero.mp (hq.trans hd)
  refine ⟨b, mem_filter.mpr ⟨mem_univ _, hD, ?_⟩, hg⟩
  rw [degree_eq hD, ← Nat.pow_le_pow_iff_right (show 1 < t by omega)]
  let S := (addOrderOf b).primeFactors \ primes (t ^ e)
  calc
    _ = ∏ _p ∈ S, t := (prod_const t).symm
    _ ≤ ∏ p ∈ S, p := by
      apply Finset.prod_le_prod
      intro p hp
      obtain ⟨hp', hne⟩ := mem_sdiff.mp hp
      have hpr := (Nat.mem_primeFactors.mp hp').1
      simp only [primes, Nat.mem_primesLE, hpr, and_true, not_le] at hne
      exact (Nat.le_self_pow he.ne' t).trans (by omega)
    _ ≤ r.den := Nat.le_of_dvd r.den_pos ((prod_dvd_prod_of_subset _ _ id sdiff_subset).trans
      ((Nat.prod_primeFactors_dvd _).trans hq))
    _ ≤ _ := hr

private theorem order_gap (b : ZMod L) (hb : b ≠ 0) : 1 ≤ (addOrderOf b : ℝ) * gap (freq b) := by
  let q := addOrderOf b
  have hq : q • b = 0 := addOrderOf_nsmul_eq_zero _
  have hd : L ∣ q * b.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, hq])
  have hl := ZMod.val_lt b
  have hv : 0 < b.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero b).mp hb)
  have hq' : 0 < q := addOrderOf_pos _
  have hm : L ∣ q * min b.val (L - b.val) := by
    rcases le_total b.val (L - b.val) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h, Nat.mul_sub]
      exact Nat.dvd_sub (dvd_mul_left _ _) hd
  have hm' := Nat.le_of_dvd (Nat.mul_pos hq' (show 0 < min b.val (L - b.val) by omega)) hm
  rw [gap, freq, abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt hl, ← mul_div_assoc,
    one_le_div (by exact_mod_cast NeZero.pos L : (0 : ℝ) < L)]
  exact_mod_cast hm'

theorem separation (e A u v : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ (l : ℕ) [NeZero l],
    ∀ b ∈ grid e A t u l, b ≠ 0 → (v : ℝ) < widthDen e t * gap (freq b) := by
  filter_upwards [period_small e A 0 (A * u + 1), eventually_ge_atTop v,
    eventually_gt_atTop 0] with t ht hv ht₀
  intro l hl b hb hb'
  have hQ : period e A t ≤ period e A (2 * t) :=
    Nat.le_of_dvd (period_pos _ _ _) (period_dvd _ _ _)
  have he : v * addOrderOf b < widthDen e t := by
    rw [mul_comm]
    refine lt_of_le_of_lt (Nat.mul_le_mul ((grid_order ht₀ hb).trans
      (Nat.mul_le_mul_right (t ^ (A * u)) hQ)) hv) ?_
    rw [mul_assoc, ← pow_succ]
    exact ht.1
  have hg := order_gap b hb'
  have hg₀ : 0 < gap (freq b) := pos_of_mul_pos_right (zero_lt_one.trans_le hg) (by positivity)
  calc
    _ ≤ v * ((addOrderOf b : ℝ) * gap (freq b)) := le_mul_of_one_le_right (by positivity) hg
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right (by exact_mod_cast he) hg₀

/-- For a positive modulus `L` and `b : ZMod L`, summing `ZMod.stdAddChar (b * y)` over all
`y : ZMod L` gives `L` if `b = 0` and zero otherwise. This is `AddChar.sum_mulShift`
for the primitive standard character. -/
theorem char_sum (b : ZMod L) :
    ∑ y, ZMod.stdAddChar (b * y) = if b = 0 then (L : ℂ) else 0 := by
  simpa [mul_comm b, ZMod.card, apply_ite Nat.cast] using
    AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar L)

private def overlap (M : ℕ) (b : ZMod L) : ℂ :=
  ∑ x ∈ range M, ∑ y ∈ range M, if (x : ZMod L) + b = y then (L : ℂ) else 0

private theorem overlap_eq {M : ℕ} (hM : 2 * M ≤ L) (b : ZMod L) (hb : 2 * b.val ≤ L) :
    overlap M b = ((M - b.val : ℕ) : ℂ) * L := by
  have hx (x : ℕ) (hx : x < M) (y : ℕ) (hy : y < M) :
      (x : ZMod L) + b = y ↔ x + b.val = y := by
    conv_lhs => rw [← ZMod.natCast_zmod_val b, ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h => h.eq_of_lt_of_lt (by omega) (by omega), fun h => h ▸ Nat.ModEq.refl _⟩
  have hs : (range M).filter (fun x => x + b.val < M) = range (M - b.val) := by
    ext x
    simp only [mem_filter, mem_range]; omega
  unfold overlap
  calc
    _ = ∑ x ∈ range M, if x + b.val < M then (L : ℂ) else 0 := by
      refine sum_congr rfl fun x h => ?_
      apply Eq.trans (b := ∑ y ∈ range M, if x + b.val = y then (L : ℂ) else 0)
      · exact sum_congr rfl fun y hy => by simp only [hx x (mem_range.mp h) y (mem_range.mp hy)]
      · simp
    _ = _ := by rw [← sum_filter, hs, sum_const, card_range, nsmul_eq_mul]

private theorem overlap_mask {M e t : ℕ} (hM : 2 * M ≤ L) (hM' : M * widthDen e t = L)
    (b : ZMod L) : overlap M b / ((M : ℂ) * L) = mask e t b := by
  have heq (b : ZMod L) (hb : 2 * b.val ≤ L) :
      overlap M b / ((M : ℂ) * L) = mask e t b := by
    have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
    have hM₀ : M ≠ 0 := by intro h; rw [h, zero_mul] at hM'; exact NeZero.ne L hM'.symm
    have hMp : 0 < (M : ℝ) := by positivity
    have he : (M : ℝ) * widthDen e t = L := by exact_mod_cast hM'
    have hgap : gap (freq b) = (b.val : ℝ) / L := by
      rw [gap, freq, abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt (ZMod.val_lt _),
        min_eq_left (by omega)]
    rw [overlap_eq hM b hb, mul_div_mul_right _ _ (by exact_mod_cast NeZero.ne L : (L : ℂ) ≠ 0),
      mask, hgap, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast M, ← Complex.ofReal_div]
    congr 1
    rw [← mul_div_assoc, ← he, mul_comm (widthDen e t : ℝ),
      mul_div_mul_right _ _ (by unfold widthDen; positivity : (widthDen e t : ℝ) ≠ 0)]
    rcases le_total b.val M with h | h
    · rw [Nat.cast_sub h, sub_div, div_self hMp.ne', max_eq_right]
      exact sub_nonneg.mpr ((div_le_one hMp).mpr (by exact_mod_cast h))
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, max_eq_left]
      exact sub_nonpos.mpr ((one_le_div hMp).mpr (by exact_mod_cast h))
  by_cases hb : 2 * b.val ≤ L
  · exact heq b hb
  have : NeZero b := ⟨fun h => hb (by simp [h])⟩
  have hs : overlap M b = overlap M (-b) := by
    unfold overlap
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp only [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm]
  rw [hs, heq (-b) (by rw [ZMod.val_neg_of_ne_zero]; omega), mask, freq_neg, mask]

theorem mask_kernel {e A t : ℕ} (ht : 2 ≤ t) (hL : Fits e A t L) :
    ∃ w : ZMod L → ℝ, (∀ y, 0 ≤ w y) ∧ ∑ y, w y = 1 ∧
      ∀ b : ZMod L, (∑ y, (w y : ℂ) * ZMod.stdAddChar (b * y)) = mask e t b := by
  let M := L / widthDen e t
  have hM : M * widthDen e t = L := Nat.div_mul_cancel hL.2
  have hM' : 2 * M ≤ L := by
    have hw : 2 ≤ widthDen e t := Nat.le_self_pow (pow_ne_zero _ (by omega)) _
    exact (Nat.mul_le_mul_right M hw).trans_eq ((mul_comm _ _).trans hM)
  let F (y : ZMod L) := ∑ x ∈ range M, ZMod.stdAddChar ((x : ZMod L) * y)
  let w (y : ZMod L) := ‖F y‖ ^ 2 / ((M : ℝ) * L)
  have he (b : ZMod L) : (∑ y, (w y : ℂ) * ZMod.stdAddChar (b * y)) = mask e t b := by
    have hw (y : ZMod L) : (w y : ℂ) = F y * conj (F y) / ((M : ℂ) * L) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [w]
    simp_rw [hw, div_mul_eq_mul_div, ← sum_div]
    rw [← overlap_mask hM' hM]
    congr 1
    simp only [F, map_sum, sum_mul, mul_sum]
    conv_rhs => unfold overlap; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hphase (x : ZMod L) :
        ZMod.stdAddChar ((i : ZMod L) * x) * conj (ZMod.stdAddChar ((j : ZMod L) * x)) *
          ZMod.stdAddChar (b * x) = ZMod.stdAddChar (((i : ZMod L) + b - (j : ZMod L)) * x) := by
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [hphase, char_sum, sub_eq_zero]
  refine ⟨w, fun _ => by unfold w; positivity, ?_, he⟩
  apply Complex.ofReal_injective
  simpa [mask, gap, freq] using he 0

end PolynomialAverages
