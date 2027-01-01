/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The odd square case of the Nagell–Ljunggren equation

For odd `n ≥ 7` and `|x| > 1`, the geometric sum of length `n` and base `x` is not a square.
-/

namespace MetaMathlibExt.NagellLjunggren

private def pair (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => let z := pair a b n
    ((a + b) * z.1 + 2 * b * z.2, 2 * a * z.1 + (a + b) * z.2)

private lemma pair_swap (a b : ℤ) (n : ℕ) : pair b a n = (pair a b n).swap := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pair, ih, Prod.swap, Prod.mk.injEq]; constructor <;> ring

private lemma pair_descent {a b u v : ℤ} (hab : a = b + 1) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (h : a * u ^ 2 - b * v ^ 2 = 1) :
    ∃ n, pair a b n = (u, v) := by
  subst a
  induction hu' : u.natAbs using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    rcases eq_or_ne u 1 with rfl | hne
    · have : b * (v ^ 2 - 1) = 0 := by linear_combination -h
      have := (mul_eq_zero.mp this).resolve_left hb.ne'
      have : v = 1 := by nlinarith
      exact ⟨0, by rw [this]; rfl⟩
    have ht : u < v := by
      by_contra! hle
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hle 2) hb.le
      nlinarith [show 2 ≤ u by omega]
    let t := v - u
    let r := u - 2 * b * t
    have ht' : 1 ≤ t := by unfold t; omega
    have ht2 : 1 ≤ b * t ^ 2 := one_le_mul_of_one_le_of_one_le (by omega) (one_le_pow₀ ht')
    have hr : r * u = b * t ^ 2 + 1 := by unfold r t; linear_combination h
    have hr0 : 0 < r := pos_of_mul_pos_left (by linarith : 0 < r * u) hu.le
    have hru : r < u := by unfold r; nlinarith [mul_pos hb (show 0 < t by omega)]
    have hrt : r < t := by
      apply lt_of_mul_lt_mul_right _ hu.le
      have hh : 0 < t * r := by positivity
      have hi : t * u = t * r + 2 * (b * t ^ 2) := by unfold r; ring
      linarith
    have he : (b + 1) * r ^ 2 - b * (t - r) ^ 2 = 1 := by
      unfold r t; linear_combination h
    obtain ⟨m, hm⟩ := ih r.natAbs (by omega) hr0 (by omega) he rfl
    refine ⟨m + 1, ?_⟩
    simp only [pair, hm, Prod.mk.injEq, r, t]
    constructor <;> ring

private lemma pair_eval {a b : ℤ} {x y : ℝ} (hx : x ^ 2 = a) (hy : y ^ 2 = b) (r : ℕ) :
    (x + y) ^ (2 * r + 1) = x * (pair a b r).1 + y * (pair a b r).2 := by
  induction r with
  | zero => simp [pair]
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by omega, pow_add, ih, pair]
    push_cast
    rw [← hx, ← hy]
    ring

private lemma pair_dvd {a b : ℤ} (ha : 0 < a) (hb : 0 < b) {r n : ℕ}
    (hd : 2 * r + 1 ∣ 2 * n + 1) : (pair a b r).1 ∣ (pair a b n).1 := by
  obtain ⟨j, hj⟩ := hd
  have hj' : Odd j := (Nat.odd_mul.mp (hj ▸ (show Odd (2 * n + 1) from ⟨n, rfl⟩))).2
  obtain ⟨s, rfl⟩ := hj'
  let u := (pair a b r).1
  let v := (pair a b r).2
  let w := pair (a * u ^ 2) (b * v ^ 2) s
  let x := Real.sqrt a
  let y := Real.sqrt b
  have hx : x ^ 2 = a := Real.sq_sqrt (by positivity)
  have hy : y ^ 2 = b := Real.sq_sqrt (by positivity)
  have eq (z : ℝ) (hz : z ^ 2 = b) :
      x * (pair a b n).1 + z * (pair a b n).2 = x * u * w.1 + z * v * w.2 := by
    rw [← pair_eval hx hz, hj, pow_mul, pair_eval hx hz]
    exact pair_eval (x := x * u) (y := z * v) (a := a * u ^ 2) (b := b * v ^ 2)
      (by push_cast; rw [mul_pow, hx]) (by push_cast; rw [mul_pow, hz]) s
  have hn := eq (-y) (by rwa [neg_sq])
  refine ⟨w.1, ?_⟩
  have hh : ((pair a b n).1 : ℝ) = (u : ℝ) * w.1 := by
    apply mul_left_cancel₀ (show x ≠ 0 from (Real.sqrt_pos.mpr (by positivity)).ne')
    linear_combination (eq y hy + hn) / 2
  exact_mod_cast hh

private lemma pair_size {a b : ℤ} (ha : 1 < a) (hb : 0 < b) (r : ℕ) :
    3 * (r : ℤ) + 1 ≤ (pair a b r).1 ∧ 1 ≤ (pair a b r).2 := by
  induction r with
  | zero => simp [pair]
  | succ r ih =>
    obtain ⟨hu, hv⟩ := ih
    simp only [pair, Nat.cast_succ]
    have hu' : 1 ≤ (pair a b r).1 := by omega
    have h1 := mul_le_mul_of_nonneg_right (show 3 ≤ a + b by omega) (by omega : 0 ≤ (pair a b r).1)
    have h2 := mul_le_mul_of_nonneg_right (show 3 ≤ a + b by omega) (by omega : 0 ≤ (pair a b r).2)
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hv hb.le,
      mul_le_mul_of_nonneg_left hu' (show 0 ≤ a by omega)]

private lemma pair_mod (a b : ℤ) (r : ℕ) :
    a ∣ (pair a b r).1 - (2 * (r : ℤ) + 1) * b ^ r ∧ a ∣ (pair a b r).2 - b ^ r := by
  induction r with
  | zero => simp [pair]
  | succ r ih =>
    obtain ⟨⟨l, hl⟩, ⟨m, hm⟩⟩ := ih
    simp only [pair, Nat.cast_succ, pow_succ]
    constructor
    · refine ⟨(pair a b r).1 + b * l + 2 * b * m, ?_⟩
      linear_combination b * hl + 2 * b * hm
    · refine ⟨2 * (pair a b r).1 + (pair a b r).2 + b * m, ?_⟩
      linear_combination b * hm

private lemma pair_mod_sq (a b : ℤ) (r : ℕ) :
    a ^ 2 ∣ 3 * b * (pair a b r).1 -
      (2 * (r : ℤ) + 1) * (3 * b + r * (2 * (r : ℤ) - 1) * a) * b ^ r ∧
    a ^ 2 ∣ b * (pair a b r).2 - (b + r * (2 * (r : ℤ) + 1) * a) * b ^ r := by
  induction r with
  | zero => simp [pair]
  | succ r ih =>
    obtain ⟨⟨l, hl⟩, ⟨m, hm⟩⟩ := ih
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := pair_mod a b r
    simp only [pair, Nat.cast_succ, pow_succ]
    constructor
    · refine ⟨3 * b * u + b * l + 6 * b * m, ?_⟩
      linear_combination 3 * a * b * hu + b * hl + 6 * b * hm
    · refine ⟨2 * b * u + b * v + b * m, ?_⟩
      linear_combination 2 * a * b * hu + a * b * hv + b * hm

private lemma sq_dvd_supported {u a : ℤ} {p k : ℕ} (hp : p.Prime) (hu : (p : ℤ) < u)
    (h : u ∣ a ^ k) (hs : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ u → (q : ℤ) ∣ a → q = p) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ^ 2 ∣ u := by
  have aux (d : ℤ) (hd : 1 < d) (hdu : d ∣ u) : (p : ℤ) ∣ d ∧ (p : ℤ) ∣ a := by
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show d.natAbs ≠ 1 by omega)
    have hdq : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hqd
    have hqu := hdq.trans hdu
    have hqa := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow (hqu.trans h)
    rw [← hs q hq hqu hqa]
    exact ⟨hdq, hqa⟩
  have hpp := hp.one_lt
  obtain ⟨⟨d, hd⟩, hpa⟩ := aux u (by omega) (dvd_refl _)
  have hd1 : 1 < d := lt_of_mul_lt_mul_left (by simpa [← hd] : (p : ℤ) * 1 < p * d)
    (by positivity : (0 : ℤ) ≤ p)
  have hd2 := (aux d hd1 (by rw [hd]; exact dvd_mul_left _ _)).1
  exact ⟨hpa, by rw [hd, sq]; exact mul_dvd_mul_left _ hd2⟩

private lemma pair_prime {a b : ℤ} (ha : 1 < a) (hb : 0 < b)
    (hab : a = b + 1 ∨ b = a + 1) {r k : ℕ} (hp : (2 * r + 1).Prime)
    (h : (pair a b r).1 ∣ a ^ k) : 2 * r + 1 = 3 := by
  let p := 2 * r + 1
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp' : (p : ℤ) = 2 * (r : ℤ) + 1 := by simp [p]
  have nc (q : ℕ) (hq : q.Prime) (hqa : (q : ℤ) ∣ a) : ¬ (q : ℤ) ∣ b := by
    intro hqb
    have h1 : (q : ℤ) ∣ 1 := by
      rcases hab with he | he
      · simpa [he] using dvd_sub hqa hqb
      · simpa [he] using dvd_sub hqb hqa
    exact (Nat.prime_iff_prime_int.mp hq).not_dvd_one h1
  have hsize := (pair_size ha hb r).1
  have hpp : 1 < p := hp.one_lt
  have hsu : (p : ℤ) < (pair a b r).1 := by omega
  obtain ⟨hpa, hp2⟩ := sq_dvd_supported (p := p) hp hsu h (by
    intro q hq hqu hqa
    have hdiv := (pair_mod a b r).1
    rw [← hp'] at hdiv
    have hqZ := Nat.prime_iff_prime_int.mp hq
    have hqpb := (dvd_sub_right hqu).mp (hqa.trans hdiv)
    have hqp := (hqZ.dvd_or_dvd hqpb).resolve_right (fun hd => nc q hq hqa (hqZ.dvd_of_dvd_pow hd))
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast hqp))
  have hd := (pair_mod_sq a b r).1
  rw [← hp', mul_assoc (p : ℤ)] at hd
  have hpb := (dvd_sub_right (dvd_mul_of_dvd_right hp2 (3 * b))).mp
    ((pow_dvd_pow_of_dvd hpa 2).trans hd)
  rw [sq, mul_dvd_mul_iff_left hpZ.ne_zero] at hpb
  have hfirst := (hpZ.dvd_or_dvd hpb).resolve_right (fun hd => nc p hp hpa (hpZ.dvd_of_dvd_pow hd))
  have h3 := (dvd_add_left (dvd_mul_of_dvd_right hpa ((r : ℤ) * (2 * r - 1)))).mp hfirst
  have hp3 := (hpZ.dvd_or_dvd h3).resolve_right (nc p hp hpa)
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast hp3)

private lemma pair_nine {a b : ℤ} (ha : 1 < a) (hb : 0 < b)
    (hab : a = b + 1 ∨ b = a + 1) {k : ℕ} (h : (pair a b 4).1 ∣ a ^ k) : False := by
  let t := a + 3 * b
  let w := 4 * a * t ^ 2 + 3 * (b - a) ^ 3
  have he : (pair a b 4).1 = t * w := by simp only [pair, w, t]; ring
  have hw : w ∣ a ^ k := dvd_trans (by rw [he]; exact dvd_mul_left _ _) h
  have hc : (b - a) ^ 3 = b - a := by rcases hab with e | e <;> rw [e] <;> ring
  have hw3 : 3 < w := by
    have ht : 5 ≤ t := by unfold t; omega
    unfold w; rw [hc]
    nlinarith [mul_le_mul_of_nonneg_left (show 25 ≤ t ^ 2 by nlinarith) (show 0 ≤ a by omega),
      show -1 ≤ b - a by omega]
  obtain ⟨h3a, h9w⟩ := sq_dvd_supported Nat.prime_three (by simpa using hw3) hw (by
    intro q hq hqw hqa
    have hw' : w = 4 * a * t ^ 2 + 3 * (b - a) := by unfold w; rw [hc]
    rw [hw'] at hqw
    have h3 := (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqa 4) (t ^ 2))).mp hqw
    have hqd : ¬ (q : ℤ) ∣ b - a := by
      rcases hab with e | e <;> rw [e] <;> simp [(Nat.prime_iff_prime_int.mp hq).not_dvd_one]
    have hqp := ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h3).resolve_right hqd
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (by exact_mod_cast hqp))
  norm_num at h3a h9w
  have ht3 : (3 : ℤ) ∣ t := dvd_add h3a (dvd_mul_right _ _)
  have ht9 : (9 : ℤ) ∣ t ^ 2 := pow_dvd_pow_of_dvd ht3 2
  have hv := dvd_sub h9w (dvd_mul_of_dvd_right ht9 (4 * a))
  unfold w at hv
  rw [hc, add_sub_cancel_left] at hv
  omega

private lemma pair_supported {a b : ℤ} (ha : 1 < a) (hb : 0 < b)
    (hab : a = b + 1 ∨ b = a + 1) (n k : ℕ) (h : (pair a b n).1 ∣ a ^ k) : n ≤ 1 := by
  by_contra! hn
  have all3 (p : ℕ) (hp : p.Prime) (hd : p ∣ 2 * n + 1) : p = 3 := by
    have hop : Odd p := Odd.of_dvd_nat (show Odd (2 * n + 1) from ⟨n, rfl⟩) hd
    obtain ⟨r, rfl⟩ := hop
    exact pair_prime ha hb hab hp ((pair_dvd (by omega) hb hd).trans h)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show 2 * n + 1 ≠ 1 by omega)
  have hp3 := all3 p hp hd
  subst p
  obtain ⟨m, hm⟩ := hd
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have hq3 := all3 q hq (hd.trans (by rw [hm]; exact dvd_mul_left _ _))
  subst q
  exact pair_nine ha hb hab
    ((pair_dvd (r := 4) (by omega) hb (show 2 * 4 + 1 ∣ 2 * n + 1 by omega)).trans h)

private lemma no_large_power {a b v : ℤ} {k : ℕ} (ha : 1 < a) (hb : 0 < b)
    (hab : a = b + 1 ∨ b = a + 1) (hk : 3 ≤ k) (hv : 0 < v)
    (h : a * (a ^ k) ^ 2 - b * v ^ 2 = a - b) : False := by
  have hu : 0 < a ^ k := pow_pos (by omega) _
  obtain ⟨n, he⟩ : ∃ n, pair a b n = (a ^ k, v) := by
    rcases hab with he | he
    · exact pair_descent he hb hu hv (by linarith)
    · obtain ⟨n, hn⟩ := pair_descent he (by omega) hv hu
        (show b * v ^ 2 - a * (a ^ k) ^ 2 = 1 by linarith)
      exact ⟨n, by rw [pair_swap, hn]; rfl⟩
  have hsmall := pair_supported ha hb hab n k (by rw [he])
  have hw : a ^ 3 ≤ a ^ k := pow_le_pow_right₀ (by omega) hk
  have big : 2 * a ≤ a ^ 2 := by nlinarith
  have ha3 : 4 * a ≤ a ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left big (show 0 ≤ a by omega)]
  have hu' := congrArg Prod.fst he
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall with rfl | rfl
  · change 1 = a ^ k at hu'; omega
  · simp only [pair, mul_one] at hu'
    rcases hab with hab | hab
    · omega
    · have : a = 2 := by
        by_contra! hne
        nlinarith [mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ a ^ 2 by positivity)]
      subst a
      have : k = 3 ∨ 4 ≤ k := by omega
      rcases this with rfl | h4
      · norm_num at hu'; omega
      · have : (2 : ℤ) ^ 4 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h4
        omega

public theorem odd_sq_no_solution {x y : ℤ} {n : ℕ} (hx : 1 < x.natAbs) (hn : 7 ≤ n)
    (hodd : Odd n) (heq : x ^ n - 1 = (x - 1) * y ^ 2) : False := by
  obtain ⟨k, rfl⟩ := hodd
  rw [pow_succ, mul_comm 2 k, pow_mul] at heq
  have hk : 3 ≤ k := by omega
  have hy : 0 < |y| := by
    apply abs_pos.mpr
    rintro rfl
    have hxk : 1 < x.natAbs ^ k := one_lt_pow₀ hx (by omega)
    have he : (x ^ k) ^ 2 * x = 1 := by norm_num at heq; omega
    have he' := congrArg Int.natAbs he
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_one] at he'
    have hsq : 1 ≤ (x.natAbs ^ k) ^ 2 := one_le_pow₀ (by omega)
    nlinarith [Nat.mul_le_mul_right x.natAbs hsq]
  rcases le_or_gt 2 x with hx' | hx'
  · apply no_large_power hx' (show 0 < x - 1 by omega) (Or.inl (by ring)) hk hy
    rw [sq_abs]; linear_combination heq
  · apply no_large_power (a := -x) (by omega) (show 0 < 1 - x by omega) (Or.inr (by ring)) hk hy
    rw [sq_abs, ← pow_mul, mul_comm k, pow_mul, neg_sq, ← pow_mul, mul_comm 2 k, pow_mul]
    linear_combination -heq

end MetaMathlibExt.NagellLjunggren
