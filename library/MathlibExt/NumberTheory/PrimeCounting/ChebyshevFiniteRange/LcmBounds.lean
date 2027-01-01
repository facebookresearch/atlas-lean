/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-range bounds for Chebyshev's functions, from least common multiples

Let $\theta(v)=\sum_{p\le v}\log p$ and $\psi(v)=\sum_{n\le v}\Lambda(n)$ be Chebyshev's functions
(`Chebyshev.theta` and `Chebyshev.psi`).

* `abs_psi_sub_floor_le_mul_sqrt`: $|\psi(v)-\lfloor v\rfloor|\le0.75\sqrt v$ for
  $2^{13}\le v<2^{20}$.
* `theta_1024_bounds`: $970\le\theta(1024)\le1030$.
* `psi_sub_theta_dyadic_bounds`: a lower and an upper bound for $\psi(v)-\theta(v)$ on each
  interval $[2^k,2^{k+1})$ with $20\le k\le26$.

## Comparison with the other explicit bounds

* `Chebyshev.psi_sub_theta_le_sqrt_add_cbrt` states $\psi(x)-\theta(x)\le1.387\sqrt x+26x^{1/3}$
  for every $x\ge0$. On each of the seven intervals the upper bound here is smaller, and there is
  a lower bound too; outside them nothing is stated here.
* `MetaMathlibExt.chebyshev_theta_explicit_bounds` and
  `MetaMathlibExt.ExplicitPrimeEstimates.theta_bounds` bound $\theta(x)$ from both sides for every
  $x>1$. At $x=1024$ each gives a longer interval than $[970,1030]$.
* `MetaMathlibExt.ExplicitPrimeEstimates.le_theta_4096` is the bound $3400\le\theta(4096)$, at
  another point.
-/

namespace MetaMathlibExt.ChebyshevFiniteRange

open Finset
open Chebyshev (psi theta)

/-- The least common multiple of `i + 1, …, i + 2 ^ (d + 1)`; `Nat.rec` and the plain operations on
`ℕ` keep the kernel's evaluation small. -/
private noncomputable def chunk (d : ℕ) : ℕ → ℕ :=
  Nat.rec (fun i => Nat.mul (Nat.succ i) (Nat.succ (Nat.succ i)))
    (fun d f i => Nat.div (Nat.mul (f i) (f (Nat.add i (Nat.pow 2 (Nat.succ d)))))
      (Nat.gcd (f i) (f (Nat.add i (Nat.pow 2 (Nat.succ d)))))) d

private lemma chunk_succ (d i : ℕ) :
    chunk (d + 1) i = Nat.lcm (chunk d i) (chunk d (i + 2 ^ (d + 1))) := rfl

/-- The test on `[a, b)`, for the least common multiples `x` and `x * q` of the integers up to `a`
and up to `b`. -/
private def spanOk (a b x q : ℕ) : Bool :=
  let e := (9 * a).sqrt / 4
  let l := ((b - e) * 10000000 + 6931470) / 6931471
  let r := ((a + e) * 10000000) / 6931472
  decide (16 * e ^ 2 ≤ 9 * a ∧ 10000000 * b ≤ 6931471 * l + 10000000 * e ∧
    6931472 * r ≤ 10000000 * (a + e) ∧ 1000 ≤ r ∧ 1 ≤ x >>> l ∧
    (x >>> (r - 1000) + 1) * q ≤ 2 ^ 1000)

/-- `spanOk` on pieces of `[a, a + 2 ^ (d + 1))` of length at most `512`, halved where it fails, for
the least common multiple `x` of the integers up to `a`. -/
private noncomputable def test : ℕ → ℕ → ℕ → Bool
  | 0, a, x => spanOk a (a + 2) x (chunk 0 a / Nat.gcd x (chunk 0 a))
  | d + 1, a, x =>
    (d ≤ 7 && spanOk a (a + 2 ^ (d + 2)) x (chunk (d + 1) a / Nat.gcd x (chunk (d + 1) a))) ||
      (test d a x &&
        test d (Nat.add a (Nat.pow 2 (Nat.succ d))) (x * (chunk d a / Nat.gcd x (chunk d a))))

private lemma chunk_eq (d i : ℕ) :
    chunk d i = (Ico (i + 1) (i + 2 ^ (d + 1) + 1)).lcm id := by
  induction d generalizing i with
  | zero =>
    have h : Ico (i + 1) (i + 2 ^ (0 + 1) + 1) = {i + 1, i + 1 + 1} := by ext; simp; omega
    rw [h, lcm_insert, lcm_singleton, normalize_eq]
    exact (Nat.Coprime.lcm_eq_mul (m := i + 1) (n := i + 1 + 1) (by simp)).symm
  | succ d ih =>
    rw [chunk_succ, ih, ih,
      show i + 2 ^ (d + 1 + 1) + 1 = i + 2 ^ (d + 1) + 2 ^ (d + 1) + 1 by ring,
      ← Ico_union_Ico_eq_Ico (Nat.succ_le_succ (Nat.le_add_right i (2 ^ (d + 1))))
        (Nat.succ_le_succ (Nat.le_add_right (i + 2 ^ (d + 1)) (2 ^ (d + 1)))), lcm_union]
    rfl

private lemma lcmUpto_eq (n : ℕ) : Nat.lcmUpto n = (Ico 1 (n + 1)).lcm id := by
  have h : Icc 1 n = Ico 1 (n + 1) := by ext; simp
  rw [Nat.lcmUpto, h]

private lemma lcmUpto_add (a s : ℕ) :
    Nat.lcmUpto (a + 2 ^ (s + 1)) = Nat.lcm (Nat.lcmUpto a) (chunk s a) := by
  rw [lcmUpto_eq, lcmUpto_eq, chunk_eq,
    ← Ico_union_Ico_eq_Ico (show 1 ≤ a + 1 by omega)
      (Nat.succ_le_succ (Nat.le_add_right a (2 ^ (s + 1)))),
    lcm_union]
  rfl

private lemma lcmUpto_add' (a s : ℕ) : Nat.lcmUpto (a + 2 ^ (s + 1)) =
    Nat.lcmUpto a * (chunk s a / Nat.gcd (Nat.lcmUpto a) (chunk s a)) := by
  rw [lcmUpto_add, Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]

private lemma psi_lower {n l : ℕ} (h : 2 ^ l ≤ Nat.lcmUpto n) :
    0.6931471 * (l : ℝ) ≤ psi n := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have hx : (2 : ℝ) ^ l ≤ (Nat.lcmUpto n : ℝ) := by exact_mod_cast h
  calc _ ≤ Real.log 2 * (l : ℝ) := mul_le_mul_of_nonneg_right
          (by linarith [Real.log_two_gt_d9]) (by positivity)
    _ = Real.log ((2 : ℝ) ^ l) := by rw [Real.log_pow, mul_comm]
    _ ≤ _ := Real.log_le_log (by positivity) hx

private lemma psi_upper {n r : ℕ} (h : Nat.lcmUpto n ≤ 2 ^ r) :
    psi n ≤ 0.6931472 * (r : ℝ) := by
  rw [Chebyshev.psi_eq_log_lcmUpto]
  have hx : (Nat.lcmUpto n : ℝ) ≤ 2 ^ r := by exact_mod_cast h
  calc _ ≤ Real.log ((2 : ℝ) ^ r) := Real.log_le_log
          (by exact_mod_cast Nat.lcmUpto_pos n) hx
    _ = Real.log 2 * (r : ℝ) := by rw [Real.log_pow, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (by positivity)

private lemma span_sound {a b q : ℕ} {v : ℝ} (ha : a ≤ v) (hb : v < b)
    (hq : Nat.lcmUpto b = Nat.lcmUpto a * q) (h : spanOk a b (Nat.lcmUpto a) q = true) :
    |psi v - (⌊v⌋₊ : ℝ)| ≤ 0.75 * √v := by
  have hv0 := (Nat.cast_nonneg (α := ℝ) a).trans ha
  let e := (9 * a).sqrt / 4
  have hs : ∃ l r : ℕ, 16 * e ^ 2 ≤ 9 * a ∧ 10000000 * b ≤ 6931471 * l + 10000000 * e ∧
      6931472 * r ≤ 10000000 * (a + e) ∧ 1000 ≤ r ∧ 1 ≤ Nat.lcmUpto a >>> l ∧
      (Nat.lcmUpto a >>> (r - 1000) + 1) * q ≤ 2 ^ 1000 := by
    simp only [spanOk, decide_eq_true_eq] at h
    exact ⟨_, _, h⟩
  obtain ⟨l, r, he, hl, hr, h1000, hx, hy⟩ := hs
  rw [Nat.shiftRight_eq_div_pow] at hx hy
  have hx' : 2 ^ l ≤ Nat.lcmUpto a := (Nat.div_pos_iff.mp hx).2
  have hy' : Nat.lcmUpto b ≤ 2 ^ r := by
    have hm := Nat.mul_le_mul_right q
      (Nat.lt_mul_div_succ (Nat.lcmUpto a) (Nat.two_pow_pos (r - 1000))).le
    rw [← hq, mul_assoc] at hm
    refine hm.trans ((Nat.mul_le_mul_left _ hy).trans_eq ?_)
    rw [← pow_add, Nat.sub_add_cancel h1000]
  have hl' := (Nat.cast_le (α := ℝ)).mpr hl
  have hr' := (Nat.cast_le (α := ℝ)).mpr hr
  have he' := (Nat.cast_le (α := ℝ)).mpr he
  push_cast at hl' hr' he'
  have hleft := (psi_lower hx').trans (Chebyshev.psi_mono ha)
  have hright := (Chebyshev.psi_mono hb.le).trans (psi_upper hy')
  have hfa : (a : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast (Nat.le_floor ha)
  have hfb := (Nat.floor_le hv0).trans hb.le
  refine le_trans (b := (e : ℝ)) ?_ ?_
  · rw [abs_le]
    constructor <;> linarith
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [he', ha, Real.sq_sqrt hv0]

private lemma test_sound {d a : ℕ} (h : test d a (Nat.lcmUpto a) = true)
    {v : ℝ} (ha : a ≤ v) (hb : v < ((a + 2 ^ (d + 1) : ℕ) : ℝ)) :
    |psi v - (⌊v⌋₊ : ℝ)| ≤ 0.75 * √v := by
  induction d generalizing a with
  | zero => exact span_sound ha hb (lcmUpto_add' a 0) h
  | succ d ih =>
    simp only [test, Nat.add_eq, Nat.pow_eq, Nat.succ_eq_add_one, Bool.or_eq_true, Bool.and_eq_true,
      ← lcmUpto_add'] at h
    rcases h with h | h
    · exact span_sound ha hb (lcmUpto_add' a (d + 1)) h.2
    rcases lt_or_ge v ((a + 2 ^ (d + 1) : ℕ) : ℝ) with hlt | hge
    · exact ih h.1 ha hlt
    · refine ih h.2 hge ?_
      rwa [show a + 2 ^ (d + 1) + 2 ^ (d + 1) = a + 2 ^ (d + 1 + 1) by ring]

-- Check the certificates one after the other to bound the kernel's memory.
set_option Elab.async false

private lemma test13 : test 12 (2 ^ 13) (chunk 12 0) = true := by decide +kernel

private lemma test14 : test 13 (2 ^ 14) (chunk 13 0) = true := by decide +kernel

private lemma test15 : test 14 (2 ^ 15) (chunk 14 0) = true := by decide +kernel

private lemma test16 : test 15 (2 ^ 16) (chunk 15 0) = true := by decide +kernel

private lemma test17 : test 16 (2 ^ 17) (chunk 16 0) = true := by decide +kernel

private lemma test18 : test 17 (2 ^ 18) (chunk 17 0) = true := by decide +kernel

private lemma test19 : test 18 (2 ^ 19) (chunk 18 0) = true := by decide +kernel

/-- **Square-root error bound for Chebyshev's psi function on a finite range.**
Let $\psi(v)=\sum_{n\le v}\Lambda(n)$, where $\Lambda$ is the von Mangoldt function. For every real
number $v$ with $8192\le v<2^{20}$, $|\psi(v)-\lfloor v\rfloor|\le0.75\sqrt v$. -/
public theorem abs_psi_sub_floor_le_mul_sqrt {v : ℝ} (hv : 8192 ≤ v) (hu : v < 2 ^ 20) :
    |psi v - (⌊v⌋₊ : ℝ)| ≤ 0.75 * √v := by
  let i := ⌊v⌋₊.log2
  have hv0 : 0 < v := by linarith
  have hn : ⌊v⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by linarith)).ne'
  have hi : i < 20 := (Nat.log2_lt hn).mpr ((Nat.floor_lt hv0.le).mpr (by exact_mod_cast hu))
  have hi' : 13 ≤ i := (Nat.le_log2 hn).mpr (Nat.le_floor (by norm_num; exact hv))
  have hc : test (i - 1) (2 ^ i) (chunk (i - 1) 0) = true := by
    interval_cases i
    · exact test13
    · exact test14
    · exact test15
    · exact test16
    · exact test17
    · exact test18
    · exact test19
  rw [chunk_eq, zero_add, zero_add, ← lcmUpto_eq, Nat.sub_add_cancel (by omega)] at hc
  refine test_sound hc ?_ ?_
  · exact ((Nat.cast_le (α := ℝ)).mpr (Nat.log2_self_le hn)).trans (Nat.floor_le hv0.le)
  · have h : ⌊v⌋₊ < 2 ^ (i + 1) := Nat.lt_log2_self
    rw [Nat.sub_add_cancel (by omega), ← mul_two, ← pow_succ]
    exact (Nat.floor_lt hv0.le).mp h

private noncomputable def upto : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, n =>
    if n < 2 ^ (d + 1) then upto d n
    else Nat.lcm (upto d (n - 2 ^ (d + 1))) (chunk d (n - 2 ^ (d + 1)))

private lemma upto_eq {d n : ℕ} (hn : n < 2 ^ (d + 1)) : upto d n = Nat.lcmUpto n := by
  induction d generalizing n with
  | zero => interval_cases n <;> rfl
  | succ d ih =>
    rw [upto]
    rw [pow_succ] at hn
    split
    · exact ih (by assumption)
    · rw [ih (by omega), ← lcmUpto_add, Nat.sub_add_cancel (by omega)]

private lemma at_point (n l r : ℕ) (h : n < 2 ^ 16 ∧ 2 ^ l ≤ upto 15 n ∧ upto 15 n ≤ 2 ^ r) :
    0.6931471 * (l : ℝ) ≤ psi n ∧ psi n ≤ 0.6931472 * (r : ℝ) := by
  rw [upto_eq h.1] at h
  exact ⟨psi_lower h.2.1, psi_upper h.2.2⟩

private lemma extra (v : ℝ) (hv : 0 ≤ v) (a b c d : ℕ)
    (ha : (a : ℝ) ^ 2 ≤ v) (hb : v ≤ (b : ℝ) ^ 2) (hc : v ≤ (c : ℝ) ^ 3) (hd : v ≤ (d : ℝ) ^ 5) :
    psi a ≤ psi v - theta v ∧ psi v - theta v ≤ psi b + psi c + psi d := by
  have h₁ : (a : ℝ) ≤ v ^ (2 : ℝ)⁻¹ := by
    rw [Real.le_rpow_inv_iff_of_pos (by positivity) hv (by norm_num), Real.rpow_two]
    exact ha
  have h₂ : v ^ (2 : ℝ)⁻¹ ≤ (b : ℝ) := by
    rw [Real.rpow_inv_le_iff_of_pos hv (by positivity) (by norm_num), Real.rpow_two]
    exact hb
  have h₃ : v ^ (3 : ℝ)⁻¹ ≤ (c : ℝ) := by
    rw [Real.rpow_inv_le_iff_of_pos hv (by positivity) (by norm_num)]
    simpa using (show v ≤ (c : ℝ) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]; exact hc)
  have h₅ : v ^ (5 : ℝ)⁻¹ ≤ (d : ℝ) := by
    rw [Real.rpow_inv_le_iff_of_pos hv (by positivity) (by norm_num)]
    simpa using (show v ≤ (d : ℝ) ^ ((5 : ℕ) : ℝ) by rw [Real.rpow_natCast]; exact hd)
  constructor
  · refine (Chebyshev.psi_mono h₁).trans (le_trans ?_
      (Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi hv))
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Chebyshev.psi_nonneg _))
      (Chebyshev.psi_nonneg _)
  · exact (Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi v).trans
      (add_le_add (add_le_add (Chebyshev.psi_mono h₂) (Chebyshev.psi_mono h₃))
        (Chebyshev.psi_mono h₅))

/-- **Bounds for Chebyshev's theta function at 1024.**
The sum $\theta(1024)$ of $\log p$ over the primes $p\le1024$ satisfies
$970\le\theta(1024)\le1030$. -/
public theorem theta_1024_bounds : 970 ≤ theta 1024 ∧ theta 1024 ≤ 1030 := by
  have h := extra 1024 (by norm_num) 32 32 11 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h₁ := at_point 1024 1478 1479 (by decide +kernel)
  have h₂ := at_point 32 47 48 (by decide +kernel)
  have h₃ := at_point 11 14 15 (by decide +kernel)
  have h₄ := at_point 4 3 4 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at *
  constructor <;> linarith

private lemma dyadic (k a b c d l r s t x y : ℕ)
    (h : (a ^ 2 ≤ 2 ^ k ∧ 2 ^ (k + 1) ≤ b ^ 2 ∧ 2 ^ (k + 1) ≤ c ^ 3 ∧ 2 ^ (k + 1) ≤ d ^ 5) ∧
      (a < 2 ^ 16 ∧ b < 2 ^ 16 ∧ c < 2 ^ 16 ∧ d < 2 ^ 16) ∧
      (2 ^ l ≤ upto 15 a ∧ upto 15 b ≤ 2 ^ r ∧ upto 15 c ≤ 2 ^ s ∧ upto 15 d ≤ 2 ^ t) ∧
      10000000 * x ≤ 6931471 * l ∧ 6931472 * (r + s + t) ≤ 10000000 * y)
    {v : ℝ} (hv : 2 ^ k ≤ v) (hu : v < 2 ^ (k + 1)) :
    (x : ℝ) ≤ psi v - theta v ∧ psi v - theta v ≤ y := by
  obtain ⟨⟨ha, hb, hc, hd⟩, ⟨ha', hb', hc', hd'⟩, ⟨hl, hr, hs, ht⟩, hx, hy⟩ := h
  rw [upto_eq ha'] at hl
  rw [upto_eq hb'] at hr
  rw [upto_eq hc'] at hs
  rw [upto_eq hd'] at ht
  obtain ⟨h₁, h₂⟩ := extra v ((by positivity : (0 : ℝ) ≤ 2 ^ k).trans hv) a b c d
    ((by exact_mod_cast ha : (a : ℝ) ^ 2 ≤ 2 ^ k).trans hv)
    (hu.le.trans (by exact_mod_cast hb)) (hu.le.trans (by exact_mod_cast hc))
    (hu.le.trans (by exact_mod_cast hd))
  have hx' := (Nat.cast_le (α := ℝ)).mpr hx
  have hy' := (Nat.cast_le (α := ℝ)).mpr hy
  push_cast at hx' hy'
  constructor
  · linarith only [h₁, hx', psi_lower hl]
  · linarith only [h₂, hy', psi_upper hr, psi_upper hs, psi_upper ht]

/-- **Bounds for the difference of Chebyshev's psi and theta functions on seven dyadic intervals.**
Let $\theta(v)=\sum_{p\le v}\log p$, the sum running over primes, and
$\psi(v)=\sum_{n\le v}\Lambda(n)$, where $\Lambda$ is the von Mangoldt function. For each of the
seven triples $(k,c,d)$ equal to $(20,1000,1650)$, $(21,1250,2500)$, $(22,2000,3400)$,
$(23,2850,4800)$, $(24,3950,6800)$, $(25,5500,9400)$ and $(26,8000,13000)$, every real number $v$
with $2^k\le v<2^{k+1}$ satisfies $c\le\psi(v)-\theta(v)\le d$. -/
public theorem psi_sub_theta_dyadic_bounds :
    ∀ k : ℕ, ∀ c d : ℝ, (k, c, d) ∈ [(20, 1000, 1650), (21, 1250, 2500), (22, 2000, 3400),
        (23, 2850, 4800), (24, 3950, 6800), (25, 5500, 9400), (26, 8000, 13000)] →
      ∀ v : ℝ, 2 ^ k ≤ v → v < 2 ^ (k + 1) →
        c ≤ psi v - theta v ∧ psi v - theta v ≤ d := by
  intro k c d h v hv hu
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact_mod_cast dyadic 20 1024 1449 128 32 1478 2073 184 48 1000 1650 (by decide +kernel) hv hu
  · exact_mod_cast dyadic 21 1448 2048 256 32 2072 2945 363 48 1250 2500 (by decide +kernel) hv hu
  · exact_mod_cast dyadic 22 2048 2897 256 32 2944 4203 363 48 2000 3400 (by decide +kernel) hv hu
  · exact_mod_cast dyadic 23 2896 4096 256 32 4191 5925 363 48 2850 4800 (by decide +kernel) hv hu
  · exact_mod_cast dyadic 24 4096 5793 512 32 5924 8352 743 48 3950 6800 (by decide +kernel) hv hu
  · exact_mod_cast dyadic 25 5792 8192 512 64 8351 11797 743 90 5500 9400 (by decide +kernel) hv hu
  · exact_mod_cast dyadic 26 8192 11586 512 64 11796 16663 743 90 8000 13000 (by decide +kernel)
      hv hu

end MetaMathlibExt.ChebyshevFiniteRange
