/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Primorial
public import MathlibExt.NumberTheory.PrimeCounting.DusartMertensReciprocalSumDefs
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsup
import MathlibExt.NumberTheory.PrimeCounting.WeakPNTArithmeticProgression

/-!
# Eventual bound for $C(k)B(k)$ by $e^\gamma \log\log$ of a primorial quotient

This file proves `MetaMathlibExt.exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_log`: for
$j \in \{1, 2, 3\}$ and all large $k$, $C(k)\,B(k) < e^{\gamma} \log\log(p_{k+1}\# / p_j)$, where
$C(k)$ involves the Meissel–Mertens constant $c_1$ and $B(k)$ is a product of $p^2/(p^2 - 1)$ over
the first $k + 1$ primes other than $p_j$.

The proof has four steps.

* The limit defining $c_1$ exists. Mertens' estimate
  $\sum_{n \le x} \Lambda(n)/n = \log x + O(1)$
  (`Chebyshev.exists_abs_sum_residueClass_div_sub_log_le` for the modulus one) and summation by
  parts show that $\sum_{n \le N} \Lambda(n)/(n \log n) - \log\log N$ converges. The prime powers
  $p^k$ with $k \ge 2$ add a nondecreasing sum, which is at most $\sum_p 1/(p(p-1)) \le 1$.
* Gronwall's theorem (`gronwall_sigma_limsup`), applied to $\sigma(n)/n$ for $n = (N\#)^{21}$, gives
  $\sum_{p \le N} -\log(1 - 1/p) \le \gamma + 10^{-5} + \log\log N + o(1)$. Since
  $1/p + \log(1 - 1/p) \le 0$, this yields
  $c_1 \le \gamma + \sum_{p \le 13} (1/p + \log(1 - 1/p)) + 10^{-5}$.
* $B(k)$ is at most $22/21$ times the product of $p^2/(p^2 - 1)$ over the primes $p \le 13$ other
  than $p_j$. The factor $22/21$ bounds the product over the odd $n = 2m + 1 \ge 15$, using
  $n^2/(n^2 - 1) \le (1 + 1/(3m))/(1 + 1/(3(m + 1)))$.
* For $p_j \in \{2, 3, 5\}$ these bounds give $e^{c_1 - 1/p_j} B(k) \le \kappa e^{\gamma}$ with an
  explicit $\kappa < 1$, checked with a Taylor bound for the exponential. For $k \ge 12$, with
  $u = \log(k + 1) \ge 2$, $\log L(k) \le u + \log 2 + \log u$ and $\log L^-(k) \ge u$, and
  $\log\log(p_{k+1}\#/p_j) \ge \log((k + 1)/2) = u - \log 2$, because $p_{k+1}\# \ge 2^{k+1}$ and
  $p_j \le 5$ give $\log(p_{k+1}\#/p_j) \ge (k + 1)/2$. Finally,
  $\kappa (u + \log 2 + \log u) e^{5/u} < u - \log 2$ for all large $u$, so the threshold $K$ is
  the larger of $12$ and a point past which $\log(k + 1)$ is that large.

## References

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
  Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Theorem 2.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Topology Real Finset
open scoped ArithmeticFunction.vonMangoldt

private lemma exists_abs_sum_vonMangoldt_div_sub_log_le :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(∑ m ∈ Ioc 0 n, Λ m / (m : ℝ)) - log n| ≤ C := by
  obtain ⟨C, hC⟩ := Chebyshev.exists_abs_sum_residueClass_div_sub_log_le
    (q := 1) (1 : ZMod 1) isUnit_one
  refine ⟨C, fun n hn => ?_⟩
  have h := hC n (by exact_mod_cast hn)
  have hres : ∀ m : ℕ, ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1) m = Λ m :=
    fun m => Set.indicator_of_mem (Subsingleton.elim (m : ZMod 1) 1) _
  simpa [hres, Nat.floor_natCast] using h

/-- `∑_{0 < m ≤ n} Λ(m)/m`. -/
private noncomputable def vSum (n : ℕ) : ℝ := ∑ m ∈ Ioc 0 n, Λ m / (m : ℝ)

/-- `∑_{0 < m ≤ n} Λ(m)/(m log m)`. -/
private noncomputable def aSum (n : ℕ) : ℝ := ∑ m ∈ Ioc 0 n, Λ m / ((m : ℝ) * log m)

/-- The defect between `log log (m + 1) - log log m` and `1 - log m / log (m + 1)`. -/
private noncomputable def dTerm (m : ℕ) : ℝ :=
  if 2 ≤ m then log (log ((m : ℝ) + 1)) - log (log m) - (1 - log m / log ((m : ℝ) + 1)) else 0

/-- The Mertens remainder at `m` against the decrease of `1 / log`. -/
private noncomputable def eTerm (m : ℕ) : ℝ :=
  if 2 ≤ m then (vSum m - log m) * (1 / log m - 1 / log ((m : ℝ) + 1)) else 0

private lemma aSum_sub_log_log_eq (n : ℕ) (hn : 2 ≤ n) :
    aSum n - log (log n) = 1 - log (log 2) + (vSum n - log n) / log n -
      ∑ m ∈ range n, dTerm m + ∑ m ∈ range n, eTerm m := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : Λ 2 = log 2 := by
      simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
    have hl : log (2 : ℝ) ≠ 0 := (log_pos one_lt_two).ne'
    simp [aSum, vSum, dTerm, eTerm, sum_range_succ, Finset.sum_Ioc_succ_top, h2]
    field_simp
    ring
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ha : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hb : 0 < log ((n : ℝ) + 1) := log_pos (by linarith)
    have hA : aSum (n + 1) = aSum n + Λ (n + 1) / (((n : ℝ) + 1) * log ((n : ℝ) + 1)) := by
      simp [aSum, Finset.sum_Ioc_succ_top]
    have hV : vSum (n + 1) = vSum n + Λ (n + 1) / ((n : ℝ) + 1) := by
      simp [vSum, Finset.sum_Ioc_succ_top]
    rw [sum_range_succ, sum_range_succ, hA, hV]
    have hd : dTerm n = log (log ((n : ℝ) + 1)) - log (log n) -
        (1 - log n / log ((n : ℝ) + 1)) := by simp [dTerm, hn]
    have he : eTerm n = (vSum n - log n) * (1 / log n - 1 / log ((n : ℝ) + 1)) := by
      simp [eTerm, hn]
    rw [hd, he]
    push_cast
    have hN : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    field_simp at ih
    linear_combination (log ((n : ℝ) + 1) * ((n : ℝ) + 1)) * ih

private lemma dTerm_nonneg_le (m : ℕ) :
    0 ≤ dTerm m ∧ dTerm m ≤ (1 / log 2) ^ 2 * (1 / (m : ℝ) ^ 2) := by
  unfold dTerm
  split_ifs with hm
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hl2 : 0 < log (2 : ℝ) := log_pos one_lt_two
    have ha2 : log 2 ≤ log (m : ℝ) := log_le_log two_pos h2
    have ha : 0 < log (m : ℝ) := lt_of_lt_of_le hl2 ha2
    have hab : log (m : ℝ) ≤ log ((m : ℝ) + 1) := log_le_log hm0 (by linarith)
    have hb : 0 < log ((m : ℝ) + 1) := lt_of_lt_of_le ha hab
    set a := log (m : ℝ) with ha_def
    set b := log ((m : ℝ) + 1) with hb_def
    have hba : b - a ≤ 1 / m := by
      have h1 : b - a = log (((m : ℝ) + 1) / m) := by
        rw [log_div (by positivity) hm0.ne']
      rw [h1]
      calc _ ≤ ((m : ℝ) + 1) / m - 1 := log_le_sub_one_of_pos (by positivity)
        _ = 1 / m := by field_simp; ring
    have hlogba : log b - log a = log (b / a) := (log_div hb.ne' ha.ne').symm
    have hup : log (b / a) ≤ b / a - 1 := log_le_sub_one_of_pos (by positivity)
    have hlow : log (a / b) ≤ a / b - 1 := log_le_sub_one_of_pos (by positivity)
    have hlow' : log (b / a) = - log (a / b) := by rw [← log_inv, inv_div]
    constructor
    · rw [hlogba]
      linarith
    · have h1 : log b - log a - (1 - a / b) ≤ (b - a) ^ 2 / (a * b) := by
        rw [hlogba]
        have : b / a - 1 - (1 - a / b) = (b - a) ^ 2 / (a * b) := by field_simp
        linarith
      have h3 : (b - a) ^ 2 / (a * b) ≤ (1 / (m : ℝ)) ^ 2 / (log 2) ^ 2 := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) hba 2) (by positivity)
        nlinarith
      calc _ ≤ _ := h1
        _ ≤ _ := h3
        _ = _ := by ring
  · simp only [le_refl, true_and]
    positivity

private lemma summable_dTerm : Summable dTerm :=
  Summable.of_nonneg_of_le (fun m => (dTerm_nonneg_le m).1) (fun m => (dTerm_nonneg_le m).2)
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _)

/-- The decrease of `1 / log` from `m` to `m + 1`. -/
private noncomputable def wTerm (m : ℕ) : ℝ :=
  if 2 ≤ m then 1 / log m - 1 / log ((m : ℝ) + 1) else 0

private lemma wTerm_nonneg (m : ℕ) : 0 ≤ wTerm m := by
  unfold wTerm
  split_ifs with hm
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have ha : 0 < log (m : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < m))
    have hab : log (m : ℝ) ≤ log ((m : ℝ) + 1) := log_le_log hm0 (by linarith)
    have := one_div_le_one_div_of_le ha hab
    linarith
  · exact le_rfl

private lemma sum_range_wTerm (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ range n, wTerm m = 1 / log 2 - 1 / log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [wTerm, sum_range_succ]
  | succ n hn ih =>
    rw [sum_range_succ, ih]
    simp [wTerm, hn]

private lemma summable_wTerm : Summable wTerm := by
  refine summable_of_sum_range_le (c := 1 / log 2) wTerm_nonneg fun n => ?_
  rcases lt_or_ge n 2 with hn | hn
  · rw [sum_eq_zero fun m hm => by simp only [mem_range] at hm; simp [wTerm, show ¬ 2 ≤ m by omega]]
    have := log_pos (one_lt_two : (1 : ℝ) < 2)
    positivity
  · rw [sum_range_wTerm n hn]
    have : 0 ≤ 1 / log (n : ℝ) := by
      have := log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    linarith

private lemma summable_eTerm : Summable eTerm := by
  obtain ⟨C, hC⟩ := exists_abs_sum_vonMangoldt_div_sub_log_le
  refine Summable.of_norm_bounded (summable_wTerm.mul_left C) fun m => ?_
  unfold eTerm
  split_ifs with hm
  · have hw : wTerm m = 1 / log m - 1 / log ((m : ℝ) + 1) := by simp [wTerm, hm]
    rw [Real.norm_eq_abs, abs_mul, ← hw, abs_of_nonneg (wTerm_nonneg m)]
    exact mul_le_mul_of_nonneg_right (hC m (by omega)) (wTerm_nonneg m)
  · simp [wTerm, hm]

private lemma exists_tendsto_aSum_sub_log_log :
    ∃ L : ℝ, Tendsto (fun n : ℕ => aSum n - log (log n)) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_vonMangoldt_div_sub_log_le
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (vSum n - log n) / log n) atTop (𝓝 0) := by
    have hCl : Tendsto (fun n : ℕ => C / log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    refine squeeze_zero_norm' ?_ hCl
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hC n (by omega)) hl.le
  have h := ((tendsto_const_nhds (x := 1 - log (log (2 : ℝ)))).add h1).sub
    summable_dTerm.hasSum.tendsto_sum_nat |>.add summable_eTerm.hasSum.tendsto_sum_nat
  refine ⟨_, h.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [aSum_sub_log_log_eq n hn]

/-- `∑_{p ≤ n} 1/p`, as in the definition of `meisselMertensConstant`. -/
private noncomputable def recip (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), 1 / (p : ℝ)

private lemma sum_Ioc_one_div_mul_sub_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Ioc 1 n, 1 / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (by omega), ih]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    push_cast
    rw [show (n : ℝ) + 1 - 1 = n by ring]
    field_simp
    ring

private lemma sum_primes_one_div_mul_sub_one_le (n : ℕ) :
    ∑ p ∈ Finset.filter Nat.Prime (Ioc 0 n), 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc _ ≤ ∑ m ∈ Ioc 1 n, 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_filter, mem_Ioc] at hp ⊢
          exact ⟨hp.2.one_lt, hp.1.2⟩
        · intro m hm _
          simp only [mem_Ioc] at hm
          have : (1 : ℝ) < m := by exact_mod_cast hm.1
          have : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
          positivity
    _ = 1 - 1 / n := sum_Ioc_one_div_mul_sub_one n hn
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / n := by positivity
        linarith

private lemma geom_tail_le (p K : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Ioc 1 K, (1 / (p : ℝ)) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hI : Ioc 1 K = Ico 2 (K + 1) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hI]
  calc _ ≤ (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) :=
        geom_sum_Ico_le_of_lt_one (by positivity) (by
          rw [div_lt_one (by linarith)]
          linarith)
    _ = _ := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        have : (p : ℝ) ≠ 0 := by linarith
        field_simp

private lemma aSum_sub_recip_le (n : ℕ) : aSum n - recip n ≤ 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · have h1 : recip n = 0 := sum_eq_zero fun p hp => by
      simp only [mem_filter, mem_range] at hp
      have := hp.2.two_le
      omega
    have h2 : aSum n = 0 := sum_eq_zero fun m hm => by
      simp only [mem_Ioc] at hm
      obtain rfl : m = 1 := by omega
      simp
    rw [h1, h2]
    norm_num
  have hrecip : recip n = ∑ p ∈ Finset.filter Nat.Prime (Ioc 0 n), 1 / (p : ℝ) := by
    rw [recip, ← Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_Ioc_zero]
  have hA : aSum n = ∑ m ∈ Ioc 0 ⌊(n : ℝ)⌋₊ with IsPrimePow m, Λ m / ((m : ℝ) * log m) := by
    rw [Nat.floor_natCast, sum_filter_of_ne]
    · rfl
    · intro m _ hm
      exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (div_ne_zero_iff.mp hm).1
  have key := Chebyshev.sum_PrimePow_eq_sum_sum (fun m : ℕ => Λ m / ((m : ℝ) * log m))
    (Nat.cast_nonneg (α := ℝ) n)
  have hK : 1 ≤ ⌊log (n : ℝ) / log 2⌋₊ := by
    rw [Nat.one_le_floor_iff, one_le_div (log_pos one_lt_two)]
    exact log_le_log two_pos (by exact_mod_cast hn)
  rw [hA, key, Finset.Icc_eq_cons_Ioc hK, sum_cons]
  have h1 : (∑ p ∈ Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ))⌋₊ with p.Prime,
      Λ (p ^ 1) / (((p ^ 1 : ℕ) : ℝ) * log ((p ^ 1 : ℕ) : ℝ))) = recip n := by
    rw [hrecip]
    simp only [Nat.cast_one, div_one, rpow_one, Nat.floor_natCast, pow_one]
    refine sum_congr rfl fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    have hl : log (p : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp'.one_lt)).ne'
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp']
    field_simp
  rw [h1, add_sub_cancel_left]
  calc _ ≤ ∑ k ∈ Ioc 1 ⌊log (n : ℝ) / log 2⌋₊, ∑ p ∈ Finset.filter Nat.Prime (Ioc 0 n),
        (1 / (p : ℝ)) ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (mem_Ioc.mp hk).1
        calc _ ≤ ∑ p ∈ Ioc 0 ⌊(n : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ with p.Prime,
              (1 / (p : ℝ)) ^ k := by
              refine sum_le_sum fun p hp => ?_
              have hp' := (mem_filter.mp hp).2
              have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
              have hl : 0 < log (p : ℝ) := log_pos hp1
              rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                ArithmeticFunction.vonMangoldt_apply_prime hp', Nat.cast_pow, Real.log_pow]
              have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
              rw [div_pow, one_pow]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              calc log (p : ℝ) * (p : ℝ) ^ k = 1 * ((p : ℝ) ^ k * log p) := by ring
                _ ≤ (k : ℝ) * ((p : ℝ) ^ k * log p) :=
                    mul_le_mul_of_nonneg_right hkr (by positivity)
                _ = _ := by ring
          _ ≤ _ := by
              apply sum_le_sum_of_subset_of_nonneg
              · apply filter_subset_filter
                apply Ioc_subset_Ioc_right
                apply Nat.floor_le_of_le
                calc (n : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) := by
                      apply rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
                      rw [div_le_one (by positivity)]
                      exact_mod_cast (by omega : 1 ≤ k)
                  _ = n := rpow_one _
              · intros
                positivity
    _ = ∑ p ∈ Finset.filter Nat.Prime (Ioc 0 n), ∑ k ∈ Ioc 1 ⌊log (n : ℝ) / log 2⌋₊,
        (1 / (p : ℝ)) ^ k := sum_comm
    _ ≤ ∑ p ∈ Finset.filter Nat.Prime (Ioc 0 n), 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
        sum_le_sum fun p hp => geom_tail_le p _ (mem_filter.mp hp).2.two_le
    _ ≤ 1 := sum_primes_one_div_mul_sub_one_le n

private lemma recip_succ (n : ℕ) :
    recip (n + 1) = recip n + if (n + 1).Prime then 1 / ((n : ℝ) + 1) else 0 := by
  rw [recip, recip, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [sum_insert (by simp)]
    push_cast
    ring
  · simp

private lemma aSum_succ (n : ℕ) :
    aSum (n + 1) = aSum n + Λ (n + 1) / (((n : ℝ) + 1) * log ((n : ℝ) + 1)) := by
  simp [aSum, Finset.sum_Ioc_succ_top]

private lemma monotone_aSum_sub_recip : Monotone fun n => aSum n - recip n := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [aSum_succ, recip_succ]
  split_ifs with h
  · have hl : 0 < log ((n : ℝ) + 1) := log_pos (by exact_mod_cast h.one_lt)
    have : Λ (n + 1) = log ((n : ℝ) + 1) := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime h]
      push_cast
      rfl
    rw [this]
    have : log ((n : ℝ) + 1) / (((n : ℝ) + 1) * log ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      field_simp
    linarith
  · have : 0 ≤ Λ (n + 1) / (((n : ℝ) + 1) * log ((n : ℝ) + 1)) := by
      have := log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      have := ArithmeticFunction.vonMangoldt_nonneg (n := n + 1)
      positivity
    linarith

/-- The sum of the reciprocals of primes up to `n`, minus `log (log n)`, tends to the
Meissel–Mertens constant as `n` tends to infinity through the natural numbers. -/
public theorem tendsto_sum_primesLE_one_div_sub_log_log :
    Tendsto (fun n : ℕ => (∑ p ∈ n.primesLE, 1 / (p : ℝ)) - log (log n))
      atTop (𝓝 meisselMertensConstant) := by
  change Tendsto (fun n : ℕ => recip n - log (log n)) atTop (𝓝 meisselMertensConstant)
  obtain ⟨L, hL⟩ := exists_tendsto_aSum_sub_log_log
  have hD := tendsto_atTop_ciSup monotone_aSum_sub_recip
    ⟨1, by rintro _ ⟨n, rfl⟩; exact aSum_sub_recip_le n⟩
  have h : Tendsto (fun n : ℕ => recip n - log (log n)) atTop
      (𝓝 (L - ⨆ n, (aSum n - recip n))) := by
    refine (hL.sub hD).congr fun n => ?_
    ring
  have hm : meisselMertensConstant = L - ⨆ n, (aSum n - recip n) := h.limUnder_eq
  rw [hm]
  exact h

private lemma eventually_sigma_div_lt (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / ((n : ℝ) * log (log n)) <
      exp eulerMascheroniConstant + ε := by
  have h :=
    MathlibExt.NumberTheory.ArithmeticFunction.GronwallSigmaLimsupWanted.gronwall_sigma_limsup
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ =>
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / ((n : ℝ) * log (log n))) := by
    by_contra hnb
    have h0 := Real.limsup_of_not_isBoundedUnder hnb
    rw [h] at h0
    exact (exp_pos _).ne' h0
  exact eventually_lt_of_limsup_lt (by rw [h]; linarith) hb

private lemma sigma_primorial_pow_div (n a : ℕ) :
    ((ArithmeticFunction.sigma 1 (primorial n ^ a) : ℕ) : ℝ) / ((primorial n ^ a : ℕ) : ℝ) =
      ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)),
        (1 - (1 / (p : ℝ)) ^ (a + 1)) / (1 - 1 / (p : ℝ)) := by
  have hN : primorial n ^ a = ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p ^ a := by
    rw [primorial_eq_prod_primesLE, Nat.primesLE_eq_filter_range, Finset.prod_pow]
  rw [hN, ArithmeticFunction.IsMultiplicative.map_prod _
    ArithmeticFunction.isMultiplicative_sigma _ ?_]
  · push_cast
    rw [← Finset.prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp']
    push_cast
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    rw [geom_sum_eq hp1.ne', div_pow, one_pow]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  · intro p hp q hq hpq
    exact Nat.Coprime.pow _ _
      ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq)

/-- The finite part `∑_{p ≤ 13} (1/p + log (1 - 1/p))`. -/
private noncomputable def smallSum : ℝ :=
  ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (1 / (p : ℝ) + log (1 - 1 / (p : ℝ)))

private lemma recip_le_log_sigma_div (n a : ℕ) (hn : 13 ≤ n) (ha : 1 ≤ a) :
    recip n ≤ smallSum + log (((ArithmeticFunction.sigma 1 (primorial n ^ a) : ℕ) : ℝ) /
      ((primorial n ^ a : ℕ) : ℝ)) + 2 * (1 / 2 : ℝ) ^ (a - 1) := by
  set P := Finset.filter Nat.Prime (Finset.range (n + 1)) with hP
  have hpos : ∀ p ∈ P, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast (mem_filter.mp hp).2.two_le
  have hsub : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ P := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    simp only [hP, mem_filter, mem_range]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩
  -- the part with `1/p + log (1 - 1/p)`
  have h1 : ∑ p ∈ P, (1 / (p : ℝ) + log (1 - 1 / (p : ℝ))) ≤ smallSum := by
    rw [smallSum, ← sum_sdiff hsub]
    have : ∑ p ∈ P \ ({2, 3, 5, 7, 11, 13} : Finset ℕ),
        (1 / (p : ℝ) + log (1 - 1 / (p : ℝ))) ≤ 0 := by
      refine sum_nonpos fun p hp => ?_
      have h2 := hpos p (mem_sdiff.mp hp).1
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / p by
        rw [sub_pos, div_lt_one (by linarith)]; linarith)
      linarith
    linarith
  -- the logarithm of `σ(N)/N`
  rw [sigma_primorial_pow_div, Real.log_prod]
  swap
  · intro p hp
    have h2 := hpos p hp
    have hx : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    have hx0 : 0 < 1 / (p : ℝ) := by positivity
    have : (1 / (p : ℝ)) ^ (a + 1) < 1 := pow_lt_one₀ hx0.le (by linarith) (by omega)
    apply div_ne_zero <;> linarith
  rw [← hP]
  have h3 : ∀ p ∈ P, -log (1 - 1 / (p : ℝ)) - 2 * (1 / (p : ℝ)) ^ (a + 1) ≤
      log ((1 - (1 / (p : ℝ)) ^ (a + 1)) / (1 - 1 / (p : ℝ))) := by
    intro p hp
    have h2 := hpos p hp
    have hx : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    have hx0 : 0 < 1 / (p : ℝ) := by positivity
    set y := (1 / (p : ℝ)) ^ (a + 1) with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 / 2 := by
      calc y ≤ 1 / (p : ℝ) := pow_le_of_le_one hx0.le (by linarith) (by omega)
        _ ≤ 1 / 2 := hx
    rw [log_div (by linarith) (by linarith)]
    have := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - y by linarith)
    have : (1 : ℝ) - y ≠ 0 := by linarith
    have h4 : -(2 * y) ≤ 1 - (1 - y)⁻¹ := by
      rw [show 1 - (1 - y)⁻¹ = -(y / (1 - y)) by field_simp; ring, neg_le_neg_iff,
        div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h5 : ∑ p ∈ P, (1 / (p : ℝ)) ^ (a + 1) ≤ (1 / 2 : ℝ) ^ (a - 1) := by
    calc _ ≤ ∑ p ∈ P, (1 / 2 : ℝ) ^ (a - 1) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          refine sum_le_sum fun p hp => ?_
          have h2 := hpos p hp
          have hx : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
          rw [show a + 1 = (a - 1) + 2 by omega, pow_add]
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) hx _) _ (by positivity)
            (by positivity)
          rw [div_pow, one_pow, one_div_le_one_div (by positivity) (by nlinarith)]
          nlinarith
      _ = (1 / 2 : ℝ) ^ (a - 1) * ∑ p ∈ P, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [mul_sum]
      _ ≤ (1 / 2 : ℝ) ^ (a - 1) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hP, ← Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_Ioc_zero]
          exact sum_primes_one_div_mul_sub_one_le n
      _ = _ := mul_one _
  have h6 := sum_le_sum h3
  rw [sum_sub_distrib, ← mul_sum, sum_neg_distrib] at h6
  have h7 : recip n = ∑ p ∈ P, (1 / (p : ℝ) + log (1 - 1 / (p : ℝ))) -
      ∑ p ∈ P, log (1 - 1 / (p : ℝ)) := by
    rw [← sum_sub_distrib]
    simp [recip, hP]
  linarith

private lemma meisselMertensConstant_le :
    meisselMertensConstant ≤ eulerMascheroniConstant + smallSum + 1 / 10 ^ 5 := by
  set ε : ℝ := 1 / 10 ^ 6 with hε
  set c : ℝ := log ((21 : ℝ) * log 4) with hc
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, recip n - log (log n) ≤
      smallSum + 2 * (1 / 2 : ℝ) ^ (21 - 1) + log (exp eulerMascheroniConstant + ε) +
        (log (log n + c) - log (log n)) := by
    have hN : Tendsto (fun n : ℕ => primorial n ^ 21) atTop atTop :=
      tendsto_atTop_mono (fun n => le_trans le_primorial_self (Nat.le_self_pow (by norm_num) _))
        tendsto_id
    filter_upwards [hN.eventually (eventually_sigma_div_lt ε (by norm_num)),
      eventually_ge_atTop 13] with n hn h13
    have hrec := recip_le_log_sigma_div n 21 h13 (by norm_num)
    set N : ℕ := primorial n ^ 21 with hNdef
    have hNn : n ≤ N := le_trans le_primorial_self (Nat.le_self_pow (by norm_num) _)
    have hN13 : (13 : ℝ) ≤ N := by exact_mod_cast le_trans h13 hNn
    have hlogN : 1 < log (N : ℝ) := by
      rw [lt_log_iff_exp_lt (by linarith)]
      linarith [exp_one_lt_d9]
    have hloglogN : 0 < log (log (N : ℝ)) := log_pos hlogN
    have hσ : 0 < ((ArithmeticFunction.sigma 1 N : ℕ) : ℝ) / (N : ℝ) := by
      have := ArithmeticFunction.sigma_pos 1 N (pow_ne_zero _ (primorial_ne_zero n))
      positivity
    have h1 : ((ArithmeticFunction.sigma 1 N : ℕ) : ℝ) / (N : ℝ) <
        (exp eulerMascheroniConstant + ε) * log (log (N : ℝ)) := by
      rw [div_lt_iff₀ (by positivity)] at hn
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h2 := log_lt_log hσ h1
    rw [log_mul (by positivity) hloglogN.ne'] at h2
    -- `log N ≤ 21 n log 4`
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h3 : log (N : ℝ) ≤ (n : ℝ) * ((21 : ℝ) * log 4) := by
      rw [hNdef, Nat.cast_pow, Real.log_pow]
      have h4 : log (primorial n : ℝ) ≤ n * log 4 := by
        rw [← Real.log_pow]
        apply log_le_log (by exact_mod_cast primorial_pos n)
        exact_mod_cast (primorial_lt_four_pow n (by omega)).le
      push_cast
      nlinarith
    have h5 : log (log (N : ℝ)) ≤ log n + c := by
      rw [hc, ← log_mul hn0.ne' (by positivity)]
      exact log_le_log (by linarith) h3
    have h6 : log (log (log (N : ℝ))) ≤ log (log n + c) := log_le_log hloglogN h5
    linarith
  have hlim : Tendsto (fun n : ℕ => smallSum + 2 * (1 / 2 : ℝ) ^ (21 - 1) +
      log (exp eulerMascheroniConstant + ε) + (log (log n + c) - log (log n))) atTop
      (𝓝 (smallSum + 2 * (1 / 2 : ℝ) ^ (21 - 1) + log (exp eulerMascheroniConstant + ε) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h0 : Tendsto (fun n : ℕ => log (1 + c / log (n : ℝ))) atTop (𝓝 0) := by
      have := ((continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto).comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := c)).div_atTop hlog))
      simpa [Function.comp_def] using this
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hc0 : 0 < c := log_pos (by
      have : (1 : ℝ) < log 4 := by
        rw [lt_log_iff_exp_lt (by norm_num)]
        linarith [exp_one_lt_d9]
      linarith)
    rw [← log_div (by positivity) hl.ne']
    congr 1
    field_simp
  have key := le_of_tendsto_of_tendsto tendsto_sum_primesLE_one_div_sub_log_log hlim hev
  have hγ : 0 ≤ eulerMascheroniConstant := by linarith [one_half_lt_eulerMascheroniConstant]
  have hexp : 1 ≤ exp eulerMascheroniConstant := one_le_exp hγ
  have h7 : log (exp eulerMascheroniConstant + ε) ≤ eulerMascheroniConstant + ε := by
    have h8 := log_le_sub_one_of_pos
      (show 0 < (exp eulerMascheroniConstant + ε) / exp eulerMascheroniConstant by positivity)
    rw [log_div (by positivity) (by positivity), log_exp] at h8
    have h9 : (exp eulerMascheroniConstant + ε) / exp eulerMascheroniConstant - 1 ≤ ε := by
      rw [add_div, div_self (by positivity), add_sub_cancel_left, div_le_iff₀ (by positivity)]
      have hε0 : 0 ≤ ε := by rw [hε]; norm_num
      calc ε = ε * 1 := (mul_one ε).symm
        _ ≤ ε * exp eulerMascheroniConstant := mul_le_mul_of_nonneg_left hexp hε0
    have h10 := h8.trans h9
    linarith
  norm_num [hε] at key h7 ⊢
  linarith

private lemma odd_sq_div_le (m : ℝ) (hm : 1 ≤ m) :
    (2 * m + 1) ^ 2 / ((2 * m + 1) ^ 2 - 1) ≤ (1 + 1 / (3 * m)) / (1 + 1 / (3 * (m + 1))) := by
  have e : (1 + 1 / (3 * m)) / (1 + 1 / (3 * (m + 1))) =
      (3 * m + 1) * (m + 1) / (m * (3 * m + 4)) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [sq_nonneg m]

private lemma prod_odd_tail_le (M : ℕ) :
    ∏ i ∈ range M, ((2 * (7 + i) + 1 : ℕ) : ℝ) ^ 2 / (((2 * (7 + i) + 1 : ℕ) : ℝ) ^ 2 - 1) ≤
      (1 + 1 / (3 * 7)) / (1 + 1 / (3 * ((7 + M : ℕ) : ℝ))) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [prod_range_succ]
    have hm : (1 : ℝ) ≤ ((7 + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 7 + M)
    have hstep := odd_sq_div_le _ hm
    have h0 : 0 ≤ ((2 * (7 + M) + 1 : ℕ) : ℝ) ^ 2 / (((2 * (7 + M) + 1 : ℕ) : ℝ) ^ 2 - 1) := by
      apply div_nonneg (by positivity)
      have : (1 : ℝ) ≤ ((2 * (7 + M) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (7 + M) + 1)
      nlinarith
    push_cast at hstep h0 ih ⊢
    calc _ ≤ (1 + 1 / (3 * 7)) / (1 + 1 / (3 * (7 + (M : ℝ)))) *
          ((1 + 1 / (3 * (7 + (M : ℝ)))) / (1 + 1 / (3 * (7 + (M : ℝ) + 1)))) :=
          mul_le_mul ih (by convert hstep using 2) h0 (by positivity)
      _ = _ := by
          have : (1 + 1 / (3 * (7 + (M : ℝ)))) ≠ 0 := by positivity
          field_simp
          ring

private lemma prod_sq_div_le (j k : ℕ) (hj : 1 ≤ j) :
    ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
      (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) ≤
    (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase (Nat.nth Nat.Prime (j - 1)),
      (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) * (22 / 21) := by
  set S : Finset ℕ := {2, 3, 5, 7, 11, 13} with hS
  set q := Nat.nth Nat.Prime (j - 1) with hq
  set M := Nat.nth Nat.Prime k with hM
  set T : Finset ℕ := (range M).image (fun i => 2 * (7 + i) + 1) with hT
  have hinj : Set.InjOn (fun ℓ => Nat.nth Nat.Prime (ℓ - 1)) ((Icc 1 (k + 1)).erase j) := by
    intro a ha b hb hab
    simp only [coe_erase, coe_Icc, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff] at ha hb
    have := Nat.nth_injective Nat.infinite_setOfPred_prime hab
    omega
  rw [← prod_image (f := fun p : ℕ => (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) hinj]
  have hone : ∀ p : ℕ, 2 ≤ p → 1 ≤ (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    rw [one_le_div (by nlinarith)]
    linarith
  have hsub : ((Icc 1 (k + 1)).erase j).image (fun ℓ => Nat.nth Nat.Prime (ℓ - 1)) ⊆
      S.erase q ∪ T := by
    intro x hx
    obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hx
    simp only [mem_erase, mem_Icc] at hℓ
    have hpr : (Nat.nth Nat.Prime (ℓ - 1)).Prime := Nat.prime_nth_prime _
    have hne : Nat.nth Nat.Prime (ℓ - 1) ≠ q := by
      intro h
      have := Nat.nth_injective Nat.infinite_setOfPred_prime h
      omega
    have hleM : Nat.nth Nat.Prime (ℓ - 1) ≤ M :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    rw [mem_union]
    set x := Nat.nth Nat.Prime (ℓ - 1)
    rcases le_or_gt x 13 with h13 | h13
    · left
      refine mem_erase.mpr ⟨hne, ?_⟩
      interval_cases x <;> first | (exfalso; norm_num at hpr; done) | simp [hS]
    · right
      have hodd : x % 2 = 1 := by
        rcases hpr.eq_two_or_odd with h | h
        · omega
        · exact h
      refine mem_image.mpr ⟨(x - 15) / 2, mem_range.mpr (by omega), by omega⟩
  have hdisj : Disjoint (S.erase q) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    obtain ⟨i, _, rfl⟩ := mem_image.mp hxT
    have := (mem_erase.mp hx).2
    simp only [hS, mem_insert, mem_singleton] at this
    omega
  have hT2 : ∀ x ∈ S.erase q ∪ T, 2 ≤ x := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · have := (mem_erase.mp hx).2
      simp only [hS, mem_insert, mem_singleton] at this
      omega
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      omega
  calc _ ≤ ∏ p ∈ S.erase q ∪ T, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) := by
        apply prod_le_prod_of_subset_of_one_le₀ hsub
        · intro p hp
          exact le_trans zero_le_one (hone p (hT2 p (hsub hp)))
        · intro p hp _
          exact hone p (hT2 p hp)
    _ = (∏ p ∈ S.erase q, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) *
          ∏ p ∈ T, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) := prod_union hdisj
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp =>
          le_trans zero_le_one (hone p (hT2 p (mem_union_left _ hp))))
        rw [hT, prod_image (fun a _ b _ h => by omega)]
        calc _ ≤ (1 + 1 / (3 * 7)) / (1 + 1 / (3 * ((7 + M : ℕ) : ℝ))) := prod_odd_tail_le M
          _ ≤ (1 + 1 / (3 * 7)) / 1 := by
              apply div_le_div_of_nonneg_left (by norm_num) zero_lt_one
              have : (0 : ℝ) ≤ 1 / (3 * ((7 + M : ℕ) : ℝ)) := by positivity
              linarith
          _ = 22 / 21 := by norm_num

private lemma exp_smallSum_add (r : ℝ) :
    exp (smallSum + r) =
      exp (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + r) * (192 / 1001) := by
  have hl : log (192 / 1001 : ℝ) = log (1 / 2) + log (2 / 3) + log (4 / 5) + log (6 / 7) +
      log (10 / 11) + log (12 / 13) := by
    rw [← log_mul, ← log_mul, ← log_mul, ← log_mul, ← log_mul] <;> norm_num
  have hS : smallSum = (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13) + log (192 / 1001) := by
    rw [hl]
    norm_num [smallSum]
    ring
  rw [hS, show (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 : ℝ) + log (192 / 1001) + r =
    (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + r) + log (192 / 1001) by ring,
    exp_add, exp_log (by norm_num)]

private lemma exp_lt_of (x B : ℝ) (h0 : 0 ≤ x) (h2 : x ≤ 2)
    (hB : (∑ m ∈ range 8, (x / 2) ^ m / (m.factorial : ℝ) +
      (x / 2) ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℕ) * (8 : ℕ))) ^ 2 < B) :
    exp x < B := by
  have h := Real.exp_bound' (x := x / 2) (by linarith) (by linarith) (n := 8) (by norm_num)
  calc exp x = exp (x / 2) ^ 2 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h 2
    _ < B := hB

private lemma kappa_lt_one (q : ℕ) (hq : q = 2 ∨ q = 3 ∨ q = 5) :
    exp (smallSum + 1 / 10 ^ 5 - 1 / (q : ℝ)) *
      (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase q, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) *
      (22 / 21) < 1 := by
  rcases hq with rfl | rfl | rfl
  · rw [show smallSum + 1 / 10 ^ 5 - 1 / ((2 : ℕ) : ℝ) = smallSum + (1 / 10 ^ 5 - 1 / 2) by
      push_cast; ring, exp_smallSum_add]
    have hE := exp_lt_of (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + (1 / 10 ^ 5 - 1 / 2))
      3 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [show ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase 2 = {3, 5, 7, 11, 13} by decide]
    norm_num [Finset.prod_insert] at hE ⊢
    nlinarith
  · rw [show smallSum + 1 / 10 ^ 5 - 1 / ((3 : ℕ) : ℝ) = smallSum + (1 / 10 ^ 5 - 1 / 3) by
      push_cast; ring, exp_smallSum_add]
    have hE := exp_lt_of (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + (1 / 10 ^ 5 - 1 / 3))
      (34 / 10) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [show ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase 3 = {2, 5, 7, 11, 13} by decide]
    norm_num [Finset.prod_insert] at hE ⊢
    nlinarith
  · rw [show smallSum + 1 / 10 ^ 5 - 1 / ((5 : ℕ) : ℝ) = smallSum + (1 / 10 ^ 5 - 1 / 5) by
      push_cast; ring, exp_smallSum_add]
    have hE := exp_lt_of (1 / 2 + 1 / 3 + 1 / 5 + 1 / 7 + 1 / 11 + 1 / 13 + (1 / 10 ^ 5 - 1 / 5))
      (32 / 10) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [show ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase 5 = {2, 3, 7, 11, 13} by decide]
    norm_num [Finset.prod_insert] at hE ⊢
    nlinarith

private lemma eventually_lt_sub_log_two (κ : ℝ) (hκ : κ < 1) :
    ∀ᶠ u : ℝ in atTop, κ * (u + log 2 + log u) * exp (5 / u) < u - log 2 := by
  have h1 : Tendsto (fun u : ℝ => log 2 / u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun u : ℝ => log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h3 : Tendsto (fun u : ℝ => exp (5 / u)) atTop (𝓝 1) := by
    have := (continuous_exp.tendsto 0).comp
      ((tendsto_const_nhds (x := (5 : ℝ))).div_atTop tendsto_id)
    simpa [Function.comp_def] using this
  have hg : Tendsto (fun u : ℝ => κ * (1 + log 2 / u + log u / u) * exp (5 / u)) atTop
      (𝓝 (κ * (1 + 0 + 0) * 1)) :=
    ((tendsto_const_nhds.mul ((tendsto_const_nhds.add h1).add h2))).mul h3
  have hh : Tendsto (fun u : ℝ => 1 - log 2 / u) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h1
  filter_upwards [hg.eventually_lt hh (by simpa using hκ), eventually_gt_atTop 0] with u h hu
  calc κ * (u + log 2 + log u) * exp (5 / u) =
      u * (κ * (1 + log 2 / u + log u / u) * exp (5 / u)) := by
        field_simp
    _ < u * (1 - log 2 / u) := mul_lt_mul_of_pos_left h hu
    _ = u - log 2 := by field_simp

private lemma two_pow_le_primorial_nth (k : ℕ) :
    2 ^ (k + 1) ≤ primorial (Nat.nth Nat.Prime k) := by
  have hcard : (Nat.primesLE (Nat.nth Nat.Prime k)).card = k + 1 := by
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primeCounting_eq_primeCounting'_succ,
      Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', Nat.primeCounting'_nth_eq]
    simp [Nat.prime_nth_prime k]
  rw [primorial_eq_prod_primesLE, ← hcard]
  exact Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.mem_primesLE.mp hp).2.two_le

/-- For $j \in \{1,2,3\}$ and all sufficiently large natural numbers $k$, let $p_i$ be the
$i$-th prime ($p_1 = 2$), $c_1$ the Meissel–Mertens constant, $\gamma$ the Euler–Mascheroni
constant, $x = k+1$, $L = x(\log x + \log\log x)$ and $L^- = L-x$. Then
$$\log L \cdot \exp(c_1 - 1/p_j + 5/\log L^-) \cdot
\prod_{\substack{1 \le i \le k+1 \\ i \ne j}} \frac{p_i^2}{p_i^2-1}
< e^\gamma \log(x/2).$$ -/
public lemma eventually_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_half (j : ℕ)
    (hj : 1 ≤ j) (hj3 : j ≤ 3) :
    ∀ᶠ k : ℕ in atTop,
      log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
          exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) +
            5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
          ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
            (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
        exp eulerMascheroniConstant * log ((k + 1 : ℝ) / 2) := by
  have hq235 : Nat.nth Nat.Prime (j - 1) = 2 ∨ Nat.nth Nat.Prime (j - 1) = 3 ∨
      Nat.nth Nat.Prime (j - 1) = 5 := by
    interval_cases j
    · exact Or.inl Nat.nth_prime_zero_eq_two
    · exact Or.inr (Or.inl Nat.nth_prime_one_eq_three)
    · exact Or.inr (Or.inr Nat.nth_prime_two_eq_five)
  set q := Nat.nth Nat.Prime (j - 1) with hq
  set Bs := ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase q, (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)
    with hBs
  set E0 := exp (smallSum + 1 / 10 ^ 5 - 1 / (q : ℝ)) with hE0
  have hκ := kappa_lt_one q hq235
  have hlogk : Tendsto (fun k : ℕ => log ((k : ℝ) + 1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hlogk.eventually (eventually_lt_sub_log_two (E0 * Bs * (22 / 21)) hκ),
    eventually_ge_atTop 12] with k hA hk12
  set x : ℝ := (k : ℝ) + 1 with hx
  set u : ℝ := log x with hu
  have hx13 : 13 ≤ x := by
    rw [hx]
    have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
    linarith
  have hx0 : 0 < x := by linarith
  have hu2 : 2 ≤ u := by
    rw [hu, le_log_iff_exp_le hx0]
    have h1 := exp_one_lt_d9
    have h2 : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [exp_pos 1]
  have hlogu0 : 0 ≤ log u := log_nonneg (by linarith)
  have hlogu : log u ≤ u := by
    have := log_le_sub_one_of_pos (by linarith : 0 < u)
    linarith
  have hL0 : 0 < x * (u + log u) := by positivity
  have hLle : log (x * (u + log u)) ≤ u + log 2 + log u := by
    calc log (x * (u + log u)) ≤ log (x * (2 * u)) :=
          log_le_log hL0 (mul_le_mul_of_nonneg_left (by linarith) hx0.le)
      _ = u + log 2 + log u := by
          rw [log_mul hx0.ne' (by positivity), log_mul two_ne_zero (by positivity), ← hu]
          ring
  have hLnn : 0 ≤ log (x * (u + log u)) := log_nonneg (by nlinarith)
  have hLm : u ≤ log (x * (u + log u - 1)) :=
    log_le_log hx0 (by nlinarith)
  have h5 : 5 / log (x * (u + log u - 1)) ≤ 5 / u :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hLm
  have hc1 := meisselMertensConstant_le
  have hexp : exp (meisselMertensConstant - 1 / (q : ℝ) + 5 / log (x * (u + log u - 1))) ≤
      exp eulerMascheroniConstant * E0 * exp (5 / u) := by
    rw [hE0, ← exp_add, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hB := prod_sq_div_le j k hj
  have hB0 : 0 ≤ ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
      (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) := by
    refine prod_nonneg fun ℓ _ => ?_
    have : (2 : ℝ) ≤ Nat.nth Nat.Prime (ℓ - 1) := by exact_mod_cast (Nat.prime_nth_prime _).two_le
    apply div_nonneg (by positivity)
    nlinarith
  calc _ ≤ (u + log 2 + log u) * (exp eulerMascheroniConstant * E0 * exp (5 / u)) *
        (Bs * (22 / 21)) :=
        mul_le_mul (mul_le_mul hLle hexp (exp_pos _).le (by positivity)) hB hB0 (by positivity)
    _ = exp eulerMascheroniConstant * (E0 * Bs * (22 / 21) * (u + log 2 + log u) *
        exp (5 / u)) := by ring
    _ < exp eulerMascheroniConstant * (u - log 2) := mul_lt_mul_of_pos_left hA (exp_pos _)
    _ = exp eulerMascheroniConstant * log (x / 2) := by rw [log_div hx0.ne' two_ne_zero, hu]

/-- **Eventual bound for $C(k)B(k)$ by $e^\gamma \log\log$ of a primorial quotient.** Let $p_\ell$
denote the $\ell$-th prime ($p_1 = 2$), $\log$ the natural logarithm, $\gamma$ the
Euler–Mascheroni constant, $c_1$ the Meissel–Mertens constant and $p\#$ the product of all primes
at most $p$. For $j \in \{1, 2, 3\}$ and $k \in \mathbb{N}$ put
$L(k) = (k+1)(\log(k+1) + \log\log(k+1))$, $L^-(k) = (k+1)(\log(k+1) + \log\log(k+1) - 1)$ and
$$C(k) = \log L(k) \cdot \exp\Bigl(c_1 - \frac{1}{p_j} + \frac{5}{\log L^-(k)}\Bigr),
\qquad B(k) = \prod_{\substack{1 \le \ell \le k+1 \\ \ell \ne j}} \frac{p_\ell^2}{p_\ell^2 - 1}.$$
Then there is $K \in \mathbb{N}$ such that for every $k \ge K$,
$$C(k)\,B(k) < e^{\gamma} \log\log\frac{p_{k+1}\#}{p_j}.$$

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Theorem 2
(`integers-2026-A86-thm-2`). -/
public theorem exists_bound_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_log (j : ℕ)
    (hj : 1 ≤ j) (hj3 : j ≤ 3) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)))) *
          exp (meisselMertensConstant - 1 / (Nat.nth Nat.Prime (j - 1) : ℝ) +
            5 / log ((k + 1 : ℝ) * (log (k + 1) + log (log (k + 1)) - 1))) *
          ∏ ℓ ∈ (Finset.Icc 1 (k + 1)).erase j,
            (Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 / ((Nat.nth Nat.Prime (ℓ - 1) : ℝ) ^ 2 - 1) <
        exp eulerMascheroniConstant *
          log (log ((primorial (Nat.nth Nat.Prime k) : ℝ) / Nat.nth Nat.Prime (j - 1))) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_mul_prod_sq_lt_exp_eulerMascheroni_mul_log_half j hj hj3,
    eventually_ge_atTop 12] with k hk hk12
  refine hk.trans_le (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (exp_pos _).le)
  have hq : (0 : ℝ) < Nat.nth Nat.Prime (j - 1) := by
    exact_mod_cast (Nat.prime_nth_prime (j - 1)).pos
  have hq5 : (Nat.nth Nat.Prime (j - 1) : ℝ) ≤ 5 := by
    have h := Nat.nth_monotone Nat.infinite_setOfPred_prime (show j - 1 ≤ 2 by omega)
    rw [Nat.nth_prime_two_eq_five] at h
    exact_mod_cast h
  have hP : (2 : ℝ) ^ (k + 1) ≤ (primorial (Nat.nth Nat.Prime k) : ℝ) := by
    exact_mod_cast two_pow_le_primorial_nth k
  calc
    (k + 1 : ℝ) / 2 ≤ log ((2 : ℝ) ^ (k + 1) / 5) := by
      have hlog5 : log (5 : ℝ) ≤ 3 * log 2 := by
        have e : (3 : ℝ) * log 2 = log (2 ^ 3) := by rw [Real.log_pow]; norm_num
        rw [e]
        exact log_le_log (by norm_num) (by norm_num)
      rw [log_div (by positivity) (by norm_num), Real.log_pow]
      push_cast
      have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      nlinarith [Real.log_two_gt_d9]
    _ ≤ _ := log_le_log (by positivity) (div_le_div₀ (by positivity) hP hq hq5)

end

end MetaMathlibExt
