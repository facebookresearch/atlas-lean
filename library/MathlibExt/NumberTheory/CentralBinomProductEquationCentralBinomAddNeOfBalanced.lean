/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.NumberTheory.CentralBinomProductEquationLeTen
public import MathlibExt.NumberTheory.CentralBinomProductEquationOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSmall
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubOne
public import MathlibExt.NumberTheory.CentralBinomProductEquationSubTwo
public import MathlibExt.NumberTheory.CentralBinomProductInequality
public import MathlibExt.NumberTheory.CentralBinomProductEquationCentralBinomAddNeCentralBinomMulChooseSubThree
import MathlibExt.NumberTheory.PrimeInterval.Breusch.Theta
import MathlibExt.NumberTheory.PrimeInterval.Breusch.Upper
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Central binomial products in the balanced range

We prove `MetaMathlibExt.centralBinom_add_ne_of_balanced`: if `a, b ≥ 1`, `x ≥ 2`,
`k = a + b ≥ 75`, `10a ≤ 9k` and `5b ≤ 4k`, then `C(2k, k) ≠ C(2a, a) C(x + 2b, b)`.

Following Allen, a prime `p` with `9k/5 < p ≤ 2k` divides `C(2k, k)`. It cannot divide
`C(2a, a)` because `2a ≤ 9k/5`. If `x ≥ a`, Allen's inequality rules out equality. Otherwise
`x + 2b < k + b ≤ 9k/5`, so `p` cannot divide `C(x + 2b, b)` either.

Such a prime exists for every `k ≥ 75`. For `k < 21000000` we check this against an explicit chain
of primes, each less than `10/9` times the one before it. For larger `k` we rerun the endgame of
Breusch's argument for the window `(1890n, 2100n]`, with `n = ⌊k / 1050⌋`. We show that the
shorter window `(1890n + 1890, 2100n]` already contains a prime: the at most `1890` primes in
`(1890n, 1890n + 1890]` change Breusch's upper bound for `log F₉(n)` by at most
`5670 log(2100n)`, which the main term absorbs once `n ≥ 20000`.

## References

* Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
  INTEGERS 26 (2026), Article A26 (arXiv 2406.10404), Lemma 11.
* R. Breusch, *Zur Verallgemeinerung des Bertrandschen Postulates, daß zwischen x und 2x stets
  Primzahlen liegen*, Math. Z. 34 (1932), 505–526.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

section Helpers

open MathlibExt.NumberTheory.BreuschWanted.Internal

/-- Breusch's upper bound for `log F₉(n)` when the shortened window `(1890n + 1890, 2100n]`
contains no prime. -/
private theorem logF9_upper_of_no_prime_shift (n : ℕ) (hn : 1 ≤ n)
    (hA : ∀ p : ℕ, p.Prime → 1890 * n + 1890 < p → p ≤ 2100 * n → False) :
    logF9 n ≤ (18900 / 279 + 18900 / 657 + 18900 / 963 : ℝ) * n * Real.log 3.4
      + Real.sqrt (2100 * n) * Real.log (2100 * n) + 5670 * Real.log (2100 * n) := by
  classical
  rw [U9_bridge n hn]
  set P := Nat.primesBelow (2100 * n + 1) with hP
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 1890 * n)]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (P.filter (fun p => p ≤ 1890 * n)) (fun p => 2100 * n < p ^ 2)
    (fun p => ((nu9 p n : ℤ) : ℝ) * Real.log ((p : ℕ) : ℝ))
  have hB := U9_B_le n hn
  have hC := U9_C_le n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log (2100 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hsub : P.filter (fun p => ¬ p ≤ 1890 * n) ⊆ Finset.Ioc (1890 * n) (1890 * n + 1890) := by
    intro p hp
    rw [Finset.mem_filter, hP, Nat.mem_primesBelow] at hp
    rw [Finset.mem_Ioc]
    refine ⟨by omega, ?_⟩
    by_contra h
    exact hA p hp.1.2 (by omega) (by omega)
  have hcard : (P.filter (fun p => ¬ p ≤ 1890 * n)).card ≤ 1890 := by
    simpa using Finset.card_le_card hsub
  have hterm : ∀ p ∈ P.filter (fun p => ¬ p ≤ 1890 * n),
      ((nu9 p n : ℤ) : ℝ) * Real.log ((p : ℕ) : ℝ) ≤ 3 * Real.log (2100 * (n : ℝ)) := by
    intro p hp
    rw [Finset.mem_filter, hP, Nat.mem_primesBelow] at hp
    have hpp := hp.1.2
    have hbig : 10 * Q9 * n < p ^ 2 := by
      rw [U9_10Q9]
      have h1 : 1890 * n < p := by omega
      nlinarith
    rw [nu9_eq_single hpp hn hbig]
    have h3 : ((G9r ((n : ℝ) / ((p : ℕ) : ℝ)) : ℤ) : ℝ) ≤ 3 := by
      exact_mod_cast G9r_le3 _ (by positivity)
    have hlog0 := Real.log_natCast_nonneg p
    have hlogp : Real.log ((p : ℕ) : ℝ) ≤ Real.log (2100 * (n : ℝ)) := by
      apply Real.log_le_log (by exact_mod_cast Nat.Prime.pos hpp)
      exact_mod_cast (by omega : p ≤ 2100 * n)
    nlinarith
  have hD : ∑ p ∈ P.filter (fun p => ¬ p ≤ 1890 * n),
      ((nu9 p n : ℤ) : ℝ) * Real.log ((p : ℕ) : ℝ) ≤ 5670 * Real.log (2100 * (n : ℝ)) := by
    calc _ ≤ ∑ _p ∈ P.filter (fun p => ¬ p ≤ 1890 * n), 3 * Real.log (2100 * (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((P.filter (fun p => ¬ p ≤ 1890 * n)).card : ℝ) * (3 * Real.log (2100 * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1890 * (3 * Real.log (2100 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 5670 * Real.log (2100 * (n : ℝ)) := by ring
  linarith

/-- The error terms of the shortened Breusch argument are smaller than `13n` once `n ≥ 20000`. -/
private theorem gap_pos_shift (n : ℕ) (hn : 20000 ≤ n) :
    16 + 48 * Real.log (2100 * (n : ℝ))
      + Real.sqrt (2100 * (n : ℝ)) * Real.log (2100 * (n : ℝ))
      + 5670 * Real.log (2100 * (n : ℝ)) < 13 * n := by
  have hnR : (20000 : ℝ) ≤ n := by exact_mod_cast hn
  set X : ℝ := 2100 * (n : ℝ) with hXdef
  have hX : (42000000 : ℝ) ≤ X := by rw [hXdef]; linarith
  have hla : 2 < Real.log (42000000 : ℝ) := by
    have h10 : Real.log (10 : ℝ) ≤ Real.log 42000000 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [log2_gt, log5_gt, Real.log_ten_eq]
  have hlog_a : Real.log (42000000 : ℝ) < 19.2 := by
    have h8 : Real.log (42000000 : ℝ) ≤ Real.log ((10 : ℝ) ^ 8) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h8
    push_cast at h8
    linarith [log10_lt]
  have hsa : (6480 : ℝ) < Real.sqrt 42000000 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hsXpos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have hratio : Real.log X / Real.sqrt X ≤ Real.log 42000000 / Real.sqrt 42000000 := by
    rcases eq_or_lt_of_le hX with h | h
    · rw [← h]
    · have ht : 1 < X / 42000000 := by rw [lt_div_iff₀ (by norm_num)]; linarith
      have := log_div_sqrt_decay (a := 42000000) (by norm_num) ht hla
      rw [mul_div_cancel₀ _ (by norm_num)] at this
      exact this.le
  have hsmall : Real.log 42000000 / Real.sqrt 42000000 < 0.003 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hL : Real.log X ≤ 0.003 * Real.sqrt X := by
    have h := hratio.trans hsmall.le
    rwa [div_le_iff₀ hsXpos] at h
  have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (by linarith)
  have h1 : Real.sqrt X * Real.log X ≤ 0.003 * X := by
    have := mul_le_mul_of_nonneg_left hL hsXpos.le
    nlinarith
  set s := Real.sqrt (n : ℝ) with hs
  have hss : s * s = n := Real.mul_self_sqrt (by positivity)
  have hs141 : (141 : ℝ) ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have h141 : 141 * s ≤ n := by nlinarith
  have h2100 : Real.sqrt (2100 : ℝ) < 45.83 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsqrtX : Real.sqrt X ≤ 45.83 * s := by
    rw [hXdef, Real.sqrt_mul (by norm_num), hs]
    exact mul_le_mul_of_nonneg_right h2100.le (Real.sqrt_nonneg _)
  linarith

/-- For `n ≥ 20000` the window `(1890n + 1890, 2100n]` contains a prime. -/
private theorem exists_prime_shift (n : ℕ) (hn : 20000 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 1890 * n + 1890 < p ∧ p ≤ 2100 * n := by
  by_contra hcon
  have hA : ∀ p : ℕ, p.Prime → 1890 * n + 1890 < p → p ≤ 2100 * n → False :=
    fun p hp h1 h2 => hcon ⟨p, hp, h1, h2⟩
  have hupper := logF9_upper_of_no_prime_shift n (by omega) hA
  have hlower := logF9_lower n (by omega)
  have hgap := gap_pos_shift n hn
  have hmargin := T03c_eqmain_margin
  have h34 : Real.log (34 / 10 : ℝ) = Real.log 3.4 := by congr 1; norm_num
  rw [h34] at hmargin
  have hcast : (((2100 * n : ℕ)) : ℝ) = (2100 : ℝ) * (n : ℝ) := by push_cast; ring
  rw [hcast] at hlower
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmargin_n := mul_lt_mul_of_pos_right hmargin hn0
  linarith

/-- For `k ≥ 21000000` there is a prime `p` with `9k < 5p` and `p ≤ 2k`. -/
private theorem exists_prime_of_large (k : ℕ) (hk : 21000000 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ 9 * k < 5 * p ∧ p ≤ 2 * k := by
  obtain ⟨p, hp, h1, h2⟩ := exists_prime_shift (k / 1050) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

/-- The primes after `137` in a chain in which each prime is less than `10/9` times the one
before it. -/
private def ratioChainTail : List ℕ :=
  [151, 167, 181, 199, 211, 233, 257, 283, 313, 347, 383, 421, 467, 509, 563, 619, 683, 757, 839,
  929, 1031, 1129, 1249, 1381, 1531, 1699, 1879, 2087, 2311, 2557, 2837, 3137, 3469, 3853, 4273,
  4733, 5237, 5813, 6451, 7159, 7951, 8831, 9811, 10891, 12101, 13441, 14929, 16573, 18413, 20443,
  22709, 25229, 28031, 31139, 34591, 38431, 42701, 47441, 52711, 58567, 65071, 72287, 80317,
  89237, 99149, 110161, 122401, 135979, 151057, 167809, 186451, 207139, 230149, 255713, 284117,
  315677, 350747, 389713, 433003, 481109, 534553, 593933, 659917, 733241, 814699, 905213, 1005761,
  1117489, 1241651, 1379603, 1532887, 1703203, 1892441, 2102693, 2336311, 2595899, 2884327,
  3204791, 3560833, 3956471, 4396069, 4884521, 5427229, 6030247, 6700271, 7444729, 8271889,
  9190963, 10212179, 11346817, 12607559, 14008381, 15564863, 17294269, 19215827, 21350899,
  23723221, 26359121, 29287903, 32542109, 36157897, 40175417, 44639351]

private theorem ratioChain_prime : ∀ p ∈ 137 :: ratioChainTail, p.Prime := by
  intro p hp
  simp only [ratioChainTail] at hp
  fin_cases hp <;> norm_num

private theorem ratioChain_ratio :
    ∀ pr ∈ (137 :: ratioChainTail).zip ratioChainTail, 9 * pr.2 < 10 * pr.1 := by
  decide

/-- In a list whose consecutive entries have ratio less than `10/9`, starting at most `2k` and
reaching beyond `2k`, some entry `p` satisfies `9k < 5p ≤ 10k`. -/
private theorem exists_mem_of_ratio_chain (k : ℕ) : ∀ (l : List ℕ) (c : ℕ),
    (∀ pr ∈ (c :: l).zip l, 9 * pr.2 < 10 * pr.1) → c ≤ 2 * k → (∃ d ∈ l, 2 * k < d) →
    ∃ p ∈ c :: l, 9 * k < 5 * p ∧ p ≤ 2 * k := by
  intro l
  induction l with
  | nil =>
    intro c _ _ h
    obtain ⟨d, hd, _⟩ := h
    simp at hd
  | cons d l ih =>
    intro c hz hc hd
    have hcd : 9 * d < 10 * c := hz (c, d) (by simp)
    by_cases hd2 : d ≤ 2 * k
    · obtain ⟨p, hp, hp'⟩ := ih d (fun pr hpr => hz pr (List.mem_cons_of_mem _ hpr)) hd2 (by
        obtain ⟨e, he, he'⟩ := hd
        rcases List.mem_cons.mp he with rfl | he
        · omega
        · exact ⟨e, he, he'⟩)
      exact ⟨p, List.mem_cons_of_mem c hp, hp'⟩
    · exact ⟨c, by simp, by omega, hc⟩

/-- For every `k ≥ 75` there is a prime `p` with `9k < 5p` and `p ≤ 2k`. -/
private theorem exists_prime_of_seventy_five_le (k : ℕ) (hk : 75 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ 9 * k < 5 * p ∧ p ≤ 2 * k := by
  rcases le_or_gt 21000000 k with h | h
  · exact exists_prime_of_large k h
  · obtain ⟨p, hp, hp'⟩ := exists_mem_of_ratio_chain k ratioChainTail 137 ratioChain_ratio
      (by omega) ⟨44639351, by simp [ratioChainTail], by omega⟩
    exact ⟨p, ratioChain_prime p hp, hp'⟩

/-- A prime dividing `C(n, r)` with `r ≤ n` is at most `n`. -/
private theorem le_of_prime_dvd_choose {p n r : ℕ} (hp : p.Prime) (hr : r ≤ n)
    (h : p ∣ n.choose r) : p ≤ n := by
  rw [← Nat.Prime.dvd_factorial hp]
  exact h.trans ⟨Nat.factorial r * Nat.factorial (n - r), by
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hr]⟩

end Helpers

/-- **Central binomial products in the balanced range.** Let $a$ and $b$ be positive integers,
let $x \ge 2$ be an integer, and put $k = a + b$. If $k \ge 75$, $a \le \tfrac{9}{10}k$ and
$b \le \tfrac{4}{5}k$, then $\binom{2k}{k} \ne \binom{2a}{a}\binom{x+2b}{b}$.

Source: Meaghan Allen, *Solvability of $\binom{2k}{k} = \binom{2a}{a}\binom{x+2b}{b}$*,
INTEGERS 26 (2026), Article A26, Lemma 11 (`integers-2026-A26-lem-11`). -/
public theorem centralBinom_add_ne_of_balanced (x a b : ℕ) (hx : 2 ≤ x) (ha : 0 < a)
    (hb : 0 < b) (hk : 75 ≤ a + b) (ha9 : 10 * a ≤ 9 * (a + b)) (hb8 : 5 * b ≤ 4 * (a + b)) :
    (a + b).centralBinom ≠ a.centralBinom * (x + 2 * b).choose b := by
  intro heq
  by_cases hxa : a ≤ x
  · have h := ((centralBinom_add_le_centralBinom_mul_choose_of_le x a b (by omega) hb hxa).2.mp
      heq).1
    omega
  obtain ⟨p, hp, h1, h2⟩ := exists_prime_of_seventy_five_le (a + b) hk
  have hdvd : p ∣ (a + b).centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.Prime.dvd_choose_add hp (by omega) (by omega) (by omega)
  rw [heq] at hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
  · rw [Nat.centralBinom_eq_two_mul_choose] at h
    have := le_of_prime_dvd_choose hp (by omega) h
    omega
  · have := le_of_prime_dvd_choose hp (by omega) h
    omega

end

end MetaMathlibExt
