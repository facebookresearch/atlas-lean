/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Prime.Factorial

/-!
# A deficit for the largest least factor of a factorial

For positive `n`, defines `t(n)`, the largest `t` such that `n!` is a product of exactly `n`
natural factors each at least `t` (at `n = 0`, the empty product equals `0! = 1` for every `t`,
so no greatest threshold exists and `sSup` in `ℕ` defaults to `0`), and proves
`t(n)/n ≤ 1/e - c/log n` for some `c > 0` and infinitely many `n`.
The proof uses all sufficiently large even `n`.
The proof combines the prime number theorem for the theta function with Stirling's bound.

## References

* T. F. Bloom, *Erdős Problems*, Problem 391, second question,
  https://www.erdosproblems.com/391.
* B. Alexeev, E. Conway, M. Rosenfeld, A. Sutherland, T. Tao, M. Uhr and K. Ventullo,
  *Decomposing a factorial into large factors*, arXiv:2503.20170v4 (2026),
  Theorem 1.3(iv), eqs. (1.4)–(1.5), pp. 2–3, https://arxiv.org/abs/2503.20170v4.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391Wanted

/-- For positive `n`, `t(n)` is the largest `t` such that `n! = a₁ ⋯ aₙ` with every factor
`aᵢ ≥ t`. At `n = 0`, the empty product equals `0! = 1` for every `t`, so no greatest
threshold exists and `sSup` in `ℕ` defaults to `0`. -/
noncomputable def largestLeastFactor (n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ a : Fin n → ℕ, ∏ i, a i = Nat.factorial n ∧ ∀ i, t ≤ a i}

/-- Erdős Problem 391, second question: for some `c > 0`, `t(n) / n ≤ 1 / e - c / log n` for
infinitely many `n`. -/
def largestLeastFactorDeficit : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop,
    (largestLeastFactor n : ℝ) / n ≤ 1 / Real.exp 1 - c / Real.log n


private lemma log_factorial_upper (n : ℕ) (hn : 0 < n) :
    Real.log (n.factorial : ℝ) ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  change Real.log (Stirling.stirlingSeq (m + 1)) ≤ Real.log (Stirling.stirlingSeq 1) at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one,
    Real.log_div (Real.exp_ne_zero 1) (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num), Real.log_div (by positivity) (Real.exp_ne_zero 1),
    Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h
  linarith

private lemma log_lower_of_factors (n t : ℕ) (ht : 0 < t) (a : Fin n → ℕ)
    (hprod : ∏ i, a i = n.factorial) (ha : ∀ i, t ≤ a i) :
    n * Real.log t ≤ Real.log (n.factorial : ℝ) := by
  have hpos (i : Fin n) : 0 < (a i : ℝ) := by exact_mod_cast ht.trans_le (ha i)
  have hsum : ∑ i, Real.log (a i : ℝ) = Real.log (n.factorial : ℝ) := by
    rw [← Real.log_prod (fun i _ => (hpos i).ne'), ← Nat.cast_prod, hprod]
  calc
    n * Real.log t = ∑ _i : Fin n, Real.log t := by simp
    _ ≤ ∑ i, Real.log (a i : ℝ) := by
      exact Finset.sum_le_sum fun i _ => Real.log_le_log (by exact_mod_cast ht)
        (by exact_mod_cast ha i)
    _ = _ := hsum

private lemma log_surplus (s : Finset ℕ) (a t : ℕ) (ht : 0 < t) (hta : t ≤ a)
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ a)
    (hl : ∀ p ∈ s, Real.log t + 1 / 20 ≤ Real.log p) :
    Real.log t + (s.card : ℝ) / 20 ≤ Real.log a := by
  have hpos : 0 < a := ht.trans_le hta
  have htlog : 0 ≤ Real.log t := Real.log_natCast_nonneg t
  by_cases hs : s.Nonempty
  · have hdiv := Finset.prod_primes_dvd a (fun p hp' => (hp p hp').prime) hd
    have hprodpos : 0 < ∏ p ∈ s, p :=
      Finset.prod_pos fun p hp' => (hp p hp').pos
    have hsum : ∑ p ∈ s, Real.log p ≤ Real.log a := by
      rw [← Real.log_prod (fun p hp' => by exact_mod_cast (hp p hp').ne_zero),
        ← Nat.cast_prod]
      exact Real.log_le_log (by exact_mod_cast hprodpos)
        (by exact_mod_cast Nat.le_of_dvd hpos hdiv)
    have hlow := Finset.sum_le_sum hl
    have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.card_pos.mpr hs
    simp only [Finset.sum_const, nsmul_eq_mul] at hlow
    nlinarith
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [he, Finset.card_empty, Nat.cast_zero, zero_div, add_zero]
    exact Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast hta)

private lemma log_surplus_of_factors (n t : ℕ) (hn : 0 < n) (ht : 0 < t)
    (a : Fin n → ℕ) (hprod : ∏ i, a i = n.factorial) (ha : ∀ i, t ≤ a i)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ n.factorial)
    (hl : ∀ p ∈ s, Real.log t + 1 / 20 ≤ Real.log p) :
    n * Real.log t + (s.card : ℝ) / 20 ≤ Real.log (n.factorial : ℝ) := by
  classical
  have hassign : ∀ p : ℕ, ∃ i : Fin n, p ∈ s → p ∣ a i := by
    intro p
    by_cases hps : p ∈ s
    · have h := (hp p hps).prime.dvd_finsetProd_iff (S := Finset.univ) a
      rw [hprod] at h
      obtain ⟨i, _, hi⟩ := h.mp (hd p hps)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, hn⟩, fun h => (hps h).elim⟩
  choose f hf using hassign
  have hcount : ∑ i : Fin n, ((s.filter (fun p => f p = i)).card : ℝ) = s.card := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise
      (f := f) (s := s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_surplus (s.filter (fun p => f p = i)) (a i) t ht (ha i)
      (fun p hp' => hp p (Finset.mem_filter.mp hp').1)
      (fun p hp' => by
        obtain ⟨hps, hfi⟩ := Finset.mem_filter.mp hp'
        simpa only [hfi] using hf p hps)
      (fun p hp' => hl p (Finset.mem_filter.mp hp').1))
  rw [Finset.sum_add_distrib, ← Finset.sum_div, hcount] at hsum
  have hpos (i : Fin n) : (a i : ℝ) ≠ 0 := by exact_mod_cast (ht.trans_le (ha i)).ne'
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Real.log_prod (fun i _ => hpos i), ← Nat.cast_prod, hprod] using hsum

private lemma prime_count_lower :
    ∀ᶠ k : ℕ in Filter.atTop,
      (k : ℝ) / 2 ≤ ((Nat.primesLE (2 * k) \ Nat.primesLE k).card : ℝ) * Real.log (2 * k) := by
  have hnat : Filter.Tendsto (fun k : ℕ => (k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have htwo : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * k) Filter.atTop Filter.atTop :=
    hnat.const_mul_atTop (by norm_num)
  have h1 := Chebyshev.tendsto_theta_div_atTop.comp hnat
  have h2 := Chebyshev.tendsto_theta_div_atTop.comp htwo
  have hlo : ∀ᶠ k : ℕ in Filter.atTop,
      (7 / 8 : ℝ) < Chebyshev.theta (2 * k) / (2 * k) :=
    h2.eventually (eventually_gt_nhds (by norm_num))
  have hhi : ∀ᶠ k : ℕ in Filter.atTop,
      Chebyshev.theta k / k < (5 / 4 : ℝ) :=
    h1.eventually_lt_const (by norm_num)
  filter_upwards [hlo, hhi, Filter.eventually_gt_atTop 0] with k hlo hhi hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)).mp hlo
  have hupp := (div_lt_iff₀ hk0).mp hhi
  have hsplit := Finset.sum_sdiff (f := fun p : ℕ => Real.log p)
    (Nat.primesLE_mono (by omega : k ≤ 2 * k))
  rw [← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log] at hsplit
  have hbound := Finset.sum_le_card_nsmul (Nat.primesLE (2 * k) \ Nat.primesLE k)
    (fun p : ℕ => Real.log p) (Real.log (2 * k)) (fun p hp =>
      Real.log_le_log (by exact_mod_cast
        (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.pos)
        (by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1))
  simp only [nsmul_eq_mul] at hbound
  push_cast at hsplit
  linarith

private lemma small_stirling_error :
    ∀ᶠ k : ℕ in Filter.atTop,
      1 ≤ Real.log (2 * k) ∧
      160 * (Real.log (2 * k) / 2 + 1) * Real.log (2 * k) ≤ (2 : ℝ) * k := by
  have htwo : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * k) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have hsq := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp htwo
  have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp htwo
  have hlim : Filter.Tendsto (fun k : ℕ =>
      (Real.log (2 * k) / 2 + 1) * Real.log (2 * k) / (2 * k)) Filter.atTop (nhds 0) := by
    convert (hsq.div_const 2).add hlog using 1
    · funext k
      simp only [Function.comp_apply, one_mul, add_zero, pow_one]
      ring
    · norm_num
  have hlarge := (Real.tendsto_log_atTop.comp htwo).eventually
    (Filter.eventually_ge_atTop 1)
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 160),
    hlarge, Filter.eventually_gt_atTop 0] with k hsmall hlarge hk
  have hk0 : (0 : ℝ) < 2 * k := by exact_mod_cast (by omega : 0 < 2 * k)
  have h := (div_lt_iff₀ hk0).mp hsmall
  exact ⟨hlarge, by linarith⟩

private lemma exp_neg_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h := Real.add_one_le_exp x
  have hprod : Real.exp (-x) * (1 + x) ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h'
    linarith
  have hnonneg : 0 ≤ x * (1 - x) := mul_nonneg hx (by linarith)
  nlinarith [Real.exp_pos (-x)]

private lemma factorization_deficit (k t : ℕ) (hk : 0 < k) (ht : 0 < t)
    (a : Fin (2 * k) → ℕ) (hprod : ∏ i, a i = (2 * k).factorial) (ha : ∀ i, t ≤ a i)
    (hcount : (k : ℝ) / 2 ≤
      ((Nat.primesLE (2 * k) \ Nat.primesLE k).card : ℝ) * Real.log (2 * k))
    (hlog : 1 ≤ Real.log (2 * k))
    (herror : 160 * (Real.log (2 * k) / 2 + 1) * Real.log (2 * k) ≤ (2 : ℝ) * k) :
    (t : ℝ) / (2 * k) ≤ 1 / Real.exp 1 - (1 / (320 * Real.exp 1)) / Real.log (2 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : 0 < 2 * k := by omega
  have hL : 0 < Real.log (2 * k) := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hup := log_factorial_upper (2 * k) hn
  have hbase := log_lower_of_factors (2 * k) t ht a hprod ha
  push_cast at hup hbase
  have hE : Real.log (2 * k) / 2 + 1 ≤ (2 : ℝ) * k / 160 := by
    have hEnonneg : 0 ≤ Real.log (2 * k) / 2 + 1 := by linarith
    nlinarith
  have htlog : Real.log t ≤ Real.log (2 * k) - 3 / 4 := by nlinarith
  have hgap : ∀ p ∈ Nat.primesLE (2 * k) \ Nat.primesLE k,
      Real.log t + 1 / 20 ≤ Real.log p := by
    intro p hp
    obtain ⟨hpn, hpk⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨_, hprime⟩ := Nat.mem_primesLE.mp hpn
    have hkp : k < p := by
      by_contra h
      exact hpk (Nat.mem_primesLE.mpr ⟨by omega, hprime⟩)
    have hle : Real.log k ≤ Real.log p :=
      Real.log_le_log hk0 (by exact_mod_cast hkp.le)
    have hsplit : Real.log (2 * k) = Real.log 2 + Real.log k :=
      Real.log_mul (by norm_num) hk0.ne'
    linarith [Real.log_two_lt_d9]
  have hs := log_surplus_of_factors (2 * k) t hn ht a hprod ha
    (Nat.primesLE (2 * k) \ Nat.primesLE k)
    (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2)
    (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.dvd_factorial.mpr
      (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).1) hgap
  push_cast at hs
  have hweighted : (2 : ℝ) * k *
      (Real.log (2 * k) - 1 - Real.log t) * Real.log (2 * k) ≥ k / 80 := by
    have hmul := mul_le_mul_of_nonneg_right (hs.trans hup) hL.le
    nlinarith
  have hlogdef : Real.log t - Real.log (2 * k) ≤ -1 - 1 / (160 * Real.log (2 * k)) := by
    have hw : (1 : ℝ) / 80 ≤
        2 * (Real.log (2 * k) - 1 - Real.log t) * Real.log (2 * k) := by
      apply (mul_le_mul_iff_left₀ hk0).mp
      nlinarith only [hweighted]
    have hδ : 1 / (160 * Real.log (2 * k)) ≤ Real.log (2 * k) - 1 - Real.log t := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [hw]
    linarith
  have hx : 0 ≤ 1 / (160 * Real.log (2 * k)) := by positivity
  have hx1 : 1 / (160 * Real.log (2 * k)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hexp := Real.exp_le_exp.mpr hlogdef
  rw [Real.exp_sub, Real.exp_log ht0, Real.exp_log (by positivity : (0 : ℝ) < 2 * k)] at hexp
  calc
    (t : ℝ) / (2 * k) ≤ Real.exp (-1 - 1 / (160 * Real.log (2 * k))) := hexp
    _ = (1 / Real.exp 1) * Real.exp (-(1 / (160 * Real.log (2 * k)))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
      simp only [one_div]
    _ ≤ (1 / Real.exp 1) * (1 - (1 / (160 * Real.log (2 * k))) / 2) :=
      mul_le_mul_of_nonneg_left (exp_neg_bound _ hx hx1) (by positivity)
    _ = 1 / Real.exp 1 - (1 / (320 * Real.exp 1)) / Real.log (2 * k) := by ring

private lemma largest_factorization (n : ℕ) (hn : 0 < n) :
    0 < largestLeastFactor n ∧ ∃ a : Fin n → ℕ,
      ∏ i, a i = n.factorial ∧ ∀ i, largestLeastFactor n ≤ a i := by
  let s := {t : ℕ | ∃ a : Fin n → ℕ, ∏ i, a i = n.factorial ∧ ∀ i, t ≤ a i}
  have hone : 1 ∈ s := by
    refine ⟨fun i => (i : ℕ) + 1, ?_, fun i => Nat.succ_le_succ (Nat.zero_le _)⟩
    exact (Fin.prod_univ_eq_prod_range (fun i => i + 1) n).trans
      (Finset.prod_range_add_one_eq_factorial n)
  have hbounded : BddAbove s := by
    refine ⟨n.factorial, ?_⟩
    intro t ht
    obtain ⟨a, hprod, ha⟩ := ht
    have hd := Finset.dvd_prod_of_mem a (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    rw [hprod] at hd
    exact (ha ⟨0, hn⟩).trans (Nat.le_of_dvd n.factorial_pos hd)
  have hpos : 1 ≤ sSup s := le_csSup hbounded hone
  exact ⟨hpos, Nat.sSup_mem ⟨1, hone⟩ hbounded⟩

/-- **Factoring n! into n large factors: the deficit below n/e**

For a positive integer $n$, let $t(n)$ be the largest possible least factor in a product of
$n$ positive integers equal to $n!$. There is a real constant $c>0$ such that
$t(n)/n \le 1/e-c/\log n$ for infinitely many $n$.

Alexeev, Conway, Rosenfeld, Sutherland, Tao, Uhr and Ventullo answered this second question
of Erdős Problem 391 in 2025. Their asymptotic formula is stronger than the bound stated here.

Source: T. F. Bloom, *Erdős Problems*, Problem 391, second question,
https://www.erdosproblems.com/391.

Source: B. Alexeev, E. Conway, M. Rosenfeld, A. Sutherland, T. Tao, M. Uhr and K. Ventullo,
*Decomposing a factorial into large factors*, arXiv:2503.20170v4 (2026),
Theorem 1.3(iv), eqs. (1.4)–(1.5), pp. 2–3, https://arxiv.org/abs/2503.20170v4.
-/
public theorem largestLeastFactorDeficit_holds : largestLeastFactorDeficit := by
  refine ⟨1 / (320 * Real.exp 1), by positivity, ?_⟩
  have htail : ∀ᶠ k : ℕ in Filter.atTop,
      (largestLeastFactor (2 * k) : ℝ) / (2 * k : ℕ) ≤
        1 / Real.exp 1 - (1 / (320 * Real.exp 1)) / Real.log (2 * k : ℕ) := by
    filter_upwards [prime_count_lower, small_stirling_error,
      Filter.eventually_gt_atTop 0] with k hcount herr hk
    obtain ⟨ht, a, hprod, ha⟩ := largest_factorization (2 * k) (by omega)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      factorization_deficit k (largestLeastFactor (2 * k)) hk ht a hprod ha hcount herr.1 herr.2
  obtain ⟨K, hK⟩ := htail.exists_forall_of_atTop
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨2 * max K (N + 1), by omega, ?_⟩
  exact hK _ (le_max_left K (N + 1))


end MathlibExt.NumberTheory.FactorialLargeFactorsErdosProblem391Wanted
