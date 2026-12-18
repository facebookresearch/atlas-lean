/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import MathlibExt.NumberTheory.Amicable

/-!
# Counting failures of Robin's inequality

The number of integers between `5040` (exclusive) and `x` (inclusive) that fail Robin's
inequality is `O(x / log (log x))`. The proof counts exceptions up to `√x` directly and
bounds the rest using the sum of the abundancy indices `σ(n) / n`. As a consequence, among the
integers from `1` to `N` the fraction satisfying Robin's strict inequality tends to `1`.

## References

* Idris Assani, Aiden Chester, and Alex Paschal, *On Robin’s Inequality and the Kaneko–Lagarias
  Inequality*, INTEGERS 26 (2026), Article A86, pp. 1–15, Theorem 8 (p. 9).
  https://math.colgate.edu/~integers/aa86/aa86.pdf
* Florian Luca and Patrick Solé, *On Robin’s Inequality*, INTEGERS 25 (2025), Article A8,
  pp. 1–7, Theorem 1 (p. 2). We use its exceptional-count bound in place of the
  two-adic decomposition in the proof of Theorem 8.
  https://math.colgate.edu/~integers/z8/z8.pdf
-/

open Filter Finset Real Topology

namespace MetaMathlibExt

@[expose] public section

/-- **Robin exceptional set.** For a real number $x$, the Robin exceptional set up to $x$ is the
set of natural numbers $n$ with $7! = 5040 < n \le x$ that fail Robin's inequality, that is,
with $\sigma(n) \ge e^\gamma n \log\log n$, where $\sigma(n)$ is the sum of the divisors of $n$
and $\gamma$ is the Euler–Mascheroni constant. Its cardinality is the counting function $N_R(x)$.

Source: Florian Luca and Patrick Solé, *On Robin's Inequality*, INTEGERS 25 (2025), Article A8,
Section 1. -/
public noncomputable def robinExceptionalSet (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Ioc 5040 ⌊x⌋₊).filter fun n =>
    Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤
      (ArithmeticFunction.sigma 1 n : ℝ)

/-- **The Robin exceptional set is empty up to $7!$.** For every real $x \le 7! = 5040$, the
Robin exceptional set up to $x$ is empty; that is, its cardinality $N_R(x)$ is $0$.

Source: Florian Luca and Patrick Solé, *On Robin's Inequality*, INTEGERS 25 (2025), Article A8,
Section 1 (definition of `N_R(x)`). -/
public theorem robinExceptionalSet_eq_empty_of_le {x : ℝ} (hx : x ≤ 5040) :
    robinExceptionalSet x = ∅ := by
  have h : ⌊x⌋₊ ≤ 5040 := Nat.floor_le_of_le (by exact_mod_cast hx)
  simp [robinExceptionalSet, Finset.Ioc_eq_empty_of_le h]

/-- Above the square-root cutoff, a failure contributes at least half of
`log (log x)` to the sum of the abundancy indices. -/
private theorem log_log_le_two_mul_sigma_div {x : ℝ} {n : ℕ}
    (hx : 0 < x) (hlog : 4 ≤ log x) (hcut : √x ≤ n) (hn : n ∈ robinExceptionalSet x) :
    log (log x) ≤ 2 * ((ArithmeticFunction.sigma 1 n : ℝ) / n) := by
  have hlogn := log_le_log (sqrt_pos.2 hx) hcut
  rw [log_sqrt hx.le] at hlogn
  have hn₂ : 2 ≤ log n := by linarith
  have hcomp : log x ≤ (log n) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₂) (show 0 ≤ log n by linarith)]
  have hlogs := log_le_log (by linarith : 0 < log x) hcomp
  rw [log_pow] at hlogs
  have hfail := (mem_filter.mp hn).2
  have hn₀ : 0 < (n : ℝ) := (sqrt_pos.2 hx).trans_le hcut
  have hγ : 1 ≤ exp eulerMascheroniConstant :=
    one_le_exp (by linarith [one_half_lt_eulerMascheroniConstant])
  have hratio : log (log n) ≤ (ArithmeticFunction.sigma 1 n : ℝ) / n := by
    apply (le_div_iff₀ hn₀).2
    calc
      log (log n) * n ≤ (exp eulerMascheroniConstant * n) * log (log n) := by
        rw [mul_comm (log (log n))]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn₀.le hγ)
          (log_nonneg (by linarith))
      _ ≤ _ := hfail
  exact hlogs.trans (by simpa using mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2))

/-- **Failures of Robin's inequality number $O(x/\log\log x)$.** Let $N_R(x)$ be the number of
elements of the Robin exceptional set up to $x$. Then $N_R(x) = O(x / \log\log x)$ as the real
number $x$ tends to infinity.

Source: Florian Luca and Patrick Solé, *On Robin's Inequality*, INTEGERS 25 (2025), Article A8,
Theorem 1 (`integers-2025-A8-thm-1`). -/
public theorem card_robinExceptionalSet_isBigO_div_log_log :
    (fun x : ℝ => ((robinExceptionalSet x).card : ℝ)) =O[atTop]
      fun x : ℝ => x / Real.log (Real.log x) := by
  classical
  let Z := ∑' k : ℕ, (1 : ℝ) / (k + 1) ^ 2
  refine Asymptotics.isBigO_iff.mpr ⟨2 + 2 * Z, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 4]
    with x hx hlog
  have hx₀ : 0 < x := by linarith
  have hll : 0 < log (log x) := log_pos (by linarith)
  let small := (robinExceptionalSet x).filter fun n : ℕ => (n : ℝ) ≤ √x
  let large := (robinExceptionalSet x).filter fun n : ℕ => ¬ (n : ℝ) ≤ √x
  have hsmall : (small.card : ℝ) ≤ √x := by
    have hsub : small ⊆ Ioc 0 ⌊√x⌋₊ := by
      intro n hn
      obtain ⟨hn, hcut⟩ := mem_filter.mp hn
      have hn' := (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact mem_Ioc.mpr ⟨by omega, Nat.le_floor hcut⟩
    have hc := card_le_card hsub
    simp only [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (sqrt_nonneg x))
  have hsmall_sum : (small.card : ℝ) * log (log x) ≤ 2 * x := by
    have hll' : log (log x) ≤ 2 * √x := by
      linarith [log_le_self (show 0 ≤ log x by linarith), log_le_self (sqrt_nonneg x),
        log_sqrt hx₀.le]
    calc
      _ ≤ √x * (2 * √x) := mul_le_mul hsmall hll' hll.le (sqrt_nonneg x)
      _ = _ := by nlinarith [sq_sqrt hx₀.le]
  have hlarge_sum : (large.card : ℝ) * log (log x) ≤ 2 * (Z * x) := calc
    _ = ∑ _n ∈ large, log (log x) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ large, 2 * ((ArithmeticFunction.sigma 1 n : ℝ) / n) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn, hcut⟩ := mem_filter.mp hn
      exact log_log_le_two_mul_sigma_div hx₀ hlog (le_of_not_ge hcut) hn
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, 2 * ((ArithmeticFunction.sigma 1 n : ℝ) / n) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro n hn
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1
      exact mem_Icc.mpr ⟨by omega, hhi⟩
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (MathlibExt.NumberTheory.AmicableWanted.sum_sigma_div_lt x hx).le (by norm_num)
  have hcard : small.card + large.card = (robinExceptionalSet x).card :=
    card_filter_add_card_filter_not _
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (div_nonneg hx₀.le hll.le)]
  rw [← mul_div_assoc, le_div_iff₀ hll, ← hcard, Nat.cast_add, add_mul]
  linarith

/-- **Robin's inequality holds on a set of natural density one.** Let $\sigma(n)$ be the sum of
the divisors of $n$, $\gamma$ the Euler–Mascheroni constant and $\log$ the natural logarithm. The
proportion of the integers $n$ with $1 \le n \le N$ that satisfy Robin's inequality
$\sigma(n) < e^{\gamma} n \log \log n$ tends to $1$ as $N \to \infty$.

Source: Idris Assani, Aiden Chester, and Alex Paschal, *On Robin's Inequality and the
Kaneko-Lagarias Inequality*, INTEGERS 26 (2026), Article A86, Theorem 8 (`integers-2026-A86-thm-8`).
-/
public theorem robin_inequality_density_one :
    Tendsto (fun N : ℕ => ((Finset.Icc 1 N).filter fun n : ℕ =>
        (ArithmeticFunction.sigma 1 n : ℝ) <
          exp eulerMascheroniConstant * n * log (log n)).card / (N : ℝ)) atTop (𝓝 1) := by
  classical
  let good (n : ℕ) : Prop :=
    (ArithmeticFunction.sigma 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)
  let failures (N : ℕ) := (Icc 1 N).filter fun n => ¬ good n
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_log_atTop).comp hcast
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp card_robinExceptionalSet_isBigO_div_log_log
  have hupper : Tendsto (fun N : ℕ => (5040 : ℝ) / N + C / log (log N)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hcast.const_div_atTop 5040).add (hlog.const_div_atTop C)
  have hfailures : Tendsto (fun N => ((failures N).card : ℝ) / N) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1,
      hcast.eventually hC] with N hN hlogN hbound
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogPos : 0 < log (log (N : ℝ)) := zero_lt_one.trans_le hlogN
    have hsub : failures N ⊆ Icc 1 5040 ∪ robinExceptionalSet (N : ℝ) := by
      intro n hn
      obtain ⟨hn, hfail⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
      refine mem_union.mpr ?_
      by_cases hs : n ≤ 5040
      · exact Or.inl (mem_Icc.mpr ⟨hlo, hs⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge hs, by simpa using hhi⟩,
          le_of_not_gt hfail⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    norm_num only [Nat.card_Icc] at hcard
    have hcard' : ((failures N).card : ℝ) ≤ 5040 + ((robinExceptionalSet (N : ℝ)).card : ℝ) :=
      by exact_mod_cast hcard
    have hbound' : ((robinExceptionalSet (N : ℝ)).card : ℝ) ≤ C * (N / log (log N)) := by
      simpa only [Real.norm_eq_abs, Nat.abs_cast,
        abs_of_nonneg (div_nonneg hNpos.le hlogPos.le)] using hbound
    calc
      _ ≤ (5040 + ((robinExceptionalSet (N : ℝ)).card : ℝ)) / N :=
        div_le_div_of_nonneg_right hcard' hNpos.le
      _ ≤ (5040 + C * ((N : ℝ) / log (log N))) / N := by gcongr
      _ = _ := by field_simp
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine (show Tendsto (fun N => 1 - ((failures N).card : ℝ) / N) atTop (𝓝 1) by
    simpa only [sub_zero] using hone.sub hfailures).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : ((Icc 1 N).filter good).card + (failures N).card = N := by
    simpa [Nat.card_Icc] using card_filter_add_card_filter_not (s := Icc 1 N) good
  have hc' : (((Icc 1 N).filter good).card : ℝ) + ((failures N).card : ℝ) = N := by
    exact_mod_cast hc
  change 1 - ((failures N).card : ℝ) / N = (((Icc 1 N).filter good).card : ℝ) / N
  field_simp
  linarith

end

end MetaMathlibExt
