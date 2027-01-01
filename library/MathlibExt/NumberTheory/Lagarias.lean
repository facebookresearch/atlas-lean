/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Lagarias criterion is equivalent to RH

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.Lagarias` —
riemann_hypothesis_iff_lagarias_elementary_criterion
(manifest
`manifests/problems/riemann_hypothesis_iff_lagarias_elementary_criterion.toml`,
rev 1, submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.LagariasWanted` namespace. Mathematical
statements are unchanged. Source: https://arxiv.org/abs/math/0008177
The statement and definition are retained here with a proof of the equivalence.
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal
import MathlibExt.NumberTheory.RobinCriterion.Converse
import MathlibExt.NumberTheory.RobinCriterion.Criterion
import MathlibExt.NumberTheory.RobinCriterion.ScaledLogs
import MathlibExt.NumberTheory.RobinCriterion.ThetaRange
import MathlibExt.NumberTheory.RobinKanekoLagarias

/-!
# Lagarias' elementary criterion

In the forward implication, Robin's inequality covers integers above 5040.
For smaller integers we compare the divisor sum with rational lower bounds for
the harmonic expression. For the converse we evaluate the inequality on least
common multiples and bound the error in the sum over prime powers.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.LagariasWanted.NumberTheory

-- Both original declaration names contain the inner NumberTheory namespace.
set_option linter.dupNamespace false in
/-- The assertion that for every positive integer $n$, the sum of its positive divisors is
at most $H_n + e^{H_n} \log H_n$, where $H_n$ is the $n$-th harmonic number. -/
@[expose] public def LagariasElementaryCriterion : Prop :=
  ∀ n : ℕ,
    0 < n →
      ((σ 1 n : ℕ) : ℝ) ≤
        (harmonic n : ℝ) +
          Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ)

end MathlibExt.NumberTheory.LagariasWanted.NumberTheory

namespace MathlibExt.NumberTheory.Lagarias

open MathlibExt.NumberTheory.LagariasWanted.NumberTheory
open Real MetaMathlibExt.Robin

/-! ## A finite check through 5040 -/

open Finset

-- A divisor d ≤ 70 contributes itself and, if larger than 70, its complementary divisor.
private def divisorPair (n d : ℕ) : ℕ :=
  if n % d = 0 then d + if 70 < n / d then n / d else 0 else 0

private def divisorSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divisorSum n k + divisorPair n (k + 1)

-- Split at 70 and replace each divisor above 70 by its complement.
private lemma sigma_eq_divisorSum {n : ℕ} (hn : 0 < n) (hu : n ≤ 5040) :
    σ 1 n = divisorSum n 70 := by
  have hsum (k : ℕ) : divisorSum n k = ∑ d ∈ range (k + 1), divisorPair n d := by
    induction k with
    | zero => simp [divisorSum, divisorPair, hn.ne']
    | succ k ih => rw [divisorSum, ih, sum_range_succ _ (k + 1)]
  let small (d : ℕ) := if d ≤ 70 then d else 0
  let large (d : ℕ) := if 70 < d then d else 0
  have hsplit (d : ℕ) : d = small d + large d := by
    unfold small large
    split_ifs <;> omega
  rw [ArithmeticFunction.sigma_one_apply, hsum]
  calc
    _ = ∑ d ∈ n.divisors, (small d + large d) := sum_congr rfl fun d _ => hsplit d
    _ = ∑ d ∈ n.divisors, (small d + large (n / d)) := by
      rw [sum_add_distrib, sum_add_distrib, Nat.sum_div_divisors]
    _ = ∑ d ∈ n.divisors.filter (· ≤ 70), (small d + large (n / d)) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro d hd hout
      have hd' : 71 ≤ d := by
        simp [hd] at hout
        omega
      have hq : n / d ≤ 70 := by
        by_contra! h
        have := (Nat.mul_le_mul (show 71 ≤ n / d from h) hd').trans (Nat.div_mul_le_self n d)
        omega
      simp [small, large, Nat.not_le.mpr hd', Nat.not_lt.mpr hq]
    _ = _ := by
      have hfilter : n.divisors.filter (· ≤ 70) = (range (70 + 1)).filter (fun d => n % d = 0) := by
        ext d
        simp [Nat.mem_divisors, hn.ne', Nat.dvd_iff_mod_eq_zero, and_comm, Nat.lt_succ_iff]
      rw [hfilter, sum_filter]
      refine sum_congr rfl fun d hd => ?_
      simp [divisorPair, small, Nat.le_of_lt_succ (mem_range.mp hd), large]

private def harmonicLower (n : ℕ) : ℕ := lowerLog (2 * n + 1) 2 + 5772000

private def checkBound (n : ℕ) : Bool :=
  decide (1000000000 * divisorSum n 70 ≤
    100 * harmonicLower n + 89 * (2 * n + 1) * lowerLog (harmonicLower n) 10000000)

private def checkBlock (j : ℕ) : Bool :=
  (List.range 5).all fun b => (List.range 126).all fun i =>
    let n := 1 + 630 * j + 126 * b + i
    n == 1 || checkBound n

set_option maxHeartbeats 4000000 in
-- Each kernel computation checks 630 indices, with up to 70 trial divisions per index.
private theorem checkBlock_eq_true (j : Fin 8) : checkBlock j.val = true := by
  fin_cases j <;> decide +kernel

private lemma checkBound_eq_true {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 5040) :
    checkBound n = true := by
  have h := checkBlock_eq_true ⟨(n - 1) / 630, by omega⟩
  simp only [checkBlock, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  specialize h (((n - 1) % 630) / 126) (by omega) ((n - 1) % 126) (by omega)
  rw [show 1 + 630 * ((n - 1) / 630) + 126 * (((n - 1) % 630) / 126) +
    (n - 1) % 126 = n by omega] at h
  exact h.resolve_left (by omega)

-- The scale for both logarithms is 10^7. For n ≥ 2 the first bound is
-- at least one after rescaling, so its logarithm is nonnegative.
private lemma harmonicLower_bounds {n : ℕ} (hn : 2 ≤ n) :
    10000000 ≤ harmonicLower n ∧ (harmonicLower n : ℝ) / 10000000 ≤ harmonic n := by
  constructor
  · have h : 1 ≤ Nat.log2 ((2 * n + 1) / 2) := by
      rw [Nat.le_log2 (by omega)]
      omega
    unfold harmonicLower lowerLog
    dsimp only
    omega
  · have h := lowerLog_le (a := 2 * n + 1) (b := 2) (by decide) (by omega)
    push_cast at h
    rw [show (2 * (n : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 by ring] at h
    have hγ := (harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo
      (n := n) (by omega)).1
    unfold harmonicLower
    push_cast
    linarith [eulerMascheroniConstant_mem_Ioo_decimal.1]

private lemma exp_harmonic_lower {n : ℕ} (hn : 2 ≤ n) :
    1.78 * (n + 1 / 2 : ℝ) ≤ exp (harmonic n : ℝ) := by
  have hγ := (harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo
    (n := n) (by omega)).1
  have he : 1.78 ≤ exp 0.5772 := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.5772) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h : exp (0.5772 + log (n + 1 / 2 : ℝ)) ≤ exp (harmonic n : ℝ) :=
    exp_le_exp.mpr (by linarith [eulerMascheroniConstant_mem_Ioo_decimal.1])
  rw [exp_add, exp_log (by positivity)] at h
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans h

private lemma small_bound {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 5040) :
    (σ 1 n : ℝ) ≤ harmonic n + exp (harmonic n : ℝ) * log (harmonic n : ℝ) := by
  have h := checkBound_eq_true hn hu
  rw [checkBound, decide_eq_true_eq, ← sigma_eq_divisorSum (by omega : 0 < n) hu] at h
  have hscaled : 1000000000 * (σ 1 n : ℝ) ≤ 100 * (harmonicLower n : ℝ) +
      89 * (2 * n + 1 : ℝ) * lowerLog (harmonicLower n) 10000000 := by exact_mod_cast h
  obtain ⟨hl, hH⟩ := harmonicLower_bounds hn
  have hl' : (10000000 : ℝ) ≤ harmonicLower n := by exact_mod_cast hl
  have hlog : (lowerLog (harmonicLower n) 10000000 : ℝ) / 10000000 ≤ log (harmonic n : ℝ) := by
    have ht := lowerLog_le (b := 10000000) (by decide) hl
    push_cast at ht
    linarith [log_le_log (by linarith) hH]
  have hprod := mul_le_mul (exp_harmonic_lower hn) hlog (by positivity) (exp_pos _).le
  linarith

private lemma criterion_of_rh (hrh : RiemannHypothesis) : LagariasElementaryCriterion := by
  intro n hn
  by_cases h : n = 1
  · subst n
    norm_num [show harmonic 1 = 1 by norm_num [harmonic_succ, harmonic]]
  rcases le_or_gt n 5040 with hu | hl
  · exact small_bound (by omega) hu
  · have hσ := MetaMathlibExt.kaneko_lagarias_of_robin n
      (MetaMathlibExt.robin_criterion_for_riemann_hypothesis.mp hrh n hl)
    have hpos : 0 < (harmonic n : ℝ) := by exact_mod_cast harmonic_pos hn.ne'
    exact hσ.le.trans (le_add_of_nonneg_left hpos.le)

/-! ## From the harmonic inequality to a bound on the prime-power error -/

private lemma log_tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    log v ≤ log u + (v - u) / u := by
  have h := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne'] at h
  rw [sub_div, div_self hu.ne']
  linarith

-- The two terms absorbed by n/y come from H and the extra 1 in exp γ (n + 1).
private lemma log_remainder_le {y : ℝ} (hy : 800 ≤ y) :
    1 + y + (log y + 1 / y) ≤ exp y / y := by
  have hy₀ : 0 < y := by linarith
  have hpow : 4 * y ^ 2 ≤ exp y := by
    have h := sum_le_exp_of_nonneg hy₀.le 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith [mul_nonneg (show 0 ≤ y - 24 by linarith) (sq_nonneg y), sq_nonneg y]
  have hinv : 1 / y ≤ 1 := (div_le_iff₀ hy₀).mpr (by linarith)
  have hdiv : 4 * y ≤ exp y / y := (le_div_iff₀ hy₀).mpr (by linarith)
  linarith [log_le_self hy₀.le]

private lemma logSigma_le (h : LagariasElementaryCriterion) {n : ℕ} (hn : 0 < n)
    (hy : 800 ≤ log n) :
    logSigma n ≤ eulerMascheroniConstant + log (log (log n)) + 2 / log n := by
  let y := log n
  let H := (harmonic n : ℝ)
  let g := exp eulerMascheroniConstant
  change 800 ≤ y at hy
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hy₀ : 0 < y := by linarith
  have hlog : 1 ≤ log y := by
    rw [le_log_iff_exp_le hy₀]
    linarith [exp_one_lt_d9]
  have hlog₀ : 0 < log y := by linarith
  have hg : 1 ≤ g := Real.one_le_exp (by linarith [one_half_lt_eulerMascheroniConstant])
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hH : H ≤ 1 + y := harmonic_le_one_add_log n
  have hlogH : log H ≤ log y + 1 / y := by
    have hH₀ : 0 < H := by
      unfold H
      exact_mod_cast harmonic_pos hn.ne'
    apply (log_tangent hy₀ hH₀).trans
    gcongr
    linarith
  have hexpH : exp H ≤ g * (n + 1 : ℝ) := by
    have hγ := eulerMascheroniSeq_lt_eulerMascheroniConstant n
    change H - log ((n : ℝ) + 1) < eulerMascheroniConstant at hγ
    rw [← exp_log (show 0 < (n : ℝ) + 1 by positivity)]
    unfold g
    rw [← exp_add, exp_le_exp]
    linarith
  have hratio : (σ 1 n : ℝ) / n ≤ g * (log y + 2 / y) := by
    rw [div_le_iff₀ hn₀]
    apply (h n hn).trans
    have h₁ : H ≤ g * (1 + y) := hH.trans (le_mul_of_one_le_left (by positivity) hg)
    have h₂ : exp H * log H ≤ g * (n + 1 : ℝ) * (log y + 1 / y) :=
      (mul_le_mul_of_nonneg_left hlogH (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hexpH (by positivity))
    apply (add_le_add h₁ h₂).trans
    have hr := log_remainder_le hy
    rw [show exp y = (n : ℝ) from exp_log hn₀] at hr
    have hgr := mul_le_mul_of_nonneg_left hr hg₀.le
    field_simp at hgr ⊢
    linarith
  have hσ : (0 : ℝ) < σ 1 n := by exact_mod_cast ArithmeticFunction.sigma_pos_iff.mpr hn
  apply (Real.log_le_log (div_pos hσ hn₀) hratio).trans
  rw [log_mul hg₀.ne' (by positivity), show log g = eulerMascheroniConstant from log_exp _]
  change eulerMascheroniConstant + _ ≤ eulerMascheroniConstant + log (log y) + 2 / y
  have ht := log_tangent hlog₀ (show 0 < log y + 2 / y by positivity)
  rw [add_sub_cancel_left] at ht
  linarith [div_le_self (by positivity : 0 ≤ 2 / y) hlog]

-- Evaluate at the least common multiple through ⌊x⌋. The tangent term cancels
-- the correction involving ψ(x) in the definition of primeError.
private lemma primeError_le_of_criterion (h : LagariasElementaryCriterion) {x : ℝ}
    (hx : 1000 ≤ x) : primeError x ≤ 12 / sqrt x := by
  let n := Nat.lcmUpto ⌊x⌋₊
  have hn : 0 < n := Nat.lcmUpto_pos _
  have he : log n = Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hψ := (theta_range hx).1.trans_le (Chebyshev.theta_le_psi x)
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hψ₁ : 1 < Chebyshev.psi x := by linarith
  have hψ₀ := zero_lt_one.trans hψ₁
  have ht : log (log (Chebyshev.psi x)) ≤
      log (log x) + price x * (Chebyshev.psi x - x) := by
    have hl := log_pos hx₁
    have h₁ := log_tangent hl (log_pos hψ₁)
    have h₂ := div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr (log_tangent hx₀ hψ₀)) hl.le
    rw [show price x * (Chebyshev.psi x - x) = ((Chebyshev.psi x - x) / x) / log x by
      unfold price
      field_simp]
    linarith
  have hσ := logSigma_le h hn (by rw [he]; linarith)
  rw [he] at hσ
  have hr : 2 / Chebyshev.psi x ≤ 4 / sqrt x := by
    rw [div_le_div_iff₀ hψ₀ (sqrt_pos_of_pos hx₀)]
    linarith [Real.sqrt_le_left hx₀.le |>.mpr (by nlinarith : x ≤ x ^ 2)]
  obtain ⟨_, hsum, hgap⟩ := primePowerSum_sandwich hx₁.le
  change _ - logSigma n ≤ _ at hgap
  unfold primeError
  rw [show (12 : ℝ) / sqrt x = 8 / sqrt x + 4 / sqrt x by ring]
  linarith

private lemma cutError_majorant (h : LagariasElementaryCriterion) :
    ∃ C : ℝ, ∀ x : ℝ, 1 < x → cutError x ≤ C * x ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn primeError (Set.Icc 2 1000) from continuousOn_primeError.mono
      fun x hx => lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hx.1)
  refine ⟨12 + |K| * sqrt 1000, fun x hx => ?_⟩
  have hx₀ := zero_lt_one.trans hx
  rw [Real.rpow_neg hx₀.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  by_cases hx₂ : 2 < x
  · rw [cutError, Set.indicator_of_mem hx₂]
    rcases le_total 1000 x with hi | hi
    · exact (primeError_le_of_criterion h hi).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    · rw [le_div_iff₀ (sqrt_pos_of_pos hx₀)]
      have hb : primeError x ≤ |K| :=
        (le_abs_self _).trans ((hK x ⟨hx₂.le, hi⟩).trans (le_abs_self K))
      exact (mul_le_mul hb (sqrt_le_sqrt hi) (by positivity) (by positivity)).trans
        (le_add_of_nonneg_left (by norm_num))
  · rw [cutError, Set.indicator_of_notMem hx₂]
    positivity

-- Use the continuation and reflection argument of MetaMathlibExt.Robin.rh_of_robin
-- with the majorant obtained from the harmonic inequality.
private lemma rh_of_criterion (h : LagariasElementaryCriterion) : RiemannHypothesis := by
  obtain ⟨C, hC⟩ := cutError_majorant h
  have ha := analytic_tail measurable_cutError (fun _ => integrable_of_majorant hC)
  have hz {z : ℂ} (he : riemannZeta z = 0) : z.re ≤ 1 / 2 := by
    have hn : z ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero he
    rw [riemannZeta_eq_inv_sub_mul hn] at he
    exact le_of_not_gt fun hgt => mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hn))
      (nonzero_of_analytic (fun s hs => analytic_errorTransform (ha s hs)) hgt) he
  intro s hs ht h₁
  have hp : 0 < s.re := lt_of_not_ge fun hle =>
    ht ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hs)
  have hn (n : ℕ) : s ≠ -n := by
    rintro rfl
    simp only [Complex.neg_re, Complex.natCast_re] at hp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : riemannZeta (1 - s) = 0 := by rw [riemannZeta_one_sub hn h₁, hs, mul_zero]
  have hu := hz hr
  rw [Complex.sub_re, Complex.one_re] at hu
  linarith [hz hs]

end MathlibExt.NumberTheory.Lagarias

namespace MathlibExt.NumberTheory.LagariasWanted.NumberTheory

open MathlibExt.NumberTheory.Lagarias

set_option linter.dupNamespace false in
/-- **Lagarias' elementary criterion for the Riemann hypothesis.** The Riemann hypothesis holds
(every zero $s$ of the Riemann zeta function with $s \ne 1$ that is not one of the trivial zeros
$-2, -4, -6, \dots$ has real part $1/2$) if and only if, for every positive integer $n$,
$$\sigma(n) \le H_n + e^{H_n} \log H_n,$$
where $\sigma(n)$ is the sum of the positive divisors of $n$ and $H_n = \sum_{k=1}^{n} 1/k$ is
the $n$-th harmonic number.

As of 7 December 2026, this equivalence is not proved here. Its left side, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here). Lagarias (2002,
Theorem 1.1) states: "Problem $E$ is equivalent to the Riemann hypothesis." Problem E reads: "Let
$H_{n}=\sum\limits_{j=1}^{n}\frac{1}{j}$. Show that, for each $n\geq 1$,
$\sum_{d|n}d\leq H_{n}+\exp(H_{n})\log(H_{n}),$ with equality only for $n=1$."

Source: https://arxiv.org/abs/math/0008177 Via leanprover/lean-eval@38361be, problem
`riemann_hypothesis_iff_lagarias_elementary_criterion`; J. C. Lagarias, An elementary problem
equivalent to the Riemann hypothesis, Amer. Math. Monthly 109 (2002), no. 6, 534–543,
https://doi.org/10.1080/00029890.2002.11919883, quoted as rendered in arXiv:math/0008177v2 (ar5iv,
https://ar5iv.labs.arxiv.org/html/math/0008177), §1, Problem E and Theorem 1.1; L. Alpöge, Lean
library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch
`original` of https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem riemann_hypothesis_iff_lagarias_elementary_criterion :
    RiemannHypothesis ↔ LagariasElementaryCriterion :=
  ⟨criterion_of_rh, rh_of_criterion⟩

end MathlibExt.NumberTheory.LagariasWanted.NumberTheory
