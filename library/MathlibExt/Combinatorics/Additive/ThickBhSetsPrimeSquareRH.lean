/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.NumberTheory.PrimeIntervals.PrimePowerLoss
import MathlibExt.NumberTheory.PrimeIntervals.SmallIntervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The prime interval under RH used in constructing thick Bₕ-sets

Above the finite range, use a tent whose support in logarithmic coordinates has
the prescribed endpoints. If the interval contains no prime, the contribution
of proper prime powers is too small to account for the pole term.
-/

open Real Filter Topology

namespace MetaMathlibExt

namespace PrimeIntervals

private theorem log_start : 6 < log 1024 ∧ log 1024 < 7 := by
  rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, log_pow]
  push_cast
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem log_power_bound {n : ℝ} (hn : 1024 ≤ n) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) :
    log n ^ j / n ≤ 7 ^ j / 1024 := by
  have hn0 : 0 < n := by linarith
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast hj
  have hL := Real.log_le_log (by norm_num : (0 : ℝ) < 1024) hn
  have hk : (j : ℝ) ≤ 3 := by exact_mod_cast hj'
  have h1 : log n ≤ 7 * exp ((log n - log 1024) / j) := by
    have h : 0 ≤ (log n - log 1024) / j := div_nonneg (sub_nonneg.mpr hL) hj0.le
    have he := Real.add_one_le_exp ((log n - log 1024) / j)
    have hid : (log n - log 1024) / j * j = log n - log 1024 := div_mul_cancel₀ _ hj0.ne'
    nlinarith [log_start.2]
  have hp := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ n)) h1 j
  rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hj0.ne', Real.exp_sub,
    Real.exp_log hn0, Real.exp_log (by norm_num : (0 : ℝ) < 1024)] at hp
  rw [div_le_iff₀ hn0]
  exact hp.trans (le_of_eq (by ring))

private theorem width_eq {L : ℝ} (hL : 0 < L) : (1 + 1 / L) ^ 2 * L = L + 2 + 1 / L := by
  field_simp
  ring

private theorem width_bounds {n : ℝ} (hn : 1024 ≤ n) :
    let L := log n
    let d := (1 + 1 / L) ^ 2 * L
    let H := log (n + d)
    let a := H - L
    0 < d ∧ 0 < a ∧ a ≤ 1 / 10 ∧ log (1 / a) + 3 / 2 ≤ L ∧
      L + 1.89 < a * n ∧ 3 * H ^ 2 * (d + 1) / n < 1.7 := by
  intro L d H a
  have hn0 : 0 < n := by linarith
  have hL : 6 < L := log_start.1.trans_le (Real.log_le_log (by norm_num) hn)
  have hL0 : 0 < L := by linarith
  have he : d = L + 2 + 1 / L := width_eq hL0
  have hi : 0 < 1 / L := by positivity
  have hi' : 1 / L ≤ 1 / 6 := by gcongr
  have hd : 8 < d := by linarith
  have hd0 : 0 < d := by linarith
  have hd1 : d ≤ 1.4 * L := by linarith
  have hd2 : d + 1 ≤ 1.55 * L := by linarith
  have h1 : L / n ≤ 7 / 1024 := by
    simpa only [pow_one] using log_power_bound hn (j := 1) (by decide) (by decide)
  have h2 : L ^ 2 / n ≤ 7 ^ 2 / 1024 := log_power_bound hn (by decide) (by decide)
  have h3 : L ^ 3 / n ≤ 7 ^ 3 / 1024 := log_power_bound hn (by decide) (by decide)
  have hsmall : d ^ 2 < 0.1 * n := by
    rw [div_le_iff₀ hn0] at h2
    nlinarith [pow_le_pow_left₀ hd0.le hd1 2]
  have ha : 0 < a := sub_pos.mpr (Real.log_lt_log hn0 (by linarith : n < n + d))
  have hau : a ≤ d / n := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (n + d) / n by positivity)
    rw [Real.log_div (by positivity) hn0.ne', add_div, div_self hn0.ne'] at h
    unfold a H L
    linarith
  have hal : d / (n + d) ≤ a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < n / (n + d) by positivity)
    rw [Real.log_div hn0.ne' (by positivity)] at h
    have hh : n / (n + d) + d / (n + d) = 1 := by rw [← add_div, div_self (by positivity)]
    unfold a H L
    linarith
  have ha' : a ≤ 1 / 10 := by
    apply hau.trans
    rw [div_le_iff₀ hn0] at h1 ⊢
    linarith
  have hH : H ≤ 1.02 * L := by unfold a at ha'; linarith
  have hH0 : 0 ≤ H := by unfold a at ha; linarith
  refine ⟨hd0, ha, ha', ?_, ?_, ?_⟩
  · have hb : 1 / a ≤ n / 6 := by
      calc
        _ ≤ 1 / (d / (n + d)) := by gcongr
        _ ≤ n / 6 := by
          rw [one_div, inv_div, div_le_div_iff₀ hd0 (by norm_num)]
          nlinarith
    have hex : exp (3 / 2) < 6 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.exp_add]
      have h := Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num at h
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hlog := Real.log_le_log (by positivity : 0 < 1 / a) hb
    rw [Real.log_div hn0.ne' (by norm_num)] at hlog
    unfold L
    linarith [(Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 6)).mpr hex]
  · calc
      _ < d - 0.1 := by linarith
      _ ≤ d / (n + d) * n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hal hn0.le
  · rw [div_le_iff₀ hn0] at h3
    rw [div_lt_iff₀ hn0]
    have h := mul_le_mul (pow_le_pow_left₀ hH0 hH 2) hd2 (by linarith : 0 ≤ d + 1) (sq_nonneg _)
    nlinarith

private theorem large (hRH : RiemannHypothesis) {n : ℝ} (hn : 1024 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ (p : ℝ) < (n + (1 + 1 / log n) ^ 2 * log n) ^ 2 := by
  let L := log n
  let d := (1 + 1 / L) ^ 2 * L
  let H := log (n + d)
  let a := H - L
  let x := H + L
  obtain ⟨hd, ha, ha', hlog, hlower, hloss⟩ := width_bounds hn
  have hL : 6 < L := log_start.1.trans_le (Real.log_le_log (by norm_num) hn)
  have hx : x - a = 2 * log n := by unfold x a L; ring
  have hu : x + a = 2 * log (n + d) := by unfold x a H; ring
  by_contra h
  have hb (s : ℝ) (hs : 1 / 2 < s) (hs' : s < 1) :
      a * exp ((1 - s) * (x - a)) ≤ L + 1 / 100 + 1.7 := by
    have hp := sum_primeTerm_le_of_no_prime (by linarith : 1 ≤ n) hd ha hx hu hs.le h
    have hi := Tent.prime_interval_inequality ha ha' hRH hs hs' (x := x) (B := 1.7)
      (by rw [hx]; unfold L at hL; linarith) (fun N => (hp N).trans hloss.le)
    exact hi.trans (by gcongr)
  -- Only the elementary lower bound for the pole term is taken to the critical line.
  have ht : Tendsto (fun s : ℝ => a * exp ((1 - s) * (x - a))) (𝓝[>] (1 / 2 : ℝ))
      (𝓝 (a * exp ((1 - 1 / 2) * (x - a)))) :=
    (by fun_prop : Continuous (fun s : ℝ => a * exp ((1 - s) * (x - a)))).continuousWithinAt
  have hlim := le_of_tendsto ht (b := L + 1 / 100 + 1.7) (by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with s h1 h2
    exact hb s h1 h2)
  rw [hx, show (1 - 1 / 2) * (2 * log n) = log n by ring, Real.exp_log (by linarith)] at hlim
  change L + 1.89 < a * n at hlower
  linarith

end PrimeIntervals

/-- **Dudek–Grenié–Molteni theorem.** Assume the Riemann Hypothesis. Then for every natural
number $n \ge 2$ there is a prime $p$ with
$n^2 < p < \bigl(n + (1 + 1/\log n)^2 \log n\bigr)^2$, where $\log$ is the natural logarithm.

The proof here assumes Mathlib's `RiemannHypothesis`. This hypothesis has a Lean proof
outside this library (the theorem `riemannHypothesis` of Levent Alpöge's Lean library of
20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f; these checks are reported by those sources and were
not run here).

Source: Kevin O'Bryant, *Constructing Thick `B_h`-Sets*, Journal of Integer Sequences 27
(2024), Article 24.1.2, Theorem 12 (`jis-2024-24.1.2-thm-12`); L. Alpöge, Lean library of 20
November 2026, `src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
public theorem exists_prime_between_sq_of_RH (hRH : RiemannHypothesis) (n : ℕ)
    (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ ((n : ℝ) ^ 2 < p) ∧
      (p : ℝ) < ((n : ℝ) + (1 + 1 / Real.log n) ^ 2 * Real.log n) ^ 2 := by
  by_cases h : n < 1024
  · obtain ⟨p, hp, hlo, hhi⟩ := PrimeIntervals.exists_prime_between_sq_add_four n hn h
    refine ⟨p, hp, by exact_mod_cast hlo, ?_⟩
    apply lt_of_lt_of_le (show (p : ℝ) < ((n : ℝ) + 4) ^ 2 by exact_mod_cast hhi)
    have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [PrimeIntervals.width_eq hL]
    gcongr
    field_simp
    nlinarith [sq_nonneg (Real.log n - 1)]
  · exact PrimeIntervals.large hRH (by exact_mod_cast le_of_not_gt h)

end MetaMathlibExt
