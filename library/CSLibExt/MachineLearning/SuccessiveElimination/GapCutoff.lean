/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A gap-dependent sample cutoff for successive elimination

Successive elimination with unknown biases (Even-Dar, Mannor and Mansour, Section 3.1,
Algorithm 3, p. 1086) samples every surviving arm once per round and, at round `t`, uses the
confidence radius `α_t = √(ln(c n t² / δ) / t)` for `n` arms, a confidence parameter `δ` and a
constant `c`. The proof of their Theorem 8 (p. 1087) eliminates an arm of gap `Δ_i` at a round
`t_i` with `Δ_i - 2 α_{t_i} ≥ 2 α_{t_i}`, and states `t_i = O(ln(n / (δ Δ_i)) / Δ_i²)`. This file
gives an explicit such round for `c = 5`, `k` arms and a gap `D`:

  `t(D, k, δ) = ⌈128 ln(8k / (δ D)) / D²⌉`.

## Main definitions

* `gapCutoff D k δ`: the cutoff `⌈128 ln(8k / (δ D)) / D²⌉₊`.

## Main statements

* `four_mul_sqrt_log_div_le_of_gapCutoff_le`: for `D > 0` and `0 < δ ≤ 1`, every natural number
  `t ≥ t(D, k, δ)` satisfies `4 √(ln(5 k t² / δ) / t) ≤ D`.
* `gapCutoff_pos` and `gapCutoff_lt`: for `0 < D ≤ 1`, `0 < δ ≤ 1` and `k ≥ 1`,
  `1 ≤ t(D, k, δ) < 128 ln(8k / (δ D)) / D² + 1`.
* `gapCutoff_le_of_two_le`: for `0 < D ≤ 1`, `0 < δ ≤ 1` and `k ≥ 2`,
  `t(D, k, δ) ≤ 514 ln(k / (δ D)) / D²`.

## Scope

The source fixes no constant `c` beyond `c > 4` and states the elimination round only up to a
constant factor. The value `c = 5` and the constants `128`, `8` and `514` are chosen here; the
hypotheses `D ≤ 1` and `δ ≤ 1` of the bounds on the cutoff match gaps between means of rewards in
`[0, 1]` (the source's Section 2.1, p. 1082) and confidence levels `1 - δ ≥ 0`.

## Conventions

Lean's conventions `x / 0 = 0`, `ln 0 = 0` and `√x = 0` for `x < 0` apply: with `k = 0` or
`t = 0` the left side of the first inequality is `0`.

## References

* E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
  Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
  1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>: Section 2.1
  (p. 1082), Section 3.1 (pp. 1085–1087), Algorithm 3 (p. 1086), Theorem 8 (pp. 1086–1087) and
  its proof (p. 1087).
-/

@[expose] public section

namespace Cslib.MachineLearning.SuccessiveElimination

open Real

/-- **Gap-dependent sample cutoff for successive elimination.** For a real gap $D$, a natural
number $k$ of arms and a real confidence parameter $\delta$, the cutoff $t(D,k,\delta)$ is the
least natural number that is at least $128\ln(8k/(\delta D))/D^2$, so it is $0$ when that number is
at most $0$; Lean's conventions $x/0=0$ and $\ln 0=0$ apply.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086) and the proof
of Theorem 8 (p. 1087). The source states the elimination round of an arm of gap $\Delta_i$ among
$n$ arms as $t_i = O(\ln(n/(\delta\Delta_i))/\Delta_i^2)$, for the radius
$\alpha_t = \sqrt{\ln(cnt^2/\delta)/t}$ with a constant $c > 4$, and gives no explicit round. The
cutoff $t(D,k,\delta)$, with its constants $128$ and $8$, is introduced here, for the gap $D$ in the
role of $\Delta_i$ and $k$ arms in the role of $n$. -/
noncomputable def gapCutoff (D : ℝ) (k : ℕ) (δ : ℝ) : ℕ :=
  ⌈128 * log (8 * k / (δ * D)) / D ^ 2⌉₊

/-- **Confidence radius at most a quarter of the gap from the cutoff on.** For reals $D>0$ and
$0<\delta\le 1$ and natural numbers $k$ and $t$ with $t\ge t(D,k,\delta)$, where
$t(D,k,\delta)=\lceil 128\ln(8k/(\delta D))/D^2\rceil$ is the least natural number at least
$128\ln(8k/(\delta D))/D^2$,

$$4\sqrt{\ln(5kt^2/\delta)/t}\le D.$$

With Lean's conventions $x/0=0$ and $\ln 0=0$, the left side is $0$ when $k=0$ or $t=0$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086), for the
radius $\alpha_t=\sqrt{\ln(cnt^2/\delta)/t}$ with $n$ arms and a constant $c$, and the proof of
Theorem 8 (p. 1087): with $c>4$, an arm of gap $\Delta_i$ is eliminated at a round $t_i$ with
$\Delta_i-2\alpha_{t_i}\ge 2\alpha_{t_i}$, that is $4\alpha_{t_i}\le\Delta_i$, and
$t_i=O(\ln(n/(\delta\Delta_i))/\Delta_i^2)$. The source gives no explicit round: the case $c=5$,
with $k$ arms, the gap $D$ in the role of $\Delta_i$ and the cutoff $t(D,k,\delta)$ with its
constants $128$ and $8$, is proved here. -/
theorem four_mul_sqrt_log_div_le_of_gapCutoff_le {D δ : ℝ} {k t : ℕ} (hD : 0 < D) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : gapCutoff D k δ ≤ t) :
    4 * √(log (5 * (k : ℝ) * (t : ℝ) ^ 2 / δ) / (t : ℝ)) ≤ D := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simpa using hD.le
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa using hD.le
  have hT : (0 : ℝ) < t := by exact_mod_cast htpos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hk0 : (0 : ℝ) < k := by linarith
  have hcut : 128 * log (8 * k / (δ * D)) ≤ D ^ 2 * t := by
    have ht' : ((gapCutoff D k δ : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
    have h : 128 * log (8 * k / (δ * D)) / D ^ 2 ≤ t := (Nat.le_ceil _).trans ht'
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have h8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h64 : log (64 : ℝ) = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, log_pow]
    norm_num
  have hlog8 : log (8 * k / (δ * D)) = log 8 + log k - (log δ + log D) := by
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hk0.ne',
      log_mul hδ.ne' hD.ne']
  have hlog5 : log (5 * k * t ^ 2 / δ) = log 5 + log k + 2 * log t - log δ := by
    rw [log_div (by positivity) hδ.ne', log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hk0.ne', log_pow]
    push_cast
    ring
  have hlogt : log (D ^ 2 * t / 64) ≤ D ^ 2 * t / 64 - 1 :=
    log_le_sub_one_of_pos (by positivity)
  rw [log_div (by positivity) (by norm_num), log_mul (by positivity) hT.ne', log_pow, h64]
    at hlogt
  have hlog5le : log (5 : ℝ) ≤ 2 := by
    have h := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
    have h5 : (5 : ℝ) ≤ exp 2 := by norm_num at h; linarith
    exact (log_le_log (by norm_num) h5).trans_eq (log_exp 2)
  have hlogk : 0 ≤ log (k : ℝ) := log_nonneg hk
  have hlogδ : log δ ≤ 0 := log_nonpos hδ.le hδ1
  have key : log (5 * k * t ^ 2 / δ) / t ≤ (D / 4) ^ 2 := by
    rw [div_le_iff₀ hT, hlog5]
    rw [hlog8, h8] at hcut
    push_cast at hlogt
    nlinarith
  calc 4 * √(log (5 * (k : ℝ) * (t : ℝ) ^ 2 / δ) / (t : ℝ)) ≤ 4 * √((D / 4) ^ 2) := by
        gcongr
    _ = D := by
        rw [sqrt_sq (by positivity)]
        ring

/- Under the hypotheses of the cutoff bounds, the argument of the logarithm exceeds `1`. -/
private theorem one_lt_eight_mul_div {D δ : ℝ} {k : ℕ} (hD : 0 < D) (hD1 : D ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hk : 1 ≤ k) : 1 < 8 * (k : ℝ) / (δ * D) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδD : δ * D ≤ 1 := by nlinarith
  rw [lt_div_iff₀ (mul_pos hδ hD)]
  linarith

/-- **The successive-elimination cutoff is positive.** For reals $0<D\le 1$ and
$0<\delta\le 1$ and a natural number $k\ge 1$, the least natural number
$t(D,k,\delta)=\lceil 128\ln(8k/(\delta D))/D^2\rceil$ that is at least
$128\ln(8k/(\delta D))/D^2$ satisfies $t(D,k,\delta)\ge 1$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086) and the proof
of Theorem 8 (p. 1087), which states the elimination round of an arm of gap $\Delta_i$ among $n$
arms as $O(\ln(n/(\delta\Delta_i))/\Delta_i^2)$ for a constant $c > 4$ in the radius. The source
does not state this cutoff, whose constants $128$ and $8$ are chosen here; the bound is proved here,
with $D \le 1$ as for gaps between means of rewards in $[0,1]$ (Section 2.1, p. 1082). -/
theorem gapCutoff_pos {D δ : ℝ} {k : ℕ} (hD : 0 < D) (hD1 : D ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 1 ≤ k) : 0 < gapCutoff D k δ := by
  rw [gapCutoff, Nat.ceil_pos]
  have := log_pos (one_lt_eight_mul_div hD hD1 hδ hδ1 hk)
  positivity

/-- **Upper bound on the successive-elimination cutoff.** For reals $0<D\le 1$ and
$0<\delta\le 1$ and a natural number $k\ge 1$, the least natural number
$t(D,k,\delta)=\lceil 128\ln(8k/(\delta D))/D^2\rceil$ that is at least
$128\ln(8k/(\delta D))/D^2$ satisfies

$$t(D,k,\delta)<\frac{128\ln(8k/(\delta D))}{D^2}+1.$$

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086) and the proof
of Theorem 8 (p. 1087), which states the elimination round of an arm of gap $\Delta_i$ among $n$
arms as $O(\ln(n/(\delta\Delta_i))/\Delta_i^2)$ for a constant $c > 4$ in the radius. The source
does not state this cutoff, whose constants $128$ and $8$ are chosen here; the bound is proved here,
with $D \le 1$ as for gaps between means of rewards in $[0,1]$ (Section 2.1, p. 1082). -/
theorem gapCutoff_lt {D δ : ℝ} {k : ℕ} (hD : 0 < D) (hD1 : D ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 1 ≤ k) : (gapCutoff D k δ : ℝ) < 128 * log (8 * k / (δ * D)) / D ^ 2 + 1 := by
  have := log_nonneg (one_lt_eight_mul_div hD hD1 hδ hδ1 hk).le
  exact Nat.ceil_lt_add_one (by positivity)

/-- **Order of the successive-elimination cutoff.** For reals $0<D\le 1$ and $0<\delta\le 1$ and
a natural number $k\ge 2$, the least natural number
$t(D,k,\delta)=\lceil 128\ln(8k/(\delta D))/D^2\rceil$ that is at least
$128\ln(8k/(\delta D))/D^2$ satisfies

$$t(D,k,\delta)\le\frac{514\ln(k/(\delta D))}{D^2}.$$

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006), 1079–1105,
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3 (p. 1086) and the proof
of Theorem 8 (p. 1087), which states the elimination round of an arm of gap $\Delta_i$ among $n$
arms as $O(\ln(n/(\delta\Delta_i))/\Delta_i^2)$ for a constant $c > 4$ in the radius, with no
explicit constant. The constant $514$ is proved here for the cutoff $t(D,k,\delta)$, whose constants
$128$ and $8$ are chosen here, with $D \le 1$ as for gaps between means of rewards in $[0,1]$
(Section 2.1, p. 1082) and $k \ge 2$. -/
theorem gapCutoff_le_of_two_le {D δ : ℝ} {k : ℕ} (hD : 0 < D) (hD1 : D ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hk : 2 ≤ k) : (gapCutoff D k δ : ℝ) ≤ 514 * log (k / (δ * D)) / D ^ 2 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hδD0 : 0 < δ * D := mul_pos hδ hD
  have hδD : δ * D ≤ 1 := by nlinarith
  have h2 : (2 : ℝ) ≤ k / (δ * D) := by
    rw [le_div_iff₀ hδD0]
    nlinarith
  have hL : log 2 ≤ log (k / (δ * D)) := log_le_log (by norm_num) h2
  have hlog2 : 1 / 2 ≤ log (2 : ℝ) := by
    have h := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have h8 : log (8 * k / (δ * D)) = 3 * log 2 + log (k / (δ * D)) := by
    rw [mul_div_assoc, log_mul (by norm_num) (by positivity),
      show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast
    ring
  have hlt := gapCutoff_lt (k := k) hD hD1 hδ hδ1 (by omega)
  rw [h8] at hlt
  have hD2 : 0 < D ^ 2 := by positivity
  have hD21 : D ^ 2 ≤ 1 := pow_le_one₀ hD.le hD1
  set L := log (k / (δ * D)) with hLdef
  have hA : 128 * (3 * log 2 + L) / D ^ 2 ≤ 512 * L / D ^ 2 := by
    gcongr ?_ / _
    linarith
  have hB : 1 ≤ 2 * L / D ^ 2 := by
    rw [le_div_iff₀ hD2]
    nlinarith
  have hC : 514 * L / D ^ 2 = 512 * L / D ^ 2 + 2 * L / D ^ 2 := by ring
  linarith

end Cslib.MachineLearning.SuccessiveElimination
