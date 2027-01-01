/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.KLS
import MathlibExt.Probability.Geometry.KLSSubpolynomialBound.Internal.Isoperimetry
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A subpolynomial bound for the KLS constant

The main result, `chen2021_bound`, bounds the dimensional KLS constant $\psi_n$ by
$\exp(C \sqrt{\log n} \, \log \log n)$ in all sufficiently large dimensions.

The bound is due to Chen, GAFA 31 (2021), 34--61. The proof formalized here uses the deterministic
localization argument of `ThinShellFlow`. Under the Gaussian tilts, with density proportional to
$e^{\langle c, x \rangle - t |x|^2 / 2}$, of a log-concave law with bounded support, the expectation
of a fixed function solves a backward heat equation with drift in $(c, t)$, and a maximum principle
compares its values at time $0$ with those at a later time, where the Gaussian factor gives good
estimates. The modules in `KLSSubpolynomialBound/Internal` carry this out in three steps.

* `QuadraticRecursion`: let $K$ be a constant such that $\operatorname{Var} \langle Bx, x \rangle
  \le K a \, \mathbb{E} |Bx|^2$ for all centred log-concave laws on $\mathbb{R}^n$ with bounded
  support and covariance at most $a$, and all symmetric matrices $B$. This constant controls the
  growth of the traces of the powers of the covariance matrix of the tilts (`CovarianceTrace`),
  so that a constant $K$ can be replaced by a smaller one until it is at most
  $\exp(C \sqrt{\log n} \, \log \log n)$.
* `ProfileInequality`: for a smooth function $f$ with values in $[0, 1]$ and mean $p$, the same
  control of the covariance matrix bounds $v \sqrt{1 - \log v}$, where $v = p (1 - p)$, by the
  integral of $|\nabla f|$, up to a term that vanishes where $f$ is $0$ or $1$. The factor
  $\sqrt{1 - \log v}$ makes the estimate uniform in $p$.
* `Isoperimetry`: restriction to balls removes the condition of bounded support, and smooth
  approximations of indicator functions give $\psi_n \le C \sqrt{K (2 + \log (12 n))}$ with a
  universal constant $C$.
-/

open MeasureTheory Real
open scoped ENNReal
open MathlibExt.Probability.ThinShell MathlibExt.Probability.ThinShell.Localization

namespace MathlibExt.Probability.KLS

/-- The choice of parameters in the recursion for quadratic forms. -/
private lemma exists_KB {n : ℕ} (hn : 0 < n) (hx : 100 ≤ log n) (hy : 1 ≤ log (log n)) :
    ∃ K : ℝ, 1 ≤ K ∧ KB n K ∧ K ≤ 45 * exp (44 * (√(log n) * log (log n))) := by
  set x := log n with hxdef
  set y := log x with hydef
  set s := √x with hsdef
  have hs2 : s ^ 2 = x := sq_sqrt (by linarith)
  have hs10 : 10 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set q := ⌈s⌉₊ with hq
  have hqs : s ≤ q := Nat.le_ceil _
  have hqs2 : (q : ℝ) ≤ 2 * s := by
    have := Nat.ceil_lt_add_one (show 0 ≤ s by linarith)
    linarith
  have hq3 : 3 ≤ q := by
    have h1 : (3 : ℝ) ≤ q := by linarith
    exact_mod_cast h1
  set Q := q ^ 2 + ⌈4 * x⌉₊ with hQ
  have hQ1 : 4 * x ≤ Q := by
    rw [hQ]
    push_cast
    have := Nat.le_ceil (4 * x)
    nlinarith [sq_nonneg (q : ℝ)]
  have hQ2 : (Q : ℝ) ≤ 9 * x := by
    rw [hQ]
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * x by linarith)
    have h2 : (q : ℝ) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) hqs2 2
    rw [mul_pow, hs2] at h2
    linarith
  -- the size of the moment constant
  have hD₁ : 3 * (4 * 10 ^ 14 * (n : ℝ) ^ 3) ≤ exp (4 * x) := by
    have h1 : exp (3 * x) = (n : ℝ) ^ 3 := by
      rw [show 3 * x = ((3 : ℕ) : ℝ) * x by norm_num, exp_nat_mul, hxdef, exp_log hnR]
    have h2 : 3 * ((4 : ℝ) * 10 ^ 14) ≤ exp x := by
      have h3 : (2 : ℝ) ^ 100 ≤ exp x := by
        calc (2 : ℝ) ^ 100 ≤ exp 1 ^ 100 :=
              pow_le_pow_left₀ zero_le_two (by linarith [exp_one_gt_d9]) 100
          _ = exp 100 := by rw [← exp_nat_mul]; norm_num
          _ ≤ exp x := exp_le_exp.mpr hx
      exact le_trans (by norm_num) h3
    rw [show 4 * x = x + 3 * x by ring, exp_add, h1, ← mul_assoc]
    gcongr
  have hD₁3 : (4 : ℝ) * 10 ^ 14 * (n : ℝ) ^ 3 ≤ 3 * (4 * 10 ^ 14 * (n : ℝ) ^ 3) :=
    le_mul_of_one_le_left (by positivity) (by norm_num)
  set D := exp (4 * s) with hD
  have hD1 : 1 ≤ D := one_le_exp (by linarith)
  have hKB := KB.solve hn hq3 (Q := Q) (by rw [hQ]; omega)
    (hD₁3.trans (hD₁.trans (exp_le_exp.mpr hQ1))) hD1 (by
      refine hD₁.trans ?_
      rw [hD, ← exp_nat_mul, exp_le_exp]
      nlinarith)
  have hp0 : 0 ≤ D * (476 * Q) ^ (2 * q) := by positivity
  refine ⟨_, by linarith, hKB, ?_⟩
  have hsy : 10 ≤ s * y := by nlinarith
  have h1 : (476 * (Q : ℝ)) ^ (2 * q) ≤ exp (40 * (s * y)) := by
    have h2 : 476 * (Q : ℝ) ≤ exp (10 * y) := by
      have h3 : (476 * 9 : ℝ) ≤ exp (9 * y) := by
        have h4 : (476 * 9 : ℝ) ≤ exp 1 ^ 9 := by
          have h5 : (2.7 : ℝ) ^ 9 ≤ exp 1 ^ 9 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 9
          exact le_trans (by norm_num) h5
        refine h4.trans ?_
        rw [← exp_nat_mul, exp_le_exp]
        push_cast
        linarith
      have h6 : exp y = x := exp_log (by linarith)
      calc 476 * (Q : ℝ) ≤ 476 * 9 * x := by linarith
        _ ≤ exp (9 * y) * x := by gcongr
        _ = exp (10 * y) := by
            rw [show 10 * y = 9 * y + y by ring, exp_add, h6]
    calc (476 * (Q : ℝ)) ^ (2 * q) ≤ exp (10 * y) ^ (2 * q) := by gcongr
      _ = exp ((2 * q : ℕ) * (10 * y)) := (exp_nat_mul _ _).symm
      _ ≤ exp (40 * (s * y)) := by
          rw [exp_le_exp]
          push_cast
          nlinarith
  have h2 : D * (476 * (Q : ℝ)) ^ (2 * q) ≤ exp (44 * (s * y)) := by
    calc D * (476 * (Q : ℝ)) ^ (2 * q) ≤ exp (4 * (s * y)) * exp (40 * (s * y)) := by
          gcongr
          rw [hD, exp_le_exp]
          nlinarith
      _ = exp (44 * (s * y)) := by rw [← exp_add]; ring_nf
  have h3 : 1 ≤ exp (44 * (s * y)) := one_le_exp (by linarith)
  linarith

/-- **Chen's subpolynomial bound on the KLS constant, weaker form.** There are a real $C > 0$ and
an integer $N \ge 3$ such that for every $n \ge N$ the dimensional KLS constant
$\psi_n \in [0, \infty]$ satisfies $\psi_n \le \exp\bigl(C \sqrt{\log n} \, \log \log n\bigr)$.

Source: Chen, GAFA 31 (2021), 34--61; optimizationproblems `constants/20c.md`.
Jambulapati--Lee--Vempala v1 quotes the stronger exponent `sqrt(log n * log(log n))`. -/
public theorem chen2021_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      dimensionalKlsConstant n ≤
        ENNReal.ofReal (Real.exp (C * Real.sqrt (Real.log n) * Real.log (Real.log n))) := by
  obtain ⟨C, hC0, hC⟩ := exists_inverseCheegerConstant_le
  refine ⟨25 + |log C|, by positivity, max 3 ⌈exp 100⌉₊, le_max_left _ _, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hx : 100 ≤ log n := by
    rw [le_log_iff_exp_le hnR]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hy : 1 ≤ log (log n) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  obtain ⟨K, hK1, hK, hKle⟩ := exists_KB hn0 hx hy
  refine sSup_le ?_
  rintro v ⟨μ, hμ, rfl⟩
  refine (hC hn0 hK1 hK μ hμ).trans (ENNReal.ofReal_le_ofReal ?_)
  set x := log n
  set y := log x
  set s := √x
  have hs10 : 10 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hsy : 10 ≤ s * y := by nlinarith
  have hlog : log (12 * n) ≤ 3 + x := by
    rw [log_mul (by norm_num) hnR.ne']
    have h1 : log 12 ≤ 3 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have h2 : (2.7 : ℝ) ^ 3 ≤ exp 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 3
      rw [← exp_nat_mul] at h2
      norm_num at h2 ⊢
      linarith
    linarith
  have h90 : 90 * x ≤ exp (6 * (s * y)) := by
    have h1 : exp y = x := exp_log (by linarith)
    have h2 : (90 : ℝ) ≤ exp (5 * (s * y)) := by
      have h3 : (2 : ℝ) ^ 50 ≤ exp 1 ^ 50 :=
        pow_le_pow_left₀ zero_le_two (by linarith [exp_one_gt_d9]) 50
      rw [← exp_nat_mul] at h3
      have h4 : exp ((50 : ℕ) * 1) ≤ exp (5 * (s * y)) := by
        rw [exp_le_exp]
        push_cast
        linarith
      exact le_trans (by norm_num) (h3.trans h4)
    calc 90 * x = 90 * exp y := by rw [h1]
      _ ≤ exp (5 * (s * y)) * exp (s * y) := by
          gcongr
          nlinarith
      _ = exp (6 * (s * y)) := by rw [← exp_add]; ring_nf
  have hsq : √(K * (2 + log (12 * n))) ≤ exp (25 * (s * y)) := by
    rw [sqrt_le_left (exp_pos _).le]
    have h1 : 0 ≤ log (12 * n) := log_nonneg (by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith)
    calc K * (2 + log (12 * n)) ≤ 45 * exp (44 * (s * y)) * (2 * x) := by
          gcongr
          linarith
      _ = exp (44 * (s * y)) * (90 * x) := by ring
      _ ≤ exp (44 * (s * y)) * exp (6 * (s * y)) := by gcongr
      _ = exp (25 * (s * y)) ^ 2 := by
          rw [← exp_add, ← exp_nat_mul]
          ring_nf
  calc C * √(K * (2 + log (12 * n))) ≤ exp (|log C| * (s * y)) * exp (25 * (s * y)) := by
        gcongr
        calc C = exp (log C) := (exp_log hC0).symm
          _ ≤ exp (|log C| * (s * y)) := by
              rw [exp_le_exp]
              exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
    _ = exp ((25 + |log C|) * s * y) := by
        rw [← exp_add]
        ring_nf

end MathlibExt.Probability.KLS
