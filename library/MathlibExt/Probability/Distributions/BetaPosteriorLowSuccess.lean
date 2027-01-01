/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
import Mathlib.Tactic

/-!
# A Beta posterior's lower tail at low success counts

After $j$ trials with $s$ successes and a uniform prior, the posterior of a success probability is
the Beta law with shape parameters $s + 1$ and $j - s + 1$; let $G_s(y)$ be its mass of $[0, y]$. If
the trials have success probability $p$, how much do the success counts $s \le jy$, which are low,
add to the $m$-th moment of $G_s(y)$? The analysis of Thompson sampling needs this contribution to
decrease exponentially in $j$.

**Setting.** $j \in \mathbb{N}$, $0 < y < 1$, $p < 1$, $\lambda > 1$ and $m > 0$ are given, and
$R_\lambda = p(1 - y)^\lambda / ((1 - p) y^\lambda) > 1$, so that $p > 0$. Let
$d_\lambda = y \log(y^\lambda/p) + (1 - y) \log((1 - y)^\lambda/(1 - p))$.

* `sum_choose_mul_betaMeasure_rpow_le`: the sum over $0 \le s \le \lfloor jy \rfloor$ of
  $\binom{j}{s} p^s (1 - p)^{j - s} G_s(y)^m$ is at most
  $(\lambda/(e(1 - y)m))^\lambda \cdot R_\lambda/(R_\lambda - 1) \cdot e^{-j d_\lambda}$.

**Reading.** For $y = 1/10$, $p = 9/10$ and $\lambda = 2$, $R_\lambda = 729$ and
$d_\lambda = \log(1/90)/10 + 9 \log(81/10)/10 \approx 1.43$: the low counts add at most a constant
times $e^{-1.43 j}$ to the mean of $G_s(y)$ (tests). The bound holds without $d_\lambda > 0$, but it
decreases in $j$ only when $d_\lambda > 0$.

## References

* E. Kaufmann, N. Korda and R. Munos, *Thompson Sampling: An Asymptotically Optimal Finite-Time
  Analysis*, Algorithmic Learning Theory (ALT 2012), Lecture Notes in Computer Science 7568,
  Springer, 2012, pp. 199–213.
-/

@[expose] public section

namespace MathlibExt.Probability.Distributions.BetaPosteriorLowSuccess

open Finset Real ProbabilityTheory

-- `e^{-x} ≤ (l / (e x))^l` for `x, l > 0`, from `log u ≤ u - 1`.
private lemma exp_neg_le_rpow {x l : ℝ} (hx : 0 < x) (hl : 0 < l) :
    exp (-x) ≤ (l / (exp 1 * x)) ^ l := by
  have hpos : 0 < l / (exp 1 * x) := by positivity
  rw [rpow_def_of_pos hpos, exp_le_exp, log_div hl.ne' (by positivity), log_mul (by positivity)
    hx.ne', log_exp]
  have h := log_le_sub_one_of_pos (div_pos hx hl)
  rw [log_div hx.ne' hl.ne'] at h
  have : l * (log x - log l) ≤ l * (x / l - 1) := mul_le_mul_of_nonneg_left h hl.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hl.ne', mul_one] at this
  nlinarith

-- The binomial mass of `s` successes in `j` trials.
private lemma mass_le_one_sub_binomTail {j s : ℕ} (hs : s ≤ j) {y : ℝ} (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    (j.choose s : ℝ) * y ^ s * (1 - y) ^ (j - s) ≤ 1 - binomTail j (s + 1) y := by
  have h := binomTail_eq_mass_add_of_le hs y
  have hanti : Antitone fun k => binomTail j k y :=
    antitone_nat_of_succ_le fun k => binomTail_succ_le j k hy0 hy1
  have h1 : binomTail j s y ≤ 1 := (hanti (Nat.zero_le s)).trans_eq (binomTail_zero j y)
  linarith

/-- **For 0 < y < 1, p < 1, λ > 1, m > 0 and R = p(1 − y)^λ/((1 − p)y^λ) > 1, the success counts s ≤
⌊jy⌋ of j trials of probability p contribute at most (λ/(e(1 − y)m))^λ R/(R − 1) e^(−j d), with d =
y log(y^λ/p) + (1 − y) log((1 − y)^λ/(1 − p)), to the m-th moment of the Beta(s + 1, j − s + 1) mass
of [0, y].** Let $G_s(y)$ be the mass of $[0, y]$ under the
Beta law with shape parameters $s + 1$ and $j - s + 1$, and
$d = y \log(y^\lambda/p) + (1 - y) \log((1 - y)^\lambda/(1 - p))$. Then the sum
$S = \sum_{s = 0}^{\lfloor jy \rfloor} \binom{j}{s} p^s (1 - p)^{j - s} G_s(y)^m$ satisfies
$S \le (\lambda/(e(1 - y)m))^\lambda \cdot R/(R - 1) \cdot e^{-jd}$. Here $1 - G_s(y)$ is the
probability of at most $s$ successes in $j + 1$ trials of probability $y$, which is at least
$(1 - y)$ times the binomial mass $q_s$ of $s$ successes in $j$ trials; so
$G_s(y)^m \le e^{-m(1 - y) q_s} \le (\lambda/(e(1 - y)m))^\lambda q_s^{-\lambda}$, and a geometric
sum in $R$ ends the proof. The conditions $y < p$ and $d > 0$ are not needed; they make the right
side small.

Source: in substance, E. Kaufmann, N. Korda and R. Munos, *Thompson Sampling: An Asymptotically
Optimal Finite-Time Analysis*, Algorithmic Learning Theory (ALT 2012), Lecture Notes in Computer
Science 7568, Springer, 2012, pp. 199–213, Section 2 (beta–binomial identity) and Section 3.4
(moment expansion, binomial recursion, and geometric-sum estimate of the low-count term). -/
theorem sum_choose_mul_betaMeasure_rpow_le (j : ℕ) {y p m l : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hp1 : p < 1) (hm : 0 < m) (hl : 1 < l)
    (hR : 1 < p * (1 - y) ^ l / ((1 - p) * y ^ l)) :
    ∑ s ∈ range (⌊j * y⌋₊ + 1), (j.choose s : ℝ) * p ^ s * (1 - p) ^ (j - s) *
        (betaMeasure ((s : ℝ) + 1) (((j - s : ℕ) : ℝ) + 1)).real (Set.Iic y) ^ m ≤
      (l / (exp 1 * (1 - y) * m)) ^ l *
        (p * (1 - y) ^ l / ((1 - p) * y ^ l) / (p * (1 - y) ^ l / ((1 - p) * y ^ l) - 1)) *
        exp (-(j * (y * log (y ^ l / p) + (1 - y) * log ((1 - y) ^ l / (1 - p))))) := by
  set R := p * (1 - y) ^ l / ((1 - p) * y ^ l) with hRdef
  set K := (l / (exp 1 * (1 - y) * m)) ^ l with hK
  have h1y : 0 < 1 - y := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hyl : 0 < y ^ l := rpow_pos_of_pos hy0 l
  have hyl' : 0 < (1 - y) ^ l := rpow_pos_of_pos h1y l
  have hp0 : 0 < p := by
    by_contra h
    have : R ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hyl'.le) (by positivity)
    linarith
  set a := p / y ^ l with ha
  set b := (1 - p) / (1 - y) ^ l with hb
  have ha0 : 0 < a := div_pos hp0 hyl
  have hb0 : 0 < b := div_pos h1p hyl'
  have hRab : R = a / b := by rw [hRdef, ha, hb]; field_simp
  clear_value a b
  set N := ⌊(j : ℝ) * y⌋₊ with hN
  have hNj : N ≤ j := by
    have : (N : ℝ) ≤ j * y := Nat.floor_le (by positivity)
    have : (N : ℝ) ≤ j := this.trans (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    exact_mod_cast this
  -- each term is at most `K a^s b^(j - s)`
  have hterm : ∀ s ∈ range (N + 1), (j.choose s : ℝ) * p ^ s * (1 - p) ^ (j - s) *
      (betaMeasure ((s : ℝ) + 1) (((j - s : ℕ) : ℝ) + 1)).real (Set.Iic y) ^ m ≤
      K * (a ^ s * b ^ (j - s)) := by
    intro s hs
    have hsj : s ≤ j := by have := mem_range.1 hs; omega
    set C : ℝ := (j.choose s : ℝ) with hCdef
    have hC1 : 1 ≤ C := by rw [hCdef]; exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hsj)
    set q := C * y ^ s * (1 - y) ^ (j - s) with hq
    have hq0 : 0 < q := by positivity
    set G := (betaMeasure ((s : ℝ) + 1) (((j - s : ℕ) : ℝ) + 1)).real (Set.Iic y)
    have hG : G = binomTail (j + 1) (s + 1) y := by
      have := betaMeasure_nat_real_Iic s (j - s) (x := y) ⟨hy0.le, hy1.le⟩
      rw [show s + (j - s) + 1 = j + 1 by omega] at this
      exact this
    have hG0 : 0 ≤ G := MeasureTheory.measureReal_nonneg
    -- `1 - G ≥ (1 - y) q`
    have hGq : (1 - y) * q ≤ 1 - G := by
      rw [hG, binomTail_succ_trials]
      have := mass_le_one_sub_binomTail hsj hy0.le hy1.le
      simp only [hq] at this ⊢
      nlinarith
    -- `G^m ≤ e^{-m (1 - y) q} ≤ K q^{-l}`
    have hGm : G ^ m ≤ K / q ^ l := by
      have e1 : G ^ m ≤ exp (-(m * ((1 - y) * q))) := by
        calc G ^ m ≤ exp (G - 1) ^ m :=
              rpow_le_rpow hG0 (by linarith [add_one_le_exp (G - 1)]) hm.le
          _ = exp ((G - 1) * m) := (exp_mul _ _).symm
          _ ≤ _ := exp_le_exp.2 (by nlinarith)
      refine e1.trans ((exp_neg_le_rpow (x := m * ((1 - y) * q)) (l := l) (by positivity)
        (by linarith)).trans_eq ?_)
      rw [hK, show exp 1 * (m * ((1 - y) * q)) = (exp 1 * (1 - y) * m) * q by ring,
        div_mul_eq_div_div, div_rpow (by positivity) hq0.le]
    -- `q^l = C^l (y^l)^s ((1 - y)^l)^(j - s)` and `C ≤ C^l`
    have hql : q ^ l = C ^ l * (y ^ l) ^ s * ((1 - y) ^ l) ^ (j - s) := by
      rw [hq, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
        ← rpow_natCast, ← rpow_natCast, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hy0.le,
        ← rpow_mul hy0.le, ← rpow_mul h1y.le, ← rpow_mul h1y.le, mul_comm (s : ℝ),
        mul_comm ((j - s : ℕ) : ℝ)]
    have hCl : C ≤ C ^ l := self_le_rpow_of_one_le hC1 hl.le
    have hK0 : 0 ≤ K := by positivity
    calc C * p ^ s * (1 - p) ^ (j - s) * G ^ m ≤ C * p ^ s * (1 - p) ^ (j - s) * (K / q ^ l) :=
          mul_le_mul_of_nonneg_left hGm (by positivity)
      _ = K * (C / C ^ l) * (a ^ s * b ^ (j - s)) := by
          rw [hql, ha, hb, div_pow, div_pow]
          field_simp
      _ ≤ K * 1 * (a ^ s * b ^ (j - s)) := by
          gcongr
          exact (div_le_one (by positivity)).2 hCl
      _ = K * (a ^ s * b ^ (j - s)) := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  -- the geometric sum
  have hgeom : ∑ s ∈ range (N + 1), a ^ s * b ^ (j - s) = b ^ j * ∑ s ∈ range (N + 1), R ^ s := by
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hsj : s ≤ j := by have := mem_range.1 hs; omega
    have hbs : b ^ s ≠ 0 := pow_ne_zero _ hb0.ne'
    rw [hRab, div_pow, show b ^ j = b ^ (j - s) * b ^ s by rw [← pow_add]; congr 1; omega]
    field_simp
  have hsum : ∑ s ∈ range (N + 1), R ^ s ≤ R ^ (N + 1) / (R - 1) := by
    rw [geom_sum_eq hR.ne' (N + 1), div_le_div_iff_of_pos_right (by linarith)]
    linarith
  have hRN : R ^ (N + 1) ≤ R ^ ((j : ℝ) * y) * R := by
    rw [pow_succ, ← rpow_natCast]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hR.le (Nat.floor_le (by positivity))) (by linarith)
  -- `b^j R^{jy} = e^{-j d}`
  have hexp : b ^ j * R ^ ((j : ℝ) * y) =
      exp (-(j * (y * log (y ^ l / p) + (1 - y) * log ((1 - y) ^ l / (1 - p))))) := by
    have hR0 : 0 < R := by linarith
    rw [← exp_log (pow_pos hb0 j), rpow_def_of_pos hR0, ← exp_add]
    congr 1
    rw [log_pow, hRab, log_div ha0.ne' hb0.ne', ha, hb, log_div hp0.ne' hyl.ne',
      log_div h1p.ne' hyl'.ne', log_div hyl.ne' hp0.ne', log_div hyl'.ne' h1p.ne']
    ring
  have hK0 : 0 ≤ K := by positivity
  have hR1 : 0 < R - 1 := by linarith
  calc K * ∑ s ∈ range (N + 1), a ^ s * b ^ (j - s)
      = K * (b ^ j * ∑ s ∈ range (N + 1), R ^ s) := by rw [hgeom]
    _ ≤ K * (b ^ j * (R ^ ((j : ℝ) * y) * R / (R - 1))) := by
        gcongr
        exact hsum.trans (div_le_div_of_nonneg_right hRN hR1.le)
    _ = K * (R / (R - 1)) * (b ^ j * R ^ ((j : ℝ) * y)) := by ring
    _ = _ := by rw [hexp]

end MathlibExt.Probability.Distributions.BetaPosteriorLowSuccess
