/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Minimax affine estimation of a coin bias

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp. 68–69.
Vadhan estimates uniform oracle means by independent samples and uses pairwise independence for
variance bounds. The affine minimax estimator and exact quadratic risk are local.
-/

@[expose] public section
namespace MathlibExt.Probability.BernoulliAffineEqualizer
open Finset

/-- **Squared risk for an affine frequency estimate.** For a sample mean with expectation
$p$ and variance $p(1-p)/n$, use slope $a$ and intercept $b$. The first term is sampling
variance and the second is squared bias; neither term on its own determines worst risk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp.
68–69. Vadhan computes a variance bound using pairwise independence. This quadratic risk function
is defined here. -/
noncomputable def risk (n a b p : ℝ) := a^2*p*(1-p)/n + ((a-1)*p+b)^2

/-- **Moment reduction.** On a finite probability table assume the frequency has the stated
Bernoulli sample mean and variance for positive sample size. The mean squared estimation
error of its affine correction is the risk formula. Nonnegative weights give the probability
interpretation; the identity itself needs just unit mass and the two moment equations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp.
68–69. The cited oracle averaging algorithm uses the raw mean. This bias-variance identity for an
affine correction is local. -/
theorem moment {R : Type*} [Fintype R] (w Y : R → ℝ) (n a b p : ℝ) (h1 : ∑ r, w r = 1)
    (hY : (∑ r, w r * Y r) = p) (hv : (∑ r, w r * (Y r - p) ^ 2) = p * (1 - p) / n) :
    (∑ r, w r*(a*Y r+b-p)^2) = risk n a b p := by
  have e r : w r*(a*Y r+b-p)^2 = a^2*(w r*(Y r-p)^2) +
      (2*a*((a-1)*p+b))*(w r*Y r) + (((a-1)*p+b)^2-2*a*((a-1)*p+b)*p)*w r := by ring
  simp_rw [e]; rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,hv,hY,h1]
  unfold risk; ring

/-- **A unique affine minimax equalizer.** For a positive real square root $s$ of sample
size $n$, multiplying the observed frequency by $s/(s+1)$ and adding $1/(2(s+1))$ has
constant risk $1/(4(s+1)^2)$ for every bias. Any affine rule attaining at most this risk
at just the three biases $0,1/2,1$ has exactly these coefficients. This proves minimax
optimality among affine rules; it makes no claim here about arbitrary nonlinear estimators.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp.
68–69. The book controls sampling deviation. The equalizer rule and three-point optimality
certificate for squared loss are derived here. -/
theorem equalizer (s : ℝ) (hs : 0 < s) :
    let a := s/(s+1); let b := 1/(2*(s+1)); let v := b^2
    (∀ p : ℝ, risk (s^2) a b p = v) ∧ ∀ A B : ℝ,
      (risk (s^2) A B 0 ≤ v ∧ risk (s^2) A B (1/2) ≤ v ∧ risk (s^2) A B 1 ≤ v) →
        A=a ∧ B=b := by
  intro a b v; have sp : 0 < s+1 := by linarith
  have b0 : 0 < b := by dsimp [b]; positivity
  have a0 : 0 < a := div_pos hs sp
  have zero : a+2*b=1 := by dsimp [a,b]; field_simp
  have scale : a=2*s*b := by dsimp [a,b]; field_simp
  constructor
  · intro p; dsimp [a,b,v,risk]; field_simp; ring
  · rintro A B ⟨l,m,r⟩; dsimp only [risk,v] at l m r
    norm_num only [mul_zero,mul_one,sub_zero,sub_self,zero_div,add_zero,zero_add] at l r
    have end0 : B ≤ b := (le_abs_self B).trans (((sq_le_sq).mp l).trans_eq (abs_of_pos b0))
    have end1 : 1-A-B ≤ b := by
      have e := ((sq_le_sq).mp r).trans_eq (abs_of_pos b0)
      linarith [(abs_le.mp e).1]
    have lo : a ≤ A := by linarith
    have mid : (A/(2*s))^2 ≤ b^2 := by
      have e : A^2*(1/2 : ℝ)*(1-1/2)/s^2 = (A/(2*s))^2 := by field_simp; ring
      rw [e] at m; nlinarith [sq_nonneg ((A-1)*(1/2)+B)]
    have up : A/(2*s) ≤ b := by
      have h := (sq_le_sq).mp mid; exact (le_abs_self _).trans (h.trans_eq (abs_of_pos b0))
    have bound := (div_le_iff₀ (by positivity : 0 < 2*s)).mp up
    constructor <;> linarith

/-- **Strictly larger worst risk for every different affine rule.** At positive sample
size $s^2$, if either coefficient differs from the equalizer then at least one of the three
stated biases has risk strictly above the constant optimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Proposition 3.28, pp.
68–69. The three concrete witnesses for suboptimal coefficients are derived here; no asymptotic
convergence argument is involved. -/
theorem witness (s A B : ℝ) (hs : 0 < s) (different :
    A ≠ s / (s + 1) ∨ B ≠ 1 / (2 * (s + 1))) :
    ∃ p ∈ ({0,1/2,1} : Finset ℝ), (1/(2*(s+1)))^2 < risk (s^2) A B p := by
  classical
  by_contra! bad
  have fit := (equalizer s hs).2 A B ⟨bad 0 (by simp),bad (1/2) (by simp),bad 1 (by simp)⟩
  exact different.elim (fun n ↦ n fit.1) (fun n ↦ n fit.2)

end MathlibExt.Probability.BernoulliAffineEqualizer
