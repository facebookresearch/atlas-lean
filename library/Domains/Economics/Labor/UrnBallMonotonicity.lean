/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Labor.UrnBallHiringEmployment
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Monotonicity of the urn-ball share functions

With the urn-ball hiring probability $h(a) = 1 - e^{-a}$, the applicant's hiring probability
$q(a) = (1 - e^{-a})/a$ and the offer function $f(a) = q(a)(e^a - 1 - a)$
(`urnBallHiringEmployment`), this file proves that, for every queue length $a > 0$, $f$ and
$f(a)/a$ have positive derivatives, $1/f(a) - 1/(a q(a))$ has a negative derivative, a cubic
inequality in $e^a$ holds, and, for $r, \sigma, \lambda_1 > 0$ with $\sigma + \lambda_1 \le 1$, the
function $g(a) = (r + \sigma + \lambda_1 q(a))(1/f(a) - 1/h(a))$ has $g'(a) < 0$ wherever
$(r + \sigma)/\lambda_1 > f(a)/a$.

## Main results

* `monotonicity_of_share_functions`: the five statements.

## References

* [A. Delacroix and S. Shi, *Directed search on the job and the wage ladder* (Appendix B,
  Lemma B.1 with (B.1) and (B.2))][delacroix2006directed] (not read; unverified)
-/

public section

namespace Domains.Economics.Labor.UrnBallMonotonicity

open Real Filter Topology
open WantedExt.Economics.UrnBallHiringEmploymentWanted

-- Closed forms of `q`, `f`, `f(a)/a` and `1/f - 1/h` on `(0, ∞)`.
private noncomputable def qE (x : ℝ) : ℝ := (exp x - 1) / (x * exp x)
private noncomputable def fE (x : ℝ) : ℝ := (exp x - 1) * (exp x - 1 - x) / (x * exp x)
private noncomputable def f2E (x : ℝ) : ℝ := (exp x - 1) * (exp x - 1 - x) / (x ^ 2 * exp x)
private noncomputable def dE (x : ℝ) : ℝ :=
  exp x * (2 * x - (exp x - 1)) / ((exp x - 1) * (exp x - 1 - x))

private lemma hasDerivAt_fE (a : ℝ) (ha : 0 < a) :
    HasDerivAt fE (exp a * (a * (exp a - 1) ^ 2 - (exp a - 1 - a) ^ 2) / (a * exp a) ^ 2) a := by
  have hN : HasDerivAt (fun x => (exp x - 1) * (exp x - 1 - x))
      (exp a * (exp a - 1 - a) + (exp a - 1) * (exp a - 1)) a :=
    ((Real.hasDerivAt_exp a).sub_const 1).mul
      (((Real.hasDerivAt_exp a).sub_const 1).sub (hasDerivAt_id a))
  have hD : HasDerivAt (fun x => x * exp x) (1 * exp a + a * exp a) a :=
    (hasDerivAt_id a).mul (Real.hasDerivAt_exp a)
  have hD0 : a * exp a ≠ 0 := (mul_pos ha (exp_pos a)).ne'
  convert hN.div hD hD0 using 1
  · rfl
  rw [div_eq_div_iff (pow_ne_zero 2 hD0) (pow_ne_zero 2 hD0)]
  ring

private lemma hasDerivAt_f2E (a : ℝ) (ha : 0 < a) :
    HasDerivAt f2E (a * exp a * (a * (exp a - 1) ^ 2 - (exp a - 1 - a) * (2 * (exp a - 1) - a)) /
      (a ^ 2 * exp a) ^ 2) a := by
  have hN : HasDerivAt (fun x => (exp x - 1) * (exp x - 1 - x))
      (exp a * (exp a - 1 - a) + (exp a - 1) * (exp a - 1)) a :=
    ((Real.hasDerivAt_exp a).sub_const 1).mul
      (((Real.hasDerivAt_exp a).sub_const 1).sub (hasDerivAt_id a))
  have hD : HasDerivAt (fun x => x ^ 2 * exp x) (↑2 * a ^ (2 - 1) * exp a + a ^ 2 * exp a) a :=
    (hasDerivAt_pow 2 a).mul (Real.hasDerivAt_exp a)
  have hD0 : a ^ 2 * exp a ≠ 0 := (mul_pos (pow_pos ha 2) (exp_pos a)).ne'
  convert hN.div hD hD0 using 1
  · rfl
  rw [div_eq_div_iff (pow_ne_zero 2 hD0) (pow_ne_zero 2 hD0)]
  push_cast
  ring

private lemma hasDerivAt_qE (a : ℝ) (ha : 0 < a) :
    HasDerivAt qE (-(exp a - 1 - a) * exp a / (a * exp a) ^ 2) a := by
  have hD : HasDerivAt (fun x => x * exp x) (1 * exp a + a * exp a) a :=
    (hasDerivAt_id a).mul (Real.hasDerivAt_exp a)
  have hD0 : a * exp a ≠ 0 := (mul_pos ha (exp_pos a)).ne'
  convert ((Real.hasDerivAt_exp a).sub_const 1).div hD hD0 using 1
  · rfl
  rw [div_eq_div_iff (pow_ne_zero 2 hD0) (pow_ne_zero 2 hD0)]
  ring

private lemma hasDerivAt_dE (a : ℝ) (hp : 0 < exp a - 1) (hv : 0 < exp a - 1 - a) :
    HasDerivAt dE (exp a * ((2 - a) * (exp a - 1) ^ 2 - 4 * a * (exp a - 1) + 2 * a ^ 2) /
      ((exp a - 1) * (exp a - 1 - a)) ^ 2) a := by
  have hN : HasDerivAt (fun x => (exp x - 1) * (exp x - 1 - x))
      (exp a * (exp a - 1 - a) + (exp a - 1) * (exp a - 1)) a :=
    ((Real.hasDerivAt_exp a).sub_const 1).mul
      (((Real.hasDerivAt_exp a).sub_const 1).sub (hasDerivAt_id a))
  have hNum : HasDerivAt (fun x => exp x * (2 * x - (exp x - 1)))
      (exp a * (2 * a - (exp a - 1)) + exp a * (2 * 1 - exp a)) a :=
    (Real.hasDerivAt_exp a).mul
      (((hasDerivAt_id a).const_mul 2).sub ((Real.hasDerivAt_exp a).sub_const 1))
  have hD0 : (exp a - 1) * (exp a - 1 - a) ≠ 0 := (mul_pos hp hv).ne'
  convert hNum.div hN hD0 using 1
  · rfl
  rw [div_eq_div_iff (pow_ne_zero 2 hD0) (pow_ne_zero 2 hD0)]
  ring

-- With `p = e^a - 1`: the Padé-type bound `(2 - a) p < 2 a`, from `(2 - x) e^x - (2 + x)`
-- decreasing on `[0, ∞)`.
private lemma pade_bound (a : ℝ) (ha : 0 < a) : (2 - a) * (exp a - 1) < 2 * a := by
  have hanti : StrictAntiOn (fun x : ℝ => (2 - x) * exp x - (2 + x)) (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
    · fun_prop
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun x : ℝ => (2 - x) * exp x - (2 + x))
          ((-1) * exp x + (2 - x) * exp x - 1) x := by
        have h1 : HasDerivAt (fun x : ℝ => 2 - x) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 2
        have h3 : HasDerivAt (fun x : ℝ => 2 + x) 1 x := by
          simpa using (hasDerivAt_id x).const_add 2
        exact (h1.mul (Real.hasDerivAt_exp x)).sub h3
      rw [hd.deriv]
      have hx' : (0 : ℝ) < x := hx
      have h4 : 1 - x < exp (-x) := by
        have := add_one_lt_exp (show -x ≠ 0 by linarith)
        linarith
      have h5 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos x]
  have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha.le) ha
  simp at this
  nlinarith

-- Part 5 core on an interval: if `p - a ≤ E p` and `E^2 (1 + 2E) < a₀ ≤ a`, then
-- `a p^3 > (p - a)^2 (3p - 2a)`.
private lemma core5_of (a p a₀ E : ℝ) (ha : a₀ ≤ a) (hp : a < p) (hE0 : 0 ≤ E)
    (hE : p - a ≤ E * p) (hcrit : E ^ 2 * (1 + 2 * E) < a₀) :
    0 < a * p ^ 3 - (p - a) ^ 2 * (3 * p - 2 * a) := by
  have hp0 : 0 < p := by nlinarith [sq_nonneg E]
  have hw : 0 < p - a := by linarith
  have hw2 : (p - a) ^ 2 ≤ (E * p) ^ 2 := by
    exact pow_le_pow_left₀ hw.le hE 2
  have h3 : 3 * p - 2 * a ≤ p * (1 + 2 * E) := by nlinarith
  have h3' : 0 < 3 * p - 2 * a := by linarith
  have hp3 : 0 < p ^ 3 := pow_pos hp0 3
  have key : (p - a) ^ 2 * (3 * p - 2 * a) < a * p ^ 3 :=
    calc (p - a) ^ 2 * (3 * p - 2 * a) ≤ (E * p) ^ 2 * (p * (1 + 2 * E)) :=
          mul_le_mul hw2 h3 h3'.le (sq_nonneg _)
      _ = E ^ 2 * (1 + 2 * E) * p ^ 3 := by ring
      _ < a₀ * p ^ 3 := by gcongr
      _ ≤ a * p ^ 3 := by gcongr
  linarith

-- Part 5 core: `a p^3 > (p - a)^2 (3p - 2a)` with `p = e^a - 1`.
private lemma core5 (a : ℝ) (ha : 0 < a) :
    0 < a * (exp a - 1) ^ 3 - (exp a - 1 - a) ^ 2 * (3 * (exp a - 1) - 2 * a) := by
  set p := exp a - 1 with hpdef
  have hp : a < p := by linarith [add_one_lt_exp ha.ne']
  have hp' : exp a - 1 - a = p - a := by rw [hpdef]
  have he1 := Real.exp_one_lt_d9
  have he2 : exp 2 < 7.3891 := by
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos 1]
  rw [hp']
  rcases lt_or_ge a (3 / 2) with h1 | h1
  · -- `ε = (p - a)/p < a/2`, by the Padé bound.
    have hpade := pade_bound a ha
    refine core5_of a p a (a / 2) le_rfl hp (by linarith) ?_ ?_
    · nlinarith
    · nlinarith
  rcases lt_or_ge a 2 with h2 | h2
  · have hpP : p < 6.3891 := by
      have := exp_lt_exp.2 h2
      linarith
    refine core5_of a p (3 / 2) (1 - 1.5 / 6.3891) h1 hp (by norm_num) ?_ (by norm_num)
    nlinarith
  rcases lt_or_ge a (5 / 2) with h3 | h3
  · have hpP : p < 11.1832 := by
      have := exp_lt_exp.2 h3
      have hh : exp (1 / 2) < 1.6488 := by
        have : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
        nlinarith [exp_pos (1 / 2)]
      have : exp (5 / 2) = exp 2 * exp (1 / 2) := by rw [← exp_add]; norm_num
      nlinarith [exp_pos 2, exp_pos (1 / 2)]
    refine core5_of a p 2 (1 - 2 / 11.1832) h2 hp (by norm_num) ?_ (by norm_num)
    nlinarith
  rcases lt_or_ge a 3 with h4 | h4
  · have hpP : p < 19.0857 := by
      have := exp_lt_exp.2 h4
      have : exp 3 = exp 2 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos 2, exp_pos 1]
    refine core5_of a p (5 / 2) (1 - 2.5 / 19.0857) h3 hp (by norm_num) ?_ (by norm_num)
    nlinarith
  · have hp0 : 0 < p := by linarith
    have hw : 0 < p - a := by linarith
    have hw2 : (p - a) ^ 2 < p ^ 2 := by nlinarith
    have h3' : 0 < 3 * p - 2 * a := by linarith
    have key : (p - a) ^ 2 * (3 * p - 2 * a) < a * p ^ 3 :=
      calc (p - a) ^ 2 * (3 * p - 2 * a) < p ^ 2 * (3 * p) := by
            apply mul_lt_mul'' hw2 (by linarith) (sq_nonneg _) h3'.le
        _ = 3 * p ^ 3 := by ring
        _ ≤ a * p ^ 3 := by gcongr
    linarith


-- The closed forms agree with the urn-ball functions on `(0, ∞)`.
private lemma qE_eq (C S : ℝ) (hC : 0 < C) (hS : 0 < S) {x : ℝ} (hx : 0 < x) :
    (urnBallHiringEmployment C S hC hS).1.applicantHireProb x = qE x := by
  rw [(urnBallHiringEmployment C S hC hS).2.2.1 x hx, qE, exp_neg]
  have := exp_pos x
  field_simp

private lemma fE_eq (C S : ℝ) (hC : 0 < C) (hS : 0 < S) {x : ℝ} (hx : 0 < x) :
    (urnBallHiringEmployment C S hC hS).1.offerValue x = fE x := by
  rw [(urnBallHiringEmployment C S hC hS).2.2.2.2.1 x hx.le, qE_eq C S hC hS hx, qE, fE]
  ring

private lemma hE_eq (C S : ℝ) (hC : 0 < C) (hS : 0 < S) {x : ℝ} (hx : 0 < x) :
    (urnBallHiringEmployment C S hC hS).1.hireProb x = x * qE x := by
  rw [(urnBallHiringEmployment C S hC hS).2.1 x hx.le, qE, exp_neg]
  have := exp_pos x
  field_simp

private lemma dE_eq {x : ℝ} (hx : 0 < x) : 1 / fE x - 1 / (x * qE x) = dE x := by
  have hp : x < exp x - 1 := by linarith [add_one_lt_exp hx.ne']
  have hu := exp_pos x
  have hp0 : exp x - 1 ≠ 0 := by linarith
  have hv0 : exp x - 1 - x ≠ 0 := by linarith
  rw [fE, qE, dE]
  field_simp
  ring

/-- **Monotonicity of the urn-ball share functions.** With the urn-ball probabilities $h$, $q$
and $f$, for every $a > 0$:

1. $f'(a) > 0$;
2. $\dfrac{d}{da} \dfrac{f(a)}{a} > 0$;
3. $\dfrac{d}{da} \Bigl( \dfrac{1}{f(a)} - \dfrac{1}{a\, q(a)} \Bigr) < 0$;
4. the inequality

    $$\bigl(e^{a} - 1\bigr) \Bigl[ a \bigl(e^{a} - 1\bigr)^2 - \bigl(e^{a} - 1 - a\bigr)^2 \Bigr] -
    \bigl(e^{a} - 1 - a\bigr)^3 > 0$$

    holds;

5. for $r > 0$ and $\sigma, \lambda_1 > 0$ with $\sigma + \lambda_1 \le 1$, the function

    $$g(a) = \bigl(r + \sigma + \lambda_1 q(a)\bigr) \Bigl( \frac{1}{f(a)} - \frac{1}{h(a)} \Bigr)$$

    has $g'(a) < 0$ at every $a > 0$ with $(r + \sigma)/\lambda_1 > f(a)/a$.

Here $h$, $q$ and $f$ are those of the urn-ball market with a vacancy cost $C > 0$ and an
application cost $S > 0$; they do not depend on $C$ and $S$.

The hypotheses $r > 0$, $\sigma > 0$ and $\sigma + \lambda_1 \le 1$ are the page's; the proof does
not use them, since the sign of $g'(a)$ depends only on $\lambda_1 > 0$ and on the bound on
$(r + \sigma)/\lambda_1$.

Source: as stated on the repository page *Monotonicity of the urn-ball share functions*
(`monotonicity-of-the-urn-ball-share-functions.md` in the folder
`directed-search-on-the-job-and-the-wage-ladder` of
`graph/roadmap/Economics/labor-and-distribution/search-frictions-matching-and-efficiency`), which
credits [A. Delacroix and S. Shi, *Directed search on the job and the wage ladder* (Appendix B,
Lemma B.1 with (B.1) and (B.2))][delacroix2006directed] (not read; unverified). -/
theorem monotonicity_of_share_functions (C S : ℝ) (hC : 0 < C) (hS : 0 < S) :
    let U := (urnBallHiringEmployment C S hC hS).1
    ∀ a : ℝ, 0 < a →
      0 < deriv U.offerValue a ∧
      0 < deriv (fun x => U.offerValue x / x) a ∧
      deriv (fun x => 1 / U.offerValue x - 1 / (x * U.applicantHireProb x)) a < 0 ∧
      0 < (exp a - 1) * (a * (exp a - 1) ^ 2 - (exp a - 1 - a) ^ 2) - (exp a - 1 - a) ^ 3 ∧
      ∀ r σ lam₁ : ℝ, 0 < r → 0 < σ → 0 < lam₁ → σ + lam₁ ≤ 1 →
        U.offerValue a / a < (r + σ) / lam₁ →
        deriv (fun x => (r + σ + lam₁ * U.applicantHireProb x) *
          (1 / U.offerValue x - 1 / U.hireProb x)) a < 0 := by
  intro U a ha
  have hev : ∀ᶠ x in 𝓝 a, 0 < x := lt_mem_nhds ha
  have hp : a < exp a - 1 := by linarith [add_one_lt_exp ha.ne']
  have hpade := pade_bound a ha
  have hu := exp_pos a
  have hp0 : 0 < exp a - 1 := by linarith
  have hv0 : 0 < exp a - 1 - a := by linarith
  have hd3 : (2 - a) * (exp a - 1) ^ 2 - 4 * a * (exp a - 1) + 2 * a ^ 2 < 0 := by
    rcases le_or_gt 2 a with h2 | h2 <;> nlinarith
  have hdE := hasDerivAt_dE a hp0 hv0
  have hdE' : exp a * ((2 - a) * (exp a - 1) ^ 2 - 4 * a * (exp a - 1) + 2 * a ^ 2) /
      ((exp a - 1) * (exp a - 1 - a)) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu hd3) (pow_pos (mul_pos hp0 hv0) 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `f' > 0`
    have heq : U.offerValue =ᶠ[𝓝 a] fE := hev.mono fun x hx => fE_eq C S hC hS hx
    rw [heq.deriv_eq, (hasDerivAt_fE a ha).deriv]
    have : 0 < a * (exp a - 1) ^ 2 - (exp a - 1 - a) ^ 2 := by
      rcases le_or_gt 1 a with h1 | h1 <;> nlinarith
    apply div_pos (mul_pos hu (by nlinarith)) (pow_pos (mul_pos ha hu) 2)
  · -- `(f / a)' > 0`
    have heq : (fun x => U.offerValue x / x) =ᶠ[𝓝 a] f2E := hev.mono fun x hx => by
      simp only
      rw [fE_eq C S hC hS hx, fE, f2E]
      field_simp
    rw [heq.deriv_eq, (hasDerivAt_f2E a ha).deriv]
    have : 0 < (a - 2) * (exp a - 1) ^ 2 + 3 * a * (exp a - 1) - a ^ 2 := by
      rcases le_or_gt 2 a with h2 | h2 <;> nlinarith
    apply div_pos (mul_pos (mul_pos ha hu) (by nlinarith)) (pow_pos (mul_pos (pow_pos ha 2) hu) 2)
  · -- `(1/f - 1/(a q))' < 0`
    have heq : (fun x => 1 / U.offerValue x - 1 / (x * U.applicantHireProb x)) =ᶠ[𝓝 a] dE :=
      hev.mono fun x hx => by
        simp only
        rw [fE_eq C S hC hS hx, qE_eq C S hC hS hx, dE_eq hx]
    rw [heq.deriv_eq, hdE.deriv]
    exact hdE'
  · -- the inequality
    set p := exp a - 1
    rcases le_or_gt 2 a with h2 | h2
    · have h1 : 0 ≤ (a - 2) * p ^ 3 := mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)
      have h3 : 0 < a * ((2 * p - a) ^ 2 + p ^ 2) :=
        mul_pos ha (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (by linarith) 2))
      nlinarith [h1, h3]
    · nlinarith [mul_pos (show 0 < p - a by linarith) (show 0 < 3 * p - a by linarith),
        mul_pos ha (show 0 < p by linarith)]
  · intro r σ lam₁ _hr _hσ hlam _hσlam hthr
    have heq : (fun x => (r + σ + lam₁ * U.applicantHireProb x) *
        (1 / U.offerValue x - 1 / U.hireProb x)) =ᶠ[𝓝 a]
        fun x => (r + σ + lam₁ * qE x) * dE x := hev.mono fun x hx => by
      simp only
      rw [fE_eq C S hC hS hx, qE_eq C S hC hS hx, hE_eq C S hC hS hx, dE_eq hx]
    have hg := (((hasDerivAt_qE a ha).const_mul lam₁).const_add (r + σ)).mul hdE
    have hg' : HasDerivAt (fun x => (r + σ + lam₁ * qE x) * dE x) _ a := hg
    rw [heq.deriv_eq, hg'.deriv]
    set D' := exp a * ((2 - a) * (exp a - 1) ^ 2 - 4 * a * (exp a - 1) + 2 * a ^ 2) /
      ((exp a - 1) * (exp a - 1 - a)) ^ 2 with hD'
    have hf : U.offerValue a = fE a := fE_eq C S hC hS ha
    rw [hf, div_lt_div_iff₀ ha hlam] at hthr
    -- the threshold enters through `D' < 0`
    have h1 : (r + σ) * D' < lam₁ * (fE a / a) * D' := by
      apply mul_lt_mul_of_neg_right _ hdE'
      rw [← mul_div_assoc, div_lt_iff₀ ha]
      linarith
    -- the rest is `lam₁` times a negative quantity, by `core5`
    have hid : -(exp a - 1 - a) * exp a / (a * exp a) ^ 2 * dE a + fE a / a * D' + qE a * D' =
        (-(a * (exp a - 1) ^ 3 - (exp a - 1 - a) ^ 2 * (3 * (exp a - 1) - 2 * a))) /
          (a ^ 2 * (exp a - 1) * (exp a - 1 - a) ^ 2) := by
      rw [hD', fE, qE, dE]
      field_simp
      ring
    have h5 := core5 a ha
    have hneg :
        -(exp a - 1 - a) * exp a / (a * exp a) ^ 2 * dE a + fE a / a * D' + qE a * D' < 0 := by
      rw [hid]
      apply div_neg_of_neg_of_pos (by linarith)
      positivity
    nlinarith [mul_neg_of_pos_of_neg hlam hneg]

end Domains.Economics.Labor.UrnBallMonotonicity
