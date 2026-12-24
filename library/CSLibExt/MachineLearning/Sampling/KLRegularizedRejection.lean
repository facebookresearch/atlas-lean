/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import CSLibExt.MachineLearning.Sampling.Rejection
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Rejection sampling from the KL-regularized optimal policy

Let `Y` be a finite set of responses, `π_ref(· | x)` a reference distribution at a prompt `x`,
`r` a reward and `β > 0`. The optimal policy of KL-regularized reward maximization is the tilted
distribution `π_r(y | x) = π_ref(y | x) exp (r(x, y) / β) / Z(x)`, with the partition function
`Z(x) = ∑ y, π_ref(y | x) exp (r(x, y) / β)` (`KLRegularizedReward.optimalPolicy`).

Given a number `R` with `r(x, y) ≤ R` on the support of `π_ref(· | x)`, the following sampler
needs neither `Z(x)` nor `π_r`: propose `y ~ π_ref(· | x)` and accept it with probability
`exp ((r(x, y) - R) / β)` (capped at `1`, which matters only off the support). Repeat until a
proposal is accepted. The sampler, its envelope, the law of its output and its acceptance
probability are in Liu et al. (see the references), where no response has been accepted yet and
with the largest reward replaced by an upper bound `R` (not read; unverified); the bound on the
acceptance probability by the divergence is derived here.

* `klRejectionTrial_eq_trial`: one round of this sampler is one round of the generic rejection
  sampler (`Sampling.trial`) for target `π_r`, proposal `π_ref` and envelope
  `exp (R / β) / Z(x)`.
* `tsum_klRejectionTrial_true`: a round accepts with probability
  `P_acc = ∑ y, π_ref(y | x) exp ((r(x, y) - R) / β) = Z(x) exp (-R / β)`.
* `klRejectionTrial_output`: conditional on acceptance, and for the repeated loop, the output has
  law `π_r`.
* `toReal_tsum_klRejectionTrial_true_le`: `KL(π_r ‖ π_ref)` is finite and equals
  `E_{π_r}[r] / β - log Z(x)`, so `P_acc ≤ exp (-KL(π_r ‖ π_ref))` and
  `1 / P_acc ≥ exp KL(π_r ‖ π_ref)`.

## Implementation notes

The rounds are laws on pairs (proposal, accepted?) in `[0, ∞]`, as in `Sampling.Rejection`. The
Kullback–Leibler divergence is Mathlib's `klDiv` of the laws of the two distributions, a number
in `[0, ∞]`; it is finite here and is used through its real value.

## References

* T. Liu, Y. Zhao, R. Joshi, M. Khalman, M. Saleh, P. J. Liu and J. Liu, *Statistical Rejection
  Sampling Improves Preference Optimization*, ICLR 2024, arXiv:2309.06657v2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Sampling

open Cslib.MachineLearning.KLRegularizedReward InformationTheory MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [Fintype Y]

/-- **One round of rejection sampling from the KL-regularized optimal policy.** Let $Y$ be a
finite set of responses, $x$ a prompt, $\pi_{\mathrm{ref}}(\cdot \mid x)$ a probability mass
function on $Y$, $r$ a real reward on prompts and responses, and $\beta$ and $R$ real numbers.
One round of the sampler is the probability mass function on pairs
$(y, b) \in Y \times \{\mathrm{true}, \mathrm{false}\}$ obtained by drawing $y$ from
$\pi_{\mathrm{ref}}(\cdot \mid x)$ and then flipping a coin that lands $b = \mathrm{true}$
("accepted") with probability $\min\bigl(1, e^{(r(x, y) - R)/\beta}\bigr)$. When
$r(x, y) \le R$ and $\beta > 0$, this probability is $e^{(r(x, y) - R)/\beta}$. With the
convention $t / 0 = 0$, for $\beta = 0$ the probability is $1$: every proposal is accepted.

Source: the sampler is that of T. Liu, Y. Zhao, R. Joshi, M. Khalman, M. Saleh, P. J. Liu and J.
Liu, *Statistical Rejection Sampling Improves Preference Optimization*, ICLR 2024
(arXiv:2309.06657v2), Section 3.2 and Algorithm 1 (not read; unverified), in the case where no
response has been accepted yet and with the largest reward replaced by an upper bound $R$ (not read;
unverified). -/
noncomputable def klRejectionTrial (r : X × Y → ℝ) (πref : X → PMF Y) (β R : ℝ) (x : X) :
    PMF (Y × Bool) :=
  (πref x).bind fun y ↦
    (coin (min 1 (ENNReal.ofReal (Real.exp ((r (x, y) - R) / β)))) (min_le_left _ _)).map
      (Prod.mk y)

omit [Fintype Y] in
theorem klRejectionTrial_apply (r : X × Y → ℝ) (πref : X → PMF Y) (β R : ℝ) (x : X) (y : Y)
    (b : Bool) :
    klRejectionTrial r πref β R x (y, b) =
      πref x y * coin (min 1 (ENNReal.ofReal (Real.exp ((r (x, y) - R) / β))))
        (min_le_left _ _) b := by
  classical
  rw [klRejectionTrial, PMF.bind_apply, tsum_eq_single y]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [Ne.symm hb']
  · intro y' hy'
    rw [PMF.map_apply]
    simp [Ne.symm hy']

-- The optimal policy is below the envelope `exp (R / β) / Z(x)` times the reference policy.
theorem optimalPolicy_le_envelope_mul (r : X × Y → ℝ) (πref : X → PMF Y) {β R : ℝ}
    (hβ : 0 < β) (x : X) (hR : ∀ y, πref x y ≠ 0 → r (x, y) ≤ R) (y : Y) :
    optimalPolicy r πref β x y ≤
      ENNReal.ofReal (Real.exp (R / β) / partitionFunction r πref β x) * πref x y := by
  by_cases hy : πref x y = 0
  · rw [(optimalPolicy_eq_zero_iff r πref β x y).2 hy, hy, mul_zero]
  have hZ := partitionFunction_pos r πref β x
  calc optimalPolicy r πref β x y
      = ENNReal.ofReal ((πref x y).toReal * Real.exp (r (x, y) / β) /
          partitionFunction r πref β x) := by
        rw [← optimalPolicy_toReal, ENNReal.ofReal_toReal (PMF.apply_ne_top _ y)]
    _ ≤ ENNReal.ofReal (Real.exp (R / β) / partitionFunction r πref β x * (πref x y).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, mul_comm (Real.exp (R / β))]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) hZ.le
        exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hR y hy) hβ.le)
    _ = ENNReal.ofReal (Real.exp (R / β) / partitionFunction r πref β x) * πref x y := by
        rw [ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le),
          ENNReal.ofReal_toReal (PMF.apply_ne_top _ y)]

/-- **The sampler is the generic rejection sampler for the optimal policy.** Let $Y$ be a finite
set of responses, $x$ a prompt, $\pi_{\mathrm{ref}}(\cdot \mid x)$ a probability mass function on
$Y$, $r$ a real reward, $\beta > 0$, and $R$ a real number with $r(x, y) \le R$ for every
response $y$ that $\pi_{\mathrm{ref}}(\cdot \mid x)$ charges. Let $\pi_r(\cdot \mid x)$ be the
optimal policy $\pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta} / Z(x)$, with
$Z(x) = \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$, and $M = e^{R/\beta} / Z(x)$.
Then $\pi_r(y \mid x) \le M\, \pi_{\mathrm{ref}}(y \mid x)$ for every $y$, and one round of the
sampler that proposes $y \sim \pi_{\mathrm{ref}}(\cdot \mid x)$ and accepts with probability
$\min\bigl(1, e^{(r(x,y) - R)/\beta}\bigr)$ is, as a law on pairs (proposal, accepted?), one
round of rejection sampling for target $\pi_r(\cdot \mid x)$, proposal
$\pi_{\mathrm{ref}}(\cdot \mid x)$ and envelope $M$. In particular the sampler uses neither
$Z(x)$ nor $\pi_r$.

Source: the envelope $M$ and the acceptance probability are those of T. Liu, Y. Zhao, R. Joshi, M.
Khalman, M. Saleh, P. J. Liu and J. Liu, *Statistical Rejection Sampling Improves Preference
Optimization*, ICLR 2024 (arXiv:2309.06657v2), Appendix A.1, equations (12)–(14) (not read;
unverified), in the case where no response has been accepted yet and with the largest reward
replaced by an upper bound $R$ (not read; unverified). The identification with the generic rejection
round is derived here. -/
theorem klRejectionTrial_eq_trial (r : X × Y → ℝ) (πref : X → PMF Y) {β R : ℝ} (hβ : 0 < β)
    (x : X) (hR : ∀ y, πref x y ≠ 0 → r (x, y) ≤ R) :
    klRejectionTrial r πref β R x =
      trial (optimalPolicy r πref β x) (πref x)
        (ENNReal.ofReal (Real.exp (R / β) / partitionFunction r πref β x))
        (optimalPolicy_le_envelope_mul r πref hβ x hR) := by
  ext ⟨y, b⟩
  rw [klRejectionTrial_apply, trial_apply]
  by_cases hy : πref x y = 0
  · rw [hy, zero_mul, zero_mul]
  have hZ := partitionFunction_pos r πref β x
  have hle : Real.exp ((r (x, y) - R) / β) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hR y hy)) hβ.le
  have key : min 1 (ENNReal.ofReal (Real.exp ((r (x, y) - R) / β))) =
      acceptProb (optimalPolicy r πref β x) (πref x)
        (ENNReal.ofReal (Real.exp (R / β) / partitionFunction r πref β x)) y := by
    rw [min_eq_right (ENNReal.ofReal_le_one.2 hle), acceptProb,
      ← ENNReal.ofReal_toReal (PMF.apply_ne_top (optimalPolicy r πref β x) y),
      optimalPolicy_toReal]
    set q := (πref x y).toReal with hq
    have hq0 : 0 < q := ENNReal.toReal_pos hy (PMF.apply_ne_top (πref x) y)
    have hqy : πref x y = ENNReal.ofReal q := by
      rw [hq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ y)]
    rw [hqy, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le),
      ← ENNReal.ofReal_div_of_pos (mul_pos (div_pos (Real.exp_pos _) hZ) hq0)]
    congr 1
    rw [sub_div, Real.exp_sub]
    field_simp
  have hcoin : ∀ (a a' : ℝ≥0∞) (h : a ≤ 1) (h' : a' ≤ 1), a = a' → coin a h = coin a' h' := by
    rintro a _ h h' rfl
    rfl
  rw [hcoin _ _ _ _ key]

private theorem envelope_ne_zero (r : X × Y → ℝ) (πref : X → PMF Y) (β R : ℝ) (x : X) :
    ENNReal.ofReal (Real.exp (R / β) / partitionFunction r πref β x) ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (Real.exp_pos _) (partitionFunction_pos r πref β x)

/-- **Acceptance probability.** Let $Y$ be a finite set of responses, $x$ a prompt,
$\pi_{\mathrm{ref}}(\cdot \mid x)$ a probability mass function on $Y$, $r$ a real reward,
$\beta > 0$, and $R$ a real number with $r(x, y) \le R$ for every response $y$ that
$\pi_{\mathrm{ref}}(\cdot \mid x)$ charges. One round of the sampler that proposes
$y \sim \pi_{\mathrm{ref}}(\cdot \mid x)$ and accepts with probability
$\min\bigl(1, e^{(r(x,y) - R)/\beta}\bigr)$ accepts with probability
$$P_{\mathrm{acc}} = \sum_{y} \pi_{\mathrm{ref}}(y \mid x)\, e^{(r(x,y) - R)/\beta}
= Z(x)\, e^{-R/\beta},$$
where $Z(x) = \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$.

Source: T. Liu, Y. Zhao, R. Joshi, M. Khalman, M. Saleh, P. J. Liu and J. Liu, *Statistical
Rejection Sampling Improves Preference Optimization*, ICLR 2024 (arXiv:2309.06657v2), Theorem 1 and
Appendix A.2, equations (16) and (18) (not read; unverified), in the case where no response has been
accepted yet and with the largest reward replaced by an upper bound $R$ (not read; unverified). -/
theorem tsum_klRejectionTrial_true (r : X × Y → ℝ) (πref : X → PMF Y) {β R : ℝ} (hβ : 0 < β)
    (x : X) (hR : ∀ y, πref x y ≠ 0 → r (x, y) ≤ R) :
    ∑' y, klRejectionTrial r πref β R x (y, true) =
        ENNReal.ofReal (∑ y, (πref x y).toReal * Real.exp ((r (x, y) - R) / β)) ∧
      ∑' y, klRejectionTrial r πref β R x (y, true) =
        ENNReal.ofReal (partitionFunction r πref β x * Real.exp (-R / β)) := by
  have hZ := partitionFunction_pos r πref β x
  have h2 : ∑' y, klRejectionTrial r πref β R x (y, true) =
      ENNReal.ofReal (partitionFunction r πref β x * Real.exp (-R / β)) := by
    rw [klRejectionTrial_eq_trial r πref hβ x hR, tsum_trial_true,
      ← ENNReal.ofReal_inv_of_pos (div_pos (Real.exp_pos _) hZ), inv_div, div_eq_mul_inv,
      ← Real.exp_neg, neg_div]
  refine ⟨?_, h2⟩
  rw [h2]
  congr 1
  rw [partitionFunction, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_assoc, ← Real.exp_add, sub_div, sub_eq_add_neg, neg_div]

-- The sampler outputs the optimal policy: conditional on acceptance the proposal has law `π_r`,
-- and so has the output of the loop that repeats independent rounds until one accepts. These are
-- main's `trial_true_div_tsum` and `tsum_rejections_mul_trial` through `klRejectionTrial_eq_trial`.
-- Liu et al. (ICLR 2024, Appendix A.2, equations (15)–(17); not read; unverified) state this law
-- for their sampler.
theorem klRejectionTrial_output (r : X × Y → ℝ) (πref : X → PMF Y) {β R : ℝ} (hβ : 0 < β)
    (x : X) (hR : ∀ y, πref x y ≠ 0 → r (x, y) ≤ R) (y : Y) :
    klRejectionTrial r πref β R x (y, true) / ∑' y', klRejectionTrial r πref β R x (y', true) =
        optimalPolicy r πref β x y ∧
      ∑' k : ℕ, (∑' y', klRejectionTrial r πref β R x (y', false)) ^ k *
          klRejectionTrial r πref β R x (y, true) = optimalPolicy r πref β x y := by
  rw [klRejectionTrial_eq_trial r πref hβ x hR]
  exact ⟨trial_true_div_tsum _ (envelope_ne_zero r πref β R x) ENNReal.ofReal_ne_top y,
    tsum_rejections_mul_trial _ (envelope_ne_zero r πref β R x) ENNReal.ofReal_ne_top y⟩

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **The acceptance probability is at most the exponential of minus the divergence.** Let $Y$ be
a finite set of responses with a σ-algebra in which every singleton is measurable, $x$ a
prompt, $\pi_{\mathrm{ref}}(\cdot \mid x)$ a probability mass function on $Y$, $r$ a real
reward, $\beta > 0$, and $R$ a real number with $r(x, y) \le R$ for every response $y$ that
$\pi_{\mathrm{ref}}(\cdot \mid x)$ charges. Let $\pi_r(\cdot \mid x)$ be
the optimal policy, $Z(x)$ the partition function and
$\mathrm{KL} = \mathrm{KL}(\pi_r(\cdot \mid x) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid x))$ the
Kullback–Leibler divergence of the laws of the two distributions. Then $\mathrm{KL}$ is finite,
$$\mathrm{KL} = \frac{1}{\beta} \sum_y \pi_r(y \mid x)\, r(x, y) - \log Z(x),$$
and the probability $P_{\mathrm{acc}}$ that one round of the sampler that proposes
$y \sim \pi_{\mathrm{ref}}(\cdot \mid x)$ and accepts with probability
$\min\bigl(1, e^{(r(x,y) - R)/\beta}\bigr)$ accepts satisfies
$$P_{\mathrm{acc}} \le e^{-\mathrm{KL}} \quad\text{and}\quad e^{\mathrm{KL}} \le
\frac{1}{P_{\mathrm{acc}}}.$$

Source: derived here. -/
theorem toReal_tsum_klRejectionTrial_true_le (r : X × Y → ℝ) (πref : X → PMF Y) {β R : ℝ}
    (hβ : 0 < β) (x : X) (hR : ∀ y, πref x y ≠ 0 → r (x, y) ≤ R) :
    klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure ≠ ∞ ∧
      (klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure).toReal =
        (∑ y, (optimalPolicy r πref β x y).toReal * r (x, y)) / β -
          Real.log (partitionFunction r πref β x) ∧
      (∑' y, klRejectionTrial r πref β R x (y, true)).toReal ≤
        Real.exp (-(klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure).toReal) ∧
      Real.exp (klDiv (optimalPolicy r πref β x).toMeasure (πref x).toMeasure).toReal ≤
        1 / (∑' y, klRejectionTrial r πref β R x (y, true)).toReal := by
  set p := optimalPolicy r πref β x with hp
  have hZ := partitionFunction_pos r πref β x
  have hsupp : ∀ y, πref x y = 0 → p y = 0 := fun y hy ↦
    (optimalPolicy_eq_zero_iff r πref β x y).2 hy
  have hac : p.toMeasure ≪ (πref x).toMeasure := toMeasure_absolutelyContinuous hsupp
  have hfin : klDiv p.toMeasure (πref x).toMeasure ≠ ∞ :=
    klDiv_ne_top hac MeasureTheory.Integrable.of_finite
  have hsum : ∑ y, (p y).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun y _ ↦ PMF.apply_ne_top p y, h, ENNReal.toReal_one]
  -- The divergence as a sum.
  have hkl : (klDiv p.toMeasure (πref x).toMeasure).toReal =
      (∑ y, (p y).toReal * r (x, y)) / β - Real.log (partitionFunction r πref β x) := by
    rw [toReal_klDiv_toMeasure hsupp]
    have hterm : ∀ y, (p y).toReal * Real.log ((p y).toReal / (πref x y).toReal) =
        (p y).toReal * r (x, y) / β -
          (p y).toReal * Real.log (partitionFunction r πref β x) := by
      intro y
      by_cases hy : πref x y = 0
      · rw [hsupp y hy]; simp
      · have hq := ENNReal.toReal_pos hy (PMF.apply_ne_top (πref x) y)
        have hratio : (p y).toReal / (πref x y).toReal =
            Real.exp (r (x, y) / β) / partitionFunction r πref β x := by
          rw [hp, optimalPolicy_toReal]; field_simp
        rw [hratio, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
        ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_div]
    rw [hsum, one_mul]
  -- The mean reward under the optimal policy is at most `R`.
  have hmean : ∑ y, (p y).toReal * r (x, y) ≤ R := by
    calc ∑ y, (p y).toReal * r (x, y) ≤ ∑ y, (p y).toReal * R := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : πref x y = 0
          · rw [hsupp y hy]; simp
          · exact mul_le_mul_of_nonneg_left (hR y hy) ENNReal.toReal_nonneg
      _ = R := by rw [← Finset.sum_mul, hsum, one_mul]
  have hacc : (∑' y, klRejectionTrial r πref β R x (y, true)).toReal =
      partitionFunction r πref β x * Real.exp (-R / β) := by
    rw [(tsum_klRejectionTrial_true r πref hβ x hR).2,
      ENNReal.toReal_ofReal (mul_pos hZ (Real.exp_pos _)).le]
  have hle : (∑' y, klRejectionTrial r πref β R x (y, true)).toReal ≤
      Real.exp (-(klDiv p.toMeasure (πref x).toMeasure).toReal) := by
    have h1 : (∑ y, (p y).toReal * r (x, y)) / β ≤ R / β := div_le_div_of_nonneg_right hmean hβ.le
    have h2 : -R / β = -(R / β) := neg_div β R
    rw [hacc, hkl]
    calc partitionFunction r πref β x * Real.exp (-R / β)
        = Real.exp (Real.log (partitionFunction r πref β x) + -R / β) := by
          rw [Real.exp_add, Real.exp_log hZ]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  refine ⟨hfin, hkl, hle, ?_⟩
  have hpos : 0 < (∑' y, klRejectionTrial r πref β R x (y, true)).toReal := by
    rw [hacc]; exact mul_pos hZ (Real.exp_pos _)
  rw [le_div_iff₀ hpos, mul_comm, ← one_mul 1]
  calc (∑' y, klRejectionTrial r πref β R x (y, true)).toReal *
        Real.exp (klDiv p.toMeasure (πref x).toMeasure).toReal
      ≤ Real.exp (-(klDiv p.toMeasure (πref x).toMeasure).toReal) *
          Real.exp (klDiv p.toMeasure (πref x).toMeasure).toReal :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = 1 * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end Cslib.MachineLearning.Sampling
