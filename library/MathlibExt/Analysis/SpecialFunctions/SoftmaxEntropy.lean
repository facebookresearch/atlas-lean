/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy of the softmax along a line of logits

On a nonempty finite type $\iota$, the softmax $\pi = \mathrm{softmax}(z)$ of logits
$z \in \mathbb{R}^\iota$ is a probability vector with positive entries, and its Shannon entropy
$H(\pi) = -\sum_i \pi_i \log \pi_i$ (natural logarithm) equals $\log \sum_i e^{z_i} -
\sum_i \pi_i z_i$. Moving the logits along a direction $g$, the derivative of
$t \mapsto H(\mathrm{softmax}(z + t g))$ at $t = 0$ is minus the covariance under $\pi$ of
$\log \pi$ and $g$.

## Main results

* The entropy of the softmax in terms of log-sum-exp.
* The gradient of a softmax mean $w \mapsto \sum_i r_i\, \mathrm{softmax}(w)_i$ at $z$ is the vector
  with coordinates $\pi_i (r_i - \sum_j \pi_j r_j)$, and the derivative of a softmax coordinate
  along a line of logits is $\pi_i (g_i - \sum_j \pi_j g_j)$.
* The derivative of the entropy of the softmax along a line of logits is
  $-(\sum_i \pi_i \log \pi_i\, g_i - (\sum_i \pi_i \log \pi_i)(\sum_i \pi_i g_i))$.

## References

* G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language
  Models*, preprint, 2025 (not read; unverified)
-/

@[expose] public section

namespace Real

open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

-- The softmax is the exponential of the logit minus log-sum-exp.
theorem softmax_eq_exp_sub_logSumExp (z : ι → ℝ) (i : ι) :
    softmax z i = exp (z i - logSumExp z) := by
  rw [← log_softmax, exp_log (softmax_pos z i)]

/-- **Entropy of the softmax.** Let $\iota$ be a nonempty finite type, $z \in \mathbb{R}^\iota$ and
$\pi_i = e^{z_i} / \sum_j e^{z_j}$ the softmax of $z$. Its Shannon entropy, in nats, is

$$-\sum_{i \in \iota} \pi_i \log \pi_i = \log \sum_{i \in \iota} e^{z_i} -
  \sum_{i \in \iota} \pi_i z_i,$$

where $\log$ is the natural logarithm.

Source: derived here. -/
theorem sum_negMulLog_softmax (z : ι → ℝ) :
    ∑ i, negMulLog (softmax z i) = logSumExp z - ∑ i, softmax z i * z i := by
  simp only [negMulLog, log_softmax]
  have h1 := sum_softmax z
  calc ∑ i, -softmax z i * (z i - logSumExp z)
      = logSumExp z * ∑ i, softmax z i - ∑ i, softmax z i * z i := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
    _ = logSumExp z - ∑ i, softmax z i * z i := by rw [h1, mul_one]

-- The derivative of a softmax coordinate, as a Fréchet derivative on the logits:
-- `π_i (v_i - v ⬝ᵥ π)` in the direction `v`.
theorem hasFDerivAt_softmax_apply (z : ι → ℝ) (i : ι) :
    HasFDerivAt (fun w => softmax w i)
      (softmax z i • (ContinuousLinearMap.proj i - dotL (softmax z))) z := by
  have h : HasFDerivAt (fun w : ι → ℝ => w i - logSumExp w)
      (ContinuousLinearMap.proj i - dotL (softmax z)) z :=
    (hasFDerivAt_apply i z).sub (hasFDerivAt_logSumExp z)
  have he := h.exp
  rw [← softmax_eq_exp_sub_logSumExp] at he
  convert he using 1
  funext w
  exact softmax_eq_exp_sub_logSumExp w i

/-- **Gradient of a softmax mean.** Let $\iota$ be a nonempty finite type, $r \in \mathbb{R}^\iota$
and $z \in \mathbb{R}^\iota$, and let $\pi = \mathrm{softmax}(z)$, with
$\pi_i = e^{z_i} / \sum_j e^{z_j}$. The function $w \mapsto \sum_i r_i\, \mathrm{softmax}(w)_i$ is
differentiable at $z$, with gradient the vector

$$\bigl(\pi_i (r_i - \textstyle\sum_j \pi_j r_j)\bigr)_{i \in \iota},$$

that is, its derivative at $z$ is $v \mapsto \sum_i v_i\, \pi_i (r_i - \sum_j \pi_j r_j)$.

Source: derived here. -/
theorem hasFDerivAt_dotProduct_softmax (r z : ι → ℝ) :
    HasFDerivAt (fun w => r ⬝ᵥ softmax w)
      (dotL fun i => softmax z i * (r i - r ⬝ᵥ softmax z)) z := by
  have h : HasFDerivAt (fun w => ∑ i, r i * softmax w i)
      (∑ i, r i • (softmax z i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i -
        dotL (softmax z)))) z :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_softmax_apply z i).const_mul (r i)
  have hf : (fun w => r ⬝ᵥ softmax w) = fun w => ∑ i, r i * softmax w i := rfl
  rw [hf]
  convert h using 1
  refine ContinuousLinearMap.ext fun v => ?_
  rw [dotL_apply, _root_.sum_apply]
  change v ⬝ᵥ _ = ∑ i, r i * (softmax z i * (v i - dotL (softmax z) v))
  simp only [dotL_apply, dotProduct]
  set R := ∑ j, r j * softmax z j
  set V := ∑ j, v j * softmax z j
  have hl : ∑ i, v i * (softmax z i * (r i - R)) = ∑ i, softmax z i * r i * v i - R * V := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hr : ∑ i, r i * (softmax z i * (v i - V)) = ∑ i, softmax z i * r i * v i - R * V := by
    rw [show R * V = V * R from mul_comm _ _, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hl, hr]

-- The derivative of a softmax coordinate along the line `t ↦ z + t g` at `t = 0`.
theorem hasDerivAt_softmax_line (z g : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => softmax (z + t • g) i)
      (softmax z i * (g i - g ⬝ᵥ softmax z)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => z + t • g) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add z
  have h0 : HasFDerivAt (fun w => softmax w i)
      (softmax z i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i -
        dotL (softmax z))) (z + (0 : ℝ) • g) := by
    rw [zero_smul, add_zero]
    exact hasFDerivAt_softmax_apply z i
  refine (h0.comp_hasDerivAt 0 hline).congr_deriv ?_
  change softmax z i * (g i - dotL (softmax z) g) = _
  rw [dotL_apply]

/-- **Entropy change of the softmax along a line of logits.** Let $\iota$ be a nonempty finite
type, $z, g \in \mathbb{R}^\iota$, and $\pi = \mathrm{softmax}(z)$, with
$\pi_i = e^{z_i} / \sum_j e^{z_j}$. Write $H(q) = -\sum_i q_i \log q_i$ for the Shannon entropy in
nats, $\log$ the natural logarithm, and

$$\mathrm{Cov}_\pi(a, b) = \sum_i \pi_i a_i b_i
  - \Bigl(\sum_i \pi_i a_i\Bigr)\Bigl(\sum_i \pi_i b_i\Bigr)$$

for the covariance of two vectors under $\pi$. Then $t \mapsto H(\mathrm{softmax}(z + t g))$ has
derivative $-\mathrm{Cov}_\pi(\log \pi, g)$ at $t = 0$.

Source: G. Cui et al., *The Entropy Mechanism of Reinforcement Learning for Reasoning Language
Models*, preprint, 2025 (not read; unverified), for a softmax policy whose logits take one small
update step, to first order in the step; the statement, for every direction $g$, is derived
here. -/
theorem hasDerivAt_sum_negMulLog_softmax_line (z g : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, negMulLog (softmax (z + t • g) i))
      (-(∑ i, softmax z i * log (softmax z i) * g i -
        (∑ i, softmax z i * log (softmax z i)) * ∑ i, softmax z i * g i)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => z + t • g) g 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add z
  have hL := hasDerivAt_logSumExp_line z g
  have hS : HasDerivAt (fun t : ℝ => ∑ i, softmax (z + t • g) i * (z + t • g) i)
      (∑ i, (softmax z i * (g i - g ⬝ᵥ softmax z) * z i + softmax z i * g i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hc : HasDerivAt (fun t : ℝ => (z + t • g) i) (g i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g i)).const_add (z i)
    have := (hasDerivAt_softmax_line z g i).mul hc
    convert this using 1
    simp
  have hfun : (fun t : ℝ => ∑ i, negMulLog (softmax (z + t • g) i)) =
      fun t => logSumExp (z + t • g) - ∑ i, softmax (z + t • g) i * (z + t • g) i := by
    funext t
    exact sum_negMulLog_softmax _
  rw [hfun]
  convert hL.sub hS using 1
  have hlog : ∀ i, log (softmax z i) = z i - logSumExp z := log_softmax z
  simp_rw [hlog]
  have h1 := sum_softmax z
  simp only [dotProduct]
  have e1 : ∑ i, softmax z i * (z i - logSumExp z) * g i =
      ∑ i, softmax z i * z i * g i - logSumExp z * ∑ i, softmax z i * g i := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, softmax z i * (z i - logSumExp z) =
      ∑ i, softmax z i * z i - logSumExp z := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  have e3 : ∑ i, (softmax z i * (g i - ∑ j, g j * softmax z j) * z i + softmax z i * g i) =
      ∑ i, softmax z i * z i * g i - (∑ j, g j * softmax z j) * ∑ i, softmax z i * z i +
        ∑ i, softmax z i * g i := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3]
  have e4 : ∑ j, g j * softmax z j = ∑ i, softmax z i * g i :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [e4]
  ring

end Real
