/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Group-relative REINFORCE as a gradient step on a consistency loss

Group-relative REINFORCE moves a policy `π_θ` along
`g = (1/K) ∑ᵢ (rᵢ - r̄) ∇_θ log π_θ(yᵢ | x)`, for responses `y₁, …, y_K` to a prompt `x` with
rewards `rᵢ` and group mean `r̄` (`direction`). With
`aᵢ(θ) = rᵢ - τ (log π_θ(yᵢ | x) - log π_{θₜ}(yᵢ | x))`, the pairwise consistency loss is
`L̂(θ) = (1/K²) ∑_{i<j} (aᵢ(θ) - aⱼ(θ))² / (1 + τ)²` (`consistencyLoss`). At the current
parameter `θₜ` its gradient is `-(2τ / (1 + τ)²) • g` (`hasGradientAt_consistencyLoss`), so for
`τ > 0` a step along `g` is a gradient-descent step on the loss. The identity is calculus alone:
it holds for any responses, however they were sampled.

## Main results

* `direction`: the group-relative REINFORCE direction `g`.
* `consistencyLoss`: the pairwise consistency loss `L̂`.
* `hasGradientAt_consistencyLoss`: `-∇ L̂(θₜ) = 2τ / (1 + τ)² • g`, for log-likelihoods
  differentiable at `θₜ`; `neg_gradient_consistencyLoss` restates it with `gradient`.
* `hasFDerivAt_consistencyLoss`: the derivative of `L̂` at `θₜ` in any real normed space, given
  derivatives of the log-likelihoods at `θₜ`.

The gradient results take the parameter in any real Hilbert space, such as `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`), and the derivative form in any real normed space.

Source: C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding, *Group-Relative
REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths About GRPO and Its
Friends*, ICLR 2026, Section 1, equation (1a), and Section 2.2, equations (6) and (7).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.GroupRelativeReinforce

open Finset InnerProductSpace
open scoped Gradient

variable {E X Y : Type*} {K : ℕ}

/-- **Pairwise consistency loss of group-relative REINFORCE.** Let $x$ be a prompt, $y_i$
($i$ in `Fin K`) responses with rewards $r_i = r(x, y_i)$, `π θ x y` a real function of a
parameter $\theta$, standing for the policy $\pi_\theta(y \mid x)$, $\theta_t$ the current
parameter and $\tau$ a real coefficient. With
$a_i(\theta) = r_i - \tau\,(\log \pi_\theta(y_i \mid x) - \log \pi_{\theta_t}(y_i \mid x))$, the
pairwise consistency loss is the function

$$\hat L(\theta) = \frac{1}{K^2} \sum_{i < j} \frac{(a_i(\theta) - a_j(\theta))^2}{(1+\tau)^2},$$

the sum running over the pairs of indices $i < j$. Here $\log$ is `Real.log`, with $\log 0 = 0$
and $\log(-a) = \log a$, and a quotient by $0$ is $0$.

Source: C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding, *Group-Relative
REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths About GRPO and Its
Friends*, ICLR 2026, Section 2.2, equation (6). -/
noncomputable def consistencyLoss (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin K → Y)
    (τ : ℝ) (θₜ θ : E) : ℝ :=
  1 / (K : ℝ) ^ 2 * ∑ i, ∑ j ∈ Ioi i,
    ((r x (y i) - τ * (Real.log (π θ x (y i)) - Real.log (π θₜ x (y i)))) -
      (r x (y j) - τ * (Real.log (π θ x (y j)) - Real.log (π θₜ x (y j))))) ^ 2 / (1 + τ) ^ 2

/-- **For real numbers $r_1, \dots, r_K$ and $v_1, \dots, v_K$, the sum over the pairs $i < j$ of
$(r_i - r_j)(v_i - v_j)$ is $K$ times $\sum_i (r_i - \bar r) v_i$, where $\bar r$ is the mean of the
$r_i$.** For a natural number $K$ and real families $r$ and $v$ indexed by $\{0, \dots, K - 1\}$,
$\sum_{i < j} (r_i - r_j)(v_i - v_j) = K \sum_i (r_i - \frac{1}{K} \sum_j r_j) v_i$; for $K = 0$
both sides are $0$. It is the step from pairs to the group-mean baseline.

Source: derived here. -/
theorem sum_Ioi_sub_mul_sub (r v : Fin K → ℝ) :
    ∑ i, ∑ j ∈ Ioi i, (r i - r j) * (v i - v j) =
      K * ∑ i, (r i - 1 / (K : ℝ) * ∑ j, r j) * v i := by
  calc ∑ i, ∑ j ∈ Ioi i, (r i - r j) * (v i - v j)
      = ∑ i, ∑ j ∈ Ioi i, ((r i - r j) * v i + (r j - r i) * v j) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j ∈ ({i} : Finset (Fin K))ᶜ, (r i - r j) * v i :=
        sum_sum_Ioi_add_eq_sum_sum_off_diag (fun j i => (r i - r j) * v i)
    _ = ∑ i, ∑ j, (r i - r j) * v i := by
        refine sum_congr rfl fun i _ => ?_
        rw [compl_singleton, sum_erase _ (by simp)]
    _ = K * ∑ i, (r i - 1 / (K : ℝ) * ∑ j, r j) * v i := by
        rcases eq_or_ne K 0 with rfl | hK
        · simp
        · have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

section NormedSpace

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The loss's derivative at `θₜ` in any real normed space `E`, given derivatives `D i` at `θₜ` of
-- the log-likelihoods `θ ↦ log π_θ(y i | x)`: the computation of the source's Step 3, which
-- `hasGradientAt_consistencyLoss` restates with gradients.
theorem hasFDerivAt_consistencyLoss (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (τ : ℝ) (θₜ : E) (D : Fin K → E →L[ℝ] ℝ)
    (hD : ∀ i, HasFDerivAt (fun θ => Real.log (π θ x (y i))) (D i) θₜ) :
    HasFDerivAt (consistencyLoss π r x y τ θₜ)
      (-((2 * τ / (1 + τ) ^ 2) • (1 / (K : ℝ)) •
        ∑ i, (r x (y i) - 1 / (K : ℝ) * ∑ j, r x (y j)) • D i)) θₜ := by
  set ℓ : Fin K → E → ℝ := fun i θ => Real.log (π θ x (y i))
  set R : Fin K → ℝ := fun i => r x (y i)
  have hA (i : Fin K) : HasFDerivAt (fun θ => R i - τ * (ℓ i θ - ℓ i θₜ)) (-(τ • D i)) θₜ :=
    (((hD i).sub_const (ℓ i θₜ)).const_mul τ).const_sub (R i)
  have hterm (i j : Fin K) : HasFDerivAt
      (fun θ => ((R i - τ * (ℓ i θ - ℓ i θₜ)) - (R j - τ * (ℓ j θ - ℓ j θₜ))) ^ 2 / (1 + τ) ^ 2)
      ((-(2 * τ / (1 + τ) ^ 2) * (R i - R j)) • (D i - D j)) θₜ := by
    have h := (((hA i).fun_sub (hA j)).pow 2).mul_const ((1 + τ) ^ 2)⁻¹
    simp only [div_eq_mul_inv]
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, sub_apply, neg_apply, smul_eq_mul, nsmul_eq_mul, sub_self, mul_zero,
      sub_zero]
    ring
  have hsum := (HasFDerivAt.fun_sum (u := univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Ioi i) fun j _ => hterm i j).const_mul (1 / (K : ℝ) ^ 2)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [smul_apply, _root_.sum_apply, sub_apply, neg_apply, smul_eq_mul]
  have hpull : ∑ i, ∑ j ∈ Ioi i, -(2 * τ / (1 + τ) ^ 2) * (R i - R j) * (D i v - D j v) =
      -(2 * τ / (1 + τ) ^ 2) * ∑ i, ∑ j ∈ Ioi i, (R i - R j) * (D i v - D j v) := by
    simp_rw [mul_sum, mul_assoc]
  rw [hpull, sum_Ioi_sub_mul_sub R fun i => D i v]
  rcases eq_or_ne (K : ℝ) 0 with hK | hK
  · simp [hK]
  · field_simp
    rfl

end NormedSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Group-relative REINFORCE direction.** Let $x$ be a prompt, $y_i$ ($i$ in `Fin K`)
responses with rewards $r_i = r(x, y_i)$ and group mean $\bar r = \frac{1}{K} \sum_j r_j$, and
`π θ x y` a real function of a parameter $\theta$ in a real Hilbert space $E$, standing for the
policy $\pi_\theta(y \mid x)$. At a parameter $\theta_t$ the group-relative REINFORCE direction is

$$g = \frac{1}{K} \sum_i (r_i - \bar r)\,
  \nabla_\theta \log \pi_\theta(y_i \mid x)\big|_{\theta = \theta_t},$$

whose baseline is the group mean, the response's own reward included. Here $\nabla$ is
`gradient`, which is $0$ at a point where the function is not differentiable, $\log$ is
`Real.log`, with $\log 0 = 0$ and $\log(-a) = \log a$, and $\frac{1}{K} = 0$ when $K = 0$.

Source: C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding, *Group-Relative
REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths About GRPO and Its
Friends*, ICLR 2026, Section 1, equation (1a). -/
noncomputable def direction (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin K → Y)
    (θₜ : E) : E :=
  (1 / (K : ℝ)) • ∑ i, (r x (y i) - 1 / (K : ℝ) * ∑ j, r x (y j)) •
    ∇ (fun θ => Real.log (π θ x (y i))) θₜ

/-- **Group-relative REINFORCE is a gradient step on a pairwise consistency loss.** Let $x$ be
a prompt, $y_i$ ($i$ in `Fin K`) responses with rewards $r_i = r(x, y_i)$, `π θ x y` a real
function of a parameter $\theta$ in a real Hilbert space $E$ (such as $\mathbb{R}^d$), standing
for the policy $\pi_\theta(y \mid x)$, and $\theta_t$ a parameter at which each
$\theta \mapsto \log \pi_\theta(y_i \mid x)$ is differentiable. Then for every real $\tau$ the
pairwise consistency loss $\hat L$ (`consistencyLoss`) has a gradient at $\theta_t$, and

$$-\nabla_\theta \hat L(\theta_t) = \frac{2\tau}{(1+\tau)^2}\, g,$$

where $g$ is the group-relative REINFORCE direction at $\theta_t$ (`direction`). No assumption
is made on how the responses were sampled, and none of $K \ge 2$, $\tau > 0$ or
$\pi_{\theta_t}(y_i \mid x) > 0$ is needed: $\log$ is `Real.log`, and for $\tau = -1$ both sides
are $0$, a quotient by $0$ being $0$. The hypotheses concern the point $\theta_t$ alone, so a
policy defined on an open set containing $\theta_t$ can be extended outside it without changing
either side.

Source: C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding, *Group-Relative
REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths About GRPO and Its
Friends*, ICLR 2026, Section 1, equation (1a), and Section 2.2, equation (6) and Step 3, which
derives equation (7) for a regularization coefficient $\tau > 0$. -/
theorem hasGradientAt_consistencyLoss (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (τ : ℝ) (θₜ : E)
    (hπ : ∀ i, DifferentiableAt ℝ (fun θ => Real.log (π θ x (y i))) θₜ) :
    HasGradientAt (consistencyLoss π r x y τ θₜ)
      (-((2 * τ / (1 + τ) ^ 2) • direction π r x y θₜ)) θₜ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_consistencyLoss π r x y τ θₜ
    (fun i => fderiv ℝ (fun θ => Real.log (π θ x (y i))) θₜ)
    (fun i => (hπ i).hasFDerivAt)).congr_fderiv ?_
  simp only [direction, map_neg, map_smulₛₗ, map_sum, toDual_gradient, starRingEnd_apply,
    star_trivial]

-- `hasGradientAt_consistencyLoss` with `gradient`: `-∇ L̂(θₜ) = 2τ / (1 + τ)² • g`.
theorem neg_gradient_consistencyLoss (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (τ : ℝ) (θₜ : E)
    (hπ : ∀ i, DifferentiableAt ℝ (fun θ => Real.log (π θ x (y i))) θₜ) :
    -∇ (consistencyLoss π r x y τ θₜ) θₜ = (2 * τ / (1 + τ) ^ 2) • direction π r x y θₜ := by
  rw [(hasGradientAt_consistencyLoss π r x y τ θₜ hπ).gradient, neg_neg]

/-- **Group-relative REINFORCE as a consistency-loss gradient step.** For any group of `K`
responses to one prompt with `τ > 0` (Yao et al. assume `K ≥ 2` and positive policy values
`π θt x (ys i) > 0`; the identity for every `K : ℕ` without those extra hypotheses is derived
here), the negative gradient of the pairwise consistency loss
(`consistencyLoss`) equals `2 * τ / (1 + τ) ^ 2` times the group-relative REINFORCE
direction (`direction`), and this multiplier is strictly positive. The loss sums only
unordered pairs `i < j`, with normalization `1 / K ^ 2` and denominator `(1 + τ) ^ 2`.
The baseline includes each response's own reward. Responses may repeat; no sampling law
is assumed.

The parameter space is Euclidean. The policy function represents an extension from the
open parameter domain `U`; each sampled log-likelihood is differentiable at `θt` within
`U`. Rewards and reference log-probabilities remain fixed during differentiation.

Source: C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding,
*Group-Relative REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths
About GRPO and Its Friends*, ICLR 2026, Section 1, equation (1a), and Section 2.2,
equations (3)–(7). -/
theorem neg_gradient_pairwiseConsistencyLoss_eq
    {Prompt Response : Type*} {d K : ℕ}
    (r : Prompt → Response → ℝ)
    (π : EuclideanSpace ℝ (Fin d) → Prompt → Response → ℝ)
    (x : Prompt) (ys : Fin K → Response)
    (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U)
    (θt : EuclideanSpace ℝ (Fin d)) (hθt : θt ∈ U)
    (hlog : ∀ i : Fin K,
      DifferentiableWithinAt ℝ (fun θ => Real.log (π θ x (ys i))) U θt)
    (τ : ℝ) (hτ : 0 < τ) :
    -gradient (consistencyLoss π r x ys τ θt) θt =
        (2 * τ / (1 + τ) ^ 2) • direction π r x ys θt ∧
      0 < 2 * τ / (1 + τ) ^ 2 := by
  have hd : ∀ i : Fin K,
      DifferentiableAt ℝ (fun θ => Real.log (π θ x (ys i))) θt := fun i =>
    (hlog i).differentiableAt (hU.mem_nhds hθt)
  exact ⟨neg_gradient_consistencyLoss π r x ys τ θt hd, by positivity⟩

end Cslib.MachineLearning.GroupRelativeReinforce
