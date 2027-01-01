/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GroupRelativeReinforce
public import MathlibExt.Probability.ProbabilityMassFunction.ScoreFunction

/-!
# The leave-one-out baseline (RLOO)

Let $K \ge 2$ responses $y_1, \dots, y_K$ to a prompt $x$ be drawn independently from a policy
$\pi_\theta(\cdot \mid x)$, with rewards $r_i = r(x, y_i)$. REINFORCE with the leave-one-out
baseline (RLOO) moves $\theta$ along

$$g_{\mathrm{LOO}} = \frac{1}{K} \sum_{i=1}^{K} \Bigl(r_i - \frac{1}{K-1} \sum_{j \ne i} r_j\Bigr)
  \nabla_\theta \log \pi_\theta(y_i \mid x),$$

whose baseline for the response $y_i$ is the mean reward of the other responses. It is
$\frac{K}{K-1}$ times the group-relative REINFORCE direction, whose baseline is the mean of all $K$
rewards. Because the baseline of $y_i$ does not depend on $y_i$ and the score has mean zero,
$g_{\mathrm{LOO}}$ is an unbiased estimate of the gradient of the expected reward
$J(\theta) = \sum_y \pi_\theta(y \mid x)\, r(x, y)$, while the group-mean direction has
expectation $\frac{K-1}{K} \nabla_\theta J(\theta)$. These statements are derived here; the
references below are background credits for the leave-one-out baseline itself.

## Main definitions

* The leave-one-out REINFORCE direction.

## Main statements

* The leave-one-out direction is $\frac{K}{K-1}$ times the group-relative REINFORCE direction.
* The leave-one-out direction is unbiased for $\nabla_\theta J$, and the group-relative REINFORCE
  direction has expectation $\frac{K-1}{K} \nabla_\theta J$.

## Conventions

The gradient is Mathlib's, taken in a real Hilbert space of parameters; the logarithm is the
natural logarithm with $\log 0 = 0$, and a quotient by $0$ is $0$. The expectation over $K$
independent draws is the sum over all $(y_1, \dots, y_K) \in Y^K$ weighted by
$\prod_i \pi_\theta(y_i \mid x)$. Responses are indexed from $0$.

## References

* [W. Kool, H. van Hoof and M. Welling, *Buy 4 REINFORCE Samples, Get a Baseline for
  Free!*][kool2019buy] (not read; unverified)
* [A. Ahmadian, C. Cremer, M. Gallé, M. Fadaee, J. Kreutzer, O. Pietquin, A. Üstün and S. Hooker,
  *Back to Basics: Revisiting REINFORCE-Style Optimization for Learning from Human Feedback in
  LLMs*][ahmadian2024back] (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.LeaveOneOutBaseline

open Finset InnerProductSpace GroupRelativeReinforce
open scoped Gradient

variable {E X Y : Type*} {K : ℕ}

/-! ### The leave-one-out direction -/

section Direction

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Leave-one-out REINFORCE direction.** Let $x$ be a prompt, $y_1, \dots, y_K$ responses with
rewards $r_i = r(x, y_i)$, and $\pi_\theta(y \mid x)$ a real function of a parameter $\theta$ in a
real Hilbert space $E$, standing for a policy. At a parameter $\theta_t$ the leave-one-out
REINFORCE direction is

$$g_{\mathrm{LOO}} = \frac{1}{K} \sum_{i=1}^{K} \Bigl(r_i - \frac{1}{K-1} \sum_{j \ne i} r_j\Bigr)
  \nabla_\theta \log \pi_\theta(y_i \mid x)\big|_{\theta = \theta_t},$$

whose baseline for the response $y_i$ is the mean reward of the other $K - 1$ responses. Here
$\nabla$ is the gradient, taken to be $0$ at a point where the function is not differentiable,
$\log$ is the natural logarithm, with $\log 0 = 0$ and $\log(-a) = \log a$, and a quotient by $0$
is $0$, so the definition covers every $K$. In the formal statement the responses are indexed from
$0$.

The definition is stated here.

Source: Background for the leave-one-out baseline: [W. Kool, H. van Hoof and M. Welling, *Buy 4
REINFORCE Samples, Get a Baseline for Free!*][kool2019buy] (not read; unverified); [A. Ahmadian, C.
Cremer, M. Gallé, M. Fadaee, J. Kreutzer, O. Pietquin, A. Üstün and S. Hooker, *Back to Basics:
Revisiting REINFORCE-Style Optimization for Learning from Human Feedback in LLMs*][ahmadian2024back]
(not read; unverified), which take $K \ge 2$ responses drawn independently from the policy
(not read; unverified). -/
noncomputable def leaveOneOutDirection (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (θₜ : E) : E :=
  (1 / (K : ℝ)) • ∑ i, (r x (y i) - 1 / ((K : ℝ) - 1) * ∑ j ∈ univ.erase i, r x (y j)) •
    ∇ (fun θ => Real.log (π θ x (y i))) θₜ

-- The group-relative REINFORCE direction is `(K - 1) / K` times the leave-one-out direction, for
-- every `K`.
theorem direction_eq_smul_leaveOneOutDirection (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (θₜ : E) :
    direction π r x y θₜ = (((K : ℝ) - 1) / K) • leaveOneOutDirection π r x y θₜ := by
  unfold direction leaveOneOutDirection
  rw [smul_smul, smul_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, sum_erase_eq_sub (mem_univ i)]
  congr 1
  rcases eq_or_ne (K : ℝ) 1 with h1 | h1
  · -- `K = 1`: the only response is `i`, and both coefficients vanish.
    have hK : K = 1 := by exact_mod_cast h1
    subst hK
    have : ∑ j, r x (y j) = r x (y i) := by
      rw [Fintype.sum_unique]; exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
    rw [this, h1]
    ring
  · have hK1 : (K : ℝ) - 1 ≠ 0 := sub_ne_zero.2 h1
    rcases eq_or_ne (K : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
      ring

/-- **The leave-one-out direction rescales the group-relative REINFORCE direction.** Let $x$ be a
prompt, $y_1, \dots, y_K$ responses with rewards $r_i = r(x, y_i)$, $K \ge 2$, and
$\pi_\theta(y \mid x)$ a real function of a parameter $\theta$ in a real Hilbert space $E$,
standing for a policy. At every parameter $\theta_t$, the leave-one-out REINFORCE direction is
$\frac{K}{K-1}$ times the group-relative REINFORCE direction:

$$\frac{1}{K} \sum_{i=1}^{K} \Bigl(r_i - \frac{1}{K-1} \sum_{j \ne i} r_j\Bigr) \nabla_\theta
  \log \pi_\theta(y_i \mid x) = \frac{K}{K-1} \cdot \frac{1}{K} \sum_{i=1}^{K} (r_i - \bar r)\,
  \nabla_\theta \log \pi_\theta(y_i \mid x),$$

where $\bar r = \frac{1}{K} \sum_j r_j$ is the mean of all $K$ rewards and the gradients are taken
at $\theta_t$. Here $\nabla$ is the gradient, taken to be $0$ at a point where the function is not
differentiable, and $\log$ is the natural logarithm, with $\log 0 = 0$ and $\log(-a) = \log a$. No
assumption is made on how the responses were sampled. In the formal statement the responses are
indexed from $0$.

The identity is derived here from the definitions.

Source: Background for the leave-one-out baseline: [W. Kool, H. van Hoof and M. Welling, *Buy 4
REINFORCE Samples, Get a Baseline for Free!*][kool2019buy] (not read; unverified); [A. Ahmadian, C.
Cremer, M. Gallé, M. Fadaee, J. Kreutzer, O. Pietquin, A. Üstün and S. Hooker, *Back to Basics:
Revisiting REINFORCE-Style Optimization for Learning from Human Feedback in LLMs*][ahmadian2024back]
(not read; unverified). -/
theorem leaveOneOutDirection_eq_smul_direction (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X)
    (y : Fin K → Y) (θₜ : E) (hK : 2 ≤ K) :
    leaveOneOutDirection π r x y θₜ = ((K : ℝ) / ((K : ℝ) - 1)) • direction π r x y θₜ := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (K : ℝ) ≠ 0 := by linarith
  rw [direction_eq_smul_leaveOneOutDirection, smul_smul,
    show (K : ℝ) / ((K : ℝ) - 1) * (((K : ℝ) - 1) / K) = 1 by field_simp, one_smul]

end Direction

/-! ### Expectations under independent draws -/

section Product

variable [AddCommGroup E] [Module ℝ E] [Fintype Y]

-- A product of sums over the coordinates is a sum over `Y^K` of products, with weights `π k` for
-- the coordinate `k`.
private theorem sum_prod_mul_prod (π : Fin K → Y → ℝ) (g : Fin K → Y → ℝ) :
    ∑ y : Fin K → Y, (∏ k, π k (y k)) * ∏ k, g k (y k) = ∏ k, ∑ u, π k u * g k u := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun y _ => (prod_mul_distrib).symm

-- Under independent draws, the draw `k` with law `π k`, the expectation of a function of the draw
-- `i` is its expectation under `π i`.
theorem sum_prod_smul_apply_of_laws (π : Fin K → Y → ℝ) (hπ : ∀ k, ∑ z, π k z = 1) (F : Y → E)
    (i : Fin K) : ∑ y : Fin K → Y, (∏ k, π k (y k)) • F (y i) = ∑ z, π i z • F z := by
  classical
  have hw : ∀ z, ∑ y : Fin K → Y, (∏ k, π k (y k)) * (if y i = z then 1 else 0) = π i z := by
    intro z
    have := sum_prod_mul_prod π (fun k u => if k = i then (if u = z then 1 else 0) else 1)
    rw [prod_eq_single i (fun k _ hk => by simp [hk, hπ]) (by simp)] at this
    simpa [prod_ite_eq', mul_ite] using this
  calc ∑ y : Fin K → Y, (∏ k, π k (y k)) • F (y i)
      = ∑ y : Fin K → Y, ∑ z, ((∏ k, π k (y k)) * (if y i = z then 1 else 0)) • F z := by
        refine sum_congr rfl fun y _ => ?_
        simp [mul_ite, ite_smul]
    _ = ∑ z, π i z • F z := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_smul, hw]

-- Under independent draws with law `π`, the expectation of a function of the draw `i` is its
-- expectation under `π`.
theorem sum_prod_smul_apply (π : Y → ℝ) (hπ : ∑ z, π z = 1) (F : Y → E) (i : Fin K) :
    ∑ y : Fin K → Y, (∏ k, π (y k)) • F (y i) = ∑ z, π z • F z :=
  sum_prod_smul_apply_of_laws (fun _ => π) (fun _ => hπ) F i

-- Under independent draws, the draw `k` with law `π k`, the expectation of `a(y_j) F(y_i)` for two
-- different draws `j ≠ i` is the product of the expectations.
theorem sum_prod_smul_smul_apply_of_laws (π : Fin K → Y → ℝ) (hπ : ∀ k, ∑ z, π k z = 1)
    (a : Y → ℝ) (F : Y → E) {i j : Fin K} (hij : j ≠ i) :
    ∑ y : Fin K → Y, (∏ k, π k (y k)) • (a (y j) • F (y i)) =
      (∑ u, π j u * a u) • ∑ z, π i z • F z := by
  classical
  have hw : ∀ z, ∑ y : Fin K → Y, (∏ k, π k (y k)) * (a (y j) * if y i = z then 1 else 0) =
      π i z * ∑ u, π j u * a u := by
    intro z
    set g : Fin K → Y → ℝ :=
      fun k u => if k = i then (if u = z then 1 else 0) else if k = j then a u else 1 with hg
    have hprod : ∀ y : Fin K → Y, ∏ k, g k (y k) = a (y j) * if y i = z then 1 else 0 := by
      intro y
      rw [prod_eq_mul i j hij.symm (fun c _ hc => by simp [hg, hc.1, hc.2]) (by simp) (by simp)]
      simp [hg, hij, mul_comm]
    have hsum := sum_prod_mul_prod π g
    rw [prod_eq_mul i j hij.symm (fun c _ hc => by simp [hg, hc.1, hc.2, hπ]) (by simp)
      (by simp)] at hsum
    simp only [hprod] at hsum
    rw [hsum]
    simp [hg, hij]
  calc ∑ y : Fin K → Y, (∏ k, π k (y k)) • (a (y j) • F (y i))
      = ∑ y : Fin K → Y, ∑ z,
          ((∏ k, π k (y k)) * (a (y j) * if y i = z then 1 else 0)) • F z := by
        refine sum_congr rfl fun y _ => ?_
        simp [mul_ite, ite_smul, smul_smul]
    _ = (∑ u, π j u * a u) • ∑ z, π i z • F z := by
        rw [sum_comm, smul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [← sum_smul, hw, smul_smul, mul_comm]

-- Under independent draws with law `π`, the expectation of `a(y_j) F(y_i)` for two different
-- draws `j ≠ i` is the product of the expectations.
theorem sum_prod_smul_smul_apply (π : Y → ℝ) (hπ : ∑ z, π z = 1) (a : Y → ℝ) (F : Y → E)
    {i j : Fin K} (hij : j ≠ i) :
    ∑ y : Fin K → Y, (∏ k, π (y k)) • (a (y j) • F (y i)) =
      (∑ u, π u * a u) • ∑ z, π z • F z :=
  sum_prod_smul_smul_apply_of_laws (fun _ => π) (fun _ => hπ) a F hij

end Product

section Expectation

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype Y]

private theorem sum_toReal_eq_one (q : PMF Y) : ∑ y, (q y).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => q.apply_ne_top y, h, ENNReal.toReal_one]

/-- **Leave-one-out REINFORCE is unbiased, and group-relative REINFORCE has mean
$\frac{K-1}{K} \nabla J$.** Let $x$ be a prompt, $Y$ a finite type of responses, $E$ a real
Hilbert space and $\theta \mapsto \pi_\theta(\cdot \mid x)$ a family of probability mass functions
on $Y$ indexed by $E$, let $r(x, \cdot) : Y \to \mathbb{R}$ be a reward, $K \ge 2$, and $\theta_t$ a
parameter at which $\pi_{\theta_t}(y \mid x) > 0$ and $\theta \mapsto \pi_\theta(y \mid x)$ is
differentiable for every $y \in Y$. Let $J(\theta) = \sum_{y \in Y} \pi_\theta(y \mid x)\, r(x, y)$
be the expected reward, and for responses $y_1, \dots, y_K$ with rewards $r_i = r(x, y_i)$ let

$$g_{\mathrm{LOO}} = \frac{1}{K} \sum_{i=1}^{K} \Bigl(r_i - \frac{1}{K-1} \sum_{j \ne i} r_j\Bigr)
  \nabla_\theta \log \pi_\theta(y_i \mid x), \qquad
  g = \frac{1}{K} \sum_{i=1}^{K} \Bigl(r_i - \frac{1}{K} \sum_{j=1}^{K} r_j\Bigr)
  \nabla_\theta \log \pi_\theta(y_i \mid x),$$

the leave-one-out and group-relative REINFORCE directions, with the gradients taken at
$\theta_t$ and $\log$ the natural logarithm. When $y_1, \dots, y_K$ are drawn independently from
$\pi_{\theta_t}(\cdot \mid x)$,

$$\mathbb{E}[g_{\mathrm{LOO}}] = \nabla_\theta J(\theta_t), \qquad
  \mathbb{E}[g] = \frac{K-1}{K}\, \nabla_\theta J(\theta_t),$$

the expectation being the sum over all $(y_1, \dots, y_K) \in Y^K$ weighted by
$\prod_{i=1}^{K} \pi_{\theta_t}(y_i \mid x)$. In the formal statement the responses are indexed
from $0$.

Both statements are derived here from the definitions and from the score identities for a
differentiable family of probability mass functions.

Source: Background for the leave-one-out baseline: [W. Kool, H. van Hoof and M. Welling, *Buy 4
REINFORCE Samples, Get a Baseline for Free!*][kool2019buy] (not read; unverified); [A. Ahmadian, C.
Cremer, M. Gallé, M. Fadaee, J. Kreutzer, O. Pietquin, A. Üstün and S. Hooker, *Back to Basics:
Revisiting REINFORCE-Style Optimization for Learning from Human Feedback in LLMs*][ahmadian2024back]
(not read; unverified). -/
theorem expectation_leaveOneOutDirection (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) (θₜ : E)
    (hK : 2 ≤ K) (hpos : ∀ y, 0 < p θₜ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ => (p θ x y).toReal) θₜ) :
    ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) •
        leaveOneOutDirection (fun θ x y => (p θ x y).toReal) r x y θₜ =
      ∇ (fun θ => ∑ y, (p θ x y).toReal * r x y) θₜ ∧
    ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) •
        direction (fun θ x y => (p θ x y).toReal) r x y θₜ =
      (((K : ℝ) - 1) / K) • ∇ (fun θ => ∑ y, (p θ x y).toReal * r x y) θₜ := by
  have hK0 : (K : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hπ : ∑ z, (p θₜ x z).toReal = 1 := sum_toReal_eq_one (p θₜ x)
  have hscore := PMF.sum_toReal_smul_gradient_log_eq_zero (fun θ => p θ x) hpos hdiff
  have hgrad := PMF.gradient_sum_toReal_mul (fun θ => p θ x) (r x) hpos hdiff
  -- The expectation of each summand of the leave-one-out direction is `∇J`.
  have hi : ∀ i : Fin K, ∑ y : Fin K → Y, (∏ k, (p θₜ x (y k)).toReal) •
      ((r x (y i) - 1 / ((K : ℝ) - 1) * ∑ j ∈ univ.erase i, r x (y j)) •
        ∇ (fun θ => Real.log (p θ x (y i)).toReal) θₜ) =
      ∇ (fun θ => ∑ y, (p θ x y).toReal * r x y) θₜ := by
    intro i
    have hpt : ∀ y : Fin K → Y, (∏ k, (p θₜ x (y k)).toReal) •
        ((r x (y i) - 1 / ((K : ℝ) - 1) * ∑ j ∈ univ.erase i, r x (y j)) •
          ∇ (fun θ => Real.log (p θ x (y i)).toReal) θₜ) =
        (∏ k, (p θₜ x (y k)).toReal) •
          (r x (y i) • ∇ (fun θ => Real.log (p θ x (y i)).toReal) θₜ) -
        (1 / ((K : ℝ) - 1)) • ∑ j ∈ univ.erase i, (∏ k, (p θₜ x (y k)).toReal) •
          (r x (y j) • ∇ (fun θ => Real.log (p θ x (y i)).toReal) θₜ) := by
      intro y
      rw [sub_smul, smul_sub, mul_smul, sum_smul, smul_comm _ (1 / ((K : ℝ) - 1)), smul_sum]
    rw [sum_congr rfl fun y _ => hpt y, sum_sub_distrib, ← smul_sum, sum_comm]
    have h1 := sum_prod_smul_apply (fun z => (p θₜ x z).toReal) hπ
      (fun z => r x z • ∇ (fun θ => Real.log (p θ x z).toReal) θₜ) i
    have h2 : ∀ j ∈ univ.erase i, ∑ y : Fin K → Y, (∏ k, (p θₜ x (y k)).toReal) •
        (r x (y j) • ∇ (fun θ => Real.log (p θ x (y i)).toReal) θₜ) = 0 := by
      intro j hj
      have := sum_prod_smul_smul_apply (fun z => (p θₜ x z).toReal) hπ (r x)
        (fun z => ∇ (fun θ => Real.log (p θ x z).toReal) θₜ) (ne_of_mem_erase hj)
      rw [this, hscore, smul_zero]
    rw [h1, sum_congr rfl h2, sum_const_zero, smul_zero, sub_zero, hgrad]
    exact sum_congr rfl fun z _ => by rw [smul_smul]
  have hloo : ∑ y : Fin K → Y, (∏ i, (p θₜ x (y i)).toReal) •
      leaveOneOutDirection (fun θ x y => (p θ x y).toReal) r x y θₜ =
      ∇ (fun θ => ∑ y, (p θ x y).toReal * r x y) θₜ := by
    unfold leaveOneOutDirection
    simp_rw [smul_comm _ (1 / (K : ℝ)), smul_sum]
    rw [sum_comm]
    have h3 : ∀ i : Fin K, ∑ y : Fin K → Y, (1 / (K : ℝ)) • (∏ k, (p θₜ x (y k)).toReal) •
        ((r x (y i) - 1 / ((K : ℝ) - 1) * ∑ j ∈ univ.erase i, r x (y j)) •
          ∇ (fun θ => Real.log (p θ x (y i)).toReal) θₜ) =
        (1 / (K : ℝ)) • ∇ (fun θ => ∑ y, (p θ x y).toReal * r x y) θₜ := fun i => by
      rw [← smul_sum, hi]
    rw [sum_congr rfl fun i _ => h3 i, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, mul_inv_cancel₀ hK0, one_smul]
  refine ⟨hloo, ?_⟩
  simp_rw [direction_eq_smul_leaveOneOutDirection, smul_comm _ (((K : ℝ) - 1) / K)]
  rw [← smul_sum, hloo]

end Expectation

end Cslib.MachineLearning.LeaveOneOutBaseline
