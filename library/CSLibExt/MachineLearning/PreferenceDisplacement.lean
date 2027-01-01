/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Analysis.SpecialFunctions.Softplus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Where the probability goes when one preference pair is trained

Training on one preference pair with a positive step and $\beta > 0$ makes the odds of the preferred
answer over the rejected one strictly increase when their features differ, and leaves them equal to
$1$ otherwise. Where does the probability go when answers share features?

The answers form a finite nonempty set $Y$, each answer $y$ has a feature vector $\phi(y)$ in a real
Hilbert space $E$, and a parameter $\theta \in E$ gives the log-linear policy
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$,
the softmax of the inner products of the parameter with the features. For a preferred answer $w$, a
rejected answer $l$, a reference parameter $\vartheta$ and $\beta > 0$, the DPO loss of the pair is
trained by gradient descent with a constant step $\eta > 0$ from a start parameter $\theta_0$. Write
$\Delta = \phi(w) - \phi(l)$.

* `logLinear`: the log-linear policy $\pi_\theta$.
* `dpoLoss`: the DPO loss of one pair.
* `descent`: gradient descent with constant step $\eta$ on that loss.
* `hasGradientAt_dpoLoss`: the loss is
  $\log(1 + e^{-\beta \langle \theta - \vartheta, \Delta \rangle})$, and its gradient is a negative
  multiple of $\Delta$.
* `descent_eq_ray`: for $\eta > 0$ and $\beta > 0$, gradient descent stays on the ray
  $\theta_0 + c\,\Delta$, with a coefficient $c_k$ that starts at $0$, strictly increases and tends
  to $+\infty$.
* `tendsto_logLinear_ray`: along a ray $\theta_0 + c\,u$, as $c \to +\infty$, the policy tends to
  $\pi_{\theta_0}$ conditioned on the set of maximizers of $\langle u, \phi(y) \rangle$.
* `tendsto_logLinear_descent`: for $\eta > 0$ and $\beta > 0$, along gradient descent the policy
  tends to $\pi_{\theta_0}$ conditioned on the set $M$ of maximizers of
  $\langle \Delta, \phi(y) \rangle$, and the probability of $l$ tends to $0$ when
  $\phi(w) \ne \phi(l)$.
* `tendsto_logLinear_descent_tabular`: with orthonormal features, $w \ne l$, $\eta > 0$ and
  $\beta > 0$, the probability of $w$ tends to $1$.
* `exampleFeatures`, `exampleStart`: three answers in the plane and a start parameter.
* `displacement_example`: in that example, for every reference parameter, $\eta > 0$ and
  $\beta > 0$, the answer that is never compared takes all the mass, while the preferred answer has
  probability $2/7$ at the start and $1/3$ at the point $\theta_0 + (\log 2)\Delta$ of the ray.

**Reading.** With log-linear policies, training on one pair with $\eta > 0$ and $\beta > 0$ moves
all the probability to the answers $y$ most aligned with $\phi(w) - \phi(l)$, in proportion to their
start probabilities. The rejected answer tends to $0$ when $\phi(w) \ne \phi(l)$, and the preferred
answer tends to $0$ exactly when it is not a maximizer of
$\langle \phi(w) - \phi(l), \phi(y) \rangle$, which can happen when answers share features. With
orthonormal features and $w \ne l$ the preferred answer tends to $1$.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, Advances in Neural Information
  Processing Systems (NeurIPS), 2023.
* N. Razin, S. Malladi, A. Bhaskar, D. Chen, S. Arora and B. Hanin, *Unintentional Unalignment:
  Likelihood Displacement in Direct Preference Optimization*, International Conference on Learning
  Representations (ICLR), 2025.
* A. Pal, D. Karkhanis, S. Dooley, M. Roberts, S. Naidu and C. White, *Smaug: Fixing Failure Modes
  of Preference Optimisation with DPO-Positive*, arXiv:2402.13228, 2024.
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, Journal of Machine Learning Research 22
    (2021).
* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, American Mathematical
  Society, 2009.
-/

@[expose] public section

open Finset Filter Topology
open scoped InnerProductSpace

namespace Cslib.MachineLearning.PreferenceDisplacement

variable {Y E : Type*} [Fintype Y] [Nonempty Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Log-linear policy.** For a finite nonempty set $Y$, a real inner product space $E$, features
$\phi : Y \to E$ and a parameter $\theta \in E$, the law
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$
on $Y$, the softmax of the inner products of the parameter with the features.

Source: the log-linear policies of A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the
Theory of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, Journal of
Machine Learning Research 22 (2021), for one state; written here with an inner product space. -/
noncomputable def logLinear (φ : Y → E) (θ : E) (y : Y) : ℝ :=
  Real.softmax (fun z ↦ ⟪θ, φ z⟫_ℝ) y

/-- **The DPO loss of one preference pair.** For a finite nonempty set $Y$, a real inner product
space $E$, features $\phi : Y \to E$, $\beta \in \mathbb{R}$, a reference parameter $\vartheta$,
answers $w$ (preferred) and $l$ (rejected) and a parameter $\theta$, the number
$-\log \sigma(\beta (r_\theta(w) - r_\theta(l)))$ with
$r_\theta(y) = \log(\pi_\theta(y)/\pi_\vartheta(y))$, where $\pi_\theta$ is the log-linear policy
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$
and $\sigma(x) = 1/(1 + e^{-x})$.

Source: the loss of direct preference optimization of R. Rafailov, A. Sharma, E. Mitchell, C. D.
Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a
Reward Model*, Advances in Neural Information Processing Systems (NeurIPS), 2023, for one pair and
log-linear policies. -/
noncomputable def dpoLoss (β : ℝ) (φ : Y → E) (θref : E) (w l : Y) (θ : E) : ℝ :=
  -Real.log (Real.sigmoid (β * (Real.log (logLinear φ θ w / logLinear φ θref w) -
    Real.log (logLinear φ θ l / logLinear φ θref l))))

/-- **Gradient descent on the DPO loss of one pair.** For a finite nonempty set $Y$, a real Hilbert
space $E$, features $\phi : Y \to E$, a step $\eta$, $\beta \in \mathbb{R}$, a reference parameter
$\vartheta$, answers $w$ (preferred) and $l$ (rejected) and a start parameter $\theta_0$, the
sequence $\theta_0, \theta_1, \dots$ with $\theta_{k+1} = \theta_k - \eta \nabla L(\theta_k)$, where
$L$ is the DPO loss of the pair for log-linear policies,
$L(\theta) = -\log \sigma(\beta (r_\theta(w) - r_\theta(l)))$ with
$r_\theta(y) = \log(\pi_\theta(y)/\pi_\vartheta(y))$,
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$
and $\sigma(x) = 1/(1 + e^{-x})$, and $\nabla$ is the gradient in $E$.

Source: gradient descent with a constant step on the loss of R. Rafailov, A. Sharma, E. Mitchell, C.
D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a
Reward Model*, Advances in Neural Information Processing Systems (NeurIPS), 2023; written here for
one pair. -/
noncomputable def descent [CompleteSpace E] (η β : ℝ) (φ : Y → E) (θref : E) (w l : Y)
    (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | k + 1 => descent η β φ θref w l θ₀ k -
      η • gradient (dpoLoss β φ θref w l) (descent η β φ θref w l θ₀ k)

/-! ### The loss and its gradient -/

-- A log-linear policy gives every answer a positive probability.
private theorem logLinear_pos (φ : Y → E) (θ : E) (y : Y) : 0 < logLinear φ θ y :=
  Real.softmax_pos _ y

-- The log-probability of a log-linear policy.
private theorem log_logLinear (φ : Y → E) (θ : E) (y : Y) :
    Real.log (logLinear φ θ y) = ⟪θ, φ y⟫_ℝ - Real.logSumExp (fun z ↦ ⟪θ, φ z⟫_ℝ) :=
  Real.log_softmax _ y

-- The log-ratio of two log-linear policies at an answer.
private theorem log_logLinear_div (φ : Y → E) (θ θref : E) (y : Y) :
    Real.log (logLinear φ θ y / logLinear φ θref y) =
      ⟪θ, φ y⟫_ℝ - ⟪θref, φ y⟫_ℝ - (Real.logSumExp (fun z ↦ ⟪θ, φ z⟫_ℝ) -
        Real.logSumExp (fun z ↦ ⟪θref, φ z⟫_ℝ)) := by
  rw [Real.log_div (logLinear_pos φ θ y).ne' (logLinear_pos φ θref y).ne', log_logLinear,
    log_logLinear]
  ring

/-- **For log-linear policies, the DPO loss of one pair is
$\log(1 + e^{-\beta \langle \theta - \vartheta, \phi(w) - \phi(l) \rangle})$, and its gradient is
$-\beta \sigma(-\beta \langle \theta - \vartheta, \phi(w) - \phi(l) \rangle) (\phi(w) - \phi(l))$.**
Let $Y$ be a finite nonempty set, $E$ a real Hilbert space, $\phi : Y \to E$,
$\beta \in \mathbb{R}$, $\vartheta, \theta \in E$ and $w, l \in Y$. Let
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$,
$\sigma(x) = 1/(1 + e^{-x})$ and $L(\theta) = -\log \sigma(\beta (r_\theta(w) - r_\theta(l)))$ with
$r_\theta(y) = \log(\pi_\theta(y)/\pi_\vartheta(y))$. Then
$L(\theta) = \log(1 + e^{-\beta \langle \theta - \vartheta, \phi(w) - \phi(l) \rangle})$, and $L$
has at $\theta$ the gradient
$-\beta \sigma(-\beta \langle \theta - \vartheta, \phi(w) - \phi(l) \rangle) (\phi(w) - \phi(l))$.

Source: a case of the gradient of the DPO loss in R. Rafailov, A. Sharma, E. Mitchell, C. D.
Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a
Reward Model*, Advances in Neural Information Processing Systems (NeurIPS), 2023, for one pair and
log-linear policies. -/
theorem hasGradientAt_dpoLoss [CompleteSpace E] (β : ℝ) (φ : Y → E) (θref : E) (w l : Y) (θ : E) :
    dpoLoss β φ θref w l θ = Real.softplus (-(β * ⟪θ - θref, φ w - φ l⟫_ℝ)) ∧
    HasGradientAt (dpoLoss β φ θref w l)
      ((-(β * Real.sigmoid (-(β * ⟪θ - θref, φ w - φ l⟫_ℝ)))) • (φ w - φ l)) θ := by
  have hform : ∀ θ' : E, dpoLoss β φ θref w l θ' =
      Real.softplus (-(β * ⟪θ' - θref, φ w - φ l⟫_ℝ)) := by
    intro θ'
    rw [dpoLoss, log_logLinear_div, log_logLinear_div, Real.neg_log_sigmoid]
    congr 2
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  refine ⟨hform θ, ?_⟩
  have hfun : dpoLoss β φ θref w l = fun θ' ↦ Real.softplus (-(β * ⟪θ' - θref, φ w - φ l⟫_ℝ)) :=
    funext hform
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun θ' : E ↦ ⟪φ w - φ l, θ' - θref⟫_ℝ) (innerSL ℝ (φ w - φ l)) θ :=
    (innerSL ℝ (φ w - φ l)).hasFDerivAt.comp θ ((hasFDerivAt_id θ).sub_const θref)
  have h3 : HasFDerivAt (fun θ' : E ↦ -(β * ⟪φ w - φ l, θ' - θref⟫_ℝ))
      (-(β • innerSL ℝ (φ w - φ l))) θ := (h1.const_mul β).neg
  have h2 := (Real.hasDerivAt_softplus (-(β * ⟪φ w - φ l, θ - θref⟫_ℝ))).comp_hasFDerivAt θ h3
  have heq : (fun θ' : E ↦ Real.softplus (-(β * ⟪θ' - θref, φ w - φ l⟫_ℝ))) =
      Real.softplus ∘ fun θ' : E ↦ -(β * ⟪φ w - φ l, θ' - θref⟫_ℝ) := by
    funext θ'
    simp only [Function.comp_apply, real_inner_comm (φ w - φ l)]
  rw [heq]
  convert h2 using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply,
    Pi.neg_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left,
    real_inner_comm (φ w - φ l) (θ - θref)]
  ring

/-! ### Gradient descent moves along one ray -/

-- The coefficient of the ray after `k` steps, with `a = ⟪θ₀ - θref, Δ⟫` and `s = ‖Δ‖²`.
private noncomputable def rayCoeff (η β a s : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => rayCoeff η β a s k + η * (β * Real.sigmoid (-(β * (a + rayCoeff η β a s k * s))))

/-- **For $\eta > 0$ and $\beta > 0$, gradient descent with constant step $\eta$ on the DPO loss of
one pair, with log-linear policies, stays on the ray $\theta_0 + c (\phi(w) - \phi(l))$, with a
coefficient $c_k$ that starts at $0$, strictly increases and tends to $+\infty$.** Let $Y$ be a
finite nonempty set, $E$ a real Hilbert space, $\phi : Y \to E$, $\vartheta, \theta_0 \in E$,
$w, l \in Y$, and let $\theta_0, \theta_1, \dots$ be given by
$\theta_{k+1} = \theta_k - \eta \nabla L(\theta_k)$, where
$L(\theta) = -\log \sigma(\beta (r_\theta(w) - r_\theta(l)))$ with
$r_\theta(y) = \log(\pi_\theta(y)/\pi_\vartheta(y))$,
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$
and $\sigma(x) = 1/(1 + e^{-x})$. Then there are real numbers $c_0 = 0 < c_1 < c_2 < \dots$ with
$c_k \to +\infty$ and $\theta_k = \theta_0 + c_k (\phi(w) - \phi(l))$ for every $k$.

Source: in substance, the direction $\phi(w) - \phi(l)$ of the updates is in N. Razin, S. Malladi,
A. Bhaskar, D. Chen, S. Arora and B. Hanin, *Unintentional Unalignment: Likelihood Displacement in
Direct Preference Optimization*, International Conference on Learning Representations (ICLR), 2025.
Derived here: the statement for gradient descent with a constant step. -/
theorem descent_eq_ray [CompleteSpace E] {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (φ : Y → E)
    (θref : E) (w l : Y) (θ₀ : E) :
    ∃ c : ℕ → ℝ, c 0 = 0 ∧ StrictMono c ∧
      (∀ k, descent η β φ θref w l θ₀ k = θ₀ + c k • (φ w - φ l)) ∧ Tendsto c atTop atTop := by
  set Δ := φ w - φ l with hΔ
  set a := ⟪θ₀ - θref, Δ⟫_ℝ
  set s := ‖Δ‖ ^ 2
  set c := rayCoeff η β a s with hc
  have hstep : ∀ k, c (k + 1) = c k + η * (β * Real.sigmoid (-(β * (a + c k * s)))) :=
    fun k ↦ rfl
  have hinc : ∀ k, 0 < η * (β * Real.sigmoid (-(β * (a + c k * s)))) :=
    fun k ↦ mul_pos hη (mul_pos hβ (Real.sigmoid_pos _))
  have hmono : StrictMono c := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hstep]; linarith [hinc k]
  refine ⟨c, rfl, hmono, ?_, ?_⟩
  · intro k
    induction k with
    | zero => simp [descent, hc, rayCoeff]
    | succ k ih =>
      have hg := ((hasGradientAt_dpoLoss β φ θref w l
        (descent η β φ θref w l θ₀ k)).2).gradient
      change descent η β φ θref w l θ₀ k -
          η • gradient (dpoLoss β φ θref w l) (descent η β φ θref w l θ₀ k) = _
      rw [← hΔ] at hg
      rw [hg, ih, hstep]
      have hin : ⟪θ₀ + c k • Δ - θref, Δ⟫_ℝ = a + c k * s := by
        rw [show θ₀ + c k • Δ - θref = (θ₀ - θref) + c k • Δ by abel, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hin]
      module
  · refine tendsto_atTop_atTop_of_monotone hmono.monotone fun b ↦ ?_
    by_contra hcon
    push Not at hcon
    set δ := η * (β * Real.sigmoid (-(β * (a + b * s))))
    have hδ : 0 < δ := mul_pos hη (mul_pos hβ (Real.sigmoid_pos _))
    have hs : 0 ≤ s := sq_nonneg _
    have hlow : ∀ k, k * δ ≤ c k := by
      intro k
      induction k with
      | zero => simp [hc, rayCoeff]
      | succ k ih =>
        rw [hstep]
        have hle : δ ≤ η * (β * Real.sigmoid (-(β * (a + c k * s)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.sigmoid_strictMono.monotone ?_) hβ.le) hη.le
          have := (hcon k).le
          nlinarith [mul_nonneg (mul_nonneg hβ.le hs) (sub_nonneg.2 this)]
        push_cast
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (b / δ)
    have := hlow k
    have h2 : b < k * δ := by rwa [div_lt_iff₀ hδ] at hk
    linarith [hcon k]

/-! ### The limit of the policy along a ray -/

/-- **Along a ray $\theta_0 + c u$ of parameters of a log-linear policy, as $c \to +\infty$, the
probability of an answer $y$ tends to $\pi_{\theta_0}(y) / \pi_{\theta_0}(M)$ if $y$ is in the set
$M$ of maximizers of $\langle u, \phi(z) \rangle$ over $z \in Y$, and to $0$ otherwise.** Let $Y$ be
a finite nonempty set, $E$ a real inner product space, $\phi : Y \to E$, $\theta_0, u \in E$ and
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$.
Let $M$ be the set of $z \in Y$ with $\langle u, \phi(x) \rangle \le \langle u, \phi(z) \rangle$ for
every $x \in Y$, and $\pi_{\theta_0}(M) = \sum_{z \in M} \pi_{\theta_0}(z)$. Then for every
$y \in Y$, $\pi_{\theta_0 + c u}(y)$ tends, as $c \to +\infty$, to
$\pi_{\theta_0}(y) / \pi_{\theta_0}(M)$ if $y \in M$ and to $0$ if $y \notin M$.

Source: for $\theta_0 = 0$, where the start policy is uniform, the limit is the zero-temperature
limit of a Gibbs law, in which the law proportional to $\lambda^{f(y)}$ tends, as $\lambda \to
\infty$, to the uniform law on the maximizers of $f$; here $\lambda = e^c$ and $f(y) = \langle u,
\phi(y) \rangle$: D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, American
Mathematical Society, 2009, Section 3.2.1, Example 3.2. Derived here: the form with a start
parameter $\theta_0$, with the proof. -/
theorem tendsto_logLinear_ray (φ : Y → E) (θ₀ u : E) (y : Y) :
    Tendsto (fun c : ℝ ↦ logLinear φ (θ₀ + c • u) y) atTop
      (𝓝 (if ∀ z, ⟪u, φ z⟫_ℝ ≤ ⟪u, φ y⟫_ℝ then
        logLinear φ θ₀ y / ∑ z ∈ univ.filter (fun z ↦ ∀ x, ⟪u, φ x⟫_ℝ ≤ ⟪u, φ z⟫_ℝ),
          logLinear φ θ₀ z
        else 0)) := by
  set g : Y → ℝ := fun z ↦ ⟪u, φ z⟫_ℝ with hg
  set b : Y → ℝ := fun z ↦ ⟪θ₀, φ z⟫_ℝ with hb
  set G := univ.sup' univ_nonempty g with hG
  have hmax : ∀ z, (∀ x, g x ≤ g z) ↔ g z = G := fun z ↦
    ⟨fun h ↦ le_antisymm (le_sup' g (mem_univ z)) (sup'_le _ _ fun x _ ↦ h x),
      fun h x ↦ h ▸ le_sup' g (mem_univ x)⟩
  -- the policy along the ray, with the scores shifted by `c G`
  have hform : ∀ c : ℝ, logLinear φ (θ₀ + c • u) y =
      Real.exp (b y + c * (g y - G)) / ∑ z, Real.exp (b z + c * (g z - G)) := by
    intro c
    have h := Real.softmax_add_const (fun z ↦ b z + c * (g z - G)) (c * G) y
    simp only [show ∀ z, b z + c * (g z - G) + c * G = ⟪θ₀ + c • u, φ z⟫_ℝ from fun z ↦ by
      simp only [hb, hg, inner_add_left, real_inner_smul_left]; ring] at h
    rw [logLinear, h, Real.softmax]
  -- each weight converges
  have hlim : ∀ z, Tendsto (fun c : ℝ ↦ Real.exp (b z + c * (g z - G))) atTop
      (𝓝 (if g z = G then Real.exp (b z) else 0)) := by
    intro z
    by_cases hz : g z = G
    · rw [ite_eq_left hz]
      simp only [hz, sub_self, mul_zero, add_zero]
      exact tendsto_const_nhds
    · rw [ite_eq_right hz]
      have hneg : g z - G < 0 := sub_neg.2 (lt_of_le_of_ne (le_sup' g (mem_univ z)) hz)
      have h1 : Tendsto (fun c : ℝ ↦ c * (g z - G)) atTop atBot :=
        tendsto_id.atTop_mul_const_of_neg hneg
      exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (b z) h1)
  have hden : 0 < ∑ z, (if g z = G then Real.exp (b z) else 0) := by
    obtain ⟨z₀, -, hz₀⟩ := exists_mem_eq_sup' univ_nonempty g
    refine Finset.sum_pos' (fun z _ ↦ by split_ifs <;> positivity) ⟨z₀, mem_univ _, ?_⟩
    rw [ite_eq_left hz₀.symm]
    exact Real.exp_pos _
  have htend := (hlim y).div (tendsto_finsetSum univ fun z _ ↦ hlim z) hden.ne'
  refine (htend.congr fun c ↦ (hform c).symm).trans_eq ?_
  -- the value of the limit
  have hS : 0 < ∑ z, Real.exp (b z) := Finset.sum_pos (fun z _ ↦ Real.exp_pos _) univ_nonempty
  have hll : ∀ z, logLinear φ θ₀ z = Real.exp (b z) / ∑ x, Real.exp (b x) := fun z ↦ rfl
  have hfilter : univ.filter (fun z ↦ ∀ x, ⟪u, φ x⟫_ℝ ≤ ⟪u, φ z⟫_ℝ) = univ.filter (g · = G) := by
    ext z; simp only [mem_filter, mem_univ, true_and]; exact hmax z
  have hsumM : (∑ z, (if g z = G then Real.exp (b z) else 0)) =
      ∑ z ∈ univ.filter (g · = G), Real.exp (b z) := by
    rw [Finset.sum_filter]
  by_cases hy : ∀ z, ⟪u, φ z⟫_ℝ ≤ ⟪u, φ y⟫_ℝ
  · have hy' : g y = G := (hmax y).1 hy
    rw [ite_eq_left hy', ite_eq_left hy, hfilter, hsumM]
    congr 1
    rw [Finset.sum_congr rfl fun z _ ↦ hll z, ← Finset.sum_div, hll]
    have hM : 0 < ∑ z ∈ univ.filter (g · = G), Real.exp (b z) :=
      Finset.sum_pos (fun z _ ↦ Real.exp_pos _) ⟨y, by simp [hy']⟩
    field_simp
  · have hy' : ¬ g y = G := fun h ↦ hy ((hmax y).2 h)
    rw [ite_eq_right hy', ite_eq_right hy, zero_div]

/-! ### The limit along gradient descent -/

/-- **For $\eta > 0$ and $\beta > 0$, along gradient descent with constant step $\eta$ on the DPO
loss of one pair $(w, l)$, with log-linear policies, the probability of an answer $y$ tends to
$\pi_{\theta_0}(y) / \pi_{\theta_0}(M)$ if $y$ is in the set $M$ of maximizers of
$\langle \phi(w) - \phi(l), \phi(z) \rangle$ over $z \in Y$, and to $0$ otherwise; the probability
of $l$ tends to $0$ when $\phi(w) \ne \phi(l)$.** Let $Y$ be a finite nonempty set, $E$ a real
Hilbert space, $\phi : Y \to E$, $\vartheta, \theta_0 \in E$, $w, l \in Y$, and let
$\theta_0, \theta_1, \dots$ be given by $\theta_{k+1} = \theta_k - \eta \nabla L(\theta_k)$, where
$L(\theta) = -\log \sigma(\beta (r_\theta(w) - r_\theta(l)))$ with
$r_\theta(y) = \log(\pi_\theta(y)/\pi_\vartheta(y))$,
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$
and $\sigma(x) = 1/(1 + e^{-x})$. Let $M$ be the set of $z \in Y$ with
$\langle \phi(w) - \phi(l), \phi(x) \rangle \le \langle \phi(w) - \phi(l), \phi(z) \rangle$ for
every $x \in Y$, and $\pi_{\theta_0}(M) = \sum_{z \in M} \pi_{\theta_0}(z)$. Then

1. for every $y \in Y$, $\pi_{\theta_k}(y)$ tends to $\pi_{\theta_0}(y) / \pi_{\theta_0}(M)$ if
   $y \in M$ and to $0$ if $y \notin M$;
2. if $\phi(w) \ne \phi(l)$, then $\pi_{\theta_k}(l)$ tends to $0$.

Source: in substance, the direction $\phi(w) - \phi(l)$ and the move of the probability to the
answers aligned with it are in N. Razin, S. Malladi, A. Bhaskar, D. Chen, S. Arora and B. Hanin,
*Unintentional Unalignment: Likelihood Displacement in Direct Preference Optimization*,
International Conference on Learning Representations (ICLR), 2025, and the fall of the probability
of the preferred answer is in A. Pal, D. Karkhanis, S. Dooley, M. Roberts, S. Naidu and C. White,
*Smaug: Fixing Failure Modes of Preference Optimisation with DPO-Positive*, arXiv:2402.13228, 2024.
Derived here: the limit law along gradient descent. -/
theorem tendsto_logLinear_descent [CompleteSpace E] {η β : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (φ : Y → E) (θref : E) (w l : Y) (θ₀ : E) (y : Y) :
    Tendsto (fun k ↦ logLinear φ (descent η β φ θref w l θ₀ k) y) atTop
      (𝓝 (if ∀ z, ⟪φ w - φ l, φ z⟫_ℝ ≤ ⟪φ w - φ l, φ y⟫_ℝ then
        logLinear φ θ₀ y / ∑ z ∈ univ.filter (fun z ↦ ∀ x, ⟪φ w - φ l, φ x⟫_ℝ ≤
          ⟪φ w - φ l, φ z⟫_ℝ), logLinear φ θ₀ z
        else 0)) ∧
    (φ w ≠ φ l → Tendsto (fun k ↦ logLinear φ (descent η β φ θref w l θ₀ k) l) atTop (𝓝 0)) := by
  obtain ⟨c, -, -, hdesc, hc⟩ := descent_eq_ray hη hβ φ θref w l θ₀
  have key : ∀ y, Tendsto (fun k ↦ logLinear φ (descent η β φ θref w l θ₀ k) y) atTop
      (𝓝 (if ∀ z, ⟪φ w - φ l, φ z⟫_ℝ ≤ ⟪φ w - φ l, φ y⟫_ℝ then
        logLinear φ θ₀ y / ∑ z ∈ univ.filter (fun z ↦ ∀ x, ⟪φ w - φ l, φ x⟫_ℝ ≤
          ⟪φ w - φ l, φ z⟫_ℝ), logLinear φ θ₀ z
        else 0)) := fun y ↦ by
    simpa only [hdesc, Function.comp_def] using (tendsto_logLinear_ray φ θ₀ (φ w - φ l) y).comp hc
  refine ⟨key y, fun hwl ↦ ?_⟩
  have hnot : ¬ ∀ z, ⟪φ w - φ l, φ z⟫_ℝ ≤ ⟪φ w - φ l, φ l⟫_ℝ := fun h ↦ by
    have h1 := h w
    have h2 : 0 < ⟪φ w - φ l, φ w - φ l⟫_ℝ := real_inner_self_pos.2 (sub_ne_zero.2 hwl)
    rw [inner_sub_right] at h2
    linarith
  simpa only [ite_eq_right hnot] using key l

/-- **With orthonormal features, $w \ne l$, $\eta > 0$ and $\beta > 0$, along gradient descent with
constant step $\eta$ on the DPO loss of the pair $(w, l)$, with log-linear policies, the probability
of the preferred answer $w$ tends to $1$.** Let $Y$ be a finite nonempty set, $E$ a real Hilbert
space, $\phi : Y \to E$ with $\langle \phi(y), \phi(z) \rangle = 1$ if $y = z$ and $0$ otherwise,
$\vartheta, \theta_0 \in E$, $w \ne l$ in $Y$, and let $\theta_0, \theta_1, \dots$ be given by
$\theta_{k+1} = \theta_k - \eta \nabla L(\theta_k)$, where
$L(\theta) = -\log \sigma(\beta (r_\theta(w) - r_\theta(l)))$ with
$r_\theta(y) = \log(\pi_\theta(y)/\pi_\vartheta(y))$,
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$
and $\sigma(x) = 1/(1 + e^{-x})$. Then $\pi_{\theta_k}(w) \to 1$.

Source: derived here. -/
theorem tendsto_logLinear_descent_tabular [CompleteSpace E] {η β : ℝ} (hη : 0 < η)
    (hβ : 0 < β) (φ : Y → E) (θref : E) {w l : Y} (hwl : w ≠ l) (θ₀ : E)
    (horth : Orthonormal ℝ φ) :
    Tendsto (fun k ↦ logLinear φ (descent η β φ θref w l θ₀ k) w) atTop (𝓝 1) := by
  classical
  have horth' := orthonormal_iff_ite.1 horth
  have hg : ∀ z, ⟪φ w - φ l, φ z⟫_ℝ = (if w = z then 1 else 0) - (if l = z then 1 else 0) :=
    fun z ↦ by rw [inner_sub_left, horth', horth']
  have hmax : ∀ z, ⟪φ w - φ l, φ z⟫_ℝ ≤ ⟪φ w - φ l, φ w⟫_ℝ := fun z ↦ by
    rw [hg, hg, ite_eq_left rfl, ite_eq_right hwl.symm]
    split_ifs <;> norm_num
  have hfilter : univ.filter (fun z ↦ ∀ x, ⟪φ w - φ l, φ x⟫_ℝ ≤ ⟪φ w - φ l, φ z⟫_ℝ) = {w} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hmax⟩
    by_contra hz
    have := h w
    rw [hg, hg, ite_eq_left rfl, ite_eq_right hwl.symm, ite_eq_right (Ne.symm hz)] at this
    split_ifs at this <;> norm_num at this
  have h := (tendsto_logLinear_descent hη hβ φ θref w l θ₀ w).1
  rwa [ite_eq_left hmax, hfilter, Finset.sum_singleton, div_self (logLinear_pos φ θ₀ w).ne'] at h

/-! ### An answer that is never compared takes all the mass -/

/-- **Features of three answers in the plane.** The answers $0$, $1$ and $2$ have the features
$(1, 0)$, $(1, 1)$ and $(0, -1)$ in $\mathbb{R}^2$ with its usual inner product.

Source: introduced here as an example. -/
noncomputable def exampleFeatures : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[1, 1], !₂[0, -1]]

/-- **A start parameter in the plane.** The point $(0, \log 2)$ of $\mathbb{R}^2$.

Source: introduced here as an example. -/
noncomputable def exampleStart : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.log 2]

-- The inner product in the plane.
private theorem inner_two (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪!₂[a, b], v⟫_ℝ = a * v 0 + b * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

-- The difference of the features of the compared answers.
private theorem exampleFeatures_sub : exampleFeatures 0 - exampleFeatures 1 = !₂[0, -1] := by
  ext i
  fin_cases i <;> simp [exampleFeatures]

-- The scores of the three answers in the direction of the difference.
private theorem inner_exampleFeatures (z : Fin 3) :
    ⟪exampleFeatures 0 - exampleFeatures 1, exampleFeatures z⟫_ℝ = ![0, -1, 1] z := by
  rw [exampleFeatures_sub, inner_two]
  fin_cases z <;> simp [exampleFeatures]

-- A log-linear policy on the three answers.
private theorem logLinear_example (θ : EuclideanSpace ℝ (Fin 2)) (y : Fin 3) :
    logLinear exampleFeatures θ y = Real.exp (⟪θ, exampleFeatures y⟫_ℝ) /
      (Real.exp ⟪θ, exampleFeatures 0⟫_ℝ + Real.exp ⟪θ, exampleFeatures 1⟫_ℝ +
        Real.exp ⟪θ, exampleFeatures 2⟫_ℝ) := by
  rw [logLinear, Real.softmax, Fin.sum_univ_three]

/-- **With features $(1, 0)$, $(1, 1)$, $(0, -1)$ of three answers and start parameter
$(0, \log 2)$, for every reference parameter, $\eta > 0$ and $\beta > 0$, gradient descent with
constant step $\eta$ on the DPO loss of the pair (answer $0$ preferred to answer $1$), with
log-linear policies, sends the probability of answer $2$, which is never compared, to $1$ and those
of answers $0$ and $1$ to $0$, while the start law is $(2/7, 4/7, 1/7)$ and answer $0$ has
probability $1/3$ at the point $\theta_0 + (\log 2)(\phi(0) - \phi(1))$ of the ray.** Let
$\phi(0) = (1, 0)$, $\phi(1) = (1, 1)$ and $\phi(2) = (0, -1)$ in $\mathbb{R}^2$,
$\theta_0 = (0, \log 2)$, $\vartheta \in \mathbb{R}^2$, and
$\pi_\theta(y) = e^{\langle \theta, \phi(y) \rangle} / \sum_z e^{\langle \theta, \phi(z) \rangle}$.
Let $\theta_0, \theta_1, \dots$ be given by $\theta_{k+1} = \theta_k - \eta \nabla L(\theta_k)$,
where $L(\theta) = -\log \sigma(\beta (r_\theta(0) - r_\theta(1)))$ with
$r_\theta(y) = \log(\pi_\theta(y)/\pi_\vartheta(y))$ and $\sigma(x) = 1/(1 + e^{-x})$. Then

1. $\pi_{\theta_0} = (2/7, 4/7, 1/7)$;
2. $\pi_{\theta_0 + (\log 2)(\phi(0) - \phi(1))}(0) = 1/3$;
3. $\pi_{\theta_k}(0) \to 0$, $\pi_{\theta_k}(1) \to 0$ and $\pi_{\theta_k}(2) \to 1$.

Source: derived here, with its proof. -/
theorem displacement_example {η β : ℝ} (hη : 0 < η) (hβ : 0 < β)
    (θref : EuclideanSpace ℝ (Fin 2)) :
    logLinear exampleFeatures exampleStart 0 = 2 / 7 ∧
    logLinear exampleFeatures exampleStart 1 = 4 / 7 ∧
    logLinear exampleFeatures exampleStart 2 = 1 / 7 ∧
    logLinear exampleFeatures
      (exampleStart + Real.log 2 • (exampleFeatures 0 - exampleFeatures 1)) 0 = 1 / 3 ∧
    Tendsto (fun k ↦ logLinear exampleFeatures
      (descent η β exampleFeatures θref 0 1 exampleStart k) 0) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ logLinear exampleFeatures
      (descent η β exampleFeatures θref 0 1 exampleStart k) 1) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ logLinear exampleFeatures
      (descent η β exampleFeatures θref 0 1 exampleStart k) 2) atTop (𝓝 1) := by
  have hl2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have hl2' : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, hl2]; norm_num
  have hstart : ∀ y, ⟪exampleStart, exampleFeatures y⟫_ℝ = ![0, Real.log 2, -Real.log 2] y := by
    intro y
    rw [exampleStart, inner_two]
    fin_cases y <;> simp [exampleFeatures]
  have he0 : Real.exp (![0, Real.log 2, -Real.log 2] 0) = 1 := by simp
  have he1 : Real.exp (![0, Real.log 2, -Real.log 2] 1) = 2 := by simp [hl2]
  have he2 : Real.exp (![0, Real.log 2, -Real.log 2] 2) = 1 / 2 := by
    rw [← hl2']; rfl
  have hmid : exampleStart + Real.log 2 • (exampleFeatures 0 - exampleFeatures 1) = !₂[0, 0] := by
    rw [exampleFeatures_sub]
    ext i
    fin_cases i <;> simp [exampleStart]
  have hne : exampleFeatures 0 ≠ exampleFeatures 1 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [exampleFeatures] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [logLinear_example]
    simp only [hstart, he0, he1, he2]
    norm_num
  · rw [logLinear_example]
    simp only [hstart, he0, he1, he2]
    norm_num
  · rw [logLinear_example]
    simp only [hstart, he0, he1, he2]
    norm_num
  · rw [hmid, logLinear_example, inner_two, inner_two, inner_two]
    norm_num
  · have h := (tendsto_logLinear_descent hη hβ exampleFeatures θref 0 1 exampleStart 0).1
    have hn : ¬ ∀ z, ⟪exampleFeatures 0 - exampleFeatures 1, exampleFeatures z⟫_ℝ ≤
        ⟪exampleFeatures 0 - exampleFeatures 1, exampleFeatures 0⟫_ℝ := fun hz ↦ by
      have := hz 2
      rw [inner_exampleFeatures, inner_exampleFeatures] at this
      norm_num at this
    rwa [ite_eq_right hn] at h
  · exact (tendsto_logLinear_descent hη hβ exampleFeatures θref 0 1 exampleStart 1).2 hne
  · have h := (tendsto_logLinear_descent hη hβ exampleFeatures θref 0 1 exampleStart 2).1
    have hy : ∀ z, ⟪exampleFeatures 0 - exampleFeatures 1, exampleFeatures z⟫_ℝ ≤
        ⟪exampleFeatures 0 - exampleFeatures 1, exampleFeatures 2⟫_ℝ := fun z ↦ by
      rw [inner_exampleFeatures, inner_exampleFeatures]
      fin_cases z <;> norm_num
    rw [ite_eq_left hy] at h
    convert h using 2
    rw [Finset.sum_eq_single_of_mem 2 (by simpa using hy) (fun b hb hb2 ↦ ?_),
      div_self (logLinear_pos exampleFeatures exampleStart 2).ne']
    exfalso
    simp only [mem_filter, mem_univ, true_and] at hb
    have := hb 2
    rw [inner_exampleFeatures, inner_exampleFeatures] at this
    fin_cases b <;> first | exact absurd rfl hb2 | norm_num at this

end Cslib.MachineLearning.PreferenceDisplacement
