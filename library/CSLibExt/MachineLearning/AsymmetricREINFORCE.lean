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
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymmetric REINFORCE

Let `Y` be a finite type of responses, `r : Y → ℝ` a reward, `μ` a behavior policy (a probability
vector `Convexity.StdSimplex ℝ Y`) and `V` a real baseline. Asymmetric REINFORCE (AsymRE) is
REINFORCE with the baseline `V` applied to samples drawn from `μ`, with no importance-sampling
correction.

## Main definitions

* `expectedReward r π`: the expected reward `V^π = ∑ y, π(y) r(y)` of a policy `π`.
* `objective μ r V π`: the expected objective `J(π) = ∑ y, μ(y) log π(y) (r(y) - V)` of a policy
  `π` positive on `Y`.
* `PositivePolicyFamily Y d`: policies `π_θ` with parameters `θ` in an open subset of `ℝ^d`
  (`EuclideanSpace ℝ (Fin d)`), positive on `Y`, with `θ ↦ log π_θ(y)` differentiable.
* `direction μ r V p θ`: the expected AsymRE direction
  `∑ y, μ(y) (r(y) - V) ∇_θ log π_θ(y)` at a parameter `θ` of the family `p`.
* `threshold μ r V hV`: for `V < V^μ`, the unique real `τ_{μ,V}` with
  `∑ y, (μ(y)(r(y) - V) - τ_{μ,V})⁺ = V^μ - V` (`existsUnique_threshold`).
* `limitPolicy μ r V hV`: the policy `T_V μ`, with weights
  `(μ(y)(r(y) - V) - τ_{μ,V})⁺ / (V^μ - V)`.

## Main statements

* `hasGradientAt_objective`: the direction is the gradient at `θ` of `θ' ↦ J(π_θ')`.
* `existsUnique_threshold`: the threshold exists and is unique.

## Conventions

The gradient `∇` is Mathlib's `gradient` in the Euclidean space `EuclideanSpace ℝ (Fin d)`. The
function `x ↦ x⁺` is `max x 0`.

## References

* C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric REINFORCE for
  off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural
  Information Processing Systems 38 (NeurIPS 2025), Sections 3 and 4.
-/

@[expose] public section

namespace Cslib.MachineLearning.AsymmetricREINFORCE

open Convexity Finset
open scoped Gradient

variable {Y : Type*} [Fintype Y]

/-! ### Expected reward, objective and direction -/

-- The expected reward `V^π = ∑ y, π(y) r(y)` of a policy `π`.
noncomputable def expectedReward (r : Y → ℝ) (π : StdSimplex ℝ Y) : ℝ :=
  ∑ y, π.weights y * r y

/-- **Expected objective of asymmetric REINFORCE.** Let $Y$ be a finite set, let
$r : Y \to \mathbb{R}$ be a reward, let the behavior policy $\mu$ be a probability distribution on
$Y$ and let $V \in \mathbb{R}$ be a baseline. For a policy $\pi$ with $\pi(y) > 0$ for every
$y \in Y$, the expected objective of asymmetric REINFORCE is
$J(\pi) = \mathbb{E}_{y \sim \mu}[\log \pi(y) (r(y) - V)]$.

The expectation is the finite sum $\sum_{y} \mu(y) (\log \pi(y) (r(y) - V))$. A policy positive on
$Y$ is an element of the subtype `{π : StdSimplex ℝ Y // ∀ y, 0 < π.weights y}`, where the logarithm
is defined. The source's Definition 4.1 takes no finite set; its tabular analysis (Theorem 4.2)
takes a finite set $Y$.

Source: C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric
REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*,
NeurIPS 2025, Definition 4.1, equation (1) (p. 4). -/
noncomputable def objective (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (π : {π : StdSimplex ℝ Y // ∀ y, 0 < π.weights y}) : ℝ :=
  ∑ y, μ.weights y * (Real.log (π.1.weights y) * (r y - V))

/-- **Positive differentiable family of policies.** Let $Y$ be a response set and $d$ a natural
number. The family consists of an open set $U \subseteq \mathbb{R}^d$ and a finitely supported
probability distribution $\pi_\theta$ on $Y$ for every $\theta \in \mathbb{R}^d$. For every
$\theta \in U$ and $y \in Y$, $\pi_\theta(y) > 0$ and $\theta' \mapsto \log \pi_{\theta'}(y)$ is
differentiable at $\theta$.

Source: C. Arnal et al., *Asymmetric REINFORCE*, NeurIPS 2025, Definition 4.1 (p. 4), which takes a
trainable policy $\pi$ and the gradient $\nabla \log \pi(y)$. The open set of parameters in
$\mathbb{R}^d$, the positivity of $\pi_\theta$ and the differentiability of
$\theta \mapsto \log \pi_\theta(y)$ are added, so that the gradient is defined. -/
structure PositivePolicyFamily (Y : Type*) (d : ℕ) where
  /-- The open set of parameters. -/
  domain : Set (EuclideanSpace ℝ (Fin d))
  isOpen_domain : IsOpen domain
  /-- The policy `π_θ` of a parameter `θ`. -/
  policy : EuclideanSpace ℝ (Fin d) → StdSimplex ℝ Y
  pos : ∀ θ ∈ domain, ∀ y, 0 < (policy θ).weights y
  differentiableAt_log : ∀ θ ∈ domain, ∀ y,
    DifferentiableAt ℝ (fun θ' => Real.log ((policy θ').weights y)) θ

variable {d : ℕ}

/-- **Expected asymmetric REINFORCE.** Let `Y` be a finite set, let $r : Y \to \mathbb{R}$ be a
reward, let the behavior policy `μ` be a probability distribution on `Y` and let $V \in \mathbb{R}$
be a baseline. For a policy $\pi_\theta$ with parameters `θ` in an open subset of $\mathbb{R}^d$,
with $\pi_\theta(y) > 0$ and $\theta \mapsto \log \pi_\theta(y)$ differentiable for every $y \in Y$,
the expected asymmetric REINFORCE direction at `θ` is
$\mathbb{E}_{y \sim \mu}[\nabla_\theta \log \pi_\theta(y) (r(y) - V)]
= \sum_{y \in Y} \mu(y) (r(y) - V) \nabla_\theta \log \pi_\theta(y)$.

The family $\pi_\theta$ is a `PositivePolicyFamily Y d` and the parameter `θ` a point of its open
domain, where the gradient is defined. See `objective` for the expected objective and
`hasGradientAt_objective` for its gradient on this domain. The source's Definition 4.1 takes no
finite set; its tabular analysis (Theorem 4.2) takes a finite set `Y`.

Source: C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric
REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*,
NeurIPS 2025, Definition 4.1 and equation (1) (p. 4). -/
noncomputable def direction (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (p : PositivePolicyFamily Y d) (θ : p.domain) : EuclideanSpace ℝ (Fin d) :=
  ∑ y, (μ.weights y * (r y - V)) • ∇ (fun θ' => Real.log ((p.policy θ').weights y)) θ

-- The objective of the policy of a parameter in the domain.
theorem objective_policy (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (p : PositivePolicyFamily Y d) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ p.domain) :
    objective μ r V ⟨p.policy θ, p.pos θ hθ⟩ =
      ∑ y, μ.weights y * (Real.log ((p.policy θ).weights y) * (r y - V)) :=
  rfl

/-- **The expected AsymRE direction is the gradient of the expected objective.** Let `Y` be a finite
set, let $r : Y \to \mathbb{R}$ be a reward, let the behavior policy `μ` be a probability
distribution on `Y`, let $V \in \mathbb{R}$ be a baseline, and let $\pi_\theta$ be a family of
policies with parameters `θ` in an open subset of $\mathbb{R}^d$, with $\pi_\theta(y) > 0$ and
$\theta \mapsto \log \pi_\theta(y)$ differentiable for every $y \in Y$. At every parameter `θ`, the
expected AsymRE direction $\sum_{y \in Y} \mu(y) (r(y) - V) \nabla_\theta \log \pi_\theta(y)$ is the
gradient at `θ` of $\theta' \mapsto \sum_{y \in Y} \mu(y) \log \pi_{\theta'}(y) (r(y) - V)$.

The family is a `PositivePolicyFamily Y d`, and `objective_policy` identifies the sum with
`objective` on the open set.

Source: C. Arnal et al., *Asymmetric REINFORCE*, NeurIPS 2025, Definition 4.1 (p. 4): "This
corresponds to a stochastic gradient ascent on the expected objective". -/
theorem hasGradientAt_objective (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (p : PositivePolicyFamily Y d) (θ : p.domain) :
    HasGradientAt
      (fun θ' => ∑ y, μ.weights y * (Real.log ((p.policy θ').weights y) * (r y - V)))
      (direction μ r V p θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ y ∈ (univ : Finset Y),
      HasFDerivAt (fun θ' => μ.weights y * (Real.log ((p.policy θ').weights y) * (r y - V)))
        ((μ.weights y * (r y - V)) •
          fderiv ℝ (fun θ' => Real.log ((p.policy θ').weights y)) θ) θ := by
    intro y _
    have h := ((p.differentiableAt_log θ θ.2 y).hasFDerivAt).const_mul (μ.weights y * (r y - V))
    convert h using 1
    funext θ'
    ring
  convert HasFDerivAt.sum hterm using 1
  · funext θ'
    simp
  · simp only [direction, map_sum, map_smulₛₗ, starRingEnd_apply, star_trivial, gradient,
      LinearIsometryEquiv.apply_symm_apply]

/-! ### The limit-policy operator -/

-- The weights `μ(y)(r(y) - V)` sum to `V^μ - V`.
theorem sum_weight_mul_sub (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ) :
    ∑ y, μ.weights y * (r y - V) = expectedReward r μ - V := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, StdSimplex.total_of_fintype, one_mul,
    expectedReward]

/-- **The threshold of the limit-policy operator.** Let `Y` be a finite set, let
$r : Y \to \mathbb{R}$ be a reward, let `μ` be a probability distribution on `Y` and let `V` be a
real number with $V < V^\mu = \mathbb{E}_{y \sim \mu}[r(y)]$. Then there is exactly one real number
`τ` with $\sum_{y \in Y} (\mu(y)(r(y) - V) - \tau)^+ = V^\mu - V$, where $x^+ = \max(x, 0)$.

Theorem 4.2 assumes that `μ` has full support on `Y`. The threshold characterization proved here
also allows zero weights.

Source: C. Arnal et al., *Asymmetric REINFORCE*, NeurIPS 2025, Theorem 4.2 (p. 5), where
$\tau_{\mu,V}$ "is uniquely characterized by the constraint"; their proof shows it (Appendix A.1,
p. 19). -/
theorem existsUnique_threshold (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) :
    ∃! τ : ℝ, ∑ y, max (μ.weights y * (r y - V) - τ) 0 = expectedReward r μ - V := by
  set a : Y → ℝ := fun y => μ.weights y * (r y - V) with ha
  set G : ℝ → ℝ := fun τ => ∑ y, max (a y - τ) 0 with hG
  have hb : 0 < expectedReward r μ - V := sub_pos.2 hV
  have hsum : ∑ y, a y = expectedReward r μ - V := sum_weight_mul_sub μ r V
  have hex : ∃ τ, G τ = expectedReward r μ - V := by
    -- Existence, by the intermediate value theorem on `[0, M]`, `M = ∑ y, |a y|`.
    set M : ℝ := ∑ y, |a y|
    have hM : 0 ≤ M := sum_nonneg fun y _ => abs_nonneg _
    have hcont : Continuous G := by
      simp only [hG]
      fun_prop
    have hG0 : expectedReward r μ - V ≤ G 0 := by
      rw [← hsum]
      exact sum_le_sum fun y _ => by simp
    have hGM : G M = 0 := by
      refine sum_eq_zero fun y _ => max_eq_right ?_
      have : a y ≤ M := (le_abs_self _).trans
        (single_le_sum (f := fun y => |a y|) (fun y _ => abs_nonneg _) (mem_univ y))
      linarith
    obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc' hM hcont.continuousOn
      ⟨hGM ▸ hb.le, hG0⟩
    exact ⟨τ, hτ⟩
  have huniq : ∀ τ₁ τ₂, G τ₁ = expectedReward r μ - V → G τ₂ = expectedReward r μ - V →
      τ₁ = τ₂ := by
    -- Uniqueness: `G` decreases strictly where it is positive.
    have key : ∀ τ₁ τ₂, τ₁ < τ₂ → 0 < G τ₂ → G τ₂ < G τ₁ := by
      intro τ₁ τ₂ h12 hpos
      obtain ⟨y₀, -, hy₀⟩ : ∃ y ∈ (univ : Finset Y), 0 < max (a y - τ₂) 0 := by
        by_contra hne
        simp only [mem_univ, true_and, not_exists, not_lt] at hne
        exact hpos.ne' (sum_eq_zero fun y _ => le_antisymm (hne y) (le_max_right _ _))
      have hy₀' : 0 < a y₀ - τ₂ := by
        rcases le_or_gt (a y₀ - τ₂) 0 with h | h
        · simp [max_eq_right h] at hy₀
        · exact h
      refine sum_lt_sum (fun y _ => max_le_max (by linarith) le_rfl) ⟨y₀, mem_univ _, ?_⟩
      rw [max_eq_left hy₀'.le]
      exact (by linarith : a y₀ - τ₂ < a y₀ - τ₁).trans_le (le_max_left _ _)
    intro τ₁ τ₂ h₁' h₂'
    rcases lt_trichotomy τ₁ τ₂ with h | h | h
    · exact absurd (key τ₁ τ₂ h (h₂' ▸ hb)) (by rw [h₁', h₂']; exact lt_irrefl _)
    · exact h
    · exact absurd (key τ₂ τ₁ h (h₁' ▸ hb)) (by rw [h₁', h₂']; exact lt_irrefl _)
  obtain ⟨τ, hτ⟩ := hex
  exact ⟨τ, hτ, fun τ' hτ' => huniq τ' τ hτ' hτ⟩

-- The threshold `τ_{μ,V}`: the unique real `τ` with `∑ y, (μ(y)(r(y) - V) - τ)⁺ = V^μ - V`, for
-- `V < V^μ`.
noncomputable def threshold (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (hV : V < expectedReward r μ) : ℝ :=
  (existsUnique_threshold μ r hV).exists.choose

-- The threshold satisfies its defining equation.
theorem sum_max_sub_threshold (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) :
    ∑ y, max (μ.weights y * (r y - V) - threshold μ r V hV) 0 = expectedReward r μ - V :=
  (existsUnique_threshold μ r hV).exists.choose_spec

-- Any solution of the defining equation is the threshold.
theorem eq_threshold (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ} (hV : V < expectedReward r μ)
    {τ : ℝ} (hτ : ∑ y, max (μ.weights y * (r y - V) - τ) 0 = expectedReward r μ - V) :
    τ = threshold μ r V hV :=
  (existsUnique_threshold μ r hV).unique hτ (sum_max_sub_threshold μ r hV)

/-- **Limit-policy operator of asymmetric REINFORCE.** Let `Y` be a finite set, let
$r : Y \to \mathbb{R}$ be a reward and let $V \in \mathbb{R}$ be a baseline. For a policy `μ`, a
probability distribution on `Y`, with expected reward $V^\mu = \mathbb{E}_{y \sim \mu}[r(y)] > V$,
let $\tau_{\mu,V}$ be the real number uniquely characterized by
$\sum_{y \in Y} (\mu(y)(r(y) - V) - \tau_{\mu,V})^+ = V^\mu - V$, where $x^+ = \max(x, 0)$. The
operator $T_V$ maps `μ` to the policy
$(T_V \mu)(y) = (\mu(y)(r(y) - V) - \tau_{\mu,V})^+ / (V^\mu - V)$ for $y \in Y$.

The expected reward is `expectedReward`, the number $\tau_{\mu,V}$ is `threshold`, whose existence
and uniqueness is `existsUnique_threshold`, and the weights of $T_V \mu$ sum to $1$ by its defining
equation. The hypothesis `hV` is the source's case $V < V^\mu$; it makes $V^\mu - V$ positive, so
that the weights are defined, nonnegative and sum to $1$. Theorem 4.2 gives this formula for a
full-support behavior policy. This definition also allows zero weights; it does not assert
convergence of any iterates.

Source: C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric
REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*,
NeurIPS 2025, Section 4 (p. 5) and the first case of Theorem 4.2 (p. 5). -/
noncomputable def limitPolicy (μ : StdSimplex ℝ Y) (r : Y → ℝ) (V : ℝ)
    (hV : V < expectedReward r μ) : StdSimplex ℝ Y where
  weights := Finsupp.equivFunOnFinite.symm fun y =>
    max (μ.weights y * (r y - V) - threshold μ r V hV) 0 / (expectedReward r μ - V)
  nonneg y := by
    simpa using div_nonneg (le_max_right _ _) (sub_pos.2 hV).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ← sum_div, sum_max_sub_threshold μ r hV]
    exact div_self (sub_pos.2 hV).ne'

-- The weights of `T_V μ`.
theorem limitPolicy_weights (μ : StdSimplex ℝ Y) (r : Y → ℝ) {V : ℝ}
    (hV : V < expectedReward r μ) (y : Y) :
    (limitPolicy μ r V hV).weights y =
      max (μ.weights y * (r y - V) - threshold μ r V hV) 0 / (expectedReward r μ - V) := by
  simp [limitPolicy]

end Cslib.MachineLearning.AsymmetricREINFORCE
