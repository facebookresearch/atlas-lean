/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal timing of an irreversible emission reduction

In Pindyck's model, the social cost of a pollutant stock `M` is shifted by `θ`, which follows a
geometric Brownian motion with drift `α` and volatility `σ₁`, and the stock follows an arithmetic
Brownian motion with drift `β E - δ M` and volatility `σ₂`, where `E` is the emission rate. The
flow of social benefit is `-θ M²`. Emissions are `E₀` until a policy is adopted, at which they
fall to zero at the sunk cost `K = k E₀`. The value functions before and after adoption solve two
Bellman equations, with value matching and smooth pasting at the adoption boundary `θ*(M)`. When
the pollutant does not decay, `δ = 0`, both equations have explicit solutions; those before
adoption solve it exactly when their coefficient is zero or their exponents solve a characteristic
equation.

## Main definitions

* `Model`: the parameters of the model.
* `socialBenefit`: the flow of social benefit `-θ M²`.
* `Model.SolvesNoAdoptBellman`, `Model.SolvesAdoptBellman`: the Bellman equations before and after
  adoption.
* `Model.IsBellmanSolution`: the Bellman system with its boundary, value-matching and
  smooth-pasting conditions.

## Main results

* `Model.bellmanSolutions_noDecay`: the explicit solutions of the two Bellman equations for
  `δ = 0`.

## Implementation notes

The Bellman equations are required at every state `θ > 0` and `M`, with the value function twice
continuously differentiable there; partial derivatives are the derivatives of the sections in `θ`
and in `M`. The model's dynamics and the stopping problem whose value functions the source takes to
solve the system are not stated here.

## References

* R. S. Pindyck, *Optimal timing problems in environmental economics*, Journal of Economic Dynamics
  and Control 26(9–10) (2002), 1677–1697, the published version on the author's site (the version
  read): Sections 2 and 3 (pp. 1680–1692).
-/

@[expose] public section

open Set Filter Topology

namespace Domains.Economics.IrreversibleEmissionReduction

/-- **Model of the optimal timing of an irreversible emission reduction.** The model has a
discount rate $r$, a drift $\alpha < r$ and a volatility $\sigma_1 \ge 0$ of the stochastic shift
$\theta$ in the social cost of the pollutant, a natural decay rate $\delta \ge 0$, an emission
coefficient $\beta$ and a volatility $\sigma_2 \ge 0$ of the pollutant stock $M$, emissions
$E_0 \ge 0$ before a policy is adopted, and a cost coefficient $k > 0$, the sunk cost of adoption
being $K = k E_0$.

Source: introduced here, for the model of R. S. Pindyck, "Optimal timing problems in environmental
economics", Journal of Economic Dynamics and Control 26(9–10) (2002), 1677–1697 (the version read:
the published version on the author's site): Section 2, equation (3) (p. 1680), and Section 3,
equations (28) and (29) (p. 1689), which is stated there with the dynamics
$d\theta = \alpha\theta\, dt + \sigma_1\theta\, dz_1$ and
$dM = (\beta E - \delta M)\, dt + \sigma_2\, dz_2$ for the emission rate $E$ and independent
standard Brownian motions $z_1$ and $z_2$, with the objective (3) of a planner who chooses the time
of adoption, and with nonnegative emissions, which adoption cuts from $E_0$ to a level $E_1$ with
$0 \le E_1 \le E_0$ in Section 2 (p. 1680) and to zero in Section 3 (p. 1689), negative emissions
not being possible (footnote 9, p. 1688). -/
structure Model where
  /-- The discount rate $r$. -/
  r : ℝ
  /-- The drift $\alpha$ of the cost shift. -/
  α : ℝ
  /-- The volatility $\sigma_1$ of the cost shift. -/
  σ₁ : ℝ
  /-- The natural decay rate $\delta$ of the pollutant. -/
  δ : ℝ
  /-- The emission coefficient $\beta$ of the pollutant stock. -/
  β : ℝ
  /-- The volatility $\sigma_2$ of the pollutant stock. -/
  σ₂ : ℝ
  /-- The emissions $E_0$ before adoption. -/
  E₀ : ℝ
  /-- The cost coefficient $k$. -/
  k : ℝ
  α_lt_r : α < r
  σ₁_nonneg : 0 ≤ σ₁
  δ_nonneg : 0 ≤ δ
  σ₂_nonneg : 0 ≤ σ₂
  E₀_nonneg : 0 ≤ E₀
  k_pos : 0 < k

/-- **Flow of social benefit.** In the model of the optimal timing of an irreversible emission
reduction, the flow of social benefit at the cost shift $\theta$ and the pollutant stock $M$ is
$B(\theta, M) = -\theta M^2$.

Source: R. S. Pindyck, "Optimal timing problems in environmental economics", Journal of Economic
Dynamics and Control 26(9–10) (2002), 1677–1697 (the version read: the published version on the
author's site): Section 3, equation (30) (p. 1689), which is stated there for the cost shift
$\theta$ of (28) and the pollutant stock $M$ of (29). -/
def socialBenefit (θ M : ℝ) : ℝ := -θ * M ^ 2

namespace Model

variable (P : Model)

/-- **Bellman equation before adoption.** In the model of the optimal timing of an irreversible
emission reduction, with discount rate $r$, drift $\alpha$ and volatility $\sigma_1$ of the cost
shift $\theta$ in the social cost of the pollutant, natural decay rate $\delta$, emission
coefficient $\beta$ and volatility $\sigma_2$ of the pollutant stock $M$, and emissions $E_0$ before
adoption, a function $W(\theta, M)$ solves the Bellman equation of the no-adopt region if it is
twice continuously differentiable on $\theta > 0$ and, at every $\theta > 0$ and every $M$,
$$rW = -\theta M^2 + (\beta E_0 - \delta M) W_M + \alpha\theta W_\theta
+ \tfrac12\sigma_1^2\theta^2 W_{\theta\theta} + \tfrac12\sigma_2^2 W_{MM},$$
where the subscripts denote partial derivatives.

Source: introduced here, for the Bellman equation (31) of R. S. Pindyck, "Optimal timing problems
in environmental economics", Journal of Economic Dynamics and Control 26(9–10) (2002), 1677–1697
(the version read: the published version on the author's site): Section 3 (p. 1689), which is
stated there for the value function in the no-adopt region, where $\theta$ is below the free
boundary $\theta^*(M)$ at which the policy is adopted. -/
def SolvesNoAdoptBellman (W : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry W) (Ioi 0 ×ˢ univ) ∧
  ∀ θ, 0 < θ → ∀ M, P.r * W θ M = socialBenefit θ M +
    (P.β * P.E₀ - P.δ * M) * deriv (fun m => W θ m) M + P.α * θ * deriv (fun t => W t M) θ +
    P.σ₁ ^ 2 / 2 * θ ^ 2 * deriv (fun t => deriv (fun s => W s M) t) θ +
    P.σ₂ ^ 2 / 2 * deriv (fun m => deriv (fun m' => W θ m') m) M

/-- **Bellman equation after adoption.** In the model of the optimal timing of an irreversible
emission reduction, with discount rate $r$, drift $\alpha$ and volatility $\sigma_1$ of the cost
shift $\theta$ in the social cost of the pollutant, and natural decay rate $\delta$ and volatility
$\sigma_2$ of the pollutant stock $M$, a function $W(\theta, M)$ solves the Bellman equation of the
adopt region if it is twice continuously differentiable on $\theta > 0$ and, at every $\theta > 0$
and every $M$,
$$rW = -\theta M^2 - \delta M W_M + \alpha\theta W_\theta
+ \tfrac12\sigma_1^2\theta^2 W_{\theta\theta} + \tfrac12\sigma_2^2 W_{MM},$$
where the subscripts denote partial derivatives.

Source: introduced here, for the Bellman equation (32) of R. S. Pindyck, "Optimal timing problems
in environmental economics", Journal of Economic Dynamics and Control 26(9–10) (2002), 1677–1697
(the version read: the published version on the author's site): Section 3 (p. 1689), which is
stated there for the value function in the adopt region, where $\theta$ is at or above the free
boundary $\theta^*(M)$ at which the policy is adopted. -/
def SolvesAdoptBellman (W : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry W) (Ioi 0 ×ˢ univ) ∧
  ∀ θ, 0 < θ → ∀ M, P.r * W θ M = socialBenefit θ M -
    P.δ * M * deriv (fun m => W θ m) M + P.α * θ * deriv (fun t => W t M) θ +
    P.σ₁ ^ 2 / 2 * θ ^ 2 * deriv (fun t => deriv (fun s => W s M) t) θ +
    P.σ₂ ^ 2 / 2 * deriv (fun m => deriv (fun m' => W θ m') m) M

/-- **Bellman system of the adoption problem.** In the model of the optimal timing of an
irreversible emission reduction, with cost shift $\theta$ in the social cost of the pollutant and
pollutant stock $M$, functions $W^N$ and $W^A$ of $(\theta, M)$ and a boundary $\theta^*(M)$ in the
cost shift solve the Bellman system of the adoption problem if $W^N$ solves the Bellman equation of
the no-adopt region, $W^A$ that of the adopt region, $W^A(0, M) = W^N(0, M) = 0$ and
$W^A(\theta, M) \to 0$ and $W^N(\theta, M) \to 0$ as $\theta \to 0^+$ for every $M$, and, for every
$M$, $\theta^*(M) > 0$ and
$$W^N(\theta^*(M), M) = W^A(\theta^*(M), M) - K, \qquad
W^N_\theta(\theta^*(M), M) = W^A_\theta(\theta^*(M), M), \qquad
W^N_M(\theta^*(M), M) = W^A_M(\theta^*(M), M),$$
where $K = k E_0$ is the sunk cost, with cost coefficient $k$ and emissions $E_0$ before adoption,
and the subscripts denote partial derivatives.

Source: introduced here, for the Bellman system (31)–(37) of R. S. Pindyck, "Optimal timing
problems in environmental economics", Journal of Economic Dynamics and Control 26(9–10) (2002),
1677–1697 (the version read: the published version on the author's site): Section 3
(pp. 1689–1690), which is stated there for the value functions of the stopping problem, each
equation in its region, split at the free boundary $\theta^*(M)$ above which the policy is
adopted, with derivatives continuous at $\theta^*(M)$; here both equations are required at every
$\theta > 0$, a stronger, global form, and the boundary conditions (33) and (34) are required as
limits as $\theta \to 0^+$ as well as values at $\theta = 0$. -/
def IsBellmanSolution (WN WA : ℝ → ℝ → ℝ) (θstar : ℝ → ℝ) : Prop :=
  P.SolvesNoAdoptBellman WN ∧ P.SolvesAdoptBellman WA ∧
    (∀ M, WA 0 M = 0 ∧ Tendsto (fun θ => WA θ M) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ M, WN 0 M = 0 ∧ Tendsto (fun θ => WN θ M) (𝓝[>] 0) (𝓝 0)) ∧ ∀ M, 0 < θstar M ∧
      WN (θstar M) M = WA (θstar M) M - P.k * P.E₀ ∧
      deriv (fun t => WN t M) (θstar M) = deriv (fun t => WA t M) (θstar M) ∧
      deriv (fun m => WN (θstar M) m) M = deriv (fun m => WA (θstar M) m) M

end Model

/-! ### Explicit solutions without decay -/

section Shape

variable {a γ η c₀ c₁ c₂ : ℝ}

/-- The functions `a θ^γ e^(η M) + θ (c₀ + c₁ M + c₂ M²)`, of which both explicit solutions are. -/
private noncomputable def shape (a γ η c₀ c₁ c₂ : ℝ) (θ M : ℝ) : ℝ :=
  a * θ ^ γ * Real.exp (η * M) + θ * (c₀ + c₁ * M + c₂ * M ^ 2)

private lemma contDiffOn_shape :
    ContDiffOn ℝ 2 (Function.uncurry (shape a γ η c₀ c₁ c₂)) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have hp1 : p.1 ≠ 0 := (show 0 < p.1 from hp.1).ne'
  have hpow : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => q.1 ^ γ) p :=
    (Real.contDiffAt_rpow_const_of_ne hp1).comp p contDiffAt_fst
  have hexp : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.exp (η * q.2)) p := by fun_prop
  have hpoly : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => q.1 * (c₀ + c₁ * q.2 + c₂ * q.2 ^ 2)) p := by
    fun_prop
  exact ((((contDiffAt_const (c := a)).mul hpow).mul hexp).add hpoly).contDiffWithinAt

private lemma hasDerivAt_shape_θ {θ : ℝ} (hθ : 0 < θ) (M : ℝ) :
    HasDerivAt (fun t => shape a γ η c₀ c₁ c₂ t M)
      (a * (γ * θ ^ (γ - 1)) * Real.exp (η * M) + (c₀ + c₁ * M + c₂ * M ^ 2)) θ := by
  have h := (((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hθ.ne')).const_mul a).mul_const
    (Real.exp (η * M))).add ((hasDerivAt_id θ).mul_const (c₀ + c₁ * M + c₂ * M ^ 2))
  change HasDerivAt (fun t => a * t ^ γ * Real.exp (η * M) + t * (c₀ + c₁ * M + c₂ * M ^ 2)) _ θ
  convert h using 1
  · funext t
    simp
  · ring

private lemma deriv_shape_θ {θ : ℝ} (hθ : 0 < θ) (M : ℝ) :
    deriv (fun t => shape a γ η c₀ c₁ c₂ t M) θ =
      a * (γ * θ ^ (γ - 1)) * Real.exp (η * M) + (c₀ + c₁ * M + c₂ * M ^ 2) :=
  (hasDerivAt_shape_θ hθ M).deriv

private lemma deriv_deriv_shape_θ {θ : ℝ} (hθ : 0 < θ) (M : ℝ) :
    deriv (fun t => deriv (fun s => shape a γ η c₀ c₁ c₂ s M) t) θ =
      a * (γ * ((γ - 1) * θ ^ (γ - 1 - 1))) * Real.exp (η * M) := by
  have heq : (fun t => deriv (fun s => shape a γ η c₀ c₁ c₂ s M) t) =ᶠ[𝓝 θ]
      fun t => a * (γ * t ^ (γ - 1)) * Real.exp (η * M) + (c₀ + c₁ * M + c₂ * M ^ 2) := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht using deriv_shape_θ ht M
  rw [heq.deriv_eq]
  have h := ((((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hθ.ne')).const_mul γ).const_mul
    a).mul_const (Real.exp (η * M))).add_const (c₀ + c₁ * M + c₂ * M ^ 2)
  exact h.deriv

private lemma hasDerivAt_shape_M (θ M : ℝ) :
    HasDerivAt (fun m => shape a γ η c₀ c₁ c₂ θ m)
      (a * θ ^ γ * (Real.exp (η * M) * η) + θ * (c₁ + c₂ * (2 * M))) M := by
  have he : HasDerivAt (fun m => Real.exp (η * m)) (Real.exp (η * M) * η) M := by
    have := ((hasDerivAt_id M).const_mul η).exp
    simpa using this
  have hp : HasDerivAt (fun m => c₀ + c₁ * m + c₂ * m ^ 2) (c₁ + c₂ * (2 * M)) M := by
    have h := (((hasDerivAt_id M).const_mul c₁).const_add c₀).add
      ((hasDerivAt_pow 2 M).const_mul c₂)
    convert h using 1
    · funext m
      simp
    · norm_num
  change HasDerivAt (fun m => a * θ ^ γ * Real.exp (η * m) + θ * (c₀ + c₁ * m + c₂ * m ^ 2)) _ M
  exact (he.const_mul (a * θ ^ γ)).add (hp.const_mul θ)

private lemma deriv_shape_M (θ : ℝ) :
    deriv (fun m => shape a γ η c₀ c₁ c₂ θ m) =
      fun M => a * θ ^ γ * (Real.exp (η * M) * η) + θ * (c₁ + c₂ * (2 * M)) :=
  funext fun M => (hasDerivAt_shape_M θ M).deriv

private lemma deriv_deriv_shape_M (θ M : ℝ) :
    deriv (fun m => deriv (fun m' => shape a γ η c₀ c₁ c₂ θ m') m) M =
      a * θ ^ γ * (Real.exp (η * M) * η * η) + θ * (c₂ * 2) := by
  rw [deriv_shape_M]
  have he : HasDerivAt (fun m => Real.exp (η * m) * η) (Real.exp (η * M) * η * η) M := by
    have := (((hasDerivAt_id M).const_mul η).exp).mul_const η
    simpa using this
  have hp : HasDerivAt (fun m => c₁ + c₂ * (2 * m)) (c₂ * 2) M := by
    have := (((hasDerivAt_id M).const_mul 2).const_mul c₂).const_add c₁
    simpa using this
  exact ((he.const_mul (a * θ ^ γ)).add (hp.const_mul θ)).deriv

/-- The residual of the Bellman equation with drift `b` of the stock and no decay, for `shape`. -/
private lemma residual_shape (P : Model) (b : ℝ) {θ : ℝ} (hθ : 0 < θ) (M : ℝ) :
    P.r * shape a γ η c₀ c₁ c₂ θ M - (socialBenefit θ M +
      b * deriv (fun m => shape a γ η c₀ c₁ c₂ θ m) M +
      P.α * θ * deriv (fun t => shape a γ η c₀ c₁ c₂ t M) θ +
      P.σ₁ ^ 2 / 2 * θ ^ 2 * deriv (fun t => deriv (fun s => shape a γ η c₀ c₁ c₂ s M) t) θ +
      P.σ₂ ^ 2 / 2 * deriv (fun m => deriv (fun m' => shape a γ η c₀ c₁ c₂ θ m') m) M) =
    a * θ ^ γ * Real.exp (η * M) *
        (P.r - (P.α * γ + 1 / 2 * P.σ₁ ^ 2 * γ * (γ - 1) + 1 / 2 * P.σ₂ ^ 2 * η ^ 2 + b * η)) +
      θ * ((P.r - P.α) * (c₀ + c₁ * M + c₂ * M ^ 2) + M ^ 2 - b * (c₁ + 2 * c₂ * M) -
        P.σ₂ ^ 2 * c₂) := by
  rw [deriv_deriv_shape_θ hθ, deriv_deriv_shape_M, deriv_shape_θ hθ, deriv_shape_M]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have h1 : θ * θ ^ (γ - 1) = θ ^ γ := by
    rw [Real.rpow_sub_one hθ.ne']
    field_simp
  have h2 : θ ^ 2 * θ ^ (γ - 1 - 1) = θ ^ γ := by
    rw [Real.rpow_sub_one hθ.ne', Real.rpow_sub_one hθ.ne']
    field_simp
  simp only [shape, socialBenefit]
  linear_combination (-(P.α * a * γ * Real.exp (η * M))) * h1 +
    (-(P.σ₁ ^ 2 / 2 * a * γ * (γ - 1) * Real.exp (η * M))) * h2

end Shape

/-- **Bellman solutions for adopting emission reduction when the pollutant does not decay.** In the
model of the optimal timing of an irreversible emission reduction, with discount rate $r$, drift
$\alpha$ and volatility $\sigma_1$ of the cost shift $\theta$ in the social cost of the pollutant,
natural decay rate $\delta$, emission coefficient $\beta$ and volatility $\sigma_2$ of the pollutant
stock $M$, and emissions $E_0$ before adoption, with no natural decay of the pollutant,
$\delta = 0$, let
$$W^A(\theta, M) = -\frac{\theta M^2}{r - \alpha} - \frac{\sigma_2^2\theta}{(r - \alpha)^2}$$
and, for constants $a$, $\gamma$ and $\eta$,
$$W^N(\theta, M) = a\,\theta^\gamma e^{\eta M} - \frac{\theta M^2}{r - \alpha}
- \frac{2\beta^2 E_0^2\theta}{(r - \alpha)^3} - \frac{2\beta E_0\theta M}{(r - \alpha)^2}
- \frac{\sigma_2^2\theta}{(r - \alpha)^2}.$$
Then:
1. $W^A$ solves the Bellman equation of the adopt region;
2. $W^N$ solves the Bellman equation of the no-adopt region if and only if $a = 0$ or

$$r = \alpha\gamma + \tfrac12\sigma_1^2\gamma(\gamma - 1) + \tfrac12\sigma_2^2\eta^2
+ \beta E_0\eta.$$

Source: derived here, for equations (38)–(40) of R. S. Pindyck, "Optimal timing problems in
environmental economics", Journal of Economic Dynamics and Control 26(9–10) (2002), 1677–1697 (the
version read: the published version on the author's site): Section 3.1 (pp. 1690–1691), which are
stated there with $W^N = \theta^\gamma G(M) - \cdots$ for an unknown $G$ with $G'(M) > 0$ and
$G(0) > 0$, tried as $G(M) = ae^{\eta M}$ (p. 1690), the homogeneous solution
$a\theta^\gamma e^{\eta M}$ and the characteristic equation (40) obtained by substituting it, one of
whose two roots $\gamma$ condition (34) rules out (footnote 10, p. 1691), and with
$(r - \alpha)^2$ in the third term of (39) and $(r - \alpha)^3$ in the corresponding terms of (41)
and (42). -/
theorem Model.bellmanSolutions_noDecay (P : Model) (hδ : P.δ = 0) :
    P.SolvesAdoptBellman
        (fun θ M => -(θ * M ^ 2) / (P.r - P.α) - P.σ₂ ^ 2 * θ / (P.r - P.α) ^ 2) ∧
      ∀ a γ η : ℝ, P.SolvesNoAdoptBellman (fun θ M => a * θ ^ γ * Real.exp (η * M) -
          θ * M ^ 2 / (P.r - P.α) - 2 * P.β ^ 2 * P.E₀ ^ 2 * θ / (P.r - P.α) ^ 3 -
          2 * P.β * P.E₀ * θ * M / (P.r - P.α) ^ 2 - P.σ₂ ^ 2 * θ / (P.r - P.α) ^ 2) ↔
        a = 0 ∨ P.r = P.α * γ + 1 / 2 * P.σ₁ ^ 2 * γ * (γ - 1) + 1 / 2 * P.σ₂ ^ 2 * η ^ 2 +
          P.β * P.E₀ * η := by
  have hrα : P.r - P.α ≠ 0 := (sub_pos.2 P.α_lt_r).ne'
  -- both functions are instances of `shape`
  have hA : (fun θ M => -(θ * M ^ 2) / (P.r - P.α) - P.σ₂ ^ 2 * θ / (P.r - P.α) ^ 2) =
      shape 0 0 0 (-(P.σ₂ ^ 2 / (P.r - P.α) ^ 2)) 0 (-(1 / (P.r - P.α))) := by
    funext θ M
    simp only [shape]
    field_simp
    ring
  have hN : ∀ a γ η : ℝ, (fun θ M => a * θ ^ γ * Real.exp (η * M) - θ * M ^ 2 / (P.r - P.α) -
      2 * P.β ^ 2 * P.E₀ ^ 2 * θ / (P.r - P.α) ^ 3 - 2 * P.β * P.E₀ * θ * M / (P.r - P.α) ^ 2 -
      P.σ₂ ^ 2 * θ / (P.r - P.α) ^ 2) =
      shape a γ η (-(2 * P.β ^ 2 * P.E₀ ^ 2 / (P.r - P.α) ^ 3) - P.σ₂ ^ 2 / (P.r - P.α) ^ 2)
        (-(2 * P.β * P.E₀ / (P.r - P.α) ^ 2)) (-(1 / (P.r - P.α))) := by
    intro a γ η
    funext θ M
    simp only [shape]
    field_simp
    ring
  refine ⟨?_, fun a γ η => ?_⟩
  · -- the adopt region
    rw [hA]
    refine ⟨contDiffOn_shape, fun θ hθ M => ?_⟩
    have h0 := residual_shape (a := 0) (γ := 0) (η := 0) (c₀ := -(P.σ₂ ^ 2 / (P.r - P.α) ^ 2))
      (c₁ := 0) (c₂ := -(1 / (P.r - P.α))) P 0 hθ M
    have hb : (P.r - P.α) * (-(P.σ₂ ^ 2 / (P.r - P.α) ^ 2) + 0 * M + -(1 / (P.r - P.α)) * M ^ 2) +
        M ^ 2 - 0 * (0 + 2 * -(1 / (P.r - P.α)) * M) - P.σ₂ ^ 2 * -(1 / (P.r - P.α)) = 0 := by
      field_simp
      ring
    rw [hδ]
    linear_combination h0 + θ * hb
  · -- the no-adopt region
    rw [hN]
    set c₀ := -(2 * P.β ^ 2 * P.E₀ ^ 2 / (P.r - P.α) ^ 3) - P.σ₂ ^ 2 / (P.r - P.α) ^ 2
    set c₁ := -(2 * P.β * P.E₀ / (P.r - P.α) ^ 2)
    set c₂ := -(1 / (P.r - P.α))
    have hpart : ∀ M, (P.r - P.α) * (c₀ + c₁ * M + c₂ * M ^ 2) + M ^ 2 -
        P.β * P.E₀ * (c₁ + 2 * c₂ * M) - P.σ₂ ^ 2 * c₂ = 0 := fun M => by
      simp only [c₀, c₁, c₂]
      field_simp
      ring
    have key : ∀ θ, 0 < θ → ∀ M, (P.r * shape a γ η c₀ c₁ c₂ θ M = socialBenefit θ M +
        (P.β * P.E₀ - P.δ * M) * deriv (fun m => shape a γ η c₀ c₁ c₂ θ m) M +
        P.α * θ * deriv (fun t => shape a γ η c₀ c₁ c₂ t M) θ +
        P.σ₁ ^ 2 / 2 * θ ^ 2 * deriv (fun t => deriv (fun s => shape a γ η c₀ c₁ c₂ s M) t) θ +
        P.σ₂ ^ 2 / 2 * deriv (fun m => deriv (fun m' => shape a γ η c₀ c₁ c₂ θ m') m) M) ↔
        a * θ ^ γ * Real.exp (η * M) * (P.r - (P.α * γ + 1 / 2 * P.σ₁ ^ 2 * γ * (γ - 1) +
          1 / 2 * P.σ₂ ^ 2 * η ^ 2 + P.β * P.E₀ * η)) = 0 := by
      intro θ hθ M
      have h := residual_shape (a := a) (γ := γ) (η := η) (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) P
        (P.β * P.E₀) hθ M
      rw [hpart M, mul_zero, add_zero] at h
      rw [hδ, zero_mul, sub_zero, ← h, sub_eq_zero]
    constructor
    · rintro ⟨-, hsol⟩
      have h1 := (key 1 one_pos 0).1 (hsol 1 one_pos 0)
      simp only [Real.one_rpow, mul_zero, Real.exp_zero, mul_one] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.1 h)
    · intro h
      refine ⟨contDiffOn_shape, fun θ hθ M => (key θ hθ M).2 ?_⟩
      rcases h with h | h
      · rw [h]
        ring
      · rw [h, sub_self, mul_zero]

end Domains.Economics.IrreversibleEmissionReduction
