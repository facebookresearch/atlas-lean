/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.Basic
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

@[expose] public section

/-!
# Bistable coagulation wave in the reduced thrombin–factor Xa model

Ratto, Bouchnita, Chelle, Marion, Panteleev, Nechipurenko, Tardy-Poncet and Volpert reduce the
coagulation cascade in platelet-poor plasma, far from the vessel wall (`k₁ = 0`) and with
`P + T ≡ T₀`, to the reaction–diffusion system for thrombin `T` and activated factor X `u`

  `∂ₜT = D ∂ₓₓT + F₁(T, u)`,   `∂ₜu = D ∂ₓₓu + F₂(T, u)`,
  `F₁ = (k₅ u + k₆ T + k₇ T² + k₈ T³)(T₀ - T) - k₉ T`,   `F₂ = (k₂ T + k₃ T²)(u₀ - u) - k₄ u`

(Bull. Math. Biol. 83 (2021), 50, Section 3.1, Eqs. (7)–(8)). The wanted theorems state that the
system is monotone on `[0, T₀] × [0, u₀]`, the reduction of its equilibria to one equation for `T`
(Eq. (9), with the misprint `k₂ + k₂ T` there read as `k₂ + k₃ T`), and the existence, uniqueness of
speed, global stability and minimax speed formula of the bistable travelling wave (Theorem 1).
-/

namespace WantedExt.Biology.CoagulationWaveWanted

open Set Filter Topology

/-- **Parameters of the reduced coagulation model**, all positive: the rate constants
`k₂, …, k₉`, the total prothrombin-plus-thrombin concentration `T₀`, the factor X concentration
`u₀` and the common diffusion coefficient `D`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Sections 2 and 3.1, Eqs. (1)–(8). -/
structure Params where
  /-- Activation of factor X by thrombin, `k₂`. -/
  k₂ : ℝ
  /-- Quadratic activation of factor X by thrombin, `k₃`. -/
  k₃ : ℝ
  /-- Inactivation of factor Xa, `k₄`. -/
  k₄ : ℝ
  /-- Activation of prothrombin by factor Xa, `k₅`. -/
  k₅ : ℝ
  /-- Linear thrombin self-activation, `k₆`. -/
  k₆ : ℝ
  /-- Quadratic thrombin self-activation, `k₇`. -/
  k₇ : ℝ
  /-- Cubic thrombin self-activation, `k₈`. -/
  k₈ : ℝ
  /-- Inactivation of thrombin (antithrombin), `k₉`. -/
  k₉ : ℝ
  /-- The conserved total `P + T ≡ T₀`. -/
  T₀ : ℝ
  /-- The total factor X concentration `u₀`. -/
  u₀ : ℝ
  /-- The common diffusion coefficient `D`. -/
  D : ℝ
  k₂_pos : 0 < k₂
  k₃_pos : 0 < k₃
  k₄_pos : 0 < k₄
  k₅_pos : 0 < k₅
  k₆_pos : 0 < k₆
  k₇_pos : 0 < k₇
  k₈_pos : 0 < k₈
  k₉_pos : 0 < k₉
  T₀_pos : 0 < T₀
  u₀_pos : 0 < u₀
  D_pos : 0 < D

/-- **Thrombin reaction term** `F₁(T, u) = (k₅ u + k₆ T + k₇ T² + k₈ T³)(T₀ - T) - k₉ T`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Eq. (7). -/
def F₁ (p : Params) (T u : ℝ) : ℝ :=
  (p.k₅ * u + p.k₆ * T + p.k₇ * T ^ 2 + p.k₈ * T ^ 3) * (p.T₀ - T) - p.k₉ * T

/-- **Factor Xa reaction term** `F₂(T, u) = (k₂ T + k₃ T²)(u₀ - u) - k₄ u`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Eq. (8). -/
def F₂ (p : Params) (T u : ℝ) : ℝ :=
  (p.k₂ * T + p.k₃ * T ^ 2) * (p.u₀ - u) - p.k₄ * u

/-- **Kinetics** `(T, u) ↦ (F₁(T, u), F₂(T, u))`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1. -/
def kinetics (p : Params) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![F₁ p (x 0) (x 1), F₂ p (x 0) (x 1)]

/-- **Factor Xa at equilibrium** `u = (k₂ T + k₃ T²) u₀ / (k₄ + k₂ T + k₃ T²)`, the solution of
`F₂(T, u) = 0`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1. -/
noncomputable def equilibriumXa (p : Params) (T : ℝ) : ℝ :=
  (p.k₂ * T + p.k₃ * T ^ 2) * p.u₀ / (p.k₄ + p.k₂ * T + p.k₃ * T ^ 2)

/-- **Positive root of the equilibrium equation** (Eq. (9)): `T > 0` and
`(k₅ (k₂ + k₃ T) u₀ / (k₄ + k₂ T + k₃ T²) + k₆ + k₇ T + k₈ T²)(T₀ - T) = k₉`. The source prints
`k₂ + k₂ T` in Eq. (9), a misprint; substituting `u = equilibriumXa T` into `F₁ = 0` gives
`k₂ + k₃ T`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Eq. (9). -/
def IsPositiveRoot (p : Params) (T : ℝ) : Prop :=
  0 < T ∧
    (p.k₅ * (p.k₂ + p.k₃ * T) * p.u₀ / (p.k₄ + p.k₂ * T + p.k₃ * T ^ 2) + p.k₆ + p.k₇ * T +
      p.k₈ * T ^ 2) * (p.T₀ - T) = p.k₉

/-- **Travelling wave from `(T*, u*)` to `(0, 0)` with speed `c`** (Eqs. (10)–(12)). `θ` and `ω`
are `C²`, satisfy `D θ'' + c θ' + F₁(θ, ω) = 0` and `D ω'' + c ω' + F₂(θ, ω) = 0` on `ℝ`, and tend
to `(T*, u*)` at `-∞` and to `(0, 0)` at `+∞`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Eqs. (10)–(12). -/
def IsWave (p : Params) (Tstar ustar c : ℝ) (θ ω : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 θ ∧ ContDiff ℝ 2 ω ∧
    (∀ ξ, p.D * deriv (deriv θ) ξ + c * deriv θ ξ + F₁ p (θ ξ) (ω ξ) = 0) ∧
    (∀ ξ, p.D * deriv (deriv ω) ξ + c * deriv ω ξ + F₂ p (θ ξ) (ω ξ) = 0) ∧
    Tendsto θ atBot (𝓝 Tstar) ∧ Tendsto ω atBot (𝓝 ustar) ∧
    Tendsto θ atTop (𝓝 0) ∧ Tendsto ω atTop (𝓝 0)

/-- **Classical solution of the reduced system on `ℝ`** (Eqs. (7)–(8)) with values in the
invariant rectangle `[0, T₀] × [0, u₀]`. `T` and `u` are continuous on `[0, ∞) × ℝ`; for `t > 0`,
`x ↦ T t x` and `x ↦ u t x` are `C²` and `∂ₜT = D ∂ₓₓT + F₁(T, u)`, `∂ₜu = D ∂ₓₓu + F₂(T, u)` at
every `x`. The initial data are `T 0` and `u 0`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Eqs. (7)–(8). -/
def IsSolution (p : Params) (T u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry T) (Ici 0 ×ˢ univ) ∧
    ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧
    (∀ t ≥ 0, ∀ x, T t x ∈ Icc 0 p.T₀ ∧ u t x ∈ Icc 0 p.u₀) ∧
    (∀ t > 0, ContDiff ℝ 2 (T t) ∧ ContDiff ℝ 2 (u t)) ∧
    ∀ t > 0, ∀ x,
      HasDerivAt (fun s => T s x) (p.D * deriv (deriv (T t)) x + F₁ p (T t x) (u t x)) t ∧
      HasDerivAt (fun s => u s x) (p.D * deriv (deriv (u t)) x + F₂ p (T t x) (u t x)) t

/-- **Test functions of the minimax formula** (the set `M` of Eq. (13)). `w₁` and `w₂` are smooth,
have negative derivative everywhere, and tend to `(T*, u*)` at `-∞` and to `(0, 0)` at `+∞`. The
derivatives are taken negative so that the quotients of Eq. (13) are defined.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Theorem 1. -/
def IsTestPair (Tstar ustar : ℝ) (w₁ w₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w₁ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w₂ ∧
    (∀ x, deriv w₁ x < 0) ∧ (∀ x, deriv w₂ x < 0) ∧
    Tendsto w₁ atBot (𝓝 Tstar) ∧ Tendsto w₂ atBot (𝓝 ustar) ∧
    Tendsto w₁ atTop (𝓝 0) ∧ Tendsto w₂ atTop (𝓝 0)

/-- **The quotients of the minimax formula** `(D wᵢ'' + Fᵢ(w₁, w₂)) / (-wᵢ')` at `x`, for
`i = 1` (`first = true`) and `i = 2`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Eq. (13). -/
noncomputable def speedQuotient (p : Params) (w₁ w₂ : ℝ → ℝ) (first : Bool) (x : ℝ) : ℝ :=
  if first then (p.D * deriv (deriv w₁) x + F₁ p (w₁ x) (w₂ x)) / -deriv w₁ x
  else (p.D * deriv (deriv w₂) x + F₂ p (w₁ x) (w₂ x)) / -deriv w₂ x

/-- **The reduced system is monotone** (Section 3.1). On `0 ≤ T ≤ T₀`, `0 ≤ u ≤ u₀`, one has
`∂F₁/∂u ≥ 0` and `∂F₂/∂T ≥ 0`.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1. -/
theorem_wanted monotone_system (p : Params) {T u : ℝ} (hT : T ∈ Icc 0 p.T₀)
    (hu : u ∈ Icc 0 p.u₀) :
    0 ≤ deriv (fun v => F₁ p T v) u ∧ 0 ≤ deriv (fun S => F₂ p S u) T

/-- **Equilibria** (Eq. (9)). For `T ≥ 0`, `(T, u)` is an equilibrium of the kinetics iff
`u = (k₂ T + k₃ T²) u₀ / (k₄ + k₂ T + k₃ T²)` and either `T = 0` or `T` is a positive root of
Eq. (9).

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Eq. (9). -/
theorem_wanted equilibrium_iff (p : Params) {T u : ℝ} (hT : 0 ≤ T) :
    F₁ p T u = 0 ∧ F₂ p T u = 0 ↔ u = equilibriumXa p T ∧ (T = 0 ∨ IsPositiveRoot p T)

/-- **Bistable coagulation wave** (Theorem 1). Suppose Eq. (9) has exactly two positive roots
`T_* < T*`, with the bistability the source describes for them: `(0, 0)` and `(T*, u*)` are
linearly stable for the kinetics (Hurwitz Jacobians) and `(T_*, u_*)` is unstable (its Jacobian
has an eigenvalue with positive real part), where `u* = equilibriumXa T*`, `u_* = equilibriumXa
T_*`. Then:
* there is exactly one speed `c` for which a component-wise non-increasing travelling wave from
  `(T*, u*)` to `(0, 0)` exists;
* every such wave `(θ, ω)` is globally asymptotically stable: for every solution of the reduced
  system whose initial data are non-increasing with limits `(T*, u*)` at `-∞` and `(0, 0)` at
  `+∞`, there is `h` with `T(x, t) - θ(x - ct + h) → 0` and `u(x, t) - ω(x - ct + h) → 0`
  uniformly in `x` as `t → ∞`;
* `c = inf_{w ∈ M} sup_{x, i} (D wᵢ'' + Fᵢ(w)) / (-wᵢ') = sup_{w ∈ M} inf_{x, i} (D wᵢ'' + Fᵢ(w)) /
  (-wᵢ')`, in `[-∞, ∞]`, over the test pairs `M`.

The source assumes only the two positive roots and describes the stability of the three
equilibria for physiological parameters; the stability is assumed here because two positive
roots alone allow `(k₅ k₂ u₀ / k₄ + k₆) T₀ > k₉`, where `(0, 0)` is a saddle of the kinetics and
one positive root is tangential.

Source: N. Ratto, A. Bouchnita, P. Chelle, M. Marion, M. Panteleev, D. Nechipurenko,
B. Tardy-Poncet and V. Volpert, *Patient-specific modelling of blood coagulation*, Bull. Math.
Biol. 83 (2021), 50, Section 3.1, Theorem 1 and Eq. (13); A. I. Volpert, V. A. Volpert and
V. A. Volpert, *Traveling Wave Solutions of Parabolic Systems*, AMS (1994). -/
theorem_wanted bistable_wave (p : Params) {Tlow Thigh : ℝ} (hlow : IsPositiveRoot p Tlow)
    (hhigh : IsPositiveRoot p Thigh) (hlt : Tlow < Thigh)
    (honly : ∀ T, IsPositiveRoot p T → T = Tlow ∨ T = Thigh)
    (hzero : (MetaMathlibExt.jacobianMatrix (kinetics p) ![0, 0]).IsHurwitz)
    (hhighStable :
      (MetaMathlibExt.jacobianMatrix (kinetics p) ![Thigh, equilibriumXa p Thigh]).IsHurwitz)
    (hlowUnstable : ∃ μ ∈ spectrum ℂ ((MetaMathlibExt.jacobianMatrix (kinetics p)
      ![Tlow, equilibriumXa p Tlow]).map (algebraMap ℝ ℂ)), 0 < μ.re) :
    (∃! c, ∃ θ ω, IsWave p Thigh (equilibriumXa p Thigh) c θ ω ∧ Antitone θ ∧ Antitone ω) ∧
    ∀ c θ ω, IsWave p Thigh (equilibriumXa p Thigh) c θ ω → Antitone θ → Antitone ω →
      (∀ T u, IsSolution p T u → Antitone (T 0) → Antitone (u 0) →
        Tendsto (T 0) atBot (𝓝 Thigh) → Tendsto (u 0) atBot (𝓝 (equilibriumXa p Thigh)) →
        Tendsto (T 0) atTop (𝓝 0) → Tendsto (u 0) atTop (𝓝 0) →
        ∃ h, ∀ ε > 0, ∃ t₀, ∀ t ≥ t₀, ∀ x,
          |T t x - θ (x - c * t + h)| < ε ∧ |u t x - ω (x - c * t + h)| < ε) ∧
      (c : EReal) = ⨅ (w₁ : ℝ → ℝ) (w₂ : ℝ → ℝ)
        (_ : IsTestPair Thigh (equilibriumXa p Thigh) w₁ w₂),
          ⨆ (x : ℝ) (i : Bool), ((speedQuotient p w₁ w₂ i x : ℝ) : EReal) ∧
      (c : EReal) = ⨆ (w₁ : ℝ → ℝ) (w₂ : ℝ → ℝ)
        (_ : IsTestPair Thigh (equilibriumXa p Thigh) w₁ w₂),
          ⨅ (x : ℝ) (i : Bool), ((speedQuotient p w₁ w₂ i x : ℝ) : EReal)

end WantedExt.Biology.CoagulationWaveWanted
