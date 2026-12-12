/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The Ross–Macdonald malaria model with quarantine

Humans (constant total `H`) are susceptible, infectious `I_h` or quarantined `Q_h`; mosquitoes
(constant total `V`, `m = V / H`) are susceptible or infectious `I_v`. Mosquitoes bite at the
constant rate `a` (standard incidence), with transmission probabilities `b` (mosquito to human)
and `c` (human to mosquito). A fraction `θ̂ = θ γ₁ / (θ γ₁ + (1 - θ) γ)` of infectious humans
(`θ` is a coefficient) is detected and quarantined at rate `γ₁`, the others recover at rate `γ`;
quarantined humans recover at rate `γ₂` and receive a fraction `1 - σ` of the bites, `σ ∈ [0, 1]`.
Bites are redistributed to the non-quarantined population, which gives, for the state
`x = (I_h, Q_h, I_v)`,

* `I_h' = a b I_v / (H - σ Q_h) · (H - I_h - Q_h) - (θ γ₁ + (1 - θ) γ) I_h`,
* `Q_h' = θ γ₁ I_h - γ₂ Q_h`,
* `I_v' = a c (I_h + (1 - σ) Q_h) / (H - σ Q_h) · (V - I_v) - μ I_v`.

For `θ = 0` this is the classical Ross–Macdonald model. The source assumes throughout that
quarantine does not change the infectious period, `1 / γ = 1 / γ₁ + 1 / γ₂`; the statements here
are for all positive rates and do not use it.

## Main definitions

* `Params`, `Params.IsValid`: the parameters and their ranges.
* `Params.field`: the vector field `x ↦ x'` above, and `Params.Omega`, the set
  `{x ≥ 0 | I_h + Q_h ≤ H, I_v ≤ V}` the source shows to be positively invariant.
* `Params.IsSolution`, `Params.IsStable`, `Params.IsLocallyAsymptoticallyStable`,
  `Params.IsGloballyAsymptoticallyStable`: solutions on `[0, ∞)` and the stability notions of the
  disease-free equilibrium `0`.
* `Params.R₁₀`, `Params.R₀`: the basic reproduction number `R₁₀` and `R₀`, the same quantity with
  `σ = 0` (quarantine does not reduce bites), so `R₁₀ ≤ R₀`; for `θ = 0` both are the reproduction
  number `√(a² b c m / (γ μ))` of the classical Ross–Macdonald model.
* `Params.IsEndemic`: an endemic equilibrium, a zero of the field in `Ω` other than `0`.
* `Params.withRatio`: the parameters with the mosquito-to-human ratio `m = V / H` replaced.

## References

* X. Jin, S. Jin, D. Gao, *Mathematical analysis of the Ross–Macdonald model with quarantine*,
  Bulletin of Mathematical Biology 82 (2020), no. 47, <https://doi.org/10.1007/s11538-020-00723-0>:
  Eqs. (1)–(9), Proposition 1 and Theorems 1–6.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.RossMacdonaldQuarantine

open Filter Topology Set

/-- The parameters of the model: the biting rate `a`, the transmission probabilities `b` (mosquito
to human) and `c` (human to mosquito), the recovery rate `γ` of non-quarantined humans, the rates
`γ₁` of quarantine and `γ₂` of recovery in quarantine, the mosquito death rate `μ`, the
quarantine coefficient `θ`, the reduction `σ` of bites of quarantined humans, and the total human
and mosquito populations `H` and `V`. -/
structure Params where
  /-- The mosquito biting rate `a`. -/
  a : ℝ
  /-- The probability `b` of transmission from an infectious mosquito to a susceptible human. -/
  b : ℝ
  /-- The probability `c` of transmission from an infectious human to a susceptible mosquito. -/
  c : ℝ
  /-- The recovery rate `γ` of non-quarantined infectious humans. -/
  γ : ℝ
  /-- The rate `γ₁` at which detected infectious humans are quarantined. -/
  γ₁ : ℝ
  /-- The recovery rate `γ₂` of quarantined humans. -/
  γ₂ : ℝ
  /-- The mosquito death rate `μ`. -/
  μ : ℝ
  /-- The coefficient `θ` of quarantine: the fraction of infectious humans that is quarantined is
  `θ̂ = θ γ₁ / (θ γ₁ + (1 - θ) γ)`. -/
  θ : ℝ
  /-- The proportion `σ` by which quarantine reduces the mosquito bites a human receives. -/
  σ : ℝ
  /-- The total human population `H`. -/
  H : ℝ
  /-- The total mosquito population `V`. -/
  V : ℝ

/-- The ranges of the parameters: the rates, the probabilities `b, c` and the populations are
positive, and `θ` and `σ` lie in `[0, 1]` (`θ = 0`: no quarantine; `σ = 0`: quarantine does not
reduce bites). -/
structure Params.IsValid (p : Params) : Prop where
  /-- `a > 0`. -/
  a_pos : 0 < p.a
  /-- `b > 0`. -/
  b_pos : 0 < p.b
  /-- `c > 0`. -/
  c_pos : 0 < p.c
  /-- `γ > 0`. -/
  γ_pos : 0 < p.γ
  /-- `γ₁ > 0`. -/
  γ₁_pos : 0 < p.γ₁
  /-- `γ₂ > 0`. -/
  γ₂_pos : 0 < p.γ₂
  /-- `μ > 0`. -/
  μ_pos : 0 < p.μ
  /-- `0 ≤ θ ≤ 1`. -/
  θ_mem : p.θ ∈ Icc (0 : ℝ) 1
  /-- `0 ≤ σ ≤ 1`. -/
  σ_mem : p.σ ∈ Icc (0 : ℝ) 1
  /-- `H > 0`. -/
  H_pos : 0 < p.H
  /-- `V > 0`. -/
  V_pos : 0 < p.V

/-- The parameters `p` with the mosquito-to-human ratio `m = V / H` replaced by `m`, the human
population `H` being kept. -/
def Params.withRatio (p : Params) (m : ℝ) : Params :=
  { p with V := m * p.H }

/-- The **vector field** of the reduced system for the state `x = (I_h, Q_h, I_v)`
(`x 0 = I_h`, `x 1 = Q_h`, `x 2 = I_v`). A division by `H - σ Q_h = 0` is `0` in Lean; on
the set `Omega` it happens only for `σ = 1` at `(0, H, ·)`. -/
noncomputable def Params.field (p : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p.a * p.b * x 2 / (p.H - p.σ * x 1) * (p.H - x 0 - x 1) -
      (p.θ * p.γ₁ + (1 - p.θ) * p.γ) * x 0,
    p.θ * p.γ₁ * x 0 - p.γ₂ * x 1,
    p.a * p.c * (x 0 + (1 - p.σ) * x 1) / (p.H - p.σ * x 1) * (p.V - x 2) - p.μ * x 2]

/-- The biologically relevant region `Ω`: nonnegative states with `I_h + Q_h ≤ H` and `I_v ≤ V`.
It is positively invariant under the flow (Theorem 1 of the source). -/
def Params.Omega (p : Params) : Set (Fin 3 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ p.H ∧ x 2 ≤ p.V}

/-- A **solution** on `[0, ∞)` of the system with the vector field `p.field`: a map `x` that is
continuous on `[0, ∞)` and has the derivative `p.field (x t)` at every `t > 0`. -/
def Params.IsSolution (p : Params) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t, 0 < t → HasDerivAt x (p.field (x t)) t

/-- The equilibrium `e` is **stable** relative to the set `S`: every solution that starts in `S`
close enough to `e` stays within a given distance of `e` for all times `t ≥ 0`. -/
def Params.IsStable (p : Params) (S : Set (Fin 3 → ℝ)) (e : Fin 3 → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, p.IsSolution x → x 0 ∈ S → dist (x 0) e < δ →
    ∀ t, 0 ≤ t → dist (x t) e < ε

/-- The equilibrium `e` is **locally asymptotically stable** relative to the set `S`: it is stable
relative to `S` and every solution that starts in `S` close enough to `e` tends to `e`. -/
def Params.IsLocallyAsymptoticallyStable (p : Params) (S : Set (Fin 3 → ℝ))
    (e : Fin 3 → ℝ) : Prop :=
  p.IsStable S e ∧ ∃ δ > 0, ∀ x, p.IsSolution x → x 0 ∈ S → dist (x 0) e < δ →
    Tendsto x atTop (𝓝 e)

/-- The equilibrium `e` is **globally asymptotically stable** relative to the set `S`: it is stable
relative to `S` and every solution that starts in `S` tends to `e`. -/
def Params.IsGloballyAsymptoticallyStable (p : Params) (S : Set (Fin 3 → ℝ))
    (e : Fin 3 → ℝ) : Prop :=
  p.IsStable S e ∧ ∀ x, p.IsSolution x → x 0 ∈ S → Tendsto x atTop (𝓝 e)

/-- The **basic reproduction number with quarantine**
`R₁₀ = √(a² b c m (θ (1 - σ) γ₁ + γ₂) / (μ γ₂ (θ γ₁ + (1 - θ) γ)))` with `m = V / H`: the spectral
radius of the next-generation matrix `F₁ V₁⁻¹` at the disease-free equilibrium, a square root
because an infection passes from humans to mosquitoes and back.

Source: Jin–Jin–Gao (2020), Section "Basic Reproduction Number". -/
noncomputable def Params.R₁₀ (p : Params) : ℝ :=
  Real.sqrt (p.a ^ 2 * p.b * p.c * (p.V / p.H) * (p.θ * (1 - p.σ) * p.γ₁ + p.γ₂) /
    (p.μ * p.γ₂ * (p.θ * p.γ₁ + (1 - p.θ) * p.γ)))

/-- The basic reproduction number `R₀` of the model in which quarantine does not reduce bites:
`R₁₀` with `σ = 0`. -/
noncomputable def Params.R₀ (p : Params) : ℝ :=
  { p with σ := 0 }.R₁₀

/-- For parameters in their ranges, `R₁₀ ≤ R₀`: quarantine that reduces bites does not raise the
reproduction number.

Source: Jin–Jin–Gao (2020), Section "Basic Reproduction Number" (derived here from the formulas). -/
theorem Params.R₁₀_le_R₀ {p : Params} (hp : p.IsValid) : p.R₁₀ ≤ p.R₀ := by
  obtain ⟨hθ₀, hθ₁⟩ := hp.θ_mem
  obtain ⟨hσ₀, hσ₁⟩ := hp.σ_mem
  have hd : 0 < p.θ * p.γ₁ + (1 - p.θ) * p.γ := by
    rcases hθ₀.eq_or_lt with h | h
    · rw [← h]; simpa using hp.γ_pos
    · have := mul_pos h hp.γ₁_pos
      have := mul_nonneg (sub_nonneg.2 hθ₁) hp.γ_pos.le
      linarith
  unfold Params.R₀ Params.R₁₀
  simp only
  apply Real.sqrt_le_sqrt
  have hden : 0 < p.μ * p.γ₂ * (p.θ * p.γ₁ + (1 - p.θ) * p.γ) :=
    mul_pos (mul_pos hp.μ_pos hp.γ₂_pos) hd
  have hpre : 0 ≤ p.a ^ 2 * p.b * p.c * (p.V / p.H) := by
    have := hp.H_pos
    have := hp.V_pos
    have := hp.a_pos
    have := hp.b_pos
    have := hp.c_pos
    positivity
  apply div_le_div_of_nonneg_right _ hden.le
  apply mul_le_mul_of_nonneg_left _ hpre
  have := mul_nonneg hθ₀ (mul_nonneg hσ₀ hp.γ₁_pos.le)
  nlinarith


/-- An **endemic equilibrium**: a zero of the vector field in `Ω` other than the disease-free
equilibrium `0`. -/
def Params.IsEndemic (p : Params) (e : Fin 3 → ℝ) : Prop :=
  e ∈ p.Omega ∧ p.field e = 0 ∧ e ≠ 0

end Domains.Biology.Epidemiology.RossMacdonaldQuarantine
