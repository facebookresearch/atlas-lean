/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Domains.Biology.Dynamics.MichaelisMenten
public import PhyslibExt.FluidDynamics.Hydraulics.PoiseuilleSeries

/-!
# Tubuloglomerular feedback with a compliant thick ascending limb

A short-loop nephron is modelled from its loop bend to its collecting-duct outlet. Pressure,
flow and radius obey Poiseuille flow along a compliant tube, chloride is transported along the
thick ascending limb, and a delayed feedback on the macula-densa chloride level sets the inflow
pressure. For a positive viscosity and a positive full tubule length, and with all other data
free, this file defines which fields solve that model, and realizes the wanted specification
`compliantTGFModel` from that definition.

## Main definitions

* `compliantTGFSolution`: the solution predicate of the model for parameters with `μ` and `L₀`
  positive and no other restriction on the parameters, the profiles or the feedback target.
* `compliantTGFModel`: the wanted specification, whose feedback target is the macula-densa value
  of supplied steady reference profiles.

## Implementation notes

The declarations keep the namespace `WantedExt.Biology.TubuloglomerularFeedbackWanted` in which
they were stated, so their full names match the pages. The construction uses none of the
assumptions `hRₒ`, `hKM`, `hβ`, `hCₑ` and `href` of `compliantTGFModel`. Those binders are kept
verbatim from the wanted statement, and the linters for unused arguments are silenced on that
declaration only.

## References

* [A. T. Layton, *Feedback-mediated dynamics in a model of a compliant thick ascending limb*
  (Section 2.1, equations (1)–(5))][layton2010feedback]: the model.
-/

@[expose] public section

namespace WantedExt.Biology.TubuloglomerularFeedbackWanted

open Set
open FluidDynamics.Hydraulics.PoiseuilleSeries
open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- Joint continuous differentiability on the closed spatial interval and all real times. -/
def IsC1Field (length : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun z : ℝ × ℝ => f z.1 z.2) (Icc 0 length ×ˢ univ)

/-- `P`, `Q` and `R` are jointly C¹ on `[0, L₀] × ℝ` and `C` on `[0, L] × ℝ` (`IsC1Field`).
For every `x ∈ [0, L₀]` and real `t`: `R x t > 0`, `R x t = α (P x t − Pₑ x) + β x`
(so `∂R/∂P = α`), `∂P/∂x = −8 μ Q / (π R⁴)` and `∂Q/∂x = −2 π R α ∂P/∂t`, with spatial
derivatives taken within `[0, L₀]`. For every `x ∈ [0, L]` and real `t`: `C x t ≥ 0` and
`π R² ∂C/∂t = −2 π R C ∂R/∂t − Q ∂C/∂x − 2 π Rₒ (Vmax C / (KM + C) + κ (C − Cₑ x))`,
with `∂C/∂x` taken within `[0, L]`. -/
def SatisfiesBalances (μ α L L₀ Rₒ Vmax KM κ : ℝ) (Pₑ β Cₑ : ℝ → ℝ)
    (hμ : 0 < μ) (hL₀ : 0 < L₀) (P Q R C : ℝ → ℝ → ℝ) : Prop :=
  IsC1Field L₀ P ∧ IsC1Field L₀ Q ∧ IsC1Field L₀ R ∧ IsC1Field L C ∧
    (∀ x ∈ Icc 0 L₀, ∀ t : ℝ, ∃ hR : 0 < R x t,
      R x t = α * (P x t - Pₑ x) + β x ∧
      HasDerivAt (fun p : ℝ => α * (p - Pₑ x) + β x) α (P x t) ∧
      HasDerivWithinAt (fun y => P y t)
        (-Tube.gradient
          { viscosity := μ, length := L₀, radius := R x t,
            viscosity_pos := hμ, length_pos := hL₀, radius_pos := hR }
          (Q x t)) (Icc 0 L₀) x ∧
      HasDerivWithinAt (fun y => Q y t)
        (-2 * Real.pi * R x t * α * deriv (fun s => P x s) t) (Icc 0 L₀) x) ∧
    (∀ x ∈ Icc 0 L, ∀ t : ℝ,
      0 ≤ C x t ∧
      Real.pi * R x t ^ 2 * deriv (fun s => C x s) t =
        -2 * Real.pi * R x t * C x t * deriv (fun s => R x s) t -
          Q x t * derivWithin (fun y => C y t) (Icc 0 L) x -
          2 * Real.pi * Rₒ * (mmRate Vmax KM (C x t) + κ * (C x t - Cₑ x)))

/-- **Solutions of the compliant thick-ascending-limb feedback model, for positive viscosity and
tubule length.** Take a viscosity $\mu > 0$, a tubule length $L_0 > 0$, a thick-ascending-limb
length $L$, a compliance $\alpha$, a transport radius $R_o$, transport constants $V_{\max}$, $K_M$
and $\kappa$, boundary values $C_o$, $P_0$ and $P_1$, feedback constants $K_1$, $K_2$ and $\tau$,
a feedback target $C_{op}$, and spatial profiles $P_e$, $\beta$ and $C_e$, with no other condition
on any of them. Pressure $P$, flow $Q$, radius $R$ and chloride concentration $C$, real functions
of position $x$ and time $t$, are a solution when:
* $P$, $Q$ and $R$ are jointly continuously differentiable on $[0, L_0] \times \mathbb{R}$, and
  $C$ on $[0, L] \times \mathbb{R}$;
* for $0 \le x \le L_0$ and every $t$, $R > 0$, $R = \alpha (P - P_e(x)) + \beta(x)$,
  $\partial P / \partial x = -8 \mu Q / (\pi R^4)$ and
  $\partial Q / \partial x = -2 \pi R \alpha \, \partial P / \partial t$;
* for $0 \le x \le L$ and every $t$, $C \ge 0$ and
  $$\pi R^2 \frac{\partial C}{\partial t} = -2 \pi R C \frac{\partial R}{\partial t}
    - Q \frac{\partial C}{\partial x}
    - 2 \pi R_o \left(\frac{V_{\max} C}{K_M + C} + \kappa (C - C_e(x))\right);$$
* for every $t$, $C(0, t) = C_o$, $P(L_0, t) = P_1$ and
  $P(0, t) = P_0 + K_1 \tanh(K_2 (C_{op} - C(L, t - \tau)))$.

Spatial derivatives are taken within the closed intervals. A time derivative, and a spatial
derivative of the concentration within $[0, L]$, is zero at a point where the function is not
differentiable, and a division by zero gives zero.

Source: introduced here, for the model of [A. T. Layton, *Feedback-mediated dynamics in a model
of a compliant thick ascending limb* (Section 2.1, equations (1)–(5))][layton2010feedback], which
is stated there for a thick ascending limb $[0, L]$ inside the tubule $[0, L_0]$ with
$L \le L_0$, base-case parameter values given in its Table 1, and the target $C_{op}$ the steady
concentration at the macula densa when $P(0, t) = P_0$; the regularity and positivity conditions
are those of the page "Tubuloglomerular feedback model with a compliant thick ascending limb",
whose assumptions $\mu > 0$ and $L_0 > 0$ are kept here, while its other assumptions on the data are
dropped. -/
def compliantTGFSolution (μ α L L₀ Rₒ Vmax KM κ Cₒ P₀ P₁ K₁ K₂ τ Cₒₚ : ℝ) (Pₑ β Cₑ : ℝ → ℝ)
    (hμ : 0 < μ) (hL₀ : 0 < L₀) :
    (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop :=
  fun P Q R C => SatisfiesBalances μ α L L₀ Rₒ Vmax KM κ Pₑ β Cₑ hμ hL₀ P Q R C ∧
    ∀ t : ℝ, C 0 t = Cₒ ∧ P L₀ t = P₁ ∧
      P 0 t = P₀ + K₁ * Real.tanh (K₂ * (Cₒₚ - C L (t - τ)))

-- The construction is `compliantTGFSolution`, with the feedback target `Cref L`; it uses none of
-- the assumptions `hRₒ`, `hKM`, `hβ`, `hCₑ` and `href`, which are kept verbatim from the wanted
-- statement.
set_option linter.unusedVariables false in
/-- The solution predicate for tubuloglomerular feedback in one short-loop nephron with a
pressure-compliant thick ascending limb. The full tubule is `[0, L₀]`, the TAL is `[0, L]`,
and the macula densa is at `L`. Solutions are jointly C¹ and obey the balances pointwise,
fixed inflow chloride `Cₒ`, fixed terminal pressure `P₁`, and delayed hyperbolic-tangent
feedback about `P₀`, with signed gain `K₁`, sensitivity `K₂`, and time shift `τ`, a delay when
`τ > 0`.
`Pₑ`, `β`, and `Cₑ` are prescribed spatial data; `Rₒ` is the prescribed steady-state radius
in the transport perimeter, while storage and changing volume use instantaneous `R`.

The supplied time-independent reference profiles satisfy the same balances and fixed
boundaries with inflow pressure `P₀`. Thus the feedback target `Cₒₚ` is `Cref L`, a separate
role from the inflow value `Cₒ`; their values may agree. This specifies a model, without asserting
existence, uniqueness, or stability. Time ranges over all reals, including the history evaluated at
`t - τ`; no initial-value or history-extension theorem is asserted.

Source: A. T. Layton, "Feedback-mediated dynamics in a model of a compliant thick ascending
limb", Mathematical Biosciences 228(2) (2010), 185–194,
https://doi.org/10.1016/j.mbs.2010.10.002. Edition: accepted author manuscript, PMC2991496,
Section 2.1, equations (1)–(5), with the stated domain and C¹ solution restrictions. -/
@[nolint unusedArguments]
public def compliantTGFModel
    (μ α L L₀ Rₒ Vmax KM κ Cₒ P₀ P₁ K₁ K₂ τ : ℝ) (Pₑ β Cₑ : ℝ → ℝ)
    (hμ : 0 < μ) (hRₒ : 0 < Rₒ) (hL : 0 < L) (hLL₀ : L ≤ L₀) (hKM : 0 < KM)
    (hβ : ContDiffOn ℝ 1 (fun x => β x - α * Pₑ x) (Icc 0 L₀))
    (hCₑ : ContinuousOn Cₑ (Icc 0 L))
    (Pref Qref Rref Cref : ℝ → ℝ)
    (href : SatisfiesBalances μ α L L₀ Rₒ Vmax KM κ Pₑ β Cₑ hμ
        (lt_of_lt_of_le hL hLL₀)
        (fun x _ => Pref x) (fun x _ => Qref x) (fun x _ => Rref x) (fun x _ => Cref x) ∧
      Cref 0 = Cₒ ∧ Pref L₀ = P₁ ∧ Pref 0 = P₀) :
    { isSolution : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) →
        (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop //
      ∀ P Q R C : ℝ → ℝ → ℝ, isSolution P Q R C ↔
        SatisfiesBalances μ α L L₀ Rₒ Vmax KM κ Pₑ β Cₑ hμ
          (lt_of_lt_of_le hL hLL₀) P Q R C ∧
        ∀ t : ℝ, C 0 t = Cₒ ∧ P L₀ t = P₁ ∧
          P 0 t = P₀ + K₁ * Real.tanh (K₂ * (Cref L - C L (t - τ))) } :=
  ⟨compliantTGFSolution μ α L L₀ Rₒ Vmax KM κ Cₒ P₀ P₁ K₁ K₂ τ (Cref L) Pₑ β Cₑ hμ
      (lt_of_lt_of_le hL hLL₀),
    fun _ _ _ _ => Iff.rfl⟩

end WantedExt.Biology.TubuloglomerularFeedbackWanted
