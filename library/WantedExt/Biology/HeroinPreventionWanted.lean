/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.HeroinPrevention
public import Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
public import Mathlib.Algebra.Polynomial.Reverse
public import MathlibExt.Analysis.ODE.LaSalle
public import MathlibExt.Analysis.ODE.LinearizedSpectralStability
public import MathlibExt.LinearAlgebra.HurwitzTransform

@[expose] public section

namespace Domains.Biology.Epidemiology.HeroinPrevention

open MathlibExt.Analysis.ODE
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted (LocallyAsymptoticallyStable)
open WantedExt.Biology.WilsonCowanStabilityWanted (jacobian)
open NonlinearIncidenceGlobalStability (GloballyStable)

/-- Local asymptotic stability in the ambient five-dimensional space: forward solutions
exist from every sufficiently near state, the equilibrium is Lyapunov stable and all
sufficiently near initial states give convergence to it. -/
def LocallyStableAt (q : Params) (e : State) : Prop :=
  field q e = 0 ∧
  (∃ r > 0, ∀ y ∈ Metric.ball e r, ∃ x : ℝ → State,
    x 0 = y ∧ IsIntegralCurveOn x (fun _ => field q) (Set.Ici 0)) ∧
  LocallyAsymptoticallyStable (field q) Set.univ e

/-- An endemic equilibrium has a positive population of untreated users and is a stationary
point of the model in the feasible region. -/
def Endemic (q : Params) (e : State) : Prop :=
  e ∈ region q ∧ 0 < e 1 ∧ field q e = 0

/-- The five leading Hurwitz determinants of the characteristic polynomial of the Jacobian
at `e` are positive. For `X⁵ + c₁ X⁴ + ⋯ + c₅`, the first two rows start `c₁, c₃, c₅` and
`1, c₂, c₄`, padded with zeros; transform index `n` gives the minor of size `n + 1`. -/
def SatisfiesRouthHurwitz (q : Params) (e : State) : Prop :=
  let c := (jacobian (field q) e).charpoly.reverse.coeff
  ∀ n : ℕ, n < 5 → 0 < MetaMathlibExt.hurwitzTransform (fun j => c (2 * j + 1))
    (fun j => c (2 * j)) n

/-- **Thresholds for the heroin epidemic with information-driven prevention.** Take
nonnegative parameters with natural mortality `μ` and information decay `a₀` positive.
The nonnegative states with `S + U₁ + U₂ + E ≤ Λ / μ` and `Z ≤ a Λ / (a₀ μ)` form a
positively invariant region `D`: each admits a global forward solution in `D`, and every
solution starting there stays there throughout its forward interval.

The heroin-free equilibrium `E₀ = (Λ / μ, 0, 0, 0, 0)` belongs to `D`. With `U₁` the sole
compartment generating initiations, `R₀ = β₁ Λ / (μ (μ + δ₁ + p))` by `reproductionNumber_eq`.
If `R₀ < 1`, `E₀` is locally asymptotically stable. If `β₁ Λ / (μ (μ + δ₁)) < 1`, it is
Lyapunov stable in `D` and attracts all forward solutions there. If `R₀ > 1`, an endemic
equilibrium exists and every such equilibrium satisfying the five strict Routh–Hurwitz
conditions is locally asymptotically stable.

Source: [P. T. Sowndarrajan, L. Shangerganesh, A. Debbouche and D. F. M. Torres,
*Optimal control of a heroin epidemic mathematical model*
(§2 and Theorems 3.1–3.3) (not read; unverified)][sowndarrajan2021heroin]. -/
theorem_wanted heroin_epidemic_threshold (q : Params) (hμ : 0 < q.μ) (ha₀ : 0 < q.a₀) :
    IsForwardInvariant (field q) (region q) ∧
    (∀ T ≥ 0, ∀ x : ℝ → State, IsIntegralCurveOn x (fun _ => field q) (Set.Icc 0 T) →
      x 0 ∈ region q → x T ∈ region q) ∧
    free q ∈ region q ∧ field q (free q) = 0 ∧
    reproductionNumber q = (q.β₁ : ℝ) * q.Λ / ((q.μ : ℝ) * (q.μ + q.δ₁ + q.p : ℝ)) ∧
    (reproductionNumber q < 1 → LocallyStableAt q (free q)) ∧
    ((q.β₁ : ℝ) * q.Λ / ((q.μ : ℝ) * (q.μ + q.δ₁ : ℝ)) < 1 →
      GloballyStable (field q) (region q) (region q) (free q)) ∧
    (1 < reproductionNumber q → (∃ e, Endemic q e) ∧
      ∀ e, Endemic q e → SatisfiesRouthHurwitz q e → LocallyStableAt q e)

end Domains.Biology.Epidemiology.HeroinPrevention
