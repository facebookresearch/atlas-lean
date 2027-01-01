/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VectorBiasMalariaTreatment
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.ODE.Basic

/-!
# Stability and endemic equilibria in the vector-bias malaria model

The field and the next-generation threshold are defined in
`Domains.Biology.Epidemiology.VectorBiasMalariaTreatment`. This module records the nonlinear claims.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation on
malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
https://doi.org/10.1016/j.heliyon.2021.e06824, Sections 2–4.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.VectorBiasMalariaTreatment

/-- For every radius `ε > 0`, there is a `δ > 0` such that any solution of
system (1) starting within `δ` of `e` stays in the `ε`-ball throughout its solution interval
`[0, T]`.

Derived here: Stability is tested on arbitrary finite forward solution segments.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Theorem 1, for the stability notion. -/
def IsLyapunovStable (p : Params) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → State,
    IsIntegralCurveOn x (fun _ => field p) (Icc 0 T) → dist (x 0) e < δ →
    ∀ t ∈ Icc 0 T, dist (x t) e < ε

/-- For admissible parameters and a forward solution of system (1)
whose initial coordinates are nonnegative and whose initial human total is positive, all
coordinates stay nonnegative. The human and mosquito totals converge to `Λ_h / μ_h` and
`Λ_v / (μ_v + u₂)`, respectively.

Derived here: The exact limits follow by summing each pair of population equations;
Section 2 states boundedness, not these limit equations. A total initially above its limit need
not cross it in finite time. The positive initial human total excludes the singular face.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Section 2, nonnegativity and population bounds. -/
theorem_wanted nonneg_and_population_limits {p : Params} (hp : p.Admissible) {x : ℝ → State}
    (hx : IsIntegralCurveOn x (fun _ => field p) (Ici 0)) (hx₀ : 0 ≤ x 0)
    (hH₀ : 0 < x 0 0 + x 0 1) :
    (∀ t ≥ 0, 0 ≤ x t) ∧
    Tendsto (fun t => x t 0 + x t 1) atTop (𝓝 (p.lambdaH / p.muH)) ∧
    Tendsto (fun t => x t 2 + x t 3) atTop (𝓝 (p.lambdaV / vectorRemoval p))

/-- For admissible parameters and `R₀ < 1`, the disease-free equilibrium is
Lyapunov stable. Nearby states admit a forward solution on `[0, ∞)`, and every forward
solution from sufficiently nearby states tends to the equilibrium.

Derived here: The statement spells out local asymptotic stability using finite-segment
stability and existence and convergence of nearby forward trajectories.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Theorem 1, stability half. -/
theorem_wanted diseaseFree_locallyAsymptoticallyStable {p : Params} (hp : p.Admissible)
    (hR : reproductionNumber p < 1) :
    IsLyapunovStable p (diseaseFree p) ∧
    ∃ δ > 0,
      (∀ x₀, dist x₀ (diseaseFree p) < δ → ∃ x : ℝ → State,
        x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ => field p) (Ici 0)) ∧
      ∀ x : ℝ → State, IsIntegralCurveOn x (fun _ => field p) (Ici 0) →
        dist (x 0) (diseaseFree p) < δ → Tendsto x atTop (𝓝 (diseaseFree p))

/-- For admissible parameters and `R₀ > 1`, the disease-free equilibrium is
not Lyapunov stable.

Derived here: The statement reads instability as failure of finite-segment stability.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Theorem 1, instability half. -/
theorem_wanted diseaseFree_unstable {p : Params} (hp : p.Admissible)
    (hR : 1 < reproductionNumber p) : ¬ IsLyapunovStable p (diseaseFree p)

/-- An endemic equilibrium has all four compartments positive and its
vector field is zero.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Section 3.2, Equation (4). -/
def IsEndemicEquilibrium (p : Params) (x : State) : Prop := (∀ i, 0 < x i) ∧ field p x = 0

/-- The endemic-equilibrium polynomial. Write `H = Λ_h / μ_h`,
`M = Λ_v / (μ_v + u₂)`, `m = μ_v + u₂`, `D = H + (bias - 1) X`, `Q = m D + β_v bias X`,
and `T = 1 + a X`. The polynomial is
`m μ_h² (D Q ((μ_h + δ₀) T + u₁ δ₁) - β_h β_v bias M (H - X) T)`.

Derived here: The displayed factorization comes from clearing the equilibrium
denominators in system (1). Its cubic coefficient can vanish, e.g. if `a = 0` or `bias = 1`.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Equation (5). -/
noncomputable def endemicPolynomial (p : Params) : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let H := Polynomial.C (p.lambdaH / p.muH)
  let D := H + Polynomial.C (p.bias - 1) * X
  let Q := Polynomial.C (vectorRemoval p) * D + Polynomial.C (p.betaV * p.bias) * X
  let T := 1 + Polynomial.C p.a * X
  Polynomial.C (vectorRemoval p * p.muH ^ 2) *
    (D * Q * (Polynomial.C (p.muH + p.delta0) * T + Polynomial.C (p.u1 * p.delta1)) -
      Polynomial.C (p.betaH * p.betaV * p.bias * (p.lambdaV / vectorRemoval p)) * (H - X) * T)

/-- Reconstruction of `(S_h, I_h, S_v, I_v)` from the infected-human
coordinate `i`, using the equilibrium populations and the infected-mosquito balance.

Derived here: The infected-mosquito coordinate is solved from its equation in
system (1), using the fixed vector total.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, System (1) and Equation (4). -/
noncomputable def endemicState (p : Params) (i : ℝ) : State :=
  let H := p.lambdaH / p.muH
  let M := p.lambdaV / vectorRemoval p
  let D := H + (p.bias - 1) * i
  let Iv := p.betaV * p.bias * i * M / (vectorRemoval p * D + p.betaV * p.bias * i)
  ![H - i, i, M - Iv, Iv]

/-- For admissible parameters, endemic equilibria are precisely the
reconstructions of roots of the equilibrium polynomial whose infected-human coordinate
is strictly between zero and the equilibrium human total.

Derived here: The upper endpoint excludes algebraic roots with a nonpositive
susceptible-human coordinate in the page’s parameter range.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Section 3.2, Equations (4)–(5). -/
theorem_wanted endemicEquilibrium_iff {p : Params} (hp : p.Admissible) {x : State} :
    IsEndemicEquilibrium p x ↔
      0 < x 1 ∧ x 1 < p.lambdaH / p.muH ∧ (endemicPolynomial p).eval (x 1) = 0 ∧
      x = endemicState p (x 1)

/-- For admissible parameters, if `R₀ > 1` then system (1) has an endemic
equilibrium.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Theorem 2. -/
theorem_wanted exists_endemicEquilibrium {p : Params} (hp : p.Admissible)
    (hR : 1 < reproductionNumber p) : ∃ x, IsEndemicEquilibrium p x

/-- The parameter family from varying `β_h` with all other parameters fixed. Its
intended input is admissible fixed parameters and a nonnegative reproduction parameter `r`;
at `r = 0` it sets `β_h = 0`.

Derived here: the algebraic definition is total outside the intended parameter range.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Section 3.2, substitution `β_h*`; Equation (3). -/
noncomputable def atReproduction (p : Params) (r : ℝ) : Params :=
  { p with betaH := r ^ 2 * p.lambdaH * vectorRemoval p ^ 2 * humanRemoval p /
    (p.muH * p.bias * p.lambdaV * p.betaV) }

/-- For admissible parameters with positive hospital fraction and inequality
(6), varying `β_h` yields a backward bifurcation at `R₀ = 1`: a branch of polynomial roots
through `I_h = 0` with strictly negative derivative there, and exactly two distinct endemic
equilibria on a left neighborhood of the threshold.

Derived here: The inequality is given after multiplying both sides by the positive
denominator in (6); a positive hospital fraction is required for that form of the threshold.

Source: D. Aldila and M. Angelina, *Optimal control problem and backward bifurcation*
*on malaria transmission with vector bias*, Heliyon 7(4) (2021), e06824,
<https://doi.org/10.1016/j.heliyon.2021.e06824>, Equation (6) and Theorems 3–4. -/
theorem_wanted backwardBifurcation {p : Params} (hp : p.Admissible) (hu1 : 0 < p.u1)
    (ha : p.muH * humanRemoval p *
        (p.bias * p.betaV + (2 * p.bias - 1) * vectorRemoval p) <
      p.a * (vectorRemoval p * p.lambdaH * p.delta1 * p.u1)) :
    (∃ (i : ℝ → ℝ) (slope : ℝ), i 1 = 0 ∧ slope < 0 ∧ HasDerivAt i slope 1 ∧
      ∀ᶠ r in 𝓝 (1 : ℝ), (endemicPolynomial (atReproduction p r)).eval (i r) = 0) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ r ∈ Ioo (1 - ε) 1,
      ∃ x y, x ≠ y ∧ IsEndemicEquilibrium (atReproduction p r) x ∧
        IsEndemicEquilibrium (atReproduction p r) y ∧
        ∀ z, IsEndemicEquilibrium (atReproduction p r) z → z = x ∨ z = y

end Domains.Biology.Epidemiology.VectorBiasMalariaTreatment
