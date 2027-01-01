/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Analysis.ODE.DiscreteDelay
public import MathlibExt.Dynamics.DelayEquilibriumStability

/-!
# Tumour-free equilibria with delayed immune recruitment

The target gives both characteristic determinants, a sufficient condition for local asymptotic
stability with normal cells present and instability in their absence. The delay may be zero.
-/

public section

namespace WantedExt.Biology.Dynamics.DelayedTumourImmune

open Set
open MathlibExt.Analysis.ODE.DiscreteDelay (IsDelaySolution)
open MathlibExt.Dynamics.DelayEquilibriumStability (IsLocallyAsymptoticallyStable IsLyapunovStable)

/-- **Cell rates without treatment.** For real coefficients, current state $x=(E,T,N)$ and
past state $y=(E_d,T_d,N_d)$ in $\mathbb R^3$, the rates of change of effector, tumour and
normal cells, respectively, are

$$
\left(\sigma+\frac{\rho E_d T_d}{\eta+T_d}-\mu E_d T_d-\delta E,\;
 r_2 T(1-\beta T)-nET-c_1 NT,\; r_3 N(1-N)-c_2 TN\right).
$$

The normal-cell coefficient $\beta_2$ is one. The fraction is zero at a zero denominator;
for $\eta>0$ and $T_d\ge 0$ its denominator is positive.

Source: ATLAS, *Tumour-free equilibrium threshold of the delayed tumour-immune-normal cell model*
(Model), citing [F. A. Rihan et al., *Delay differential model for tumour-immune response with
chemoimmunotherapy and optimal control*, Computational and Mathematical Methods in Medicine (2014),
982978 (Section 3.1, Eqs. (12)-(13); Section 3.2) (not read; unverified)][rihan2014delay]. -/
noncomputable def cellRates (σ ρ η μ δ r₂ β n c₁ r₃ c₂ : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ + ρ * y 0 * y 1 / (η + y 1) - μ * y 0 * y 1 - δ * x 0,
    r₂ * x 1 * (1 - β * x 1) - n * x 0 * x 1 - c₁ * x 2 * x 1,
    r₃ * x 2 * (1 - x 2) - c₂ * x 1 * x 2]

/-- **Tumour-free equilibrium threshold.** Fix positive model coefficients and a delay $\tau\ge0$.
Let $x=(E,T,N)$ solve $x'(t)=F(x(t),x(t-\tau))$ with the drug-free rates `cellRates`,
continuous nonnegative history on $[-\tau,0]$ and right derivative at $t\ge0$. Histories are
extended constantly to the left of $-\tau$, so the history distance is the uniform distance
on this interval, using the maximum norm on states.

At the equilibrium $E_0=(\sigma/\delta,0,1)$ the delayed Jacobian can be nonzero only in the
entry from tumour to effector cells. The characteristic determinant at an equilibrium $q$ is
$\det(zI-D_1F(q,q)-e^{-z\tau}D_2F(q,q))$. Its roots at $E_0$, with multiplicity, are
$-\delta$, $r_2-n\sigma/\delta-c_1$ and $-r_3$. If $r_2<n\sigma/\delta+c_1$, then $E_0$ is
locally asymptotically stable: sufficiently close histories admit forward solutions, the
solutions are Lyapunov stable about $E_0$ and those starting sufficiently close tend to $E_0$.

The lethal equilibrium $(\sigma/\delta,0,0)$ is not Lyapunov stable. Its characteristic roots
are $-\delta$, $r_2-n\sigma/\delta$ and $r_3$, a saddle in the sense of roots of both signs,
without requiring the middle root to be nonzero.

Source: ATLAS, *Tumour-free equilibrium threshold of the delayed tumour-immune-normal cell model*
(Model and Statement), citing [F. A. Rihan et al., *Delay differential model for tumour-immune
response with chemoimmunotherapy and optimal control*, Computational and Mathematical Methods
in Medicine (2014), 982978
(Section 3.1, Eqs. (12)-(13); Section 3.2) (not read; unverified)][rihan2014delay]. -/
theorem_wanted tumourFree_threshold (σ ρ η μ δ r₂ β n c₁ r₃ c₂ τ : ℝ)
    (hσ : 0 < σ) (hρ : 0 < ρ) (hη : 0 < η) (hμ : 0 < μ) (hδ : 0 < δ)
    (hr₂ : 0 < r₂) (hβ : 0 < β) (hn : 0 < n) (hc₁ : 0 < c₁) (hr₃ : 0 < r₃)
    (hc₂ : 0 < c₂) (hτ : 0 ≤ τ) :
    let F := cellRates σ ρ η μ δ r₂ β n c₁ r₃ c₂
    let E₀ := ![σ / δ, 0, 1]
    let L := ![σ / δ, 0, 0]
    let A := fun q : Fin 3 → ℝ => (fderiv ℝ (fun x => F x q) q).toLinearMap.toMatrix'
    let B := fun q : Fin 3 → ℝ => (fderiv ℝ (F q) q).toLinearMap.toMatrix'
    let Δ := fun (q : Fin 3 → ℝ) (z : ℂ) =>
      z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (A q).map Complex.ofReal -
        Complex.exp (-z * τ) • (B q).map Complex.ofReal
    let Sol := fun x : ℝ → Fin 3 → ℝ =>
      IsDelaySolution (fun _ u v => F u (v ())) (fun _ : Unit => τ) τ x x ∧
      (∀ s ∈ Icc (-τ) 0, 0 ≤ x s) ∧ ∀ s ≤ -τ, x s = x (-τ)
    F E₀ E₀ = 0 ∧
      (∀ i j, i ≠ 0 ∨ j ≠ 1 → B E₀ i j = 0) ∧
      (∀ z : ℂ, (Δ E₀ z).det = (z + δ) * (z - (r₂ - n * σ / δ - c₁ : ℝ)) * (z + r₃)) ∧
      (r₂ < n * σ / δ + c₁ →
        IsLocallyAsymptoticallyStable Sol E₀ ∧
        ∃ r > 0, ∀ φ : ℝ → Fin 3 → ℝ, ContinuousOn φ (Icc (-τ) 0) →
          (∀ s ∈ Icc (-τ) 0, 0 ≤ φ s ∧ dist (φ s) E₀ < r) →
          ∃ x, Sol x ∧ EqOn x φ (Icc (-τ) 0)) ∧
      F L L = 0 ∧
      (∀ z : ℂ, (Δ L z).det = (z + δ) * (z - (r₂ - n * σ / δ : ℝ)) * (z - r₃)) ∧
      ¬ IsLyapunovStable Sol L

end WantedExt.Biology.Dynamics.DelayedTumourImmune
