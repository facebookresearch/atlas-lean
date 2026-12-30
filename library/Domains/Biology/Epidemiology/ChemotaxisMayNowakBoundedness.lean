/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Lipschitz
import MathlibExt.Analysis.PDE.HeatKernel

/-!
# Global boundedness of the chemotaxis May–Nowak model under mildly saturated conversion

On a smooth bounded domain `Ω ⊂ ℝⁿ`, uninfected cells `u`, infected cells `v` and virus particles
`w` obey

  `u_t = Δu - ∇·(u∇v) - u - f(u)w + κ`, `v_t = Δv - v + f(u)w`, `w_t = Δw - w + v`

with homogeneous Neumann boundary conditions. Here `κ ≥ 0`, and `f ∈ C¹([0,∞))` satisfies
`f ≥ 0`, `f(0) = 0` and `f(s) ≤ K_f s^α` for all `s ≥ 1`, with `K_f > 0` and `α ∈ ℝ`.

## Main definitions

All in the namespace `WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted`:

* `MemW1InftyOn`: membership in `W^{1,∞}(Ω)` by weak partial derivatives;
* `signedDist` and `IsSmoothBoundedDomain`: signed distance and smooth bounded domains;
* `gradWithin`, `hessWithin`, `timeDeriv`: classical derivatives up to the boundary;
* `IsClassicalSolution`, `IsNonnegativeSolution`, `IsBoundedSolution`: the solution class, and
  nonnegativity and uniform-in-time boundedness of a solution.

## Main results

`WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted.exists_unique_globalBounded_of_subcritical`

If `n ≥ 1` and `α < 2/n`, then for all nonnegative `u0, w0 ∈ C⁰(closure Ω)` and every nonnegative
`v0 ∈ W^{1,∞}(Ω)` that is continuous on `closure Ω`, the system has a unique nonnegative global
classical solution, and this solution is bounded uniformly in time.

## Proof

The heat flow with Neumann conditions is built from the parametrix `H_t(x) + χ(x) H_t(ρ x)`,
where `H_t` is the whole-space heat flow of the data extended by zero, `ρ` is the reflection in
`∂Ω` along the gradient of the signed distance and `χ` is a cutoff. The parametrix satisfies the
Neumann condition exactly, and its error is an integrable-in-time Gaussian kernel, so a Volterra
equation gives classical solutions of linear problems with a drift. A Green identity against the
same kernel, in the adjoint variable, gives sup bounds, Hölder bounds and uniqueness.

For a truncated conversion term a fixed point on Hölder functions gives a solution on `[0, T]`,
and a minimum principle gives nonnegativity. Mass bounds and Gaussian averages of `f(u)w` then
bound `u`, `v`, `w` and `∇v` independently of the truncation and of `T`, after `α` has been
raised to a value in `(1/n, 2/n)`. So the truncation is inactive and the solutions on `[0, T]` fit
together. A competing solution has a bounded `∇v` by comparison with the solution constructed here
and then agrees with it by the stability estimate for the system. The initial trace of `∇v` in
`L^q` follows from almost everywhere convergence at the points of differentiability of the
Lipschitz function `v0`.

Source: Mario Fuest, "Boundedness enforced by mildly saturated conversion in a
chemotaxis-May-Nowak model for virus infection", arXiv:1809.10960 (2018), system (P) and
Theorem 1.1 in Section 1; published in Journal of Mathematical Analysis and Applications
472(2) (2019), 1729–1740.
-/

@[expose] public section

namespace WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted

open Laplacian MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

/-- Membership in `W^{1,∞}(Ω)`: `v ∈ L^∞(Ω)` with every first weak partial
derivative in `L^∞(Ω)`. -/
def MemW1InftyOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp v ∞ (volume.restrict Ω) ∧
    ∀ i : Fin n, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp g ∞ (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v g

/-- Signed distance to the boundary of `Ω`: the distance to the complement of `Ω` minus the
distance to `Ω`, `d(y) = dist(y, Ωᶜ) - dist(y, Ω)`. -/
noncomputable def signedDist {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist y Ωᶜ - Metric.infDist y Ω

/-- Smooth bounded domain in `ℝⁿ`: nonempty connected open bounded set whose
signed distance is `C^∞` on an open neighbourhood of the boundary, with unit
gradient at every boundary point. -/
def IsSmoothBoundedDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
    ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ frontier Ω ⊆ U ∧
      ContDiffOn ℝ ∞ (signedDist Ω) U ∧
      ∀ x ∈ frontier Ω, ‖gradient (signedDist Ω) x‖ = 1

/-- First spatial partial derivative within `closure Ω`: the `i`-th component of
`fderivWithin` on `closure Ω`. On the open set `Ω` it agrees with `partialDeriv`
for differentiable slices; at boundary points it is the one-sided derivative.
Its value is `0` in direction `e i` when not differentiable within. -/
noncomputable def gradWithin {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  (fderivWithin ℝ (fun y => u (y, t)) (closure Ω) x)
    (EuclideanSpace.single i (1 : ℝ))

/-- Second spatial partial derivatives within `closure Ω`: the `j`-th component
of `fderivWithin` of `gradWithin Ω u t · i` on `closure Ω`. -/
noncomputable def hessWithin {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  (fderivWithin ℝ (fun y => gradWithin Ω u t y i) (closure Ω) x)
    (EuclideanSpace.single j (1 : ℝ))

/-- Time derivative of the time slice at `x`: `∂ₜu(x,t)`. Its value is `0`
when the slice is not differentiable at `t`. -/
noncomputable def timeDeriv {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun s => u (x, s)) t

/-- Classical solution of the chemotaxis May-Nowak system (P) with homogeneous
Neumann boundary conditions and initial data `u0, v0, w0`: continuous on
`closure Ω × [0,∞)`; `C^2` in space on `Ω` and on `closure Ω` for each `t > 0`;
`C^1` in time on `(0,∞)` for each `x ∈ closure Ω`; jointly `C^{2,1}` up to the
spatial boundary for `t > 0` (first and second spatial within-derivatives and
time derivatives are jointly continuous on `closure Ω × (0,∞)`); `v` satisfies
the source's time continuity into `W^{1,q}(Ω)` for `q > n` via the stand-in
that its spatial within-gradients are Cauchy in `L^q(Ω)` as `t → 0+`
(for bounded `Ω`, `L^q` continuity at positive times follows from joint continuity);
satisfying the three equations pointwise on `Ω × (0,∞)`; zero normal derivative
on `∂Ω × (0,∞)` via `fderivWithin` on `closure Ω` paired with the inward
signed-distance gradient; and the initial conditions on `closure Ω`.
The chemotaxis term `∇·(u∇v)` is written in product-rule form
`⟨∇u,∇v⟩ + u Δv`, which agrees with the divergence form for `C^2` functions.

Source: M. Fuest, Boundedness enforced by mildly saturated conversion in a chemotaxis-May-Nowak
model for virus infection, arXiv:1809.10960, system (P) in Section 1 and the solution class of
Theorem 1.1, stated there for a smooth bounded domain. -/
def IsClassicalSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : ℝ → ℝ) (κ : ℝ)
    (u0 v0 w0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure Ω ×ˢ Set.Ici 0) ∧
  ContinuousOn v (closure Ω ×ˢ Set.Ici 0) ∧
  ContinuousOn w (closure Ω ×ˢ Set.Ici 0) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => u (y, t)) Ω) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => v (y, t)) Ω) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => w (y, t)) Ω) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => u (y, t)) (closure Ω)) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => v (y, t)) (closure Ω)) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => w (y, t)) (closure Ω)) ∧
  (∀ x ∈ closure Ω, ContDiffOn ℝ 1 (fun s => u (x, s)) (Set.Ioi 0)) ∧
  (∀ x ∈ closure Ω, ContDiffOn ℝ 1 (fun s => v (x, s)) (Set.Ioi 0)) ∧
  (∀ x ∈ closure Ω, ContDiffOn ℝ 1 (fun s => w (x, s)) (Set.Ioi 0)) ∧
  (∀ i : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => gradWithin Ω u p.2 p.1 i)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => gradWithin Ω v p.2 p.1 i)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => gradWithin Ω w p.2 p.1 i)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i j : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => hessWithin Ω u p.2 p.1 i j)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i j : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => hessWithin Ω v p.2 p.1 i j)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  (∀ i j : Fin n, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ => hessWithin Ω w p.2 p.1 i j)
    (closure Ω ×ˢ Set.Ioi 0)) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeDeriv u p.1 p.2)
    (closure Ω ×ˢ Set.Ioi 0) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeDeriv v p.1 p.2)
    (closure Ω ×ˢ Set.Ioi 0) ∧
  ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => timeDeriv w p.1 p.2)
    (closure Ω ×ˢ Set.Ioi 0) ∧
  (∀ q : ℝ, (n : ℝ) < q → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < δ → 0 < t₂ → t₂ < δ →
      ∀ i : Fin n, eLpNorm
        (fun x => gradWithin Ω v t₁ x i - gradWithin Ω v t₂ x i)
        (ENNReal.ofReal q) (volume.restrict Ω) < ENNReal.ofReal ε) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    deriv (fun s => u (x, s)) t =
      Δ (fun y => u (y, t)) x -
        (⟪gradient (fun y => u (y, t)) x, gradient (fun y => v (y, t)) x⟫_ℝ +
          u (x, t) * Δ (fun y => v (y, t)) x) -
        u (x, t) - f (u (x, t)) * w (x, t) + κ) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    deriv (fun s => v (x, s)) t =
      Δ (fun y => v (y, t)) x - v (x, t) + f (u (x, t)) * w (x, t)) ∧
  (∀ x ∈ Ω, ∀ t : ℝ, 0 < t →
    deriv (fun s => w (x, s)) t =
      Δ (fun y => w (y, t)) x - w (x, t) + v (x, t)) ∧
  (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    (fderivWithin ℝ (fun y => u (y, t)) (closure Ω) x)
      (gradient (signedDist Ω) x) = 0) ∧
  (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    (fderivWithin ℝ (fun y => v (y, t)) (closure Ω) x)
      (gradient (signedDist Ω) x) = 0) ∧
  (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t →
    (fderivWithin ℝ (fun y => w (y, t)) (closure Ω) x)
      (gradient (signedDist Ω) x) = 0) ∧
  ∀ x ∈ closure Ω, u (x, 0) = u0 x ∧ v (x, 0) = v0 x ∧ w (x, 0) = w0 x

/-- Nonnegativity on `closure Ω × [0,∞)`. -/
def IsNonnegativeSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∀ x ∈ closure Ω, ∀ t ∈ Set.Ici (0 : ℝ),
    0 ≤ u (x, t) ∧ 0 ≤ v (x, t) ∧ 0 ≤ w (x, t)

/-- Uniform-in-time boundedness: there is `C > 0` with
`‖u(·,t)‖_{L^∞} + ‖v(·,t)‖_{W^{1,∞}} + ‖w(·,t)‖_{L^∞} < C` for all `t > 0`,
where the `W^{1,∞}` norm uses the classical spatial derivatives (which agree
with the weak derivatives for classical solutions). Norms are `eLpNorm`
with `∞` on `Ω`; the bound `< ofReal C` forces each to be finite. -/
def IsBoundedSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
    eLpNorm (fun y => u (y, t)) ∞ (volume.restrict Ω) +
      (eLpNorm (fun y => v (y, t)) ∞ (volume.restrict Ω) +
        ∑ i, eLpNorm (partialDeriv i (fun y => v (y, t))) ∞
          (volume.restrict Ω)) +
      eLpNorm (fun y => w (y, t)) ∞ (volume.restrict Ω) < ENNReal.ofReal C

end WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted

end

section

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set

private noncomputable def gc : ℝ := (√(π / (1 / 4)))⁻¹

private lemma gc_pos : 0 < gc := by unfold gc; positivity

private lemma gc_le : gc ≤ 1 := by
  unfold gc
  apply inv_le_one_of_one_le₀
  rw [Real.one_le_sqrt, le_div_iff₀ (by norm_num)]
  linarith [Real.two_le_pi]

/-- Gaussian density -/
private noncomputable def gd (s : ℝ) : ℝ := gc * exp (-(1 / 4) * s ^ 2)

private lemma gd_pos (s : ℝ) : 0 < gd s := mul_pos gc_pos (exp_pos _)
private lemma gd_neg (s : ℝ) : gd (-s) = gd s := by simp [gd]
private lemma continuous_gd : Continuous gd := by unfold gd; fun_prop

private lemma hasDerivAt_gd (s : ℝ) : HasDerivAt gd (-(s / 2) * gd s) s := by
  have h1 : HasDerivAt (fun s : ℝ => -(1 / 4) * s ^ 2) (-(1 / 4) * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul (-(1 / 4 : ℝ))
  refine (h1.exp.const_mul gc).congr_deriv ?_
  simp only [gd]; ring

/-- moments of the density -/
private lemma gd_moment (s : ℝ) : (1 + |s| + s ^ 2 + |s| ^ 3 + s ^ 4) * gd s ≤ 200 := by
  have h1 : 1 + s ^ 2 / 4 + (s ^ 2 / 4) ^ 2 / 2 ≤ exp (s ^ 2 / 4) :=
    quadratic_le_exp_of_nonneg (by positivity)
  have h2 : 1 + |s| + s ^ 2 + |s| ^ 3 + s ^ 4 ≤ 200 * exp (s ^ 2 / 4) := by
    have h3 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    have h4 : s ^ 4 = |s| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, h3]
    rw [h3] at h1 ⊢
    rw [h4]
    have ha := abs_nonneg s
    set a := |s|
    nlinarith [sq_nonneg (a - 1), sq_nonneg (a ^ 2 - a), sq_nonneg (a ^ 2), sq_nonneg a]
  have h5 : exp (-(1 / 4) * s ^ 2) = (exp (s ^ 2 / 4))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  have h6 : (1 + |s| + s ^ 2 + |s| ^ 3 + s ^ 4) * exp (-(1 / 4) * s ^ 2) ≤ 200 := by
    rw [h5, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]; exact h2
  have h7 : 0 ≤ (1 + |s| + s ^ 2 + |s| ^ 3 + s ^ 4) * exp (-(1 / 4) * s ^ 2) := by positivity
  calc _ = gc * ((1 + |s| + s ^ 2 + |s| ^ 3 + s ^ 4) * exp (-(1 / 4) * s ^ 2)) := by
        rw [gd]; ring
    _ ≤ 1 * ((1 + |s| + s ^ 2 + |s| ^ 3 + s ^ 4) * exp (-(1 / 4) * s ^ 2)) := by
        exact mul_le_mul_of_nonneg_right gc_le h7
    _ ≤ 200 := by rw [one_mul]; exact h6

private lemma gd_moments (s : ℝ) : gd s ≤ 200 ∧ |s| * gd s ≤ 200 ∧ s ^ 2 * gd s ≤ 200 ∧
    |s| ^ 3 * gd s ≤ 200 ∧ s ^ 4 * gd s ≤ 200 := by
  have h := gd_moment s
  have h0 := (gd_pos s).le
  have h1 : 0 ≤ |s| * gd s := by positivity
  have h2 : 0 ≤ s ^ 2 * gd s := by positivity
  have h3 : 0 ≤ |s| ^ 3 * gd s := by positivity
  have h4 : 0 ≤ s ^ 4 * gd s := by positivity
  have e : (1 + |s| + s ^ 2 + |s| ^ 3 + s ^ 4) * gd s
      = gd s + |s| * gd s + s ^ 2 * gd s + |s| ^ 3 * gd s + s ^ 4 * gd s := by ring
  rw [e] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- the distribution function -/
private noncomputable def Gc (s : ℝ) : ℝ := 1 / 2 + ∫ r in (0 : ℝ)..s, gd r

private lemma hasDerivAt_Gc (s : ℝ) : HasDerivAt Gc (gd s) s :=
  (intervalIntegral.integral_hasDerivAt_right (continuous_gd.intervalIntegrable _ _)
    (continuous_gd.stronglyMeasurableAtFilter _ _) continuous_gd.continuousAt).const_add _

private lemma continuous_Gc : Continuous Gc :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_Gc s).continuousAt

private lemma Gc_neg (s : ℝ) : Gc (-s) = 1 - Gc s := by
  have h : ∫ r in (0 : ℝ)..(-s), gd r = -∫ r in (0 : ℝ)..s, gd r := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := s) gd
    simp only [gd_neg, neg_zero] at h1
    rw [h1, ← intervalIntegral.integral_symm]
  rw [Gc, Gc, h]; ring

private lemma monotone_Gc : Monotone Gc :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_Gc fun s => (gd_pos s).le

private lemma integrableOn_gd : IntegrableOn gd (Ioi 0) :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul gc).integrableOn

private lemma tendsto_Gc_atTop : Tendsto Gc atTop (𝓝 1) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) integrableOn_gd tendsto_id
  have h2 : ∫ r in Ioi (0 : ℝ), gd r = 1 / 2 := by
    simp only [gd]
    rw [integral_const_mul, integral_gaussian_Ioi, gc]
    have : √(π / (1 / 4)) ≠ 0 := by positivity
    field_simp
  rw [h2] at h1
  have h3 := h1.const_add (1 / 2 : ℝ)
  norm_num at h3
  exact h3

private lemma Gc_le_one (s : ℝ) : Gc s ≤ 1 := monotone_Gc.ge_of_tendsto tendsto_Gc_atTop s
private lemma Gc_nonneg (s : ℝ) : 0 ≤ Gc s := by
  have := Gc_le_one (-s); rw [Gc_neg] at this; linarith

private lemma tendsto_Gc_atBot : Tendsto Gc atBot (𝓝 0) := by
  have h1 := (tendsto_Gc_atTop.comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at h1
  refine h1.congr fun s => ?_
  simp only [Function.comp, Gc_neg]; ring

/-- tail bound -/
private lemma one_sub_Gc_le {s : ℝ} (hs : 0 < s) : 1 - Gc s ≤ 200 / s := by
  have h1 : AntitoneOn (fun s => 200 / s + Gc s) (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => 200 * (-(s ^ 2)⁻¹) + gd s)
      (convex_Ioi 0) ?_ ?_ ?_
    · exact (continuousOn_const.div continuousOn_id fun x hx => (ne_of_gt hx)).add
        continuous_Gc.continuousOn
    · intro x hx
      rw [interior_Ioi] at hx
      have h2 := ((hasDerivAt_inv (ne_of_gt hx)).const_mul 200).add (hasDerivAt_Gc x)
      refine HasDerivAt.hasDerivWithinAt ?_
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply]; rw [div_eq_mul_inv]
    · intro x hx
      rw [interior_Ioi] at hx
      have hx' : (0 : ℝ) < x := hx
      have h3 := (gd_moments x).2.2.1
      have h4 : gd x ≤ 200 * (x ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      linarith
  have h2 : Tendsto (fun s : ℝ => 200 / s + Gc s) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_Gc_atTop
  have h3 : 0 + 1 ≤ 200 / s + Gc s := by
    refine le_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop s] with y hy
    exact h1 hs (hs.trans_le hy) hy
  linarith

private lemma abs_sub_le_of_deriv {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hC : ∀ x, |f' x| ≤ C) (x y : ℝ) : |f x - f y| ≤ C * |x - y| :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hf z).hasDerivWithinAt) (fun z _ => hC z) (mem_univ y) (mem_univ x)

private lemma gd_lip (x y : ℝ) : |gd x - gd y| ≤ 200 * |x - y| := by
  refine abs_sub_le_of_deriv hasDerivAt_gd (fun s => ?_) x y
  have h := (gd_moments s).2.1
  have h0 := (gd_pos s).le
  have h1 := abs_nonneg s
  rw [abs_mul, abs_neg, abs_div, abs_of_nonneg h0, abs_two]
  nlinarith [mul_nonneg h1 h0]

/-- cubic profile -/
private noncomputable def gt (s : ℝ) : ℝ := s ^ 3 / 2 * gd s

private lemma abs_gt_le (s : ℝ) : |gt s| ≤ 200 := by
  have h := (gd_moments s).2.2.2.1
  have h0 := (gd_pos s).le
  have h1 : 0 ≤ |s| ^ 3 * gd s := by positivity
  rw [gt, abs_mul, abs_div, abs_pow, abs_of_nonneg h0, abs_two]
  linarith

private lemma gt_lip (x y : ℝ) : |gt x - gt y| ≤ 400 * |x - y| := by
  have hd : ∀ s, HasDerivAt gt (3 * s ^ 2 / 2 * gd s + s ^ 3 / 2 * (-(s / 2) * gd s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 2) (3 * s ^ 2 / 2) s := by
      simpa using (hasDerivAt_pow 3 s).div_const 2
    exact h1.mul (hasDerivAt_gd s)
  refine abs_sub_le_of_deriv hd (fun s => ?_) x y
  obtain ⟨-, -, h2, -, h4⟩ := gd_moments s
  have h0 := (gd_pos s).le
  have p2 : 0 ≤ s ^ 2 * gd s := by positivity
  have p4 : 0 ≤ s ^ 4 * gd s := by positivity
  have e : 3 * s ^ 2 / 2 * gd s + s ^ 3 / 2 * (-(s / 2) * gd s)
      = 3 / 2 * (s ^ 2 * gd s) - 1 / 4 * (s ^ 4 * gd s) := by ring
  rw [e, abs_le]
  constructor <;> linarith

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open MathlibExt.Analysis.PDE.HeatKernel
open scoped RealInnerProductSpace

private abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

private noncomputable abbrev G (t : ℝ) (z : EE n) : ℝ := heatKernel (EE n) t z

private noncomputable def cG (n : ℕ) : ℝ := 2 ^ ((n : ℝ) / 2)

private lemma cG_pos : 0 < cG n := by unfold cG; positivity

private lemma one_le_cG : 1 ≤ cG n := by
  unfold cG; exact Real.one_le_rpow (by norm_num) (by positivity)

private lemma G_eq (t : ℝ) (z : EE n) :
    G t z = (4 * π * t) ^ (-(n : ℝ) / 2) * exp (-‖z‖ ^ 2 / (4 * t)) := by
  simp [G, heatKernel]

private lemma G_nonneg {t : ℝ} (ht : 0 < t) (z : EE n) : 0 ≤ G t z := (heatKernel_pos ht z).le

private lemma G_neg (t : ℝ) (z : EE n) : G t (-z) = G t z := by simp [G_eq]

private lemma G_sub_comm (t : ℝ) (x y : EE n) : G t (x - y) = G t (y - x) := by
  rw [← G_neg, neg_sub]

private lemma pre_double {t : ℝ} (ht : 0 < t) :
    (4 * π * t) ^ (-(n : ℝ) / 2) = cG n * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) := by
  have h : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
  have h0 : 0 ≤ 4 * π * t := by positivity
  rw [h, Real.mul_rpow (x := 2) (y := 4 * π * t) (by norm_num) h0, ← mul_assoc, cG,
    ← Real.rpow_add (by norm_num)]
  rw [show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

private lemma G_double {t : ℝ} (ht : 0 < t) (z : EE n) :
    G t z = cG n * exp (-‖z‖ ^ 2 / (8 * t)) * G (2 * t) z := by
  rw [G_eq, G_eq, pre_double ht]
  have : exp (-‖z‖ ^ 2 / (4 * t)) = exp (-‖z‖ ^ 2 / (8 * t)) * exp (-‖z‖ ^ 2 / (4 * (2 * t))) := by
    rw [← exp_add]; congr 1; field_simp; ring
  rw [this]; ring

private lemma G_le_double {t : ℝ} (ht : 0 < t) (z : EE n) : G t z ≤ cG n * G (2 * t) z := by
  rw [G_double ht]
  have h1 : exp (-‖z‖ ^ 2 / (8 * t)) ≤ 1 := by
    apply exp_le_one_iff.2
    have : 0 ≤ ‖z‖ ^ 2 / (8 * t) := by positivity
    rw [neg_div]; linarith
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith) z
  have h3 := cG_pos (n := n)
  nlinarith [mul_nonneg h3.le h2]

private lemma exists_eq_sq {t : ℝ} (ht : 0 < t) : ∃ s, 0 < s ∧ t = s ^ 2 ∧ √t = s :=
  ⟨√t, sqrt_pos.2 ht, (sq_sqrt ht.le).symm, rfl⟩

private lemma exp_moment1 {t : ℝ} (ht : 0 < t) {r : ℝ} :
    r * exp (-r ^ 2 / (8 * t)) ≤ 2 * √t := by
  obtain ⟨s, hs, rfl, hst⟩ := exists_eq_sq ht
  rw [hst]
  have h1 : 1 + r ^ 2 / (8 * s ^ 2) ≤ exp (r ^ 2 / (8 * s ^ 2)) := by
    have := add_one_le_exp (r ^ 2 / (8 * s ^ 2)); linarith
  have h2 : r ≤ 2 * s * (1 + r ^ 2 / (8 * s ^ 2)) := by
    have h3 : 2 * s * (1 + r ^ 2 / (8 * s ^ 2)) - r = ((r - 2 * s) ^ 2 + 4 * s ^ 2) / (4 * s) := by
      field_simp; ring
    have h4 : 0 ≤ ((r - 2 * s) ^ 2 + 4 * s ^ 2) / (4 * s) := by positivity
    linarith
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

private lemma exp_moment2 {t : ℝ} (ht : 0 < t) {r : ℝ} :
    r ^ 2 * exp (-r ^ 2 / (8 * t)) ≤ 8 * t := by
  have h1 : r ^ 2 / (8 * t) ≤ exp (r ^ 2 / (8 * t)) := by
    have := add_one_le_exp (r ^ 2 / (8 * t)); linarith
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

private lemma exp_moment3 {t : ℝ} (ht : 0 < t) {r : ℝ} (_hr : 0 ≤ r) :
    r ^ 3 * exp (-r ^ 2 / (8 * t)) ≤ 128 * (t * √t) := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have hst : √t ^ 2 = t := sq_sqrt ht.le
  set s := √t
  have h1 : 1 + r ^ 2 / (8 * t) + (r ^ 2 / (8 * t)) ^ 2 / 2 ≤ exp (r ^ 2 / (8 * t)) :=
    quadratic_le_exp_of_nonneg (by positivity)
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [← hst]
  have h5 : 128 * (s ^ 2 * s) * (1 + r ^ 2 / (8 * s ^ 2) + (r ^ 2 / (8 * s ^ 2)) ^ 2 / 2)
      = (128 * s ^ 4 + 16 * r ^ 2 * s ^ 2 + r ^ 4) / s := by
    field_simp; ring
  rw [h5, le_div_iff₀ hs]
  nlinarith [sq_nonneg (r ^ 2 - r * s), sq_nonneg (r * s)]

private lemma G_moment {t : ℝ} (ht : 0 < t) (z : EE n) {a b : ℝ}
    (h : a * exp (-‖z‖ ^ 2 / (8 * t)) ≤ b) : a * G t z ≤ cG n * b * G (2 * t) z := by
  rw [G_double ht]
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith) z
  have h3 := cG_pos (n := n)
  calc a * (cG n * exp (-‖z‖ ^ 2 / (8 * t)) * G (2 * t) z)
      = cG n * (a * exp (-‖z‖ ^ 2 / (8 * t))) * G (2 * t) z := by ring
    _ ≤ _ := by gcongr

/-- the inner product as a bilinear continuous map -/
private noncomputable def ip (n : ℕ) : EE n →L[ℝ] EE n →L[ℝ] ℝ := innerSL ℝ

private lemma ip_apply (x y : EE n) : ip n x y = ⟪x, y⟫ := innerSL_apply_apply ℝ x y

private lemma norm_ip_apply (x : EE n) : ‖ip n x‖ = ‖x‖ := innerSL_apply_norm ℝ x

private lemma norm_ip_le : ‖ip n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_ip_apply, one_mul]

/-- first derivative of the kernel -/
private noncomputable def dG (t : ℝ) (z : EE n) : EE n →L[ℝ] ℝ := (-(G t z) / (2 * t)) • ip n z

/-- second derivative of the kernel -/
private noncomputable def d2G (t : ℝ) (z : EE n) : EE n →L[ℝ] EE n →L[ℝ] ℝ :=
  (G t z / (4 * t ^ 2)) • (ip n z).smulRight (ip n z) - (G t z / (2 * t)) • ip n

private lemma hasFDerivAt_G {t : ℝ} (ht : 0 < t) (z : EE n) : HasFDerivAt (G t) (dG t z) z := by
  have h1 : HasFDerivAt (fun z : EE n => ‖z‖ ^ 2) (2 • ip n z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 : HasFDerivAt (fun z : EE n => -‖z‖ ^ 2 / (4 * t))
      ((-1 / (4 * t)) • (2 • ip n z)) z := by
    have := h1.const_mul (-1 / (4 * t))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only []; ring
  have h3 := (h2.exp).const_mul ((4 * π * t) ^ (-(n : ℝ) / 2))
  have h4 : (G t : EE n → ℝ) = fun z => (4 * π * t) ^ (-(n : ℝ) / 2) *
      exp (-‖z‖ ^ 2 / (4 * t)) := funext fun z => G_eq t z
  rw [h4]
  refine h3.congr_fderiv ?_
  ext v
  simp only [dG, G_eq, _root_.smul_apply, ip_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  norm_num

private lemma hasFDerivAt_dG {t : ℝ} (ht : 0 < t) (z : EE n) : HasFDerivAt (dG t) (d2G t z) z := by
  have h1 : HasFDerivAt (fun z : EE n => -(G t z) / (2 * t)) ((-1 / (2 * t)) • dG t z) z := by
    have := (hasFDerivAt_G ht z).const_mul (-1 / (2 * t))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only []; ring
  have h2 : HasFDerivAt (fun z : EE n => ip n z) (ip n) z := (ip n).hasFDerivAt
  have h3 := h1.smul h2
  refine h3.congr_fderiv ?_
  ext v w
  simp only [dG, d2G, _root_.smul_apply, ip_apply, smul_eq_mul, _root_.add_apply,
    _root_.sub_apply, ContinuousLinearMap.smulRight_apply]
  field_simp
  ring

private lemma norm_dG_le {t : ℝ} (ht : 0 < t) (z : EE n) :
    ‖dG t z‖ ≤ cG n / √t * G (2 * t) z := by
  have h := G_moment ht z (exp_moment1 ht (r := ‖z‖))
  have h0 := G_nonneg ht z
  obtain ⟨s, hs, rfl, hst⟩ := exists_eq_sq ht
  rw [hst] at h ⊢
  rw [dG, norm_smul, norm_ip_apply, norm_div, norm_neg, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)]
  calc G (s ^ 2) z / (2 * s ^ 2) * ‖z‖ = (‖z‖ * G (s ^ 2) z) / (2 * s ^ 2) := by ring
    _ ≤ (cG n * (2 * s) * G (2 * s ^ 2) z) / (2 * s ^ 2) := by gcongr
    _ = _ := by field_simp

private lemma norm_d2G_le' {t : ℝ} (ht : 0 < t) (z : EE n) :
    ‖d2G t z‖ ≤ (‖z‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * G t z := by
  have h0 := G_nonneg ht z
  have h1 := norm_ip_le (n := n)
  refine (norm_sub_le ((G t z / (4 * t ^ 2)) • (ip n z).smulRight (ip n z))
    ((G t z / (2 * t)) • ip n)).trans ?_
  rw [norm_smul, norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_ip_apply,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc G t z / (4 * t ^ 2) * (‖z‖ * ‖z‖) + G t z / (2 * t) * ‖ip n‖
      ≤ G t z / (4 * t ^ 2) * (‖z‖ * ‖z‖) + G t z / (2 * t) * 1 := by gcongr
    _ = _ := by ring

private lemma norm_d2G_le {t : ℝ} (ht : 0 < t) (z : EE n) :
    ‖d2G t z‖ ≤ 3 * cG n / t * G (2 * t) z := by
  have h := G_moment ht z (exp_moment2 ht (r := ‖z‖))
  have h' := G_le_double ht z
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith) z
  have h3 := cG_pos (n := n)
  refine (norm_d2G_le' ht z).trans ?_
  calc (‖z‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * G t z
      = (‖z‖ ^ 2 * G t z) / (4 * t ^ 2) + G t z / (2 * t) := by ring
    _ ≤ (cG n * (8 * t) * G (2 * t) z) / (4 * t ^ 2) + (cG n * G (2 * t) z) / (2 * t) := by
        gcongr
    _ = 5 / 2 * (cG n / t * G (2 * t) z) := by field_simp; ring
    _ ≤ 3 * (cG n / t * G (2 * t) z) := by
        have : 0 ≤ cG n / t * G (2 * t) z := by positivity
        linarith
    _ = _ := by ring

private lemma norm_mul_d2G_le {t : ℝ} (ht : 0 < t) (z : EE n) :
    ‖z‖ * ‖d2G t z‖ ≤ 33 * cG n / √t * G (2 * t) z := by
  have h := G_moment ht z (exp_moment3 ht (norm_nonneg z))
  have h' := G_moment ht z (exp_moment1 ht (r := ‖z‖))
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith) z
  have h3 := cG_pos (n := n)
  refine (mul_le_mul_of_nonneg_left (norm_d2G_le' ht z) (norm_nonneg _)).trans ?_
  obtain ⟨s, hs, rfl, hst⟩ := exists_eq_sq ht
  rw [hst] at h h' ⊢
  calc ‖z‖ * ((‖z‖ ^ 2 / (4 * (s ^ 2) ^ 2) + 1 / (2 * s ^ 2)) * G (s ^ 2) z)
      = (‖z‖ ^ 3 * G (s ^ 2) z) / (4 * (s ^ 2) ^ 2) + (‖z‖ * G (s ^ 2) z) / (2 * s ^ 2) := by ring
    _ ≤ (cG n * (128 * (s ^ 2 * s)) * G (2 * s ^ 2) z) / (4 * (s ^ 2) ^ 2)
        + (cG n * (2 * s) * G (2 * s ^ 2) z) / (2 * s ^ 2) := by gcongr
    _ = _ := by field_simp; ring

private lemma continuousOn_G : ContinuousOn (fun p : ℝ × EE n => G p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have h4 : (fun p : ℝ × EE n => G p.1 p.2) = fun p => (4 * π * p.1) ^ (-(n : ℝ) / 2) *
      exp (-‖p.2‖ ^ 2 / (4 * p.1)) := funext fun p => G_eq _ _
  rw [h4]
  intro p hp
  have hp1 : (0 : ℝ) < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  refine ContinuousAt.mul ?_ ?_
  · exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity))
  · refine Real.continuous_exp.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

private lemma continuousOn_dG : ContinuousOn (fun p : ℝ × EE n => dG p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have h1 : ContinuousOn (fun p : ℝ × EE n => -(G p.1 p.2) / (2 * p.1)) (Ioi 0 ×ˢ univ) := by
    refine ContinuousOn.div continuousOn_G.neg (by fun_prop) fun p hp => ?_
    have : (0 : ℝ) < p.1 := hp.1
    positivity
  have h2 : Continuous (fun p : ℝ × EE n => ip n p.2) := (ip n).continuous.comp continuous_snd
  exact h1.smul h2.continuousOn

private lemma continuousOn_d2G : ContinuousOn (fun p : ℝ × EE n => d2G p.1 p.2)
    (Ioi 0 ×ˢ univ) := by
  have h1 : Continuous (fun p : ℝ × EE n => ip n p.2) := (ip n).continuous.comp continuous_snd
  have h2 : Continuous (fun p : ℝ × EE n =>
      ContinuousLinearMap.smulRightL ℝ (EE n) (EE n →L[ℝ] ℝ) (ip n p.2) (ip n p.2)) :=
    ((ContinuousLinearMap.smulRightL ℝ (EE n) (EE n →L[ℝ] ℝ)).continuous.comp h1).clm_apply h1
  have h3 : ContinuousOn (fun p : ℝ × EE n => G p.1 p.2 / (4 * p.1 ^ 2)) (Ioi 0 ×ˢ univ) := by
    refine ContinuousOn.div continuousOn_G (by fun_prop) fun p hp => ?_
    have : (0 : ℝ) < p.1 := hp.1
    positivity
  have h4 : ContinuousOn (fun p : ℝ × EE n => G p.1 p.2 / (2 * p.1)) (Ioi 0 ×ˢ univ) := by
    refine ContinuousOn.div continuousOn_G (by fun_prop) fun p hp => ?_
    have : (0 : ℝ) < p.1 := hp.1
    positivity
  have h5 : ContinuousOn (fun p : ℝ × EE n => (G p.1 p.2 / (2 * p.1)) • ip n)
      (Ioi 0 ×ˢ univ) := h4.smul continuousOn_const
  exact (h3.smul h2.continuousOn).sub h5

/-- local domination of translated Gaussians -/
private lemma G_shift_le {t₀ t : ℝ} (ht₀ : 0 < t₀) (h1 : t₀ / 2 ≤ t) (h2 : t ≤ 2 * t₀)
    {x x' y : EE n}
    (hx : ‖x' - x‖ ≤ 1) :
    G t (x' - y) ≤ (cG n) ^ 3 * exp (1 / (8 * t₀)) * G (4 * t₀) (x - y) := by
  have ht : 0 < t := by linarith
  rw [G_eq, G_eq]
  have e1 : (4 * π * t) ^ (-(n : ℝ) / 2) ≤ (cG n) ^ 3 * (4 * π * (4 * t₀)) ^ (-(n : ℝ) / 2) := by
    have h3 : (4 * π * t) ^ (-(n : ℝ) / 2) ≤ (4 * π * (t₀ / 2)) ^ (-(n : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
      · gcongr
      · have : (0 : ℝ) ≤ n := by positivity
        linarith
    refine h3.trans (le_of_eq ?_)
    rw [pre_double (t := t₀ / 2) (by positivity), pre_double (t := 2 * (t₀ / 2)) (by positivity),
      pre_double (t := 2 * (2 * (t₀ / 2))) (by positivity),
      show 2 * (2 * (2 * (t₀ / 2))) = 4 * t₀ by ring]
    ring
  have e2 : exp (-‖x' - y‖ ^ 2 / (4 * t)) ≤ exp (1 / (8 * t₀)) *
      exp (-‖x - y‖ ^ 2 / (4 * (4 * t₀))) := by
    rw [← exp_add]
    apply exp_le_exp.2
    have h3 : ‖x - y‖ ≤ ‖x' - y‖ + ‖x' - x‖ := by
      have : x - y = (x' - y) - (x' - x) := by abel
      rw [this]; exact norm_sub_le _ _
    have h4 : ‖x - y‖ ^ 2 ≤ 2 * ‖x' - y‖ ^ 2 + 2 := by
      nlinarith [norm_nonneg (x - y), norm_nonneg (x' - y), norm_nonneg (x' - x),
        sq_nonneg (‖x' - y‖ - ‖x' - x‖)]
    have h5 : ‖x' - y‖ ^ 2 / (8 * t₀) ≤ ‖x' - y‖ ^ 2 / (4 * t) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h6 : ‖x - y‖ ^ 2 / (4 * (4 * t₀)) ≤ (2 * ‖x' - y‖ ^ 2 + 2) / (4 * (4 * t₀)) := by gcongr
    have h7 : (2 * ‖x' - y‖ ^ 2 + 2) / (4 * (4 * t₀)) = ‖x' - y‖ ^ 2 / (8 * t₀) + 1 / (8 * t₀) := by
      field_simp; ring
    rw [neg_div, neg_div]
    linarith
  have h8 : 0 ≤ (4 * π * (4 * t₀)) ^ (-(n : ℝ) / 2) := by positivity
  have h9 := cG_pos (n := n)
  calc _ ≤ ((cG n) ^ 3 * (4 * π * (4 * t₀)) ^ (-(n : ℝ) / 2)) * (exp (1 / (8 * t₀)) *
      exp (-‖x - y‖ ^ 2 / (4 * (4 * t₀)))) := by gcongr
    _ = _ := by ring

private lemma integrable_G_sub {t : ℝ} (ht : 0 < t) (x : EE n) : Integrable fun y => G t (x - y) :=
  (integrable_heatKernel ht).comp_sub_left x

private lemma integral_G_sub {t : ℝ} (ht : 0 < t) (x : EE n) : ∫ y, G t (x - y) = 1 := by
  rw [integral_sub_left_eq_self (fun z => G t z) volume x]
  exact integral_heatKernel ht

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma sd_of_mem {x : EE n} (hx : x ∈ Ω) : signedDist Ω x = Metric.infDist x Ωᶜ := by
  rw [signedDist, Metric.infDist_zero_of_mem hx, sub_zero]

private lemma sd_of_not_mem {x : EE n} (hx : x ∉ Ω) : signedDist Ω x = -Metric.infDist x Ω := by
  rw [signedDist, Metric.infDist_zero_of_mem (s := Ωᶜ) hx, zero_sub]

/-- a segment from inside to outside meets the frontier -/
private lemma exists_frontier_mem_segment {x y : EE n} (hx : x ∈ Ω) (hy : y ∉ Ω) :
    ∃ z ∈ frontier Ω, dist x z + dist z y = dist x y := by
  have hc : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  obtain ⟨z, hz, hzf⟩ : (segment ℝ x y ∩ frontier Ω).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hnf : ∀ z ∈ segment ℝ x y, z ∉ frontier Ω := fun z hz hzf => by
      have : z ∈ segment ℝ x y ∩ frontier Ω := ⟨hz, hzf⟩
      rw [hne] at this; exact this
    have hxs := left_mem_segment ℝ x y
    have hys := right_mem_segment ℝ x y
    obtain ⟨z, -, hz1, hz2⟩ := hc (interior Ω) (closure Ω)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl (fun z hz => by
        by_cases h1 : z ∈ closure Ω
        · left; by_contra h2; exact hnf z hz ⟨h1, h2⟩
        · exact Or.inr h1)
      ⟨x, hxs, by_contra fun h2 => hnf x hxs ⟨subset_closure hx, h2⟩⟩
      ⟨y, hys, fun h2 => hnf y hys ⟨h2, fun h3 => hy (interior_subset h3)⟩⟩
    exact hz2 (interior_subset_closure hz1)
  exact ⟨z, hzf, dist_add_dist_of_mem_segment hz⟩

private lemma sd_sub_le (x y : EE n) : signedDist Ω x - signedDist Ω y ≤ dist x y := by
  by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
  · rw [sd_of_mem hx, sd_of_mem hy]
    linarith [Metric.infDist_le_infDist_add_dist (s := Ωᶜ) (x := x) (y := y)]
  · rw [sd_of_mem hx, sd_of_not_mem hy]
    obtain ⟨z, hz, h⟩ := exists_frontier_mem_segment hx hy
    have h1 : Metric.infDist x Ωᶜ ≤ dist x z := by
      rw [← Metric.infDist_closure]
      exact Metric.infDist_le_dist_of_mem (by
        rw [closure_compl]; exact hz.2)
    have h2 : Metric.infDist y Ω ≤ dist y z := by
      rw [← Metric.infDist_closure]
      exact Metric.infDist_le_dist_of_mem hz.1
    rw [dist_comm y z] at h2
    linarith
  · rw [sd_of_not_mem hx, sd_of_mem hy]
    have h1 := Metric.infDist_nonneg (x := x) (s := Ω)
    have h2 := Metric.infDist_nonneg (x := y) (s := Ωᶜ)
    linarith [dist_nonneg (x := x) (y := y)]
  · rw [sd_of_not_mem hx, sd_of_not_mem hy]
    have := Metric.infDist_le_infDist_add_dist (s := Ω) (x := y) (y := x)
    rw [dist_comm] at this
    linarith

private lemma abs_sd_sub_le (x y : EE n) : |signedDist Ω x - signedDist Ω y| ≤ ‖x - y‖ := by
  rw [abs_sub_le_iff, ← dist_eq_norm]
  exact ⟨sd_sub_le x y, by rw [dist_comm]; exact sd_sub_le y x⟩

private lemma continuous_sd : Continuous (signedDist Ω) := by
  have : LipschitzWith 1 (signedDist Ω) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact abs_sd_sub_le x y
  exact this.continuous

/-- the basic facts on the domain which we use -/
private structure Dom (Ω : Set (EE n)) : Prop where
  isOpen : IsOpen Ω
  bdd : Bornology.IsBounded Ω
  ne : Ω.Nonempty
  nec : Ωᶜ.Nonempty

namespace Dom

variable (h : Dom Ω)
include h

private lemma mem_iff {x : EE n} : x ∈ Ω ↔ 0 < signedDist Ω x := by
  constructor
  · intro hx
    rw [sd_of_mem hx]
    exact (h.isOpen.isClosed_compl.notMem_iff_infDist_pos h.nec).1 (by simpa using hx)
  · intro hx
    by_contra hn
    rw [sd_of_not_mem hn] at hx
    linarith [Metric.infDist_nonneg (x := x) (s := Ω)]

private lemma mem_closure_iff {x : EE n} : x ∈ closure Ω ↔ 0 ≤ signedDist Ω x := by
  constructor
  · intro hx
    have h1 : closure Ω ⊆ {x | 0 ≤ signedDist Ω x} :=
      closure_minimal (fun y hy => ((h.mem_iff).1 hy).le)
        (isClosed_le continuous_const continuous_sd)
    exact h1 hx
  · intro hx
    by_cases hn : x ∈ Ω
    · exact subset_closure hn
    · rw [sd_of_not_mem hn] at hx
      rw [Metric.mem_closure_iff_infDist_zero h.ne]
      linarith [Metric.infDist_nonneg (x := x) (s := Ω)]

private lemma mem_frontier_iff {x : EE n} : x ∈ frontier Ω ↔ signedDist Ω x = 0 := by
  rw [frontier, h.isOpen.interior_eq, Set.mem_sdiff, h.mem_closure_iff, h.mem_iff]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h1; rw [h1]; simp

private lemma isCompact_closure : IsCompact (closure Ω) := h.bdd.isCompact_closure

end Dom

/-- the gradient of a 1-Lipschitz function which drops at unit speed towards some point -/
private lemma gradient_eq_of_drop {f : EE n → ℝ} (hf : ∀ x y, |f x - f y| ≤ ‖x - y‖) {x q : EE n}
    (hd : DifferentiableAt ℝ f x) (hx : 0 < f x) (hq : f q = 0) (hxq : ‖x - q‖ = f x) :
    gradient f x = (f x)⁻¹ • (x - q) := by
  set e : EE n := (f x)⁻¹ • (x - q)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, hxq, norm_inv, Real.norm_of_nonneg hx.le, inv_mul_cancel₀ hx.ne']
  have hxe : x - q = f x • e := by rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  have h1 : ∀ s ∈ Icc 0 (f x), f (x - s • e) = f x - s := by
    intro s hs
    have a1 := (abs_le.1 (hf x (x - s • e))).2
    have a2 := (abs_le.1 (hf (x - s • e) q)).2
    have a3 : ‖x - (x - s • e)‖ = s := by
      rw [sub_sub_cancel, norm_smul, he, mul_one, Real.norm_of_nonneg hs.1]
    have a4 : ‖x - s • e - q‖ = f x - s := by
      rw [show x - s • e - q = (f x - s) • e by rw [sub_smul, ← hxe]; abel,
        norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith [hs.2])]
    rw [a3] at a1; rw [a4, hq] at a2
    linarith
  have hg : HasGradientAt f (gradient f x) x := hd.hasGradientAt
  have h2 : ⟪gradient f x, e⟫ = 1 := by
    have h3 : HasDerivWithinAt (fun s : ℝ => f (x - s • e)) (⟪gradient f x, -e⟫) (Ici 0) 0 := by
      have h4 : HasDerivAt (fun s : ℝ => x - s • e) (-e) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_sub x
        simpa using this
      have h5 : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f x)) (x - (0 : ℝ) • e) := by
        rw [zero_smul, sub_zero]; exact hg.hasFDerivAt
      have h9 := (h5.comp_hasDerivAt (0 : ℝ) h4).hasDerivWithinAt (s := Ici 0)
      rw [InnerProductSpace.toDual_apply_apply] at h9
      exact h9
    have h6 : HasDerivWithinAt (fun s : ℝ => f (x - s • e)) (-1) (Ici 0) 0 := by
      have h7 : HasDerivWithinAt (fun s : ℝ => f x - s) (-1) (Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_sub (f x)).hasDerivWithinAt
      refine h7.congr_of_eventuallyEq ?_ (h1 0 ⟨le_refl _, hx.le⟩)
      filter_upwards [Icc_mem_nhdsGE hx] with s hs using h1 s hs
    have h8 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h3 h6
    rw [inner_neg_right] at h8
    linarith
  have h3 : ‖gradient f x‖ ≤ 1 := by
    have h4 : ‖fderiv ℝ f x‖ ≤ 1 := by
      refine norm_fderiv_le_of_lip' ℝ zero_le_one (Eventually.of_forall fun y => ?_)
      rw [one_mul, Real.norm_eq_abs]; exact hf y x
    rwa [gradient, LinearIsometryEquiv.norm_map]
  have h4 : ‖gradient f x - e‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, h2, he]
    nlinarith [norm_nonneg (gradient f x)]
  have h5 : ‖gradient f x - e‖ = 0 := by
    nlinarith [norm_nonneg (gradient f x - e), sq_nonneg ‖gradient f x - e‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- nearest boundary point -/
private lemma Dom.exists_foot (h : Dom Ω) {x : EE n} (hx : signedDist Ω x ≠ 0) :
    ∃ q ∈ frontier Ω, ‖x - q‖ = |signedDist Ω x| := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hxn : x ∉ Ω := fun hm => by linarith [h.mem_iff.1 hm]
    obtain ⟨q, hq, hq'⟩ := h.isCompact_closure.exists_infDist_eq_dist h.ne.closure x
    rw [Metric.infDist_closure] at hq'
    have h1 : ‖x - q‖ = |signedDist Ω x| := by
      rw [← dist_eq_norm, ← hq', sd_of_not_mem hxn, abs_neg, abs_of_nonneg Metric.infDist_nonneg]
    refine ⟨q, h.mem_frontier_iff.2 (le_antisymm ?_ (h.mem_closure_iff.1 hq)), h1⟩
    have h2 := (abs_le.1 (abs_sd_sub_le (Ω := Ω) x q)).1
    rw [h1, abs_of_neg hneg] at h2
    linarith
  · have hxm : x ∈ Ω := h.mem_iff.2 hpos
    obtain ⟨q, hq, hq'⟩ := h.isOpen.isClosed_compl.exists_infDist_eq_dist h.nec x
    have h1 : ‖x - q‖ = |signedDist Ω x| := by
      rw [← dist_eq_norm, ← hq', sd_of_mem hxm, abs_of_nonneg Metric.infDist_nonneg]
    refine ⟨q, h.mem_frontier_iff.2 (le_antisymm ?_ ?_), h1⟩
    · exact not_lt.1 fun hc => hq (h.mem_iff.2 hc)
    · have h2 := (abs_le.1 (abs_sd_sub_le (Ω := Ω) x q)).2
      rw [h1, abs_of_pos hpos] at h2
      linarith

/-- a collar on which the signed distance is smooth with unit gradient -/
private structure Collar (Ω : Set (EE n)) (r : ℝ) : Prop where
  dom : Dom Ω
  r_pos : 0 < r
  smooth : ContDiffOn ℝ ∞ (signedDist Ω) {x | |signedDist Ω x| < 8 * r}
  grad : ∀ x, |signedDist Ω x| < 8 * r → ‖gradient (signedDist Ω) x‖ = 1

private lemma isOpen_tube (a : ℝ) : IsOpen {x : EE n | |signedDist Ω x| < a} :=
  isOpen_lt (continuous_abs.comp continuous_sd) continuous_const

private lemma exists_collar (hn : 1 ≤ n) (hΩ : IsSmoothBoundedDomain Ω) : ∃ r, Collar Ω r := by
  obtain ⟨ho, -, hb, hne, U, hU, hfU, hsm, hg⟩ := hΩ
  have instNonemptyFin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hD : Dom Ω := ⟨ho, hb, hne, by
    rw [nonempty_compl]; rintro rfl
    exact NormedSpace.unbounded_univ ℝ (EE n) hb⟩
  have hfc : IsCompact (frontier Ω) := hD.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨δ, hδ, hδU⟩ := hfc.exists_thickening_subset_open hU hfU
  have htube : ∀ x, |signedDist Ω x| < δ → x ∈ U := by
    intro x hx
    by_cases h0 : signedDist Ω x = 0
    · exact hfU (hD.mem_frontier_iff.2 h0)
    · obtain ⟨q, hq, hxq⟩ := hD.exists_foot h0
      exact hδU (Metric.mem_thickening_iff.2 ⟨q, hq, by rw [dist_eq_norm, hxq]; exact hx⟩)
  have h8 : 8 * (δ / 8) = δ := by ring
  refine ⟨δ / 8, hD, by positivity, ?_, ?_⟩
  · rw [h8]; exact hsm.mono fun x hx => htube x hx
  · rw [h8]
    intro x hx
    have hd : DifferentiableAt ℝ (signedDist Ω) x :=
      (hsm.contDiffAt (hU.mem_nhds (htube x hx))).differentiableAt (by simp)
    rcases lt_trichotomy (signedDist Ω x) 0 with hneg | h0 | hpos
    · obtain ⟨q, hq, hxq⟩ := hD.exists_foot hneg.ne
      rw [abs_of_neg hneg] at hxq
      have hf : ∀ x y, |(fun z => -signedDist Ω z) x - (fun z => -signedDist Ω z) y|
          ≤ ‖x - y‖ := fun a b => by
        have := abs_sd_sub_le (Ω := Ω) b a
        rw [norm_sub_rev] at this
        simp only []; rwa [show -signedDist Ω a - -signedDist Ω b
          = signedDist Ω b - signedDist Ω a by ring]
      have h1 := gradient_eq_of_drop (f := fun z => -signedDist Ω z) hf (x := x) (q := q)
        hd.neg (by linarith) (by rw [hD.mem_frontier_iff.1 hq, neg_zero])
        hxq
      have h2 : ‖gradient (signedDist Ω) x‖ = ‖gradient (fun z => -signedDist Ω z) x‖ := by
        rw [gradient, gradient, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
          fderiv_fun_neg, norm_neg]
      rw [h2, h1, norm_smul, hxq, norm_inv, Real.norm_of_nonneg (by linarith),
        inv_mul_cancel₀ (by linarith)]
    · exact hg x (hD.mem_frontier_iff.2 h0)
    · obtain ⟨q, hq, hxq⟩ := hD.exists_foot hpos.ne'
      rw [abs_of_pos hpos] at hxq
      rw [gradient_eq_of_drop abs_sd_sub_le hd hpos (hD.mem_frontier_iff.1 hq) hxq,
        norm_smul, hxq, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

namespace Collar

variable {r : ℝ} (h : Collar Ω r)
include h

private lemma contDiffAt {x : EE n} (hx : |signedDist Ω x| < 8 * r) :
    ContDiffAt ℝ ∞ (signedDist Ω) x :=
  h.smooth.contDiffAt ((isOpen_tube _).mem_nhds hx)

private lemma contDiffAt_grad {x : EE n} (hx : |signedDist Ω x| < 8 * r) :
    ContDiffAt ℝ ∞ (gradient (signedDist Ω)) x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (signedDist Ω)) x :=
    (h.contDiffAt hx).fderiv_right (by simp)
  exact ((InnerProductSpace.toDual ℝ (EE n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp
    x h1

private lemma hasFDerivAt_sd {x : EE n} (hx : |signedDist Ω x| < 8 * r) :
    HasFDerivAt (signedDist Ω) (ip n (gradient (signedDist Ω) x)) x := by
  have h1 := ((h.contDiffAt hx).differentiableAt (by simp)).hasFDerivAt
  refine h1.congr_fderiv ?_
  ext v
  rw [ip_apply, gradient, InnerProductSpace.toDual_symm_apply]

/-- the derivative of the unit normal annihilates the normal -/
private lemma deriv_grad_apply_grad {x : EE n} (hx : |signedDist Ω x| < 8 * r) :
    fderiv ℝ (gradient (signedDist Ω)) x (gradient (signedDist Ω) x) = 0 := by
  set N := gradient (signedDist Ω)
  have hN : HasFDerivAt N (fderiv ℝ N x) x :=
    ((h.contDiffAt_grad hx).differentiableAt (by simp)).hasFDerivAt
  have hsym : ∀ v w, ⟪fderiv ℝ N x v, w⟫ = ⟪fderiv ℝ N x w, v⟫ := by
    have hs : IsSymmSndFDerivAt ℝ (signedDist Ω) x :=
      (h.contDiffAt hx).isSymmSndFDerivAt (by simp)
    have h1 : HasFDerivAt (fderiv ℝ (signedDist Ω)) (fderiv ℝ (fderiv ℝ (signedDist Ω)) x) x :=
      (((h.contDiffAt hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h2 : ∀ v w, ⟪fderiv ℝ N x v, w⟫ = fderiv ℝ (fderiv ℝ (signedDist Ω)) x v w := by
      intro v w
      have h3 : HasFDerivAt (fun z => ⟪N z, w⟫) ((ip n w).comp (fderiv ℝ N x)) x := by
        have := (ip n w).hasFDerivAt.comp x hN
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        simp only [Function.comp, ip_apply]; exact real_inner_comm _ _
      have h4 : HasFDerivAt (fun z => fderiv ℝ (signedDist Ω) z w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (signedDist Ω)) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x h1
      have h5 : (fun z => ⟪N z, w⟫) = fun z => fderiv ℝ (signedDist Ω) z w := by
        funext z; exact InnerProductSpace.toDual_symm_apply
      rw [h5] at h3
      have h6 := congrArg (fun L => L v) (h3.unique h4)
      simp only [ContinuousLinearMap.comp_apply, ip_apply, ContinuousLinearMap.apply_apply] at h6
      rw [real_inner_comm]; exact h6
    intro v w
    rw [h2, h2]; exact hs v w
  have hone : ∀ v, ⟪fderiv ℝ N x v, N x⟫ = 0 := by
    intro v
    have h1 : HasFDerivAt (fun z => ‖N z‖ ^ 2) (2 • (ip n (N x)).comp (fderiv ℝ N x)) x :=
      hN.norm_sq
    have h2 : (fun z => ‖N z‖ ^ 2) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_tube (Ω := Ω) (8 * r)).mem_nhds hx] with z hz
      rw [h.grad z hz, one_pow]
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const (1 : ℝ) x)
    have h4 := congrArg (fun L => L v) h3
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ip_apply,
      _root_.zero_apply, nsmul_eq_mul] at h4
    rw [real_inner_comm]
    simpa using h4
  refine ext_inner_right ℝ fun w => ?_
  rw [hsym, hone, inner_zero_left]

/-- the signed distance grows at unit speed along normal lines -/
private lemma line {x : EE n} {s : ℝ} (hs : |signedDist Ω x| + |s| < 8 * r) :
    signedDist Ω (x + s • gradient (signedDist Ω) x) = signedDist Ω x + s := by
  set N := gradient (signedDist Ω)
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ T, 0 ≤ T → |signedDist Ω x| + T < 8 * r →
      signedDist Ω (x + T • (σ • N x)) = signedDist Ω x + σ * T := by
    intro σ hσ T hT hTr
    have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hx : |signedDist Ω x| < 8 * r := by linarith
    have hNx : ‖N x‖ = 1 := h.grad x hx
    set e := σ • N x
    have he : ‖e‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσ1, hNx, one_mul]
    have hin : ∀ τ ∈ Icc 0 T, |signedDist Ω (x + τ • e)| < 8 * r := by
      intro τ hτ
      have h1 := abs_sd_sub_le (Ω := Ω) (x + τ • e) x
      rw [add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_of_nonneg hτ.1] at h1
      have h2 := abs_sub_abs_le_abs_sub (signedDist Ω (x + τ • e)) (signedDist Ω x)
      linarith [hτ.2]
    have hγ : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => x + τ • e) e τ := fun τ => by
      have := ((hasDerivAt_id τ).smul_const e).const_add x
      simpa using this
    have hγc : Continuous (fun τ : ℝ => x + τ • e) := by fun_prop
    have hNd : ∀ τ ∈ Icc 0 T, HasDerivAt (fun τ : ℝ => N (x + τ • e) - N x)
        (fderiv ℝ N (x + τ • e) e) τ := fun τ hτ =>
      ((((h.contDiffAt_grad (hin τ hτ)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
        τ (hγ τ)).sub_const _
    obtain ⟨C, hC⟩ : ∃ C, ∀ τ ∈ Icc 0 T, ‖fderiv ℝ N (x + τ • e)‖ ≤ C := by
      refine isCompact_Icc.exists_bound_of_continuousOn fun τ hτ => ?_
      have h1 : ContinuousAt (fderiv ℝ N) (x + τ • e) :=
        ((h.contDiffAt_grad (hin τ hτ)).fderiv_right (m := ∞) (by simp)).continuousAt
      exact (ContinuousAt.comp (f := fun τ : ℝ => x + τ • e) h1 hγc.continuousAt).continuousWithinAt
    have hzero : ∀ τ ∈ Icc 0 T, N (x + τ • e) = N x := by
      have h1 := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := fun τ : ℝ => N (x + τ • e) - N x) (f' := fun τ => fderiv ℝ N (x + τ • e) e)
        (δ := 0) (K := C) (ε := 0) (a := 0) (b := T)
        (fun τ hτ => (hNd τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hNd τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt) (by simp) (by
          intro τ hτ
          have hτ' : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.le⟩
          have h2 : fderiv ℝ N (x + τ • e) e
              = -(σ • fderiv ℝ N (x + τ • e) (N (x + τ • e) - N x)) := by
            rw [map_sub, h.deriv_grad_apply_grad (hin τ hτ'), zero_sub, smul_neg, neg_neg,
              ← map_smul]
          rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, hσ1, one_mul, add_zero]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hC τ hτ') (norm_nonneg _)))
      intro τ hτ
      have h2 := h1 τ hτ
      rw [gronwallBound_ε0_δ0] at h2
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
    have hconst := constant_of_has_deriv_right_zero
      (f := fun τ : ℝ => signedDist Ω (x + τ • e) - σ * τ) (a := 0) (b := T) (by
        refine Continuous.continuousOn ?_
        exact (continuous_sd.comp hγc).sub (by fun_prop)) (by
        intro τ hτ
        have hτ' : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.le⟩
        have h1 := (h.hasFDerivAt_sd (hin τ hτ')).comp_hasDerivAt τ (hγ τ)
        have h2 := (h1.sub ((hasDerivAt_id τ).const_mul σ)).hasDerivWithinAt (s := Ici τ)
        refine h2.congr_deriv ?_
        change ip n (N (x + τ • e)) e - σ * 1 = 0
        rw [hzero τ hτ', ip_apply, inner_smul_right, real_inner_self_eq_norm_sq, hNx]
        ring) T ⟨hT, le_refl _⟩
    simp only [zero_smul, add_zero, mul_zero, sub_zero] at hconst
    linarith
  rcases le_total 0 s with h0 | h0
  · have := key 1 (Or.inl rfl) s h0 (by rwa [abs_of_nonneg h0] at hs)
    simpa using this
  · have := key (-1) (Or.inr rfl) (-s) (by linarith) (by rwa [abs_of_nonpos h0] at hs)
    rw [smul_smul] at this
    simpa using this

end Collar

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- one-dimensional cut-off -/
private noncomputable def cut (r s : ℝ) : ℝ := Real.smoothTransition (2 - (s / r) ^ 2)

private lemma cut_contDiff (r : ℝ) : ContDiff ℝ ∞ (cut r) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma cut_nonneg (r s : ℝ) : 0 ≤ cut r s := Real.smoothTransition.nonneg _
private lemma cut_le_one (r s : ℝ) : cut r s ≤ 1 := Real.smoothTransition.le_one _

private lemma cut_eq_one {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r) : cut r s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h1 : (s / r) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hr]
    exact (div_le_one hr).2 hs
  linarith

private lemma cut_eq_zero {r s : ℝ} (hr : 0 < r) (hs : 3 / 2 * r ≤ |s|) : cut r s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : 3 / 2 ≤ |s / r| := by
    rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; exact hs
  have h2 : (s / r) ^ 2 = |s / r| ^ 2 := (sq_abs _).symm
  nlinarith

private lemma cut_neg (r s : ℝ) : cut r (-s) = cut r s := by
  unfold cut; congr 1; rw [neg_div, neg_sq]

/-- odd smooth truncation of the identity -/
private noncomputable def odd (r s : ℝ) : ℝ := cut r s * s + (1 - cut r s) * (r * SignType.sign s)

private lemma odd_neg (r s : ℝ) : odd r (-s) = -odd r s := by
  unfold odd
  rw [cut_neg, Left.sign_neg, SignType.coe_neg]
  ring

private lemma odd_eq {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r) : odd r s = s := by
  unfold odd; rw [cut_eq_one hr hs]; ring

private lemma odd_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < odd r s := by
  have h1 := cut_nonneg r s
  have h2 := cut_le_one r s
  unfold odd; rw [sign_pos hs]
  simp only [SignType.coe_one, mul_one]
  rcases h1.eq_or_lt with h | h
  · rw [← h]; simpa using hr
  · have := mul_pos h hs
    have := mul_nonneg (sub_nonneg.2 h2) hr.le
    linarith

private lemma le_odd {r s : ℝ} (hr : 0 < r) (hs : r ≤ s) : r ≤ odd r s := by
  have h1 := cut_nonneg r s
  unfold odd; rw [sign_pos (hr.trans_le hs)]
  simp only [SignType.coe_one, mul_one]
  nlinarith

/-- geometric data of the domain used by the parametrix -/
private structure Geo (Ω : Set (EE n)) where
  r : ℝ
  col : Collar Ω r

namespace Geo

variable (o : Geo Ω)

/-- the unit normal, cut off away from the boundary -/
private noncomputable def nu (x : EE n) : EE n :=
  cut (2 * o.r) (signedDist Ω x) • gradient (signedDist Ω) x

/-- the cut-off -/
private noncomputable def chi (x : EE n) : ℝ := cut o.r (signedDist Ω x)

/-- the reflection -/
private noncomputable def rho (x : EE n) : EE n := x - (2 * signedDist Ω x) • o.nu x

/-- smooth bounded signed distance -/
private noncomputable def del (x : EE n) : ℝ := odd o.r (signedDist Ω x)

private lemma r_pos : 0 < o.r := o.col.r_pos
include o in
private lemma dom : Dom Ω := o.col.dom

/-- the compact set outside of which everything is trivial -/
private def tube : Set (EE n) := {x | |signedDist Ω x| ≤ 3 * o.r}

private lemma isCompact_tube : IsCompact o.tube := by
  have h1 : IsClosed o.tube := isClosed_le (continuous_abs.comp continuous_sd) continuous_const
  refine Metric.isCompact_of_isClosed_isBounded h1 ?_
  obtain ⟨R, hR⟩ := o.dom.isCompact_closure.isBounded.subset_closedBall 0
  refine (Metric.isBounded_closedBall (x := (0 : EE n)) (r := R + 3 * o.r)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  by_cases h0 : signedDist Ω x = 0
  · have := hR (o.dom.mem_frontier_iff.2 h0).1
    rw [mem_closedBall_zero_iff] at this
    linarith [o.r_pos]
  · obtain ⟨q, hq, hxq⟩ := o.dom.exists_foot h0
    have h2 := hR hq.1
    rw [mem_closedBall_zero_iff] at h2
    have h3 : ‖x‖ ≤ ‖x - q‖ + ‖q‖ := by simpa using norm_add_le (x - q) q
    rw [hxq] at h3
    have h4 : |signedDist Ω x| ≤ 3 * o.r := hx
    linarith

/-- gluing smooth functions -/
private lemma contDiff_of_tube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EE n → F}
    (h1 : ∀ x, |signedDist Ω x| < 8 * o.r → ContDiffAt ℝ ∞ f x)
    (h2 : ∀ x, 3 * o.r < |signedDist Ω x| → ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : |signedDist Ω x| < 8 * o.r
  · exact h1 x h
  · exact h2 x (by linarith [o.r_pos])

private lemma eventually_far {x : EE n} {a : ℝ} (hx : a < |signedDist Ω x|) :
    ∀ᶠ y in 𝓝 x, a < |signedDist Ω y| :=
  (isOpen_lt continuous_const (continuous_abs.comp continuous_sd)).mem_nhds hx

private lemma nu_smooth : ContDiff ℝ ∞ o.nu := by
  have hr := o.r_pos
  refine o.contDiff_of_tube (fun x hx => ?_) (fun x hx => ?_)
  · exact ((cut_contDiff _).contDiffAt.comp x (o.col.contDiffAt hx)).smul
      (o.col.contDiffAt_grad hx)
  · refine (contDiffAt_const (c := (0 : EE n))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_far hx] with y hy
    rw [nu, cut_eq_zero (by linarith) (by linarith), zero_smul]

private lemma chi_smooth : ContDiff ℝ ∞ o.chi := by
  have hr := o.r_pos
  refine o.contDiff_of_tube (fun x hx => ?_) (fun x hx => ?_)
  · exact (cut_contDiff _).contDiffAt.comp x (o.col.contDiffAt hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_far hx] with y hy
    rw [chi, cut_eq_zero (by linarith) (by linarith)]

private lemma shift_smooth : ContDiff ℝ ∞ (fun x => (2 * signedDist Ω x) • o.nu x) := by
  have hr := o.r_pos
  refine o.contDiff_of_tube (fun x hx => ?_) (fun x hx => ?_)
  · exact (contDiffAt_const.mul (o.col.contDiffAt hx)).smul o.nu_smooth.contDiffAt
  · refine (contDiffAt_const (c := (0 : EE n))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_far hx] with y hy
    rw [nu, cut_eq_zero (by linarith) (by linarith), zero_smul, smul_zero]

private lemma rho_smooth : ContDiff ℝ ∞ o.rho := contDiff_id.sub o.shift_smooth

private lemma del_smooth : ContDiff ℝ ∞ o.del := by
  have hr := o.r_pos
  refine o.contDiff_of_tube (fun x hx => ?_) (fun x hx => ?_)
  · by_cases h : |signedDist Ω x| < o.r
    · refine (o.col.contDiffAt hx).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_tube (Ω := Ω) o.r).mem_nhds h] with y hy
      exact odd_eq hr (le_of_lt hy)
    · have h0 : signedDist Ω x ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; exact h hr
      have h1 : ContDiffAt ℝ ∞ (fun y => cut o.r (signedDist Ω y) * signedDist Ω y
          + (1 - cut o.r (signedDist Ω y)) * (o.r * SignType.sign (signedDist Ω x))) x := by
        have h2 : ContDiffAt ℝ ∞ (fun y => cut o.r (signedDist Ω y)) x :=
          (cut_contDiff _).contDiffAt.comp x (o.col.contDiffAt hx)
        exact (h2.mul (o.col.contDiffAt hx)).add ((contDiffAt_const.sub h2).mul contDiffAt_const)
      refine h1.congr_of_eventuallyEq ?_
      have h2 : ∀ᶠ y in 𝓝 x, SignType.sign (signedDist Ω y) = SignType.sign (signedDist Ω x) := by
        rcases lt_or_gt_of_ne h0 with h3 | h3
        · filter_upwards [(isOpen_lt continuous_sd continuous_const).mem_nhds h3] with y hy
          rw [sign_neg hy, sign_neg h3]
        · filter_upwards [(isOpen_lt continuous_const continuous_sd).mem_nhds h3] with y hy
          rw [sign_pos hy, sign_pos h3]
      filter_upwards [h2] with y hy
      rw [del, odd, hy]
  · have h0 : signedDist Ω x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hx; linarith
    refine (contDiffAt_const (c := o.r * SignType.sign (signedDist Ω x))).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y in 𝓝 x, SignType.sign (signedDist Ω y) = SignType.sign (signedDist Ω x) := by
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · filter_upwards [(isOpen_lt continuous_sd continuous_const).mem_nhds h3] with y hy
        rw [sign_neg hy, sign_neg h3]
      · filter_upwards [(isOpen_lt continuous_const continuous_sd).mem_nhds h3] with y hy
        rw [sign_pos hy, sign_pos h3]
    filter_upwards [eventually_far hx, h2] with y hy hy2
    rw [del, odd, cut_eq_zero hr (by linarith), hy2]
    ring

private lemma compact_of_tube {F : Type*} [NormedAddCommGroup F] {f : EE n → F}
    (h : ∀ x, 3 * o.r < |signedDist Ω x| → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro o.isCompact_tube fun x hx => h x (not_le.1 hx)

private lemma nu_supp : HasCompactSupport o.nu := o.compact_of_tube fun x hx => by
  have hr := o.r_pos
  rw [nu, cut_eq_zero (by linarith) (by linarith), zero_smul]

private lemma chi_supp : HasCompactSupport o.chi := o.compact_of_tube fun x hx => by
  have hr := o.r_pos
  rw [chi, cut_eq_zero (by linarith) (by linarith)]

private lemma chi_nonneg (x : EE n) : 0 ≤ o.chi x := cut_nonneg _ _
private lemma chi_le_one (x : EE n) : o.chi x ≤ 1 := cut_le_one _ _

private lemma abs_lt_of_chi {x : EE n} (hx : o.chi x ≠ 0) : |signedDist Ω x| < 3 / 2 * o.r := by
  by_contra h
  exact hx (cut_eq_zero o.r_pos (not_lt.1 h))

private lemma nu_eq {x : EE n} (hx : |signedDist Ω x| ≤ 2 * o.r) :
    o.nu x = gradient (signedDist Ω) x := by
  rw [nu, cut_eq_one (by linarith [o.r_pos]) hx, one_smul]

private lemma norm_nu {x : EE n} (hx : |signedDist Ω x| ≤ 2 * o.r) : ‖o.nu x‖ = 1 := by
  rw [o.nu_eq hx]; exact o.col.grad x (by linarith [o.r_pos])

private lemma line {x : EE n} (hx : |signedDist Ω x| ≤ 2 * o.r) {s : ℝ} (hs : |s| < 6 * o.r) :
    signedDist Ω (x + s • o.nu x) = signedDist Ω x + s := by
  rw [o.nu_eq hx]; exact o.col.line (by linarith)

private lemma sd_rho {x : EE n} (hx : |signedDist Ω x| ≤ 2 * o.r) :
    signedDist Ω (o.rho x) = -signedDist Ω x := by
  have h := o.line hx (s := -(2 * signedDist Ω x)) (by
    rw [abs_neg, abs_mul, abs_two]; linarith [o.r_pos])
  rw [rho, sub_eq_add_neg, ← neg_smul, h]; ring

private lemma del_rho {x : EE n} (hx : o.chi x ≠ 0) : o.del (o.rho x) = -o.del x := by
  rw [del, o.sd_rho (by linarith [o.abs_lt_of_chi hx, o.r_pos]), odd_neg]; rfl

private lemma del_pos {x : EE n} (hx : x ∈ Ω) : 0 < o.del x := odd_pos o.r_pos (o.dom.mem_iff.1 hx)

private lemma del_neg {x : EE n} (hx : x ∉ closure Ω) : o.del x < 0 := by
  have h1 : signedDist Ω x < 0 := not_le.1 fun h => hx (o.dom.mem_closure_iff.2 h)
  have := odd_pos o.r_pos (s := -signedDist Ω x) (by linarith)
  rw [odd_neg] at this
  rw [del]; linarith

/-- distances from a reflected point to points of the domain -/
private lemma rho_dist {x y : EE n} (hK : x ∈ closure Ω) (h2 : |signedDist Ω x| ≤ 2 * o.r)
    (hy : y ∈ Ω) :
    signedDist Ω x ≤ ‖o.rho x - y‖ ∧ ‖x - y‖ ≤ 3 * ‖o.rho x - y‖ := by
  have h0 := o.dom.mem_closure_iff.1 hK
  have h3 := abs_sd_sub_le (Ω := Ω) y (o.rho x)
  rw [o.sd_rho h2, norm_sub_rev] at h3
  have h4 := o.dom.mem_iff.1 hy
  have h5 : signedDist Ω x ≤ ‖o.rho x - y‖ := by
    have := le_abs_self (signedDist Ω y - -signedDist Ω x)
    linarith
  refine ⟨h5, ?_⟩
  have h6 : ‖x - o.rho x‖ = 2 * signedDist Ω x := by
    rw [rho, sub_sub_cancel, norm_smul, o.norm_nu h2, mul_one, Real.norm_of_nonneg (by linarith)]
  have h7 : ‖x - y‖ ≤ ‖x - o.rho x‖ + ‖o.rho x - y‖ := by
    simpa using norm_add_le (x - o.rho x) (o.rho x - y)
  linarith

private lemma chi_frontier {x : EE n} (hx : x ∈ frontier Ω) : o.chi =ᶠ[𝓝 x] fun _ => 1 := by
  have h0 : |signedDist Ω x| < o.r := by
    rw [o.dom.mem_frontier_iff.1 hx, abs_zero]; exact o.r_pos
  filter_upwards [(isOpen_tube (Ω := Ω) o.r).mem_nhds h0] with y hy
  exact cut_eq_one o.r_pos (le_of_lt hy)

private lemma rho_frontier {x : EE n} (hx : x ∈ frontier Ω) : o.rho x = x := by
  rw [rho, o.dom.mem_frontier_iff.1 hx]; simp

private lemma nu_frontier {x : EE n} (hx : x ∈ frontier Ω) : o.nu x = gradient (signedDist Ω) x :=
  o.nu_eq (by rw [o.dom.mem_frontier_iff.1 hx, abs_zero]; linarith [o.r_pos])

private lemma norm_nu_frontier {x : EE n} (hx : x ∈ frontier Ω) : ‖o.nu x‖ = 1 :=
  o.norm_nu (by rw [o.dom.mem_frontier_iff.1 hx, abs_zero]; linarith [o.r_pos])

private lemma fderiv_rho_frontier {x : EE n} (hx : x ∈ frontier Ω) (v : EE n) :
    fderiv ℝ o.rho x v = v - (2 * ⟪o.nu x, v⟫) • o.nu x := by
  have h0 := o.dom.mem_frontier_iff.1 hx
  have h1 : HasFDerivAt (signedDist Ω) (ip n (gradient (signedDist Ω) x)) x :=
    o.col.hasFDerivAt_sd (by rw [h0, abs_zero]; linarith [o.r_pos])
  have h2 : HasFDerivAt o.nu (fderiv ℝ o.nu x) x :=
    (o.nu_smooth.differentiable (by simp) x).hasFDerivAt
  have h3 := (hasFDerivAt_id x).sub ((h1.const_mul 2).smul h2)
  have h4 : HasFDerivAt o.rho _ x := h3
  rw [h4.fderiv]
  simp [h0, ip_apply, o.nu_frontier hx]

include o in
/-- nearest boundary point from inside -/
private lemma foot {x : EE n} (hK : x ∈ closure Ω) : ∃ q ∈ frontier Ω,
    ‖x - q‖ = signedDist Ω x := by
  have h0 := o.dom.mem_closure_iff.1 hK
  rcases h0.eq_or_lt with h | h
  · exact ⟨x, o.dom.mem_frontier_iff.2 h.symm, by rw [sub_self, norm_zero, ← h]⟩
  · obtain ⟨q, hq, hxq⟩ := o.dom.exists_foot h.ne'
    exact ⟨q, hq, by rw [hxq, abs_of_pos h]⟩

private lemma norm_grad_del {x : EE n} (hx : |signedDist Ω x| < o.r) : ‖fderiv ℝ o.del x‖ = 1 := by
  have h1 : o.del =ᶠ[𝓝 x] signedDist Ω := by
    filter_upwards [(isOpen_tube (Ω := Ω) o.r).mem_nhds hx] with y hy
    exact odd_eq o.r_pos (le_of_lt hy)
  rw [h1.fderiv_eq, (o.col.hasFDerivAt_sd (by linarith [o.r_pos])).fderiv, norm_ip_apply]
  exact o.col.grad x (by linarith [o.r_pos])

private lemma fderiv_del_supp : HasCompactSupport (fderiv ℝ o.del) :=
  o.compact_of_tube fun x hx => by
  have hr := o.r_pos
  have h0 : signedDist Ω x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hx; linarith
  have h2 : ∀ᶠ y in 𝓝 x, SignType.sign (signedDist Ω y) = SignType.sign (signedDist Ω x) := by
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · filter_upwards [(isOpen_lt continuous_sd continuous_const).mem_nhds h3] with y hy
      rw [sign_neg hy, sign_neg h3]
    · filter_upwards [(isOpen_lt continuous_const continuous_sd).mem_nhds h3] with y hy
      rw [sign_pos hy, sign_pos h3]
  have h3 : o.del =ᶠ[𝓝 x] fun _ => o.r * SignType.sign (signedDist Ω x) := by
    filter_upwards [eventually_far hx, h2] with y hy hy2
    rw [del, odd, cut_eq_zero hr (by linarith), hy2]
    ring
  rw [h3.fderiv_eq]; simp

include o in
private lemma mem_of_dist_lt {x z : EE n} (h : ‖z - x‖ < signedDist Ω x) : z ∈ Ω := by
  refine o.dom.mem_iff.2 ?_
  have h1 := abs_sd_sub_le (Ω := Ω) x z
  rw [norm_sub_rev] at h1
  have := le_abs_self (signedDist Ω x - signedDist Ω z)
  linarith

include o in
private lemma segment_subset {x y : EE n} (h : ‖y - x‖ < signedDist Ω x) : segment ℝ x y ⊆ Ω := by
  intro z hz
  refine o.mem_of_dist_lt (lt_of_le_of_lt ?_ h)
  have := dist_add_dist_of_mem_segment hz
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm z x, dist_comm y x]
  linarith [dist_nonneg (x := z) (y := y)]

private lemma push_mem {x : EE n} (hK : x ∈ closure Ω) (hx : |signedDist Ω x| ≤ 2 * o.r) {s : ℝ}
    (h0 : 0 < s) (hs : s < 6 * o.r) : x + s • o.nu x ∈ Ω := by
  have h1 := o.dom.mem_closure_iff.1 hK
  rw [o.dom.mem_iff, o.line hx (by rwa [abs_of_pos h0])]
  linarith

include o in
/-- Lipschitz bounds along segments inside the domain give local Lipschitz bounds up to
the boundary. -/
private lemma quasiconvex : ∃ r₂ > 0, ∀ (F : Type) [NormedAddCommGroup F] (ψ : EE n → F) (C : ℝ),
    0 ≤ C →
    ContinuousOn ψ (closure Ω) → ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ r₂ →
    (∀ a b, segment ℝ a b ⊆ Ω → ‖a - x‖ ≤ 8 * ‖x - y‖ → ‖b - x‖ ≤ 8 * ‖x - y‖ →
      ‖ψ a - ψ b‖ ≤ C * ‖a - b‖) → ‖ψ x - ψ y‖ ≤ 10 * C * ‖x - y‖ := by
  have hr := o.r_pos
  obtain ⟨L, hL⟩ := o.nu_smooth.lipschitzWith_of_hasCompactSupport o.nu_supp (by simp)
  refine ⟨min (o.r / 2) (1 / (4 * (L + 1))), by positivity, ?_⟩
  intro F _ ψ C hC hψ x hx y hy hxy hseg
  have hxy1 := hxy.trans (min_le_left _ _)
  have hxy2 := hxy.trans (min_le_right _ _)
  have hdx := o.dom.mem_closure_iff.1 hx
  have hdy := o.dom.mem_closure_iff.1 hy
  set h := ‖x - y‖ with hh
  have hh0 : 0 ≤ h := norm_nonneg _
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hpos
  · have : x = y := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    rw [this, sub_self, norm_zero]; positivity
  rw [← hh] at hpos
  by_cases hd : h < signedDist Ω x
  · have h1 := hseg x y (o.segment_subset (by rwa [norm_sub_rev]))
      (by rw [sub_self, norm_zero]; linarith) (by rw [norm_sub_rev, ← hh]; linarith)
    refine h1.trans ?_
    rw [← hh]; nlinarith [mul_nonneg hC hpos.le]
  have hd' := not_lt.1 hd
  have hdy2 : signedDist Ω y ≤ 2 * h := by
    have h1 := abs_sd_sub_le (Ω := Ω) y x
    rw [norm_sub_rev, ← hh] at h1
    linarith [le_abs_self (signedDist Ω y - signedDist Ω x)]
  have key : ∀ z ∈ closure Ω, signedDist Ω z ≤ 2 * h → ‖z - x‖ ≤ h →
      ‖ψ z - ψ (z + (4 * h) • o.nu z)‖ ≤ C * (4 * h) := by
    intro z hz hzd hzx
    have hz0 := o.dom.mem_closure_iff.1 hz
    have hz2 : |signedDist Ω z| ≤ 2 * o.r := by rw [abs_of_nonneg hz0]; linarith
    have hnz := o.norm_nu hz2
    have h1 : Tendsto (fun s : ℝ => z + s • o.nu z) (𝓝[>] 0) (𝓝[closure Ω] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => z + s • o.nu z := by fun_prop
        have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h2
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 6 * o.r by linarith)] with s hs
        exact subset_closure (o.push_mem hz hz2 hs.1 hs.2)
    have h2 : Tendsto (fun s : ℝ => ‖ψ (z + s • o.nu z) - ψ (z + (4 * h) • o.nu z)‖) (𝓝[>] 0)
        (𝓝 ‖ψ z - ψ (z + (4 * h) • o.nu z)‖) := (((hψ z hz).tendsto.comp h1).sub_const _).norm
    refine le_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 * h by linarith)] with s hs
    have h3 : segment ℝ (z + s • o.nu z) (z + (4 * h) • o.nu z) ⊆ Ω := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      have h4 : a • (z + s • o.nu z) + b • (z + (4 * h) • o.nu z)
          = z + (a * s + b * (4 * h)) • o.nu z := by
        rw [show a = 1 - b by linarith]
        module
      rw [h4]
      have hs1 := hs.1
      have hs2 := hs.2
      have h5 : s ≤ a * s + b * (4 * h) := by
        have : a * s + b * s = s := by rw [← add_mul, hab, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left hs2.le hb]
      have h6 : a * s + b * (4 * h) ≤ 4 * h := by
        have : a * (4 * h) + b * (4 * h) = 4 * h := by rw [← add_mul, hab, one_mul]
        nlinarith [mul_le_mul_of_nonneg_left hs2.le ha]
      exact o.push_mem hz hz2 (by linarith) (by linarith)
    have h7 : ∀ s' : ℝ, 0 ≤ s' → s' ≤ 4 * h → ‖z + s' • o.nu z - x‖ ≤ 8 * h := by
      intro s' h0 h1
      have e : z + s' • o.nu z - x = (z - x) + s' • o.nu z := by abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hnz, mul_one, Real.norm_of_nonneg h0]
      linarith
    refine (hseg _ _ h3 (h7 s hs.1.le hs.2.le) (h7 _ (by linarith) le_rfl)).trans ?_
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hnz, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [hs.2])]
    exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hC
  have hx2 : |signedDist Ω x| ≤ 2 * o.r := by rw [abs_of_nonneg hdx]; linarith
  set x' := x + (4 * h) • o.nu x
  set y' := y + (4 * h) • o.nu y
  have hx'd : signedDist Ω x' = signedDist Ω x + 4 * h :=
    o.line hx2 (by rw [abs_of_pos (by linarith)]; linarith)
  have hxy' : ‖x' - y'‖ ≤ 2 * h := by
    have h1 : x' - y' = (x - y) + (4 * h) • (o.nu x - o.nu y) := by
      simp only [x', y', smul_sub]; abel
    have h2 : ‖o.nu x - o.nu y‖ ≤ L * h := by
      have := hL.dist_le_mul x y
      rwa [dist_eq_norm, dist_eq_norm] at this
    have h3 : 4 * h * (L * h) ≤ h := by
      have h4 : h * (4 * (L + 1)) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hxy2; exact hxy2
      have h5 : (0 : ℝ) ≤ L := L.2
      nlinarith
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 4 * h), ← hh]
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 4 * h)
    linarith
  have h1 := key x hx (by linarith) (by rw [sub_self, norm_zero]; linarith)
  have h2 := key y hy hdy2 (by rw [norm_sub_rev])
  have hy2 : |signedDist Ω y| ≤ 2 * o.r := by rw [abs_of_nonneg hdy]; linarith
  have hx'n : ‖x' - x‖ ≤ 8 * h := by
    rw [add_sub_cancel_left, norm_smul, o.norm_nu hx2, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hy'n : ‖y' - x‖ ≤ 8 * h := by
    have e : y' - x = (y - x) + (4 * h) • o.nu y := by simp only [y']; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, o.norm_nu hy2, mul_one, Real.norm_of_nonneg (by linarith), norm_sub_rev, ← hh]
    linarith
  have h3 := hseg x' y' (o.segment_subset (by rw [norm_sub_rev]; linarith)) hx'n hy'n
  have h4 : ψ x - ψ y = (ψ x - ψ x') + (ψ x' - ψ y') - (ψ y - ψ y') := by abel
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  have h5 := norm_add_le (ψ x - ψ x') (ψ x' - ψ y')
  have h6 := mul_le_mul_of_nonneg_left hxy' hC
  linarith

include o in
/-- the closure has unique derivatives -/
private lemma uniqueDiffOn : UniqueDiffOn ℝ (closure Ω) := by
  have hr := o.r_pos
  intro x hx
  by_cases hxO : x ∈ Ω
  · exact (o.dom.isOpen.uniqueDiffWithinAt hxO).mono subset_closure
  have h0 : signedDist Ω x = 0 := o.dom.mem_frontier_iff.1 ⟨hx, by
    rwa [o.dom.isOpen.interior_eq]⟩
  have hx2 : |signedDist Ω x| ≤ 2 * o.r := by rw [h0, abs_zero]; linarith
  set c := x + o.r • o.nu x
  have hc : signedDist Ω c = o.r := by
    rw [o.line hx2 (by rw [abs_of_pos hr]; linarith), h0, zero_add]
  have h1 : Metric.closedBall c o.r ⊆ closure Ω := by
    intro z hz
    refine o.dom.mem_closure_iff.2 ?_
    rw [mem_closedBall_iff_norm] at hz
    have h2 := abs_sd_sub_le (Ω := Ω) c z
    rw [norm_sub_rev, hc] at h2
    linarith [le_abs_self (o.r - signedDist Ω z)]
  refine UniqueDiffWithinAt.mono (uniqueDiffWithinAt_convex (convex_closedBall c o.r) ?_ ?_) h1
  · rw [interior_closedBall _ hr.ne']; exact ⟨c, Metric.mem_ball_self hr⟩
  · refine subset_closure ?_
    rw [mem_closedBall_iff_norm, ← neg_sub, norm_neg, add_sub_cancel_left, norm_smul,
      o.norm_nu hx2, mul_one, Real.norm_of_nonneg hr.le]

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open MathlibExt.Analysis.PDE.HeatKernel
open scoped RealInnerProductSpace

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- bounded measurable data -/
private structure Bdd (g : EE n → ℝ) (M : ℝ) : Prop where
  meas : AEStronglyMeasurable g volume
  le : ∀ y, |g y| ≤ M

private lemma Bdd.nonneg {g : EE n → ℝ} {M : ℝ} (hg : Bdd g M) : 0 ≤ M :=
  (abs_nonneg _).trans (hg.le 0)

private lemma aesm_conv {k : EE n → F} (hk : Continuous k) {g : EE n → ℝ}
    (hg : AEStronglyMeasurable g volume) (x : EE n) :
    AEStronglyMeasurable (fun y => g y • k (x - y)) volume :=
  hg.smul (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

private lemma norm_smul_kernel_le {k : EE n → F} {t C M : ℝ} {g : EE n → ℝ}
    (hb : ∀ z, ‖k z‖ ≤ C * G t z) (hg : Bdd g M) (x y : EE n) :
    ‖g y • k (x - y)‖ ≤ M * (C * G t (x - y)) := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hg.le y) (hb _) (norm_nonneg _) hg.nonneg

private lemma integrable_conv {k : EE n → F} (hk : Continuous k) {t C M : ℝ} (ht : 0 < t)
    (hb : ∀ z, ‖k z‖ ≤ C * G t z) {g : EE n → ℝ} (hg : Bdd g M) (x : EE n) :
    Integrable (fun y => g y • k (x - y)) := by
  refine Integrable.mono' (((integrable_G_sub ht x).const_mul C).const_mul M)
    (aesm_conv hk hg.meas x) (Eventually.of_forall fun y => norm_smul_kernel_le hb hg x y)

private lemma integrable_abs_mul_G {t M : ℝ} (ht : 0 < t) {g : EE n → ℝ} (hg : Bdd g M) (x : EE n) :
    Integrable (fun y => |g y| * G t (x - y)) := by
  refine Integrable.mono' ((integrable_G_sub ht x).const_mul M) ?_
    (Eventually.of_forall fun y => ?_)
  · exact (continuous_abs.comp_aestronglyMeasurable hg.meas).mul
      (integrable_G_sub ht x).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (G_nonneg ht _)]
    exact mul_le_mul_of_nonneg_right (hg.le y) (G_nonneg ht _)

/-- Gaussian average of the absolute value -/
private noncomputable def GA (t : ℝ) (g : EE n → ℝ) (x : EE n) : ℝ := ∫ y, |g y| * G t (x - y)

private lemma GA_nonneg {t : ℝ} (ht : 0 < t) (g : EE n → ℝ) (x : EE n) : 0 ≤ GA t g x :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (G_nonneg ht _)

private lemma GA_le {t M : ℝ} (ht : 0 < t) {g : EE n → ℝ} (hg : Bdd g M) (x : EE n) :
    GA t g x ≤ M := by
  calc GA t g x ≤ ∫ y, M * G t (x - y) := by
        refine integral_mono (integrable_abs_mul_G ht hg x) ((integrable_G_sub ht x).const_mul M) ?_
        intro y
        exact mul_le_mul_of_nonneg_right (hg.le y) (G_nonneg ht _)
    _ = M := by rw [integral_const_mul, integral_G_sub ht, mul_one]

private lemma norm_conv_le {k : EE n → F} {t C M : ℝ} (ht : 0 < t)
    (hb : ∀ z, ‖k z‖ ≤ C * G t z) {g : EE n → ℝ} (hg : Bdd g M) (x : EE n) :
    ‖∫ y, g y • k (x - y)‖ ≤ C * GA t g x := by
  rw [GA, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_abs_mul_G ht hg x).const_mul C)
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |g y| * ‖k (x - y)‖ ≤ |g y| * (C * G t (x - y)) :=
        mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    _ = _ := by ring

private lemma hasFDerivAt_conv {k : EE n → F} {k' : EE n → EE n →L[ℝ] F}
    (hk : ∀ z, HasFDerivAt k (k' z) z) (hk' : Continuous k') {t C M : ℝ} (ht : 0 < t)
    (hC : 0 ≤ C)
    (hb : ∀ z, ‖k z‖ ≤ C * G t z) (hb' : ∀ z, ‖k' z‖ ≤ C * G t z) {g : EE n → ℝ}
    (hg : Bdd g M) (x : EE n) :
    HasFDerivAt (fun x => ∫ y, g y • k (x - y)) (∫ y, g y • k' (x - y)) x := by
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun z => (hk z).continuousAt
  set D : ℝ := (cG n) ^ 3 * exp (1 / (8 * t))
  have hM := hg.nonneg
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => g y • k (x - y)) (F' := fun x y => g y • k' (x - y))
    (bound := fun y => M * (C * (D * G (4 * t) (x - y)))) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x' => aesm_conv hkc hg.meas x') (integrable_conv hkc ht hb hg x)
    (aesm_conv hk' hg.meas x) (Eventually.of_forall fun y x' hx' => ?_) ?_
    (Eventually.of_forall fun y x' _ => ?_)
  · refine (norm_smul_kernel_le hb' hg x' y).trans ?_
    have h1 : ‖x' - x‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hx').le
    have := G_shift_le (n := n) ht (t := t) (by linarith) (by linarith) (y := y) h1
    gcongr
  · exact (((integrable_G_sub (by positivity) x).const_mul D).const_mul C).const_mul M
  · have h1 : HasFDerivAt (fun x : EE n => k (x - y)) (k' (x' - y)) x' :=
      (hasFDerivAt_comp_sub y).2 (hk (x' - y))
    exact h1.const_smul (g y)

private lemma continuousOn_conv {k : ℝ → EE n → F}
    (hk : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioi 0 ×ˢ univ)) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ∀ t, 0 < t → ∀ z, ‖k t z‖ ≤ a t * G (2 * t) z)
    {M : ℝ} {g : EE n → ℝ} (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => ∫ y, g y • k p.1 (p.2 - y)) (Ioi 0 ×ˢ univ) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EE n))) := isOpen_Ioi.prod isOpen_univ
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  replace ht₀ : 0 < t₀ := ht₀
  apply ContinuousAt.continuousWithinAt
  have hM := hg.nonneg
  set D : ℝ := (cG n) ^ 3 * exp (1 / (8 * (2 * t₀)))
  have hkt : ∀ t, 0 < t → Continuous (k t) := fun t ht => by
    rw [← continuousOn_univ]
    exact hk.comp (f := fun z : EE n => (t, z)) (by fun_prop) fun z _ => ⟨ht, mem_univ _⟩
  have ev1 : ∀ᶠ p : ℝ × EE n in 𝓝 (t₀, x₀), p.1 ∈ Ioo (t₀ / 2) (2 * t₀) :=
    continuous_fst.continuousAt.eventually_mem
      (Ioo_mem_nhds (by simp only []; linarith) (by simp only []; linarith))
  have ev2 : ∀ᶠ p : ℝ × EE n in 𝓝 (t₀, x₀), p.2 ∈ Metric.ball x₀ 1 :=
    continuous_snd.continuousAt.eventually_mem (Metric.ball_mem_nhds _ one_pos)
  have ev3 : ∀ᶠ p : ℝ × EE n in 𝓝 (t₀, x₀), a p.1 < |a t₀| + 1 := by
    have h1 : ContinuousAt a t₀ := ha.continuousAt (Ioi_mem_nhds ht₀)
    have h2 : ContinuousAt (fun p : ℝ × EE n => a p.1) (t₀, x₀) :=
      ContinuousAt.comp (f := fun p : ℝ × EE n => p.1) (x := (t₀, x₀)) h1 continuousAt_fst
    exact h2.eventually_lt continuousAt_const (by simp only []; linarith [le_abs_self (a t₀)])
  refine continuousAt_of_dominated
    (bound := fun y => M * ((|a t₀| + 1) * (D * G (4 * (2 * t₀)) (x₀ - y)))) ?_ ?_ ?_ ?_
  · filter_upwards [ev1] with p hp
    exact aesm_conv (hkt p.1 (by linarith [hp.1])) hg.meas p.2
  · filter_upwards [ev1, ev2, ev3] with p hp hx hap
    refine Eventually.of_forall fun y => ?_
    have hp0 : 0 < p.1 := by linarith [hp.1]
    refine (norm_smul_kernel_le (hb p.1 hp0) hg p.2 y).trans ?_
    have h1 : ‖p.2 - x₀‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hx).le
    have h2 := G_shift_le (n := n) (t₀ := 2 * t₀) (by linarith) (t := 2 * p.1)
      (by linarith [hp.1]) (by linarith [hp.2]) (y := y) h1
    have h3 := G_nonneg (n := n) (t := 2 * p.1) (by linarith) (p.2 - y)
    have h4 : 0 ≤ |a t₀| + 1 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hM
    exact mul_le_mul hap.le h2 h3 h4
  · exact (((integrable_G_sub (by positivity) x₀).const_mul D).const_mul _).const_mul M
  · refine Eventually.of_forall fun y => ?_
    have h1 : ContinuousAt (fun p : ℝ × EE n => k p.1 p.2) (t₀, x₀ - y) :=
      hk.continuousAt (hopen.mem_nhds ⟨ht₀, mem_univ _⟩)
    have h2 : ContinuousAt (fun p : ℝ × EE n => k p.1 (p.2 - y)) (t₀, x₀) :=
      ContinuousAt.comp (f := fun p : ℝ × EE n => (p.1, p.2 - y)) (x := (t₀, x₀)) h1
        (by fun_prop)
    exact h2.const_smul (g y)

private noncomputable def H0 (t : ℝ) (g : EE n → ℝ) (x : EE n) : ℝ := ∫ y, g y • G t (x - y)
private noncomputable def H1 (t : ℝ) (g : EE n → ℝ) (x : EE n) : EE n →L[ℝ] ℝ :=
  ∫ y, g y • dG t (x - y)
private noncomputable def H2 (t : ℝ) (g : EE n → ℝ) (x : EE n) : EE n →L[ℝ] EE n →L[ℝ] ℝ :=
  ∫ y, g y • d2G t (x - y)

private lemma continuous_G {t : ℝ} (ht : 0 < t) : Continuous (G t : EE n → ℝ) :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_G ht z).continuousAt

private lemma continuous_dG {t : ℝ} (ht : 0 < t) : Continuous (dG t : EE n → _) :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_dG ht z).continuousAt

private lemma continuous_d2G {t : ℝ} (ht : 0 < t) : Continuous (d2G t : EE n → _) := by
  rw [← continuousOn_univ]
  exact continuousOn_d2G.comp (f := fun z : EE n => (t, z)) (by fun_prop)
    fun z _ => ⟨ht, mem_univ _⟩

private lemma norm_G_le {t : ℝ} (ht : 0 < t) (z : EE n) : ‖G t z‖ ≤ cG n * G (2 * t) z := by
  rw [Real.norm_of_nonneg (G_nonneg ht z)]; exact G_le_double ht z

section
variable {g : EE n → ℝ} {M : ℝ}

private lemma hasFDerivAt_H0 {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    HasFDerivAt (H0 t g) (H1 t g x) x := by
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith)
  have h3 := cG_pos (n := n)
  refine hasFDerivAt_conv (k := G t) (k' := dG t) (t := 2 * t) (C := cG n + cG n / √t)
    (hasFDerivAt_G ht) (continuous_dG ht) (by positivity) (by positivity)
    (fun z => (norm_G_le ht z).trans ?_) (fun z => (norm_dG_le ht z).trans ?_) hg x
  · exact mul_le_mul_of_nonneg_right (by simp only [le_add_iff_nonneg_right]; positivity) (h2 z)
  · exact mul_le_mul_of_nonneg_right (by simp only [le_add_iff_nonneg_left]; positivity) (h2 z)

private lemma hasFDerivAt_H1 {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    HasFDerivAt (H1 t g) (H2 t g x) x := by
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith)
  have h3 := cG_pos (n := n)
  refine hasFDerivAt_conv (k := dG t) (k' := d2G t) (t := 2 * t) (C := cG n / √t + 3 * cG n / t)
    (hasFDerivAt_dG ht) (continuous_d2G ht) (by positivity) (by positivity)
    (fun z => (norm_dG_le ht z).trans ?_) (fun z => (norm_d2G_le ht z).trans ?_) hg x
  · exact mul_le_mul_of_nonneg_right (by simp only [le_add_iff_nonneg_right]; positivity) (h2 z)
  · exact mul_le_mul_of_nonneg_right (by simp only [le_add_iff_nonneg_left]; positivity) (h2 z)

private lemma abs_H0_le_GA {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    |H0 t g x| ≤ GA t g x := by
  have := norm_conv_le (k := G t) (C := 1) ht (fun z => by
    rw [Real.norm_of_nonneg (G_nonneg ht z), one_mul]) hg x
  rwa [one_mul] at this

private lemma norm_H1_le_GA {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    ‖H1 t g x‖ ≤ cG n / √t * GA (2 * t) g x :=
  norm_conv_le (k := dG t) (by positivity) (norm_dG_le ht) hg x

private lemma norm_H2_le_GA {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    ‖H2 t g x‖ ≤ 3 * cG n / t * GA (2 * t) g x :=
  norm_conv_le (k := d2G t) (by positivity) (norm_d2G_le ht) hg x

private lemma abs_H0_le {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) : |H0 t g x| ≤ M :=
  (abs_H0_le_GA ht hg x).trans (GA_le ht hg x)

private lemma norm_H1_le {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    ‖H1 t g x‖ ≤ cG n / √t * M := by
  have h3 := cG_pos (n := n)
  exact (norm_H1_le_GA ht hg x).trans
    (mul_le_mul_of_nonneg_left (GA_le (by positivity) hg x) (by positivity))

private lemma norm_H2_le {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    ‖H2 t g x‖ ≤ 3 * cG n / t * M := by
  have h3 := cG_pos (n := n)
  exact (norm_H2_le_GA ht hg x).trans
    (mul_le_mul_of_nonneg_left (GA_le (by positivity) hg x) (by positivity))

private lemma continuousOn_H0 (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => H0 p.1 g p.2) (Ioi 0 ×ˢ univ) :=
  continuousOn_conv (k := fun t => G t) continuousOn_G (a := fun _ => cG n) continuousOn_const
    (fun _ ht z => norm_G_le ht z) hg

private lemma continuousOn_H1 (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => H1 p.1 g p.2) (Ioi 0 ×ˢ univ) := by
  refine continuousOn_conv (k := fun t => dG t) continuousOn_dG (a := fun t => cG n / √t) ?_
    (fun _ ht z => norm_dG_le ht z) hg
  exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht =>
    (sqrt_pos.2 ht).ne'

private lemma continuousOn_H2 (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => H2 p.1 g p.2) (Ioi 0 ×ˢ univ) := by
  refine continuousOn_conv (k := fun t => d2G t) continuousOn_d2G (a := fun t => 3 * cG n / t) ?_
    (fun _ ht z => norm_d2G_le ht z) hg
  exact continuousOn_const.div continuousOn_id fun t ht => (ne_of_gt ht)

end

/-- trace of a bilinear form -/
private noncomputable def tr (B : EE n →L[ℝ] EE n →L[ℝ] ℝ) : ℝ :=
  ∑ i, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

/-- trace as a continuous linear map -/
private noncomputable def trL (n : ℕ) : (EE n →L[ℝ] EE n →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1 : EE n)).comp
    (ContinuousLinearMap.apply ℝ (EE n →L[ℝ] ℝ) (EuclideanSpace.single i 1 : EE n))

private lemma trL_apply (B : EE n →L[ℝ] EE n →L[ℝ] ℝ) : trL n B = tr B := by
  simp [trL, tr, _root_.sum_apply]

private noncomputable def dtG (t : ℝ) (z : EE n) : ℝ :=
  G t z * (‖z‖ ^ 2 / (4 * t ^ 2) - n / (2 * t))

private lemma hasDerivAt_G_time {t : ℝ} (ht : 0 < t) (z : EE n) :
    HasDerivAt (fun s => G s z) (dtG t z) t := by
  have := hasDerivAt_heatKernel_time ht z
  rwa [finrank_euclideanSpace_fin] at this

private lemma tr_d2G {t : ℝ} (ht : 0 < t) (z : EE n) : tr (d2G t z) = dtG t z := by
  have h1 : ∑ i, z i * z i = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [tr, d2G, dtG, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, ip_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, PiLp.single_apply, ite_true, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h1]
  simp
  field_simp

private lemma abs_dtG_le {t : ℝ} (ht : 0 < t) (z : EE n) :
    ‖dtG t z‖ ≤ (2 + n) * cG n / t * G (2 * t) z := by
  have h := G_moment ht z (exp_moment2 ht (r := ‖z‖))
  have h' := G_le_double ht z
  have h0 := G_nonneg ht z
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith) z
  have h3 := cG_pos (n := n)
  have h5 : |‖z‖ ^ 2 / (4 * t ^ 2) - n / (2 * t)| ≤ ‖z‖ ^ 2 / (4 * t ^ 2) + n / (2 * t) := by
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  rw [dtG, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  calc G t z * |‖z‖ ^ 2 / (4 * t ^ 2) - n / (2 * t)|
      ≤ G t z * (‖z‖ ^ 2 / (4 * t ^ 2) + n / (2 * t)) := by gcongr
    _ = (‖z‖ ^ 2 * G t z) / (4 * t ^ 2) + n * G t z / (2 * t) := by ring
    _ ≤ (cG n * (8 * t) * G (2 * t) z) / (4 * t ^ 2) + n * (cG n * G (2 * t) z) / (2 * t) := by
        gcongr
    _ = (2 + n / 2) * (cG n / t * G (2 * t) z) := by field_simp; ring
    _ ≤ (2 + n) * (cG n / t * G (2 * t) z) := by
        have h6 : (0 : ℝ) ≤ n := by positivity
        have : 0 ≤ cG n / t * G (2 * t) z := by positivity
        apply mul_le_mul_of_nonneg_right _ this
        linarith
    _ = _ := by ring

private lemma continuous_dtG {t : ℝ} (ht : 0 < t) : Continuous (dtG t : EE n → ℝ) := by
  unfold dtG
  exact (continuous_G ht).mul (by fun_prop)

private lemma hasDerivAt_H0_time {g : EE n → ℝ} {M : ℝ} {t : ℝ} (ht : 0 < t) (hg : Bdd g M)
    (x : EE n) :
    HasDerivAt (fun s => H0 s g x) (tr (H2 t g x)) t := by
  have hM := hg.nonneg
  have h3 := cG_pos (n := n)
  set D : ℝ := (cG n) ^ 3 * exp (1 / (8 * (2 * t)))
  have key : HasDerivAt (fun s => H0 s g x) (∫ y, g y • dtG t (x - y)) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun y => M * ((2 + n) * cG n / (t / 2) * (D * G (4 * (2 * t)) (x - y))))
      (F := fun s y => g y • G s (x - y)) (F' := fun s y => g y • dtG s (x - y))
      (Ioo_mem_nhds (show t / 2 < t by linarith) (show t < 2 * t by linarith))
      ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Ioi_mem_nhds ht] with s hs
      exact aesm_conv (continuous_G hs) hg.meas x
    · exact integrable_conv (continuous_G ht) (t := 2 * t) (by positivity) (norm_G_le ht) hg x
    · exact aesm_conv (continuous_dtG ht) hg.meas x
    · refine Eventually.of_forall fun y s hs => ?_
      have hs0 : 0 < s := by linarith [hs.1]
      refine (norm_smul_kernel_le (abs_dtG_le hs0) hg x y).trans ?_
      have h2 := G_shift_le (n := n) (t₀ := 2 * t) (by linarith) (t := 2 * s)
        (by linarith [hs.1]) (by linarith [hs.2]) (x := x) (x' := x) (y := y) (by simp)
      have h4 := G_nonneg (n := n) (t := 2 * s) (by linarith) (x - y)
      refine mul_le_mul_of_nonneg_left ?_ hM
      refine mul_le_mul ?_ h2 h4 (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs.1.le
    · exact (((integrable_G_sub (by positivity) x).const_mul D).const_mul _).const_mul M
    · refine Eventually.of_forall fun y s hs => ?_
      have hs0 : 0 < s := by linarith [hs.1]
      exact (hasDerivAt_G_time hs0 (x - y)).const_smul (g y)
  convert key using 1
  rw [← trL_apply, H2, ← ContinuousLinearMap.integral_comp_comm _
    (integrable_conv (continuous_d2G ht) (t := 2 * t) (by positivity) (norm_d2G_le ht) hg x)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_smul, trL_apply, tr_d2G ht]

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open MathlibExt.Analysis.PDE.HeatKernel
open scoped RealInnerProductSpace

variable {n : ℕ}

private abbrev Bil (n : ℕ) := EE n →L[ℝ] EE n →L[ℝ] ℝ

/-- the derivative of `z ↦ ⟪z, ·⟫⟪z, ·⟫` -/
private noncomputable def dS (z : EE n) : EE n →L[ℝ] Bil n :=
  ((ContinuousLinearMap.smulRightL ℝ (EE n) (EE n →L[ℝ] ℝ)) (ip n z)).comp (ip n) +
  ((ContinuousLinearMap.smulRightL ℝ (EE n) (EE n →L[ℝ] ℝ)).flip (ip n z)).comp (ip n)

private lemma dS_apply (z v : EE n) :
    dS z v = (ip n z).smulRight (ip n v) + (ip n v).smulRight (ip n z) := by
  simp [dS]

private lemma hasFDerivAt_S (z : EE n) :
    HasFDerivAt (fun z : EE n => (ip n z).smulRight (ip n z)) (dS z) z := by
  have h := (ContinuousLinearMap.smulRightL ℝ (EE n) (EE n →L[ℝ] ℝ)).hasFDerivAt_of_bilinear
    (ip n).hasFDerivAt (ip n).hasFDerivAt (x := z)
  refine h.congr_fderiv ?_
  ext v a b
  simp [dS]

private lemma norm_dS_le (z : EE n) : ‖dS z‖ ≤ 2 * ‖z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [dS_apply]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
    norm_ip_apply, norm_ip_apply]
  ring

private lemma continuous_dS : Continuous (dS : EE n → _) := by
  unfold dS
  have h1 : Continuous fun z : EE n => ip n z := (ip n).continuous
  refine Continuous.add ?_ ?_
  · exact ((ContinuousLinearMap.continuous _).comp h1).clm_comp continuous_const
  · exact ((ContinuousLinearMap.continuous _).comp h1).clm_comp continuous_const

/-- third derivative of the kernel -/
private noncomputable def d3G (t : ℝ) (z : EE n) : EE n →L[ℝ] Bil n :=
  ((G t z / (4 * t ^ 2)) • dS z +
    ((1 / (4 * t ^ 2)) • dG t z).smulRight ((ip n z).smulRight (ip n z))) -
    ((1 / (2 * t)) • dG t z).smulRight (ip n)

private lemma hasFDerivAt_d2G {t : ℝ} (ht : 0 < t) (z : EE n) :
    HasFDerivAt (d2G t) (d3G t z) z := by
  have h1 : HasFDerivAt (fun z : EE n => G t z / (4 * t ^ 2)) ((1 / (4 * t ^ 2)) • dG t z) z := by
    refine ((hasFDerivAt_G ht z).const_mul (1 / (4 * t ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp only []; ring
  have h2 : HasFDerivAt (fun z : EE n => G t z / (2 * t)) ((1 / (2 * t)) • dG t z) z := by
    refine ((hasFDerivAt_G ht z).const_mul (1 / (2 * t))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp only []; ring
  have h3 := (h1.smul (hasFDerivAt_S z)).sub (h2.smul_const (ip n))
  exact h3

private lemma norm_dG (t : ℝ) (ht : 0 < t) (z : EE n) : ‖dG t z‖ = ‖z‖ * G t z / (2 * t) := by
  rw [dG, norm_smul, norm_ip_apply, norm_div, norm_neg, Real.norm_of_nonneg (G_nonneg ht z),
    Real.norm_of_nonneg (by positivity)]
  ring

private lemma norm_d3G_le {t : ℝ} (ht : 0 < t) (z : EE n) :
    ‖d3G t z‖ ≤ 18 * cG n / (t * √t) * G (2 * t) z := by
  have h := G_moment ht z (exp_moment3 ht (norm_nonneg z))
  have h' := G_moment ht z (exp_moment1 ht (r := ‖z‖))
  have h0 := G_nonneg ht z
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith) z
  have h3 := cG_pos (n := n)
  have h4 : ‖d3G t z‖ ≤ (G t z / (4 * t ^ 2)) * (2 * ‖z‖)
      + (1 / (4 * t ^ 2) * (‖z‖ * G t z / (2 * t))) * (‖z‖ * ‖z‖)
      + (1 / (2 * t) * (‖z‖ * G t z / (2 * t))) * 1 := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_dS_le z) (by positivity)
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_dG t ht,
        Real.norm_of_nonneg (by positivity), ContinuousLinearMap.norm_smulRight_apply,
        norm_ip_apply]
    · rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_dG t ht,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left norm_ip_le (by positivity)
  refine h4.trans ?_
  obtain ⟨s, hs, rfl, hst⟩ := exists_eq_sq ht
  rw [hst] at h h' ⊢
  calc _ = (3 / (4 * (s ^ 2) ^ 2)) * (‖z‖ * G (s ^ 2) z)
        + (1 / (8 * (s ^ 2) ^ 3)) * (‖z‖ ^ 3 * G (s ^ 2) z) := by field_simp; ring
    _ ≤ (3 / (4 * (s ^ 2) ^ 2)) * (cG n * (2 * s) * G (2 * s ^ 2) z)
        + (1 / (8 * (s ^ 2) ^ 3)) * (cG n * (128 * (s ^ 2 * s)) * G (2 * s ^ 2) z) := by gcongr
    _ = 35 / 2 * (cG n / (s ^ 2 * s) * G (2 * s ^ 2) z) := by field_simp; ring
    _ ≤ 18 * (cG n / (s ^ 2 * s) * G (2 * s ^ 2) z) := by
        have : 0 ≤ cG n / (s ^ 2 * s) * G (2 * s ^ 2) z := by positivity
        linarith
    _ = _ := by ring

private lemma continuous_d3G {t : ℝ} (ht : 0 < t) : Continuous (d3G t : EE n → _) := by
  have h1 : Continuous fun z : EE n => ip n z := (ip n).continuous
  have h2 : Continuous (fun z : EE n => (ip n z).smulRight (ip n z)) :=
    continuous_iff_continuousAt.2 fun z => (hasFDerivAt_S z).continuousAt
  have h3 := continuous_G (n := n) ht
  have h4 := continuous_dG (n := n) ht
  unfold d3G
  refine Continuous.sub (Continuous.add ?_ ?_) ?_
  · exact (h3.div_const _).smul continuous_dS
  · exact ((ContinuousLinearMap.smulRightL ℝ (EE n) (Bil n)).continuous.comp
      (h4.const_smul (1 / (4 * t ^ 2)))).clm_apply h2
  · exact ((ContinuousLinearMap.smulRightL ℝ (EE n) (Bil n)).continuous.comp
      (h4.const_smul (1 / (2 * t)))).clm_apply (continuous_const (y := ip n))

section
variable {g : EE n → ℝ} {M : ℝ}

private noncomputable def H3 (t : ℝ) (g : EE n → ℝ) (x : EE n) : EE n →L[ℝ] Bil n :=
  ∫ y, g y • d3G t (x - y)

private lemma hasFDerivAt_H2 {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    HasFDerivAt (H2 t g) (H3 t g x) x := by
  have h2 := G_nonneg (n := n) (t := 2 * t) (by linarith)
  have h3 := cG_pos (n := n)
  refine hasFDerivAt_conv (k := d2G t) (k' := d3G t) (t := 2 * t)
    (C := 3 * cG n / t + 18 * cG n / (t * √t))
    (hasFDerivAt_d2G ht) (continuous_d3G ht) (by positivity) (by positivity)
    (fun z => (norm_d2G_le ht z).trans ?_) (fun z => (norm_d3G_le ht z).trans ?_) hg x
  · exact mul_le_mul_of_nonneg_right (by simp only [le_add_iff_nonneg_right]; positivity) (h2 z)
  · exact mul_le_mul_of_nonneg_right (by simp only [le_add_iff_nonneg_left]; positivity) (h2 z)

private lemma norm_H3_le {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    ‖H3 t g x‖ ≤ 18 * cG n / (t * √t) * M := by
  have h3 := cG_pos (n := n)
  exact (norm_conv_le (k := d3G t) (by positivity) (norm_d3G_le ht) hg x).trans
    (mul_le_mul_of_nonneg_left (GA_le (by positivity) hg x) (by positivity))

private lemma sub_le_of_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EE n → F}
    {f' : EE n → EE n →L[ℝ] F} {C : ℝ} (hf : ∀ x, HasFDerivAt f (f' x) x)
    (hC : ∀ x, ‖f' x‖ ≤ C) (x y : EE n) : ‖f x - f y‖ ≤ C * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hf z).hasFDerivWithinAt) (fun z _ => hC z) (mem_univ y) (mem_univ x)

private lemma H0_lip {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x y : EE n) :
    |H0 t g x - H0 t g y| ≤ cG n / √t * M * ‖x - y‖ :=
  sub_le_of_deriv (hasFDerivAt_H0 ht hg) (norm_H1_le ht hg) x y

private lemma H1_lip {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x y : EE n) :
    ‖H1 t g x - H1 t g y‖ ≤ 3 * cG n / t * M * ‖x - y‖ :=
  sub_le_of_deriv (hasFDerivAt_H1 ht hg) (norm_H2_le ht hg) x y

private lemma H2_lip {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x y : EE n) :
    ‖H2 t g x - H2 t g y‖ ≤ 18 * cG n / (t * √t) * M * ‖x - y‖ :=
  sub_le_of_deriv (hasFDerivAt_H2 ht hg) (norm_H3_le ht hg) x y

end

/-- spreading constant -/
private noncomputable def c9 (n : ℕ) : ℝ := 9 ^ ((n : ℝ) / 2)

private lemma c9_pos : 0 < c9 n := by unfold c9; positivity

private lemma G_spread {t : ℝ} (ht : 0 < t) {z z' : EE n} (h : ‖z‖ ≤ 3 * ‖z'‖) :
    G (2 * t) z' ≤ c9 n * G (18 * t) z := by
  rw [G_eq, G_eq]
  have h1 : (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) = c9 n * (4 * π * (18 * t)) ^ (-(n : ℝ) / 2) := by
    have h2 : 4 * π * (18 * t) = 9 * (4 * π * (2 * t)) := by ring
    have h3 : (9 : ℝ) ^ ((n : ℝ) / 2) * 9 ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    rw [h2, Real.mul_rpow (x := 9) (by norm_num) (by positivity), c9]
    calc _ = 1 * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) := (one_mul _).symm
      _ = _ := by rw [← h3]; ring
  rw [h1, mul_assoc, mul_assoc]
  have h9 := c9_pos (n := n)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_)
    (by positivity)) h9.le
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : ‖z‖ ^ 2 ≤ 9 * ‖z'‖ ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg z']
  nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]

/-- Hölder moments of the Gaussian -/
private lemma rpow_mul_G_le {t β : ℝ} (ht : 0 < t) (h0 : 0 < β) (h1 : β ≤ 1) (z : EE n) :
    ‖z‖ ^ β * G t z ≤ cG n * (2 * √t) ^ β * G (2 * t) z := by
  refine G_moment ht z ?_
  have h2 : exp (-‖z‖ ^ 2 / (8 * t)) ≤ (exp (-‖z‖ ^ 2 / (8 * t))) ^ β := by
    have h3 : exp (-‖z‖ ^ 2 / (8 * t)) ≤ 1 := by
      apply exp_le_one_iff.2
      have : 0 ≤ ‖z‖ ^ 2 / (8 * t) := by positivity
      rw [neg_div]; linarith
    simpa using Real.rpow_le_rpow_of_exponent_ge (exp_pos _) h3 h1
  calc ‖z‖ ^ β * exp (-‖z‖ ^ 2 / (8 * t)) ≤ ‖z‖ ^ β * (exp (-‖z‖ ^ 2 / (8 * t))) ^ β := by gcongr
    _ = (‖z‖ * exp (-‖z‖ ^ 2 / (8 * t))) ^ β := by
        rw [Real.mul_rpow (norm_nonneg _) (exp_pos _).le]
    _ ≤ (2 * √t) ^ β := by
        apply Real.rpow_le_rpow (by positivity) (exp_moment1 ht) h0.le

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- two-jets of real functions -/
private abbrev Jet (n : ℕ) := ℝ × (EE n →L[ℝ] ℝ) × Bil n

namespace Geo

variable (o : Geo Ω)

/-- first-order reflection coefficients -/
private noncomputable def M1 (x : EE n) : Jet n →L[ℝ] (EE n →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun J => J.1 • fderiv ℝ o.chi x + o.chi x • J.2.1.comp (fderiv ℝ o.rho x)
      map_add' := fun J J' => by
        ext v; simp only [Prod.fst_add, Prod.snd_add, _root_.add_apply, _root_.smul_apply,
          smul_eq_mul, ContinuousLinearMap.comp_apply]; ring
      map_smul' := fun c J => by
        ext v; simp only [Prod.smul_fst, Prod.smul_snd, _root_.add_apply, _root_.smul_apply,
          smul_eq_mul, ContinuousLinearMap.comp_apply, RingHom.id_apply]; ring }

private lemma M1_apply (x : EE n) (J : Jet n) :
    o.M1 x J = J.1 • fderiv ℝ o.chi x + o.chi x • J.2.1.comp (fderiv ℝ o.rho x) := rfl

/-- second-order reflection coefficients, applied form -/
private noncomputable def M2fun (x : EE n) (J : Jet n) : Bil n :=
  (J.1 • fderiv ℝ (fderiv ℝ o.chi) x +
    (J.2.1.comp (fderiv ℝ o.rho x)).smulRight (fderiv ℝ o.chi x)) +
  (o.chi x • (((ContinuousLinearMap.compL ℝ (EE n) (EE n) ℝ) J.2.1).comp
      (fderiv ℝ (fderiv ℝ o.rho) x) +
    ((ContinuousLinearMap.compL ℝ (EE n) (EE n) ℝ).flip (fderiv ℝ o.rho x)).comp
      (J.2.2.comp (fderiv ℝ o.rho x))) +
    (fderiv ℝ o.chi x).smulRight (J.2.1.comp (fderiv ℝ o.rho x)))

private noncomputable def M2 (x : EE n) : Jet n →L[ℝ] Bil n :=
  LinearMap.toContinuousLinearMap
    { toFun := o.M2fun x
      map_add' := fun J J' => by
        ext v w
        simp only [M2fun, Prod.fst_add, Prod.snd_add, _root_.add_apply, _root_.smul_apply,
          smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]; ring
      map_smul' := fun c J => by
        ext v w
        simp only [M2fun, Prod.smul_fst, Prod.smul_snd, _root_.add_apply, _root_.smul_apply,
          smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, RingHom.id_apply]
        ring }

private lemma M2_apply (x : EE n) (J : Jet n) : o.M2 x J = o.M2fun x J := rfl

/-- coefficients of the error term -/
private noncomputable def MR (x : EE n) : Jet n →L[ℝ] ℝ :=
  o.chi x • (trL n).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) -
    (trL n).comp (o.M2 x)

private lemma MR_apply (x : EE n) (J : Jet n) : o.MR x J = o.chi x * tr J.2.2 - tr (o.M2 x J) := by
  simp [MR, trL_apply]

private lemma drho_smooth : ContDiff ℝ ∞ (fderiv ℝ o.rho) := o.rho_smooth.fderiv_right (by simp)
private lemma d2rho_smooth : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ o.rho)) :=
  o.drho_smooth.fderiv_right (by simp)
private lemma dchi_smooth : ContDiff ℝ ∞ (fderiv ℝ o.chi) := o.chi_smooth.fderiv_right (by simp)
private lemma d2chi_smooth : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ o.chi)) :=
  o.dchi_smooth.fderiv_right (by simp)

private lemma M1_smooth : ContDiff ℝ ∞ o.M1 := by
  rw [contDiff_clm_apply_iff]
  intro J
  simp only [M1_apply]
  have h1 : ContDiff ℝ ∞ fun x => J.1 • fderiv ℝ o.chi x := o.dchi_smooth.const_smul J.1
  have h2 : ContDiff ℝ ∞ fun x => J.2.1.comp (fderiv ℝ o.rho x) :=
    (contDiff_const (c := J.2.1)).clm_comp o.drho_smooth
  exact h1.add (o.chi_smooth.smul h2)

private lemma M2_smooth : ContDiff ℝ ∞ o.M2 := by
  rw [contDiff_clm_apply_iff]
  intro J
  simp only [M2_apply, M2fun]
  have h1 := o.chi_smooth
  have h2 := o.dchi_smooth
  have h3 := o.d2chi_smooth
  have h4 := o.drho_smooth
  have h5 := o.d2rho_smooth
  have h6 : ContDiff ℝ ∞ fun x => J.2.1.comp (fderiv ℝ o.rho x) :=
    (contDiff_const (c := J.2.1)).clm_comp h4
  have h7 : ContDiff ℝ ∞ fun x => J.2.2.comp (fderiv ℝ o.rho x) :=
    (contDiff_const (c := J.2.2)).clm_comp h4
  have h8 : ContDiff ℝ ∞ fun x => ((ContinuousLinearMap.compL ℝ (EE n) (EE n) ℝ) J.2.1).comp
      (fderiv ℝ (fderiv ℝ o.rho) x) :=
    (contDiff_const (c := (ContinuousLinearMap.compL ℝ (EE n) (EE n) ℝ) J.2.1)).clm_comp h5
  have h9 : ContDiff ℝ ∞ fun x =>
      (ContinuousLinearMap.compL ℝ (EE n) (EE n) ℝ).flip (fderiv ℝ o.rho x) :=
    ((ContinuousLinearMap.compL ℝ (EE n) (EE n) ℝ).flip.contDiff).comp h4
  have h10 : ContDiff ℝ ∞ fun x => J.1 • fderiv ℝ (fderiv ℝ o.chi) x := h3.const_smul J.1
  have h11 : ContDiff ℝ ∞ fun x => ((ContinuousLinearMap.compL ℝ (EE n) (EE n) ℝ).flip
      (fderiv ℝ o.rho x)).comp (J.2.2.comp (fderiv ℝ o.rho x)) := h9.clm_comp h7
  have h12 : ContDiff ℝ ∞ fun x =>
      (J.2.1.comp (fderiv ℝ o.rho x)).smulRight (fderiv ℝ o.chi x) := h6.smulRight h2
  have h13 : ContDiff ℝ ∞ fun x =>
      (fderiv ℝ o.chi x).smulRight (J.2.1.comp (fderiv ℝ o.rho x)) := h2.smulRight h6
  exact (h10.add h12).add ((h1.smul (h8.add h11)).add h13)

private lemma MR_smooth : ContDiff ℝ ∞ o.MR :=
  (o.chi_smooth.smul contDiff_const).sub (contDiff_const.clm_comp o.M2_smooth)

private lemma chi_eventually_zero {x : EE n} (hx : 3 / 2 * o.r < |signedDist Ω x|) :
    o.chi =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [eventually_far hx] with y hy
  rw [chi, cut_eq_zero o.r_pos hy.le]

private lemma coef_zero {x : EE n} (hx : 3 / 2 * o.r < |signedDist Ω x|) :
    o.chi x = 0 ∧ o.M1 x = 0 ∧ o.M2 x = 0 ∧ o.MR x = 0 := by
  have h1 := o.chi_eventually_zero hx
  have h2 : o.chi x = 0 := h1.eq_of_nhds
  have h3 : fderiv ℝ o.chi =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h1.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]; simp
  have h4 : fderiv ℝ o.chi x = 0 := h3.eq_of_nhds
  have h5 : fderiv ℝ (fderiv ℝ o.chi) x = 0 := by rw [h3.fderiv_eq]; simp
  have h6 : o.M2 x = 0 := by
    refine ContinuousLinearMap.ext fun J => ?_
    rw [M2_apply, M2fun, h2, h4, h5]
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    simp
  refine ⟨h2, ?_, h6, ?_⟩
  · refine ContinuousLinearMap.ext fun J => ?_
    rw [M1_apply, h2, h4]; simp
  · refine ContinuousLinearMap.ext fun J => ?_
    rw [MR_apply, h2, h6]; simp [tr]

private lemma M1_supp : HasCompactSupport o.M1 := o.compact_of_tube fun x hx =>
  (o.coef_zero (by linarith [o.r_pos])).2.1
private lemma M2_supp : HasCompactSupport o.M2 := o.compact_of_tube fun x hx =>
  (o.coef_zero (by linarith [o.r_pos])).2.2.1
private lemma MR_supp : HasCompactSupport o.MR := o.compact_of_tube fun x hx =>
  (o.coef_zero (by linarith [o.r_pos])).2.2.2

/-- jet of a function with given derivatives -/
private def jet (f : EE n → ℝ) (f1 : EE n → EE n →L[ℝ] ℝ) (f2 : EE n → Bil n) (z : EE n) : Jet n :=
  (f z, f1 z, f2 z)

/-- symmetrisation -/
private noncomputable def sym (f : EE n → ℝ) (x : EE n) : ℝ := f x + o.chi x * f (o.rho x)

private lemma hasFDerivAt_rho (x : EE n) : HasFDerivAt o.rho (fderiv ℝ o.rho x) x :=
  (o.rho_smooth.differentiable (by simp) x).hasFDerivAt
private lemma hasFDerivAt_drho (x : EE n) :
    HasFDerivAt (fderiv ℝ o.rho) (fderiv ℝ (fderiv ℝ o.rho) x) x :=
  (o.drho_smooth.differentiable (by simp) x).hasFDerivAt
private lemma hasFDerivAt_chi (x : EE n) : HasFDerivAt o.chi (fderiv ℝ o.chi x) x :=
  (o.chi_smooth.differentiable (by simp) x).hasFDerivAt
private lemma hasFDerivAt_dchi (x : EE n) :
    HasFDerivAt (fderiv ℝ o.chi) (fderiv ℝ (fderiv ℝ o.chi) x) x :=
  (o.dchi_smooth.differentiable (by simp) x).hasFDerivAt

variable {f : EE n → ℝ} {f1 : EE n → EE n →L[ℝ] ℝ} {f2 : EE n → Bil n}

private lemma hasFDerivAt_sym (h1 : ∀ z, HasFDerivAt f (f1 z) z) (x : EE n) :
    HasFDerivAt (o.sym f) (f1 x + o.M1 x (jet f f1 f2 (o.rho x))) x := by
  have h2 := (h1 x).add ((o.hasFDerivAt_chi x).mul ((h1 (o.rho x)).comp x (o.hasFDerivAt_rho x)))
  refine h2.congr_fderiv ?_
  ext v
  simp only [M1_apply, jet, _root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp]
  ring

private lemma hasFDerivAt_sym1 (h1 : ∀ z, HasFDerivAt f (f1 z) z)
    (h2 : ∀ z, HasFDerivAt f1 (f2 z) z)
    (x : EE n) :
    HasFDerivAt (fun x => f1 x + o.M1 x (jet f f1 f2 (o.rho x)))
      (f2 x + o.M2 x (jet f f1 f2 (o.rho x))) x := by
  have a1 := ((h1 (o.rho x)).comp x (o.hasFDerivAt_rho x)).smul (o.hasFDerivAt_dchi x)
  have a2 := ((h2 (o.rho x)).comp x (o.hasFDerivAt_rho x)).clm_comp (o.hasFDerivAt_drho x)
  have a3 := (o.hasFDerivAt_chi x).smul a2
  exact (h2 x).add (a1.add a3)

private lemma sym1_normal {x : EE n} (hx : x ∈ frontier Ω) :
    (f1 x + o.M1 x (jet f f1 f2 (o.rho x))) (o.nu x) = 0 := by
  have h1 := o.chi_frontier hx
  have h2 : o.chi x = 1 := h1.eq_of_nhds
  have h3 : fderiv ℝ o.chi x = 0 := by rw [h1.fderiv_eq]; simp
  simp only [M1_apply, h2, h3, jet, o.rho_frontier hx, smul_zero, zero_add, one_smul,
    _root_.add_apply, ContinuousLinearMap.comp_apply, o.fderiv_rho_frontier hx,
    real_inner_self_eq_norm_sq, o.norm_nu_frontier hx, map_sub, map_smul, smul_eq_mul]
  ring

private lemma tr_add (A B : Bil n) : tr (A + B) = tr A + tr B := by
  rw [← trL_apply, map_add, trL_apply, trL_apply]

private lemma tr_sym2 (x : EE n) (J : Jet n) :
    tr (f2 x + o.M2 x J) = tr (f2 x) + o.chi x * tr J.2.2 - o.MR x J := by
  rw [tr_add, MR_apply]; ring

/-- at the boundary the leading coefficient of the error vanishes -/
private lemma MR_frontier {x : EE n} (hx : x ∈ frontier Ω) (B : Bil n) : o.MR x (0, 0, B) = 0 := by
  have h1 := o.chi_frontier hx
  have h2 : o.chi x = 1 := h1.eq_of_nhds
  have h3 : fderiv ℝ o.chi x = 0 := by rw [h1.fderiv_eq]; simp
  have h30 := o.fderiv_rho_frontier hx
  have hν : ‖o.nu x‖ = 1 := o.norm_nu_frontier hx
  generalize o.nu x = ν at hν h30
  have h4 : ∀ v w, o.M2 x (0, 0, B) v w = B (v - (2 * ⟪ν, v⟫) • ν) (w - (2 * ⟪ν, w⟫) • ν) := by
    intro v w
    simp only [M2_apply, M2fun, h2, h3]
    simp only [zero_smul, ContinuousLinearMap.zero_comp, map_zero, zero_add, add_zero, one_smul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, _root_.add_apply, _root_.zero_apply,
      ContinuousLinearMap.smulRight_apply, smul_zero, h30]
  rw [MR_apply, h2, one_mul]
  simp only [tr, h4]
  have h5 : ∀ i, ⟪ν, (EuclideanSpace.single i 1 : EE n)⟫ = ν i := fun i => by
    simp [EuclideanSpace.inner_single_right]
  have h6 : ∑ i, ν i • (EuclideanSpace.single i 1 : EE n) = ν := by
    have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr ν
    simpa using this
  have h7 : ∑ i, ν i * ν i = 1 := by
    have : ∑ i, ν i * ν i = ‖ν‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [this, hν, one_pow]
  have h8 : ∑ i, ν i * B ν (EuclideanSpace.single i 1) = B ν ν := by
    have : B ν ν = B ν (∑ i, ν i • (EuclideanSpace.single i 1 : EE n)) := by rw [h6]
    rw [this, map_sum]
    simp only [map_smul, smul_eq_mul]
  have h9 : ∑ i, ν i * B (EuclideanSpace.single i 1) ν = B ν ν := by
    have : B ν ν = B (∑ i, ν i • (EuclideanSpace.single i 1 : EE n)) ν := by rw [h6]
    rw [this, map_sum, _root_.sum_apply]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  have h10 : ∀ i, B ((EuclideanSpace.single i 1 : EE n) - (2 * ν i) • ν)
      ((EuclideanSpace.single i 1 : EE n) - (2 * ν i) • ν)
      = B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
        - 2 * (ν i * B (EuclideanSpace.single i 1) ν) - 2 * (ν i * B ν (EuclideanSpace.single i 1))
        + 4 * (ν i * ν i) * B ν ν := by
    intro i
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    ring
  simp only [h5, h10]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, h7, h8, h9]
  ring

/-- bounds of the coefficients -/
private lemma exists_coef_bound : ∃ C : ℝ, 1 ≤ C ∧ (∀ x J, ‖o.M1 x J‖ ≤ C * (|J.1| + ‖J.2.1‖)) ∧
    (∀ x J, ‖o.M2 x J‖ ≤ C * ‖J‖) ∧
    (∀ x ∈ closure Ω, ∀ J, |o.MR x J| ≤ C * (|J.1| + ‖J.2.1‖ + signedDist Ω x * ‖J.2.2‖)) ∧
    (∀ x x' J, ‖o.M1 x J - o.M1 x' J‖ ≤ C * ‖x - x'‖ * ‖J‖) ∧
    (∀ x x' J, ‖o.M2 x J - o.M2 x' J‖ ≤ C * ‖x - x'‖ * ‖J‖) ∧
    (∀ x x' J, ‖o.MR x J - o.MR x' J‖ ≤ C * ‖x - x'‖ * ‖J‖) ∧
    (∀ x x', ‖o.rho x - o.rho x'‖ ≤ C * ‖x - x'‖) ∧
    (∀ x x', |o.chi x - o.chi x'| ≤ C * ‖x - x'‖) ∧ (∀ x J, |o.MR x J| ≤ C * ‖J‖) := by
  obtain ⟨C1, h1⟩ := o.M1_supp.exists_bound_of_continuous o.M1_smooth.continuous
  obtain ⟨C2, h2⟩ := o.M2_supp.exists_bound_of_continuous o.M2_smooth.continuous
  obtain ⟨C3, h3⟩ := o.MR_supp.exists_bound_of_continuous o.MR_smooth.continuous
  obtain ⟨L1, k1⟩ := o.M1_smooth.lipschitzWith_of_hasCompactSupport o.M1_supp (by simp)
  obtain ⟨L2, k2⟩ := o.M2_smooth.lipschitzWith_of_hasCompactSupport o.M2_supp (by simp)
  obtain ⟨L3, k3⟩ := o.MR_smooth.lipschitzWith_of_hasCompactSupport o.MR_supp (by simp)
  obtain ⟨L4, k4⟩ := o.chi_smooth.lipschitzWith_of_hasCompactSupport o.chi_supp (by simp)
  obtain ⟨L5, k5⟩ := o.shift_smooth.lipschitzWith_of_hasCompactSupport
    (o.compact_of_tube fun x hx => by
      have hr := o.r_pos
      rw [nu, cut_eq_zero (by linarith) (by linarith), zero_smul, smul_zero]) (by simp)
  have p1 := (norm_nonneg _).trans (h1 0)
  have p2 := (norm_nonneg _).trans (h2 0)
  have p3 := (norm_nonneg _).trans (h3 0)
  have q1 := L1.coe_nonneg; have q2 := L2.coe_nonneg; have q3 := L3.coe_nonneg
  have q4 := L4.coe_nonneg; have q5 := L5.coe_nonneg
  have lipb : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : EE n → Jet n →L[ℝ] F}
      {L : NNReal}, LipschitzWith L A → ∀ x x' J, ‖A x J - A x' J‖ ≤ L * ‖x - x'‖ * ‖J‖ := by
    intro F _ _ A L hA x x' J
    rw [← _root_.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have := hA.dist_le_mul x x'
    rw [dist_eq_norm, dist_eq_norm] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  set C : ℝ := 1 + C1 + C2 + C3 + L1 + L2 + L3 + L4 + L5 with hC
  have c1 : C1 ≤ C := by linarith
  have c2 : C2 ≤ C := by linarith
  have c3 : C3 ≤ C := by linarith
  have e1 : (L1 : ℝ) ≤ C := by linarith
  have e2 : (L2 : ℝ) ≤ C := by linarith
  have e3 : (L3 : ℝ) ≤ C := by linarith
  have e4 : (L4 : ℝ) ≤ C := by linarith
  have e5 : 1 + (L5 : ℝ) ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x J
    have hj : o.M1 x J = o.M1 x (J.1, J.2.1, 0) := by simp [M1_apply]
    rw [hj]
    refine ((o.M1 x).le_opNorm _).trans ?_
    have hn : ‖((J.1, J.2.1, 0) : Jet n)‖ ≤ |J.1| + ‖J.2.1‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, Real.norm_eq_abs]
      refine max_le (by linarith [norm_nonneg J.2.1]) (max_le (by linarith [abs_nonneg J.1])
        (by positivity))
    exact mul_le_mul ((h1 x).trans c1) hn (norm_nonneg _) hC0
  · intro x J
    exact ((o.M2 x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((h2 x).trans c2)
      (norm_nonneg _))
  · intro x hx J
    have hj : o.MR x J = o.MR x (J.1, J.2.1, 0) + o.MR x (0, 0, J.2.2) := by
      rw [← map_add]; simp
    obtain ⟨q, hq, hxq⟩ := o.foot hx
    have h4 := lipb k3 x q (0, 0, J.2.2)
    rw [o.MR_frontier hq, sub_zero, hxq] at h4
    have hn1 : ‖((0, 0, J.2.2) : Jet n)‖ ≤ ‖J.2.2‖ := by
      rw [Prod.norm_def, Prod.norm_def]; simp
    have hn : ‖((J.1, J.2.1, 0) : Jet n)‖ ≤ |J.1| + ‖J.2.1‖ := by
      rw [Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, Real.norm_eq_abs]
      refine max_le (by linarith [norm_nonneg J.2.1]) (max_le (by linarith [abs_nonneg J.1])
        (by positivity))
    have hd := o.dom.mem_closure_iff.1 hx
    have h5 := ((o.MR x).le_opNorm (J.1, J.2.1, 0)).trans
      (mul_le_mul ((h3 x).trans c3) hn (norm_nonneg _) hC0)
    have h6 : (L3 : ℝ) * signedDist Ω x * ‖((0, 0, J.2.2) : Jet n)‖
        ≤ C * signedDist Ω x * ‖J.2.2‖ := by gcongr
    rw [hj]
    refine (abs_add_le _ _).trans ?_
    rw [Real.norm_eq_abs] at h4 h5
    linarith
  · exact fun x x' J => (lipb k1 x x' J).trans (by gcongr)
  · exact fun x x' J => (lipb k2 x x' J).trans (by gcongr)
  · exact fun x x' J => (lipb k3 x x' J).trans (by gcongr)
  · intro x x'
    have := k5.dist_le_mul x x'
    rw [dist_eq_norm, dist_eq_norm] at this
    have h6 : o.rho x - o.rho x' = (x - x') - ((2 * signedDist Ω x) • o.nu x
        - (2 * signedDist Ω x') • o.nu x') := by simp only [rho]; abel
    rw [h6]
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_nonneg (x - x')]
  · intro x x'
    have := k4.dist_le_mul x x'
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at this
    exact this.trans (by gcongr)
  · intro x J
    exact ((o.MR x).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((h3 x).trans c3)
      (norm_nonneg _))

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma one_le_c9 : 1 ≤ c9 n := by
  unfold c9; exact Real.one_le_rpow (by norm_num) (by positivity)

/-- jet of the kernel -/
private noncomputable def JG (t : ℝ) (z : EE n) : Jet n := (G t z, dG t z, d2G t z)

/-- jet of the heat potential -/
private noncomputable def JH (t : ℝ) (g : EE n → ℝ) (z : EE n) : Jet n :=
  (H0 t g z, H1 t g z, H2 t g z)

section
variable {g : EE n → ℝ} {M : ℝ}

private lemma int_G {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    Integrable fun y => g y • G t (x - y) :=
  integrable_conv (continuous_G ht) (t := 2 * t) (by positivity) (norm_G_le ht) hg x

private lemma int_dG {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    Integrable fun y => g y • dG t (x - y) :=
  integrable_conv (continuous_dG ht) (t := 2 * t) (by positivity) (norm_dG_le ht) hg x

private lemma int_d2G {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    Integrable fun y => g y • d2G t (x - y) :=
  integrable_conv (continuous_d2G ht) (t := 2 * t) (by positivity) (norm_d2G_le ht) hg x

private lemma int_JG {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    Integrable fun y => g y • JG t (x - y) :=
  (int_G ht hg x).prodMk ((int_dG ht hg x).prodMk (int_d2G ht hg x))

private lemma JH_eq {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    JH t g x = ∫ y, g y • JG t (x - y) := by
  have h1 := integral_pair (int_dG ht hg x) (int_d2G ht hg x)
  have h2 := integral_pair (int_G ht hg x) ((int_dG ht hg x).prodMk (int_d2G ht hg x))
  rw [h1] at h2
  exact h2.symm

private lemma prod3_norm_le {J : Jet n} {A : ℝ} (h1 : |J.1| ≤ A) (h2 : ‖J.2.1‖ ≤ A)
    (h3 : ‖J.2.2‖ ≤ A) :
    ‖J‖ ≤ A := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le h1 (max_le h2 h3)

/-- weight of order `t ^ (-1/2)` -/
private noncomputable def wA (t : ℝ) : ℝ := 1 + 1 / √t
/-- weight of order `t ^ (-1)` -/
private noncomputable def wB (t : ℝ) : ℝ := 2 * (1 + 1 / t)
/-- weight of order `t ^ (-3/2)` -/
private noncomputable def wC (t : ℝ) : ℝ := 4 * (1 + 1 / (t * √t))

/-- comparison of the weights -/
private lemma pows {t : ℝ} (ht : 0 < t) :
    1 ≤ wA t ∧ wA t ≤ wB t ∧ wB t ≤ wC t ∧ 1 / √t ≤ wA t ∧ 1 / t ≤ wB t ∧
      1 / (t * √t) ≤ wC t := by
  obtain ⟨s, hs, rfl, hst⟩ := exists_eq_sq ht
  rw [wA, wB, wC, hst]
  have h1 : 0 < 1 / s := by positivity
  have e2 : 1 / s ^ 2 = (1 / s) ^ 2 := by rw [one_div_pow]
  have e3 : 1 / (s ^ 2 * s) = (1 / s) ^ 3 := by rw [one_div_pow]; ring
  rw [e2, e3]
  set a := 1 / s
  have h3 : 0 ≤ a ^ 3 := by positivity
  have h2 : 0 ≤ a ^ 2 := by positivity
  have h4 : a ^ 2 ≤ 1 + a ^ 3 := by
    nlinarith [mul_nonneg h1.le (sq_nonneg (a - 1)), sq_nonneg (a - 1)]
  refine ⟨by linarith, by nlinarith [sq_nonneg (a - 1)], by linarith, by linarith, by linarith,
    by linarith⟩

private lemma norm_JH_le {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    ‖JH t g x‖ ≤ 3 * cG n * wB t * M := by
  have hc := one_le_cG (n := n)
  have hM := hg.nonneg
  obtain ⟨p1, p2, p3, q1, q2, q3⟩ := pows ht
  have p5 : 1 ≤ wB t := p1.trans p2
  have p6 : wB t ≤ cG n * wB t := by nlinarith
  refine prod3_norm_le ?_ ?_ ?_
  · refine (abs_H0_le ht hg x).trans ?_
    have : 1 ≤ 3 * cG n * wB t := by linarith
    nlinarith
  · refine (norm_H1_le ht hg x).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [div_eq_mul_one_div]
    have := mul_le_mul_of_nonneg_left (q1.trans p2) (by linarith : 0 ≤ cG n)
    linarith
  · refine (norm_H2_le ht hg x).trans (mul_le_mul_of_nonneg_right ?_ hM)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left q2 (by linarith)

private lemma JH_lip {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x y : EE n) :
    ‖JH t g x - JH t g y‖ ≤ 18 * cG n * wC t * M * ‖x - y‖ := by
  have hc := cG_pos (n := n)
  have hM := hg.nonneg
  obtain ⟨p1, p2, p3, q1, q2, q3⟩ := pows ht
  have p6 : 0 ≤ cG n * wC t := mul_nonneg hc.le (by linarith)
  refine prod3_norm_le ?_ ?_ ?_
  · refine (H0_lip ht hg x y).trans ?_
    rw [div_eq_mul_one_div]
    have : cG n * (1 / √t) ≤ 18 * cG n * wC t := by
      have := mul_le_mul_of_nonneg_left (q1.trans (p2.trans p3)) hc.le
      linarith
    gcongr
  · refine (H1_lip ht hg x y).trans ?_
    rw [div_eq_mul_one_div]
    have : 3 * cG n * (1 / t) ≤ 18 * cG n * wC t := by
      have := mul_le_mul_of_nonneg_left (q2.trans p3) hc.le
      linarith
    gcongr
  · refine (H2_lip ht hg x y).trans ?_
    rw [div_eq_mul_one_div]
    gcongr

private lemma continuousOn_JH (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => JH p.1 g p.2) (Ioi 0 ×ˢ univ) :=
  (continuousOn_H0 hg).prodMk ((continuousOn_H1 hg).prodMk (continuousOn_H2 hg))

private lemma Bdd.sub_mul {g' : EE n → ℝ} {M' : ℝ} (hg : Bdd g M) (hg' : Bdd g' M') (c : ℝ) :
    Bdd (fun y => g y - c * g' y) (M + |c| * M') :=
  ⟨hg.meas.sub (hg'.meas.const_mul c), fun y => by
    refine (abs_sub _ _).trans (add_le_add (hg.le y) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg'.le y) (abs_nonneg c)⟩

private lemma JH_sub_mul {g' : EE n → ℝ} {M' : ℝ} {t : ℝ} (ht : 0 < t) (hg : Bdd g M)
    (hg' : Bdd g' M')
    (c : ℝ) (x : EE n) : JH t (fun y => g y - c * g' y) x = JH t g x - c • JH t g' x := by
  have h1 : Integrable fun y => c • (g' y • JG t (x - y)) := (int_JG ht hg' x).smul c
  rw [JH_eq ht (hg.sub_mul hg' c), JH_eq ht hg, JH_eq ht hg', ← integral_smul,
    ← integral_sub (int_JG ht hg x) h1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_smul, mul_smul]

end

namespace Geo

variable (o : Geo Ω)

private noncomputable def P0 (t : ℝ) (g : EE n → ℝ) (x : EE n) : ℝ :=
  H0 t g x + o.chi x * H0 t g (o.rho x)
private noncomputable def P1 (t : ℝ) (g : EE n → ℝ) (x : EE n) : EE n →L[ℝ] ℝ :=
  H1 t g x + o.M1 x (JH t g (o.rho x))
private noncomputable def P2 (t : ℝ) (g : EE n → ℝ) (x : EE n) : Bil n :=
  H2 t g x + o.M2 x (JH t g (o.rho x))
private noncomputable def PR (t : ℝ) (g : EE n → ℝ) (x : EE n) : ℝ := o.MR x (JH t g (o.rho x))

private noncomputable def k0 (t : ℝ) (x y : EE n) : ℝ := G t (x - y) + o.chi x * G t (o.rho x - y)
private noncomputable def k1 (t : ℝ) (x y : EE n) : EE n →L[ℝ] ℝ :=
  dG t (x - y) + o.M1 x (JG t (o.rho x - y))
private noncomputable def k2 (t : ℝ) (x y : EE n) : Bil n :=
  d2G t (x - y) + o.M2 x (JG t (o.rho x - y))
private noncomputable def kr (t : ℝ) (x y : EE n) : ℝ := o.MR x (JG t (o.rho x - y))

/-- pointwise Gaussian bounds of the parametrix -/
private lemma exists_kernel_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ closure Ω, ∀ y ∈ Ω, ∀ t, 0 < t →
    |o.k0 t x y| ≤ C * G (18 * t) (x - y) ∧ ‖o.k1 t x y‖ ≤ C * wA t * G (18 * t) (x - y) ∧
    ‖o.k2 t x y‖ ≤ C * wB t * G (18 * t) (x - y) ∧
    |o.kr t x y| ≤ C * wA t * G (18 * t) (x - y) := by
  obtain ⟨C, hC, b1, b2, b3, -⟩ := o.exists_coef_bound
  have hc := one_le_cG (n := n)
  have h9 := one_le_c9 (n := n)
  refine ⟨100 * C * cG n * c9 n, ?_, ?_⟩
  · have : 1 ≤ C * cG n * c9 n := by
      have := mul_le_mul hC hc zero_le_one (by linarith)
      have := mul_le_mul (this) h9 zero_le_one (by nlinarith)
      linarith
    nlinarith
  intro x hx y hy t ht
  obtain ⟨p1, p2, p3, q1, q2, q3⟩ := pows ht
  set a := wA t with ha
  set b := wB t with hb
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set g18 := G (18 * t) (x - y)
  have hg18 : 0 ≤ g18 := G_nonneg (by positivity) _
  -- bounds of a kernel jet at a point `z'`
  have jet : ∀ z' : EE n, ‖x - y‖ ≤ 3 * ‖z'‖ → |G t z'| ≤ cG n * c9 n * g18 ∧
      ‖dG t z'‖ ≤ cG n * a * c9 n * g18 ∧ ‖d2G t z'‖ ≤ 3 * cG n * b * c9 n * g18 ∧
      ‖z'‖ * ‖d2G t z'‖ ≤ 33 * cG n * a * c9 n * g18 := by
    intro z' hz'
    have h0 : G (2 * t) z' ≤ c9 n * g18 := G_spread ht hz'
    have e1 := norm_G_le ht z'
    have e2 := norm_dG_le ht z'
    have e3 := norm_d2G_le ht z'
    have e4 := norm_mul_d2G_le ht z'
    have hG2 : 0 ≤ G (2 * t) z' := G_nonneg (by positivity) _
    have hc0 : 0 ≤ cG n := by linarith
    have e2 : ‖dG t z'‖ ≤ cG n * a * G (2 * t) z' := e2.trans (by
      rw [div_eq_mul_one_div]; gcongr)
    have e4 : ‖z'‖ * ‖d2G t z'‖ ≤ 33 * cG n * a * G (2 * t) z' := e4.trans (by
      rw [div_eq_mul_one_div]; gcongr)
    have e3 : ‖d2G t z'‖ ≤ 3 * cG n * b * G (2 * t) z' := e3.trans (by
      rw [div_eq_mul_one_div]; gcongr)
    refine ⟨e1.trans ?_, e2.trans ?_, e3.trans ?_, e4.trans ?_⟩
    · rw [mul_assoc]; gcongr
    · rw [mul_assoc (cG n * a)]; gcongr
    · rw [mul_assoc (3 * cG n * b)]; gcongr
    · rw [mul_assoc (33 * cG n * a)]; gcongr
  obtain ⟨d1, d2, d3, -⟩ := jet (x - y) (by linarith [norm_nonneg (x - y)])
  set Q := cG n * c9 n * g18 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hd2 : cG n * a * c9 n * g18 = a * Q := by rw [hQ]; ring
  have hd3 : 3 * cG n * b * c9 n * g18 = 3 * (b * Q) := by rw [hQ]; ring
  have hd4 : 33 * cG n * a * c9 n * g18 = 33 * (a * Q) := by rw [hQ]; ring
  rw [hd2] at d2
  rw [hd3] at d3
  have hCQ : Q ≤ C * Q := by nlinarith
  have hQa : Q ≤ a * Q := by nlinarith
  have hab : a * Q ≤ b * Q := mul_le_mul_of_nonneg_right p2 hQ0
  have hCa : C * Q ≤ C * (a * Q) := mul_le_mul_of_nonneg_left hQa (by linarith)
  have hCb : C * (a * Q) ≤ C * (b * Q) := mul_le_mul_of_nonneg_left hab (by linarith)
  have hCa1 : a * Q ≤ C * (a * Q) := by nlinarith [mul_nonneg ha0.le hQ0]
  have hCb1 : b * Q ≤ C * (b * Q) := by nlinarith [mul_nonneg hb0.le hQ0]
  have f0 : 100 * C * cG n * c9 n * g18 = 100 * (C * Q) := by rw [hQ]; ring
  have f1 : 100 * C * cG n * c9 n * a * g18 = 100 * (C * (a * Q)) := by rw [hQ]; ring
  have f2 : 100 * C * cG n * c9 n * b * g18 = 100 * (C * (b * Q)) := by rw [hQ]; ring
  rw [f0, f1, f2]
  by_cases hd : |signedDist Ω x| ≤ 2 * o.r
  · obtain ⟨r1, r2⟩ := o.rho_dist hx hd hy
    obtain ⟨e1, e2, e3, e4⟩ := jet (o.rho x - y) r2
    rw [hd2] at e2
    rw [hd3] at e3
    rw [hd4] at e4
    have e4' : signedDist Ω x * ‖d2G t (o.rho x - y)‖ ≤ 33 * (a * Q) :=
      (mul_le_mul_of_nonneg_right r1 (norm_nonneg _)).trans e4
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (o.chi_nonneg x)]
      have : o.chi x * |G t (o.rho x - y)| ≤ 1 * Q :=
        mul_le_mul (o.chi_le_one x) e1 (abs_nonneg _) zero_le_one
      linarith
    · refine (norm_add_le _ _).trans ?_
      have h1 := b1 x (JG t (o.rho x - y))
      have h2 : C * (|(JG t (o.rho x - y)).1| + ‖(JG t (o.rho x - y)).2.1‖)
          ≤ C * (Q + a * Q) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by linarith)
      linarith
    · refine (norm_add_le _ _).trans ?_
      have h1 := b2 x (JG t (o.rho x - y))
      have h2 : ‖JG t (o.rho x - y)‖ ≤ 3 * (b * Q) :=
        prod3_norm_le (e1.trans (by linarith)) (e2.trans (by linarith)) e3
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ C)
      linarith
    · have h1 := b3 x hx (JG t (o.rho x - y))
      have h2 : C * (|(JG t (o.rho x - y)).1| + ‖(JG t (o.rho x - y)).2.1‖
          + signedDist Ω x * ‖(JG t (o.rho x - y)).2.2‖) ≤ C * (Q + a * Q + 33 * (a * Q)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) e4') (by linarith)
      rw [kr]
      linarith
  · obtain ⟨z0, z1, z2, zR⟩ := o.coef_zero (x := x) (by linarith [not_le.1 hd, o.r_pos])
    rw [k0, k1, k2, kr, z0, z1, z2, zR]
    simp only [zero_mul, add_zero, _root_.zero_apply, abs_zero]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    have := mul_nonneg ha0.le hQ0
    nlinarith

section
variable {g : EE n → ℝ} {M : ℝ}

private lemma P0_eq {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    o.P0 t g x = ∫ y, g y • o.k0 t x y := by
  have h1 : ∫ y, g y • o.k0 t x y = ∫ y, (g y • G t (x - y)
      + o.chi x • (g y • G t (o.rho x - y))) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [k0, smul_eq_mul]; ring
  have h2 : Integrable fun y => o.chi x • (g y • G t (o.rho x - y)) :=
    (int_G ht hg (o.rho x)).smul (o.chi x)
  rw [h1, integral_add (int_G ht hg x) h2, integral_smul]
  rfl

private lemma clm_JH {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : Jet n →L[ℝ] F) {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    L (JH t g x) = ∫ y, g y • L (JG t (x - y)) := by
  rw [JH_eq ht hg, ← L.integral_comp_comm (int_JG ht hg x)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_smul]

private lemma int_clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Jet n →L[ℝ] F) {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    Integrable fun y => g y • L (JG t (x - y)) := by
  refine (L.integrable_comp (int_JG ht hg x)).congr (Eventually.of_forall fun y => ?_)
  simp only [map_smul]

private lemma P1_eq {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    o.P1 t g x = ∫ y, g y • o.k1 t x y := by
  rw [P1, clm_JH _ ht hg, H1, ← integral_add (int_dG ht hg x) (int_clm _ ht hg _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [k1, smul_add]

private lemma P2_eq {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    o.P2 t g x = ∫ y, g y • o.k2 t x y := by
  rw [P2, clm_JH _ ht hg, H2, ← integral_add (int_d2G ht hg x) (int_clm _ ht hg _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [k2, smul_add]

private lemma PR_eq {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    o.PR t g x = ∫ y, g y • o.kr t x y := by
  rw [PR, clm_JH _ ht hg]; rfl

/-- integration of a Gaussian kernel bound -/
private lemma norm_int_le_GA {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : EE n → F}
    {t C : ℝ} (ht : 0 < t) (hg : Bdd g M) (hs : ∀ y ∉ Ω, g y = 0) (x : EE n)
    (hk : ∀ y ∈ Ω, ‖k y‖ ≤ C * G t (x - y)) : ‖∫ y, g y • k y‖ ≤ C * GA t g x := by
  rw [GA, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_abs_mul_G ht hg x).const_mul C)
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hy : y ∈ Ω
  · calc |g y| * ‖k y‖ ≤ |g y| * (C * G t (x - y)) :=
        mul_le_mul_of_nonneg_left (hk y hy) (abs_nonneg _)
      _ = _ := by ring
  · rw [hs y hy]; simp

/-- the parametrix is controlled by Gaussian averages -/
private lemma exists_GA_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : EE n → ℝ) (M : ℝ),
    Bdd g M → (∀ y ∉ Ω, g y = 0) →
    ∀ x ∈ closure Ω, ∀ t, 0 < t →
    |o.P0 t g x| ≤ C * GA (18 * t) g x ∧ ‖o.P1 t g x‖ ≤ C * wA t * GA (18 * t) g x ∧
    ‖o.P2 t g x‖ ≤ C * wB t * GA (18 * t) g x ∧
    |o.PR t g x| ≤ C * wA t * GA (18 * t) g x := by
  obtain ⟨C, hC, h⟩ := o.exists_kernel_bound
  refine ⟨C, hC, fun g M hg hs x hx t ht => ?_⟩
  have h18 : 0 < 18 * t := by positivity
  rw [o.P0_eq ht hg, o.P1_eq ht hg, o.P2_eq ht hg, o.PR_eq ht hg]
  simp only [← Real.norm_eq_abs] at h ⊢
  exact ⟨norm_int_le_GA h18 hg hs x fun y hy => (h x hx y hy t ht).1,
    norm_int_le_GA h18 hg hs x fun y hy => (h x hx y hy t ht).2.1,
    norm_int_le_GA h18 hg hs x fun y hy => (h x hx y hy t ht).2.2.1,
    norm_int_le_GA h18 hg hs x fun y hy => (h x hx y hy t ht).2.2.2⟩

/-- crude Lipschitz bounds -/
private lemma exists_lip_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : EE n → ℝ) (M : ℝ), Bdd g M →
    ∀ x x' : EE n, ∀ t, 0 < t →
    |o.P0 t g x - o.P0 t g x'| ≤ C * wC t * M * ‖x - x'‖ ∧
    ‖o.P1 t g x - o.P1 t g x'‖ ≤ C * wC t * M * ‖x - x'‖ ∧
    ‖o.P2 t g x - o.P2 t g x'‖ ≤ C * wC t * M * ‖x - x'‖ ∧
    |o.PR t g x - o.PR t g x'| ≤ C * wC t * M * ‖x - x'‖ := by
  obtain ⟨C, hC, b1, b2, -, l1, l2, l3, lr, lc, b4⟩ := o.exists_coef_bound
  have hc := one_le_cG (n := n)
  refine ⟨60 * (C * C) * cG n, ?_, ?_⟩
  · have := mul_le_mul (mul_le_mul hC hC zero_le_one (by linarith)) hc zero_le_one (by nlinarith)
    nlinarith
  intro g M hg x x' t ht
  have hM := hg.nonneg
  obtain ⟨p1, p2, p3, q1, q2, q3⟩ := pows ht
  have a1 := norm_JH_le ht hg (o.rho x)
  have a2 := JH_lip ht hg (o.rho x) (o.rho x')
  have a3 := JH_lip ht hg x x'
  set c := wC t
  set D := ‖x - x'‖
  have hD : 0 ≤ D := norm_nonneg _
  have hc0 : 0 < c := by linarith
  set Q := cG n * c * M * D with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have a1' : ‖JH t g (o.rho x)‖ ≤ 3 * cG n * c * M := a1.trans (by gcongr)
  have a2' : ‖JH t g (o.rho x) - JH t g (o.rho x')‖ ≤ 18 * C * Q := by
    refine a2.trans ?_
    calc 18 * cG n * c * M * ‖o.rho x - o.rho x'‖ ≤ 18 * cG n * c * M * (C * D) := by
          gcongr; exact lr x x'
      _ = _ := by rw [hQ]; ring
  have a3' : ‖JH t g x - JH t g x'‖ ≤ 18 * Q := a3.trans (le_of_eq (by rw [hQ]; ring))
  have hCQ : Q ≤ C * Q := by nlinarith
  have hCQ2 : C * Q ≤ C * C * Q := by nlinarith [mul_nonneg (by linarith : 0 ≤ C) hQ0]
  have fin : 60 * (C * C) * cG n * c * M * D = 60 * (C * C * Q) := by rw [hQ]; ring
  rw [fin]
  -- a general estimate
  have gen : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : EE n → Jet n →L[ℝ] F),
      (∀ x J, ‖A x J‖ ≤ 2 * C * ‖J‖) → (∀ x x' J, ‖A x J - A x' J‖ ≤ C * ‖x - x'‖ * ‖J‖) →
      ‖A x (JH t g (o.rho x)) - A x' (JH t g (o.rho x'))‖ ≤ 39 * (C * C * Q) := by
    intro F _ _ A hA hA'
    have e : A x (JH t g (o.rho x)) - A x' (JH t g (o.rho x')) =
        (A x (JH t g (o.rho x)) - A x' (JH t g (o.rho x))) +
        A x' (JH t g (o.rho x) - JH t g (o.rho x')) := by rw [map_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := (hA' x x' (JH t g (o.rho x))).trans
      (mul_le_mul_of_nonneg_left a1' (by positivity))
    have h2 := (hA x' (JH t g (o.rho x) - JH t g (o.rho x'))).trans
      (mul_le_mul_of_nonneg_left a2' (by positivity))
    have h3 : C * D * (3 * cG n * c * M) = 3 * (C * Q) := by rw [hQ]; ring
    have h4 : 2 * C * (18 * C * Q) = 36 * (C * C * Q) := by ring
    linarith
  have comp : |(JH t g x - JH t g x').1| ≤ 18 * Q ∧ ‖(JH t g x - JH t g x').2.1‖ ≤ 18 * Q ∧
      ‖(JH t g x - JH t g x').2.2‖ ≤ 18 * Q :=
    ⟨(norm_fst_le _).trans a3', ((norm_fst_le _).trans (norm_snd_le _)).trans a3',
      ((norm_snd_le _).trans (norm_snd_le _)).trans a3'⟩
  obtain ⟨e1, e2, e3⟩ := comp
  have hJ : ∀ J : Jet n, |J.1| ≤ ‖J‖ ∧ ‖J.2.1‖ ≤ ‖J‖ := fun J => by
    refine ⟨?_, (norm_fst_le _).trans (norm_snd_le _)⟩
    rw [← Real.norm_eq_abs]; exact norm_fst_le _
  have hC2 : ∀ {r : ℝ}, 0 ≤ r → C * r ≤ 2 * C * r := fun hr => by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : o.P0 t g x - o.P0 t g x' = (JH t g x - JH t g x').1
        + ((o.chi x - o.chi x') * (JH t g (o.rho x)).1
          + o.chi x' * (JH t g (o.rho x) - JH t g (o.rho x')).1) := by
      simp only [P0, JH, Prod.fst_sub]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(o.chi x - o.chi x') * (JH t g (o.rho x)).1
          + o.chi x' * (JH t g (o.rho x) - JH t g (o.rho x')).1|
          ≤ C * D * (3 * cG n * c * M) + 1 * (18 * C * Q) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      refine add_le_add (mul_le_mul (lc x x') ((hJ _).1.trans a1') (abs_nonneg _) (by positivity))
        (mul_le_mul ?_ ((hJ _).1.trans a2') (abs_nonneg _) zero_le_one)
      rw [abs_of_nonneg (o.chi_nonneg x')]; exact o.chi_le_one x'
    have h3 : C * D * (3 * cG n * c * M) = 3 * (C * Q) := by rw [hQ]; ring
    linarith
  · have e : o.P1 t g x - o.P1 t g x' = (JH t g x - JH t g x').2.1
        + (o.M1 x (JH t g (o.rho x)) - o.M1 x' (JH t g (o.rho x'))) := by
      simp only [P1, JH, Prod.snd_sub, Prod.fst_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := gen o.M1 (fun x J => by
      refine (b1 x J).trans ?_
      have := mul_le_mul_of_nonneg_left (add_le_add (hJ J).1 (hJ J).2) (by linarith : 0 ≤ C)
      linarith) l1
    linarith
  · have e : o.P2 t g x - o.P2 t g x' = (JH t g x - JH t g x').2.2
        + (o.M2 x (JH t g (o.rho x)) - o.M2 x' (JH t g (o.rho x'))) := by
      simp only [P2, JH, Prod.snd_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := gen o.M2 (fun x J => (b2 x J).trans (hC2 (norm_nonneg _))) l2
    linarith
  · have h1 := gen o.MR (fun x J => by
      rw [Real.norm_eq_abs]; exact (b4 x J).trans (hC2 (norm_nonneg _))) l3
    rw [← Real.norm_eq_abs]
    refine h1.trans ?_
    have : 0 ≤ C * C * Q := by positivity
    linarith

private lemma hasFDerivAt_P0 {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    HasFDerivAt (o.P0 t g) (o.P1 t g x) x :=
  o.hasFDerivAt_sym (f2 := H2 t g) (hasFDerivAt_H0 ht hg) x

private lemma hasFDerivAt_P1 {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    HasFDerivAt (o.P1 t g) (o.P2 t g x) x :=
  o.hasFDerivAt_sym1 (hasFDerivAt_H0 ht hg) (hasFDerivAt_H1 ht hg) x

private lemma P1_normal (t : ℝ) (g : EE n → ℝ) {x : EE n} (hx : x ∈ frontier Ω) :
    o.P1 t g x (o.nu x) = 0 :=
  o.sym1_normal (f := H0 t g) (f1 := H1 t g) (f2 := H2 t g) hx

private lemma hasDerivAt_P0_time {t : ℝ} (ht : 0 < t) (hg : Bdd g M) (x : EE n) :
    HasDerivAt (fun s => o.P0 s g x) (tr (o.P2 t g x) + o.PR t g x) t := by
  have h1 := (hasDerivAt_H0_time ht hg x).add
    ((hasDerivAt_H0_time ht hg (o.rho x)).const_mul (o.chi x))
  refine h1.congr_deriv ?_
  rw [P2, o.tr_sym2 (f2 := H2 t g)]
  simp only [PR, JH]; ring

private lemma continuousOn_JH_rho (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => JH p.1 g (o.rho p.2)) (Ioi 0 ×ˢ univ) := by
  have h1 : Continuous fun p : ℝ × EE n => (p.1, o.rho p.2) :=
    continuous_fst.prodMk (o.rho_smooth.continuous.comp continuous_snd)
  exact (continuousOn_JH hg).comp h1.continuousOn fun p hp => ⟨hp.1, mem_univ _⟩

private lemma continuousOn_P0 (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => o.P0 p.1 g p.2) (Ioi 0 ×ˢ univ) :=
  (continuousOn_H0 hg).add (((o.chi_smooth.continuous.comp continuous_snd).continuousOn).mul
    (o.continuousOn_JH_rho hg).fst)

private lemma continuousOn_P1 (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => o.P1 p.1 g p.2) (Ioi 0 ×ˢ univ) :=
  (continuousOn_H1 hg).add (((o.M1_smooth.continuous.comp continuous_snd).continuousOn).clm_apply
    (o.continuousOn_JH_rho hg))

private lemma continuousOn_P2 (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => o.P2 p.1 g p.2) (Ioi 0 ×ˢ univ) :=
  (continuousOn_H2 hg).add (((o.M2_smooth.continuous.comp continuous_snd).continuousOn).clm_apply
    (o.continuousOn_JH_rho hg))

private lemma continuousOn_PR (hg : Bdd g M) :
    ContinuousOn (fun p : ℝ × EE n => o.PR p.1 g p.2) (Ioi 0 ×ˢ univ) :=
  ((o.MR_smooth.continuous.comp continuous_snd).continuousOn).clm_apply (o.continuousOn_JH_rho hg)

private lemma P_sub_mul {g' : EE n → ℝ} {M' : ℝ} {t : ℝ} (ht : 0 < t) (hg : Bdd g M)
    (hg' : Bdd g' M')
    (c : ℝ) (x : EE n) :
    o.P0 t (fun y => g y - c * g' y) x = o.P0 t g x - c * o.P0 t g' x ∧
    o.P1 t (fun y => g y - c * g' y) x = o.P1 t g x - c • o.P1 t g' x ∧
    o.P2 t (fun y => g y - c * g' y) x = o.P2 t g x - c • o.P2 t g' x ∧
    o.PR t (fun y => g y - c * g' y) x = o.PR t g x - c * o.PR t g' x := by
  have h1 := JH_sub_mul ht hg hg' c x
  have h2 := JH_sub_mul ht hg hg' c (o.rho x)
  have a0 : H0 t (fun y => g y - c * g' y) x = H0 t g x - c * H0 t g' x := congrArg Prod.fst h1
  have a1 : H1 t (fun y => g y - c * g' y) x = H1 t g x - c • H1 t g' x :=
    congrArg (fun J => J.2.1) h1
  have a2 : H2 t (fun y => g y - c * g' y) x = H2 t g x - c • H2 t g' x :=
    congrArg (fun J => J.2.2) h1
  have b0 : H0 t (fun y => g y - c * g' y) (o.rho x) = H0 t g (o.rho x) - c * H0 t g' (o.rho x) :=
    congrArg Prod.fst h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [P0, a0, b0]; ring
  · simp only [P1, a1, h2, map_sub, map_smul, smul_add]; abel
  · simp only [P2, a2, h2, map_sub, map_smul, smul_add]; abel
  · simp only [PR, h2, map_sub, map_smul, smul_eq_mul]

end

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma continuousOn_conv_param {k : ℝ → EE n → F}
    (hk : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioi 0 ×ˢ univ)) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (hb : ∀ t, 0 < t → ∀ z, ‖k t z‖ ≤ a t * G (2 * t) z)
    {S : Set ℝ} {M : ℝ → ℝ} (hM : ContinuousOn M S) {g : ℝ → EE n → ℝ}
    (hg : ∀ s ∈ S, Bdd (g s) (M s)) (hgc : ∀ y, ContinuousOn (fun s => g s y) S) :
    ContinuousOn (fun p : (ℝ × ℝ) × EE n => ∫ y, g p.1.2 y • k p.1.1 (p.2 - y))
      ((Ioi 0 ×ˢ S) ×ˢ univ) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EE n))) := isOpen_Ioi.prod isOpen_univ
  rintro ⟨⟨t₀, s₀⟩, x₀⟩ ⟨⟨ht₀, hs₀⟩, -⟩
  replace ht₀ : 0 < t₀ := ht₀
  replace hs₀ : s₀ ∈ S := hs₀
  have hM0 := (hg s₀ hs₀).nonneg
  set D : ℝ := (cG n) ^ 3 * exp (1 / (8 * (2 * t₀)))
  have hkt : ∀ t, 0 < t → Continuous (k t) := fun t ht => by
    rw [← continuousOn_univ]
    exact hk.comp (f := fun z : EE n => (t, z)) (by fun_prop) fun z _ => ⟨ht, mem_univ _⟩
  set W : Set ((ℝ × ℝ) × EE n) := (Ioi 0 ×ˢ S) ×ˢ univ
  have ev0 : ∀ᶠ p : (ℝ × ℝ) × EE n in 𝓝[W] ((t₀, s₀), x₀), p ∈ W := self_mem_nhdsWithin
  have ev1 : ∀ᶠ p : (ℝ × ℝ) × EE n in 𝓝[W] ((t₀, s₀), x₀), p.1.1 ∈ Ioo (t₀ / 2) (2 * t₀) :=
    nhdsWithin_le_nhds ((continuous_fst.comp continuous_fst).continuousAt.eventually_mem
      (Ioo_mem_nhds (by simp only [Function.comp]; linarith)
        (by simp only [Function.comp]; linarith)))
  have ev2 : ∀ᶠ p : (ℝ × ℝ) × EE n in 𝓝[W] ((t₀, s₀), x₀), p.2 ∈ Metric.ball x₀ 1 :=
    nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually_mem (Metric.ball_mem_nhds _ one_pos))
  have ev3 : ∀ᶠ p : (ℝ × ℝ) × EE n in 𝓝[W] ((t₀, s₀), x₀), a p.1.1 < |a t₀| + 1 := by
    have h1 : ContinuousAt a t₀ := ha.continuousAt (Ioi_mem_nhds ht₀)
    have h2 : ContinuousAt (fun p : (ℝ × ℝ) × EE n => a p.1.1) ((t₀, s₀), x₀) :=
      ContinuousAt.comp (f := fun p : (ℝ × ℝ) × EE n => p.1.1) (x := ((t₀, s₀), x₀)) h1
        (by fun_prop)
    exact nhdsWithin_le_nhds
      (h2.eventually_lt continuousAt_const (by simp only []; linarith [le_abs_self (a t₀)]))
  have hsS : Tendsto (fun p : (ℝ × ℝ) × EE n => p.1.2) (𝓝[W] ((t₀, s₀), x₀)) (𝓝[S] s₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_snd.comp continuous_fst).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [ev0] with p hp using hp.1.2
  have ev4 : ∀ᶠ p : (ℝ × ℝ) × EE n in 𝓝[W] ((t₀, s₀), x₀), M p.1.2 < M s₀ + 1 :=
    hsS.eventually ((hM s₀ hs₀).eventually_lt continuousWithinAt_const (by linarith))
  refine continuousWithinAt_of_dominated
    (bound := fun y => (M s₀ + 1) * ((|a t₀| + 1) * (D * G (4 * (2 * t₀)) (x₀ - y)))) ?_ ?_ ?_ ?_
  · filter_upwards [ev0, ev1] with p hp0 hp
    exact aesm_conv (hkt p.1.1 (by linarith [hp.1])) (hg _ hp0.1.2).meas p.2
  · filter_upwards [ev0, ev1, ev2, ev3, ev4] with p hp00 hp hx hap hMp
    refine Eventually.of_forall fun y => ?_
    have hp0 : 0 < p.1.1 := by linarith [hp.1]
    refine (norm_smul_kernel_le (hb p.1.1 hp0) (hg _ hp00.1.2) p.2 y).trans ?_
    have h1 : ‖p.2 - x₀‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hx).le
    have h2 := G_shift_le (n := n) (t₀ := 2 * t₀) (by linarith) (t := 2 * p.1.1)
      (by linarith [hp.1]) (by linarith [hp.2]) (y := y) h1
    have h3 := G_nonneg (n := n) (t := 2 * p.1.1) (by linarith) (p.2 - y)
    have h4 : 0 ≤ |a t₀| + 1 := by positivity
    have h5 : a p.1.1 * G (2 * p.1.1) (p.2 - y) ≤ (|a t₀| + 1) * (D * G (4 * (2 * t₀)) (x₀ - y)) :=
      mul_le_mul hap.le h2 h3 h4
    have h6 : 0 ≤ (|a t₀| + 1) * (D * G (4 * (2 * t₀)) (x₀ - y)) :=
      mul_nonneg h4 (h3.trans h2)
    exact (mul_le_mul_of_nonneg_left h5 (hg _ hp00.1.2).nonneg).trans
      (mul_le_mul_of_nonneg_right hMp.le h6)
  · exact (((integrable_G_sub (by positivity) x₀).const_mul D).const_mul _).const_mul _
  · refine Eventually.of_forall fun y => ?_
    have h1 : ContinuousAt (fun p : ℝ × EE n => k p.1 p.2) (t₀, x₀ - y) :=
      hk.continuousAt (hopen.mem_nhds ⟨ht₀, mem_univ _⟩)
    have h2 : ContinuousAt (fun p : (ℝ × ℝ) × EE n => k p.1.1 (p.2 - y)) ((t₀, s₀), x₀) :=
      ContinuousAt.comp (f := fun p : (ℝ × ℝ) × EE n => (p.1.1, p.2 - y)) (x := ((t₀, s₀), x₀)) h1
        (by fun_prop)
    have h3 : ContinuousWithinAt (fun p : (ℝ × ℝ) × EE n => g p.1.2 y) W ((t₀, s₀), x₀) :=
      (hgc y s₀ hs₀).tendsto.comp hsS
    exact h3.smul h2.continuousWithinAt

section
variable {S : Set ℝ} {M : ℝ → ℝ} {g : ℝ → EE n → ℝ}

private lemma continuousOn_JH_param (hM : ContinuousOn M S) (hg : ∀ s ∈ S, Bdd (g s) (M s))
    (hgc : ∀ y, ContinuousOn (fun s => g s y) S) :
    ContinuousOn (fun p : (ℝ × ℝ) × EE n => JH p.1.1 (g p.1.2) p.2)
      ((Ioi 0 ×ˢ S) ×ˢ univ) := by
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
  · exact continuousOn_conv_param (k := fun t => G t) continuousOn_G (a := fun _ => cG n)
      continuousOn_const (fun _ ht z => norm_G_le ht z) hM hg hgc
  · refine continuousOn_conv_param (k := fun t => dG t) continuousOn_dG (a := fun t => cG n / √t)
      ?_ (fun _ ht z => norm_dG_le ht z) hM hg hgc
    exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht =>
      (sqrt_pos.2 ht).ne'
  · refine continuousOn_conv_param (k := fun t => d2G t) continuousOn_d2G
      (a := fun t => 3 * cG n / t) ?_ (fun _ ht z => norm_d2G_le ht z) hM hg hgc
    exact continuousOn_const.div continuousOn_id fun t ht => (ne_of_gt ht)

end

private lemma bdd_one : Bdd (fun _ : EE n => (1 : ℝ)) 1 :=
  ⟨aestronglyMeasurable_const, fun _ => by simp⟩

private lemma H0_one {t : ℝ} (ht : 0 < t) (x : EE n) : H0 t (fun _ => (1 : ℝ)) x = 1 := by
  simp only [H0, one_smul]; exact integral_G_sub ht x

private lemma H1_one {t : ℝ} (ht : 0 < t) (x : EE n) : H1 t (fun _ => (1 : ℝ)) x = 0 := by
  have h1 := hasFDerivAt_H0 ht bdd_one x
  have h2 : H0 t (fun _ : EE n => (1 : ℝ)) = fun _ => 1 := funext fun x => H0_one ht x
  rw [h2] at h1
  exact h1.unique (hasFDerivAt_const _ _)

private lemma H2_one {t : ℝ} (ht : 0 < t) (x : EE n) : H2 t (fun _ => (1 : ℝ)) x = 0 := by
  have h1 := hasFDerivAt_H1 ht bdd_one x
  have h2 : H1 t (fun _ : EE n => (1 : ℝ)) = fun _ => 0 := funext fun x => H1_one ht x
  rw [h2] at h1
  exact h1.unique (hasFDerivAt_const _ _)

private lemma integrable_norm_mul_G {t : ℝ} (ht : 0 < t) (x : EE n) :
    Integrable fun y => ‖x - y‖ * G t (x - y) := by
  refine Integrable.mono' ((integrable_G_sub (t := 2 * t) (by positivity) x).const_mul
    (cG n * (2 * √t))) ?_ (Eventually.of_forall fun y => ?_)
  · exact ((continuous_const.sub continuous_id).norm.mul
      ((continuous_G ht).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (G_nonneg ht _))]
    exact G_moment ht _ (exp_moment1 ht)

private lemma H0_sub_le {t L M : ℝ} (ht : 0 < t) {g : EE n → ℝ} (hg : Bdd g M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (x : EE n) :
    |H0 t g x - g x| ≤ L * (cG n * (2 * √t)) := by
  have h0 := JH_sub_mul ht hg bdd_one (g x) x
  have h1 : H0 t (fun y => g y - g x * 1) x = H0 t g x - g x * H0 t (fun _ => (1 : ℝ)) x :=
    congrArg Prod.fst h0
  rw [H0_one ht, mul_one] at h1
  rw [← h1, H0]
  have h2 : ∀ y, ‖(g y - g x * 1) • G t (x - y)‖ ≤ L * (‖x - y‖ * G t (x - y)) := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg (G_nonneg ht _), Real.norm_eq_abs, mul_one, abs_sub_comm,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hL x y) (G_nonneg ht _)
  have h3 := norm_integral_le_of_norm_le ((integrable_norm_mul_G ht x).const_mul L)
    (Eventually.of_forall h2)
  rw [integral_const_mul] at h3
  simp only [mul_one] at h3 ⊢
  rw [← Real.norm_eq_abs]
  refine h3.trans ?_
  have h4 : ∫ y, ‖x - y‖ * G t (x - y) ≤ cG n * (2 * √t) := by
    calc ∫ y, ‖x - y‖ * G t (x - y) ≤ ∫ y, cG n * (2 * √t) * G (2 * t) (x - y) :=
          integral_mono (integrable_norm_mul_G ht x)
            ((integrable_G_sub (t := 2 * t) (by positivity) x).const_mul _)
            fun y => G_moment ht _ (exp_moment1 ht)
      _ = cG n * (2 * √t) := by
          rw [integral_const_mul, integral_G_sub (by positivity), mul_one]
  exact mul_le_mul_of_nonneg_left h4 hL0

private lemma norm_H2_le_lip {t L M : ℝ} (ht : 0 < t) {g : EE n → ℝ} (hg : Bdd g M) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |g x - g y| ≤ L * ‖x - y‖) (x : EE n) :
    ‖H2 t g x‖ ≤ 33 * cG n / √t * L := by
  have h0 := JH_sub_mul ht hg bdd_one (g x) x
  have h1 : H2 t (fun y => g y - g x * 1) x = H2 t g x - g x • H2 t (fun _ => (1 : ℝ)) x :=
    congrArg (fun J => J.2.2) h0
  rw [H2_one ht, smul_zero, sub_zero] at h1
  rw [← h1, H2]
  have h2 : ∀ y, ‖(g y - g x * 1) • d2G t (x - y)‖ ≤ L * (33 * cG n / √t * G (2 * t) (x - y)) := by
    intro y
    rw [norm_smul, Real.norm_eq_abs, mul_one, abs_sub_comm]
    calc _ ≤ L * ‖x - y‖ * ‖d2G t (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hL x y) (norm_nonneg _)
      _ = L * (‖x - y‖ * ‖d2G t (x - y)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_mul_d2G_le ht _) hL0
  have h3 := norm_integral_le_of_norm_le
    (((integrable_G_sub (t := 2 * t) (by positivity) x).const_mul (33 * cG n / √t)).const_mul L)
    (Eventually.of_forall h2)
  rw [integral_const_mul, integral_const_mul, integral_G_sub (by positivity), mul_one] at h3
  simp only [mul_one] at h3 ⊢
  linarith

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set intervalIntegral

/-- the singular weight on the unit interval -/
private noncomputable def sw (a b σ : ℝ) : ℝ := (1 - σ) ^ (-a) * σ ^ (-b)

private lemma sw_le {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 < σ) (h1 : σ < 1) :
    sw a b σ ≤ 2 ^ a * σ ^ (-b) + 2 ^ b * (1 - σ) ^ (-a) := by
  have h2 : 0 < 1 - σ := by linarith
  have p1 : 0 < σ ^ (-b) := rpow_pos_of_pos h0 _
  have p2 : 0 < (1 - σ) ^ (-a) := rpow_pos_of_pos h2 _
  have key : ∀ {x c : ℝ}, 0 ≤ c → 1 / 2 ≤ x → x ^ (-c) ≤ 2 ^ c := by
    intro x c hc hx
    calc x ^ (-c) ≤ (1 / 2 : ℝ) ^ (-c) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
      _ = 2 ^ c := by rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num),
          inv_inv]
  unfold sw
  rcases le_total σ (1 / 2) with h | h
  · have h3 := key ha (show 1 / 2 ≤ 1 - σ by linarith)
    have h4 : 0 ≤ 2 ^ b * (1 - σ) ^ (-a) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h3 p1.le]
  · have h3 := key hb h
    have h4 : 0 ≤ 2 ^ a * σ ^ (-b) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 p2.le]

private lemma intervalIntegrable_sw {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hb1 : b < 1) :
    IntervalIntegrable (sw a b) volume 0 1 := by
  have h1 : IntervalIntegrable (fun σ : ℝ => σ ^ (-b)) volume 0 1 :=
    intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun σ : ℝ => (1 - σ) ^ (-a)) volume 0 1 := by
    have h3 : IntervalIntegrable (fun σ : ℝ => σ ^ (-a)) volume 0 1 :=
      intervalIntegrable_rpow' (by linarith)
    have := (h3.comp_sub_left 1).symm
    simpa using this
  have h4 := (h1.const_mul (2 ^ a)).add (h2.const_mul (2 ^ b))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h4 ⊢
  refine Integrable.mono' h4 ?_ ?_
  · unfold sw
    refine Measurable.aestronglyMeasurable ?_
    exact ((measurable_const.sub measurable_id).pow_const _).mul (measurable_id.pow_const _)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun σ hσ => ?_
    have h5 : 0 ≤ sw a b σ := mul_nonneg (rpow_nonneg (by linarith [hσ.2]) _)
      (rpow_nonneg hσ.1.le _)
    rw [Real.norm_of_nonneg h5]
    exact sw_le ha hb hσ.1 hσ.2

/-- the beta-type constant -/
private noncomputable def Ib (a b : ℝ) : ℝ := ∫ σ in (0 : ℝ)..1, sw a b σ

private lemma Ib_nonneg (a b : ℝ) : 0 ≤ Ib a b :=
  intervalIntegral.integral_nonneg zero_le_one fun σ hσ =>
    mul_nonneg (rpow_nonneg (by linarith [hσ.2]) _) (rpow_nonneg hσ.1 _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma scale_eq {t : ℝ} (f : ℝ → F) :
    ∫ s in (0 : ℝ)..t, f s = ∫ σ in (0 : ℝ)..1, t • f (t * σ) := by
  rw [intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left]
  simp

private lemma scale_weight {a b t σ : ℝ} (ht : 0 < t) (h0 : 0 < σ) (h1 : σ < 1) :
    t * ((t - t * σ) ^ (-a) * (t * σ) ^ (-b)) = t ^ (1 - a - b) * sw a b σ := by
  have e1 : t - t * σ = t * (1 - σ) := by ring
  rw [e1, Real.mul_rpow ht.le (by linarith), Real.mul_rpow ht.le h0.le, sw]
  have e2 : t ^ (1 - a - b) = t * (t ^ (-a) * t ^ (-b)) := by
    rw [← Real.rpow_add ht]
    nth_rewrite 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [e2]; ring

/-- integrability of a singular time convolution -/
private lemma intervalIntegrable_time {a b t : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hb1 : b < 1)
    (ht : 0 < t) : IntervalIntegrable (fun s => (t - s) ^ (-a) * s ^ (-b)) volume 0 t := by
  have h1 := (intervalIntegrable_sw ha ha1 hb hb1).comp_mul_left (c := t⁻¹)
  have e : (1 : ℝ) / t⁻¹ = t := by simp
  rw [zero_div, e] at h1
  have h2 := h1.const_mul (t ^ (-a - b))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at h2 ⊢
  refine h2.congr_fun (fun s hs => ?_) measurableSet_Ioo
  simp only [sw]
  have e1 : 1 - t⁻¹ * s = t⁻¹ * (t - s) := by field_simp
  have h3 : 0 ≤ t⁻¹ := by positivity
  rw [e1, Real.mul_rpow h3 (by linarith [hs.2]), Real.mul_rpow h3 hs.1.le,
    Real.inv_rpow ht.le, Real.inv_rpow ht.le, Real.rpow_neg ht.le, Real.rpow_neg ht.le, inv_inv,
    inv_inv, show -a - b = -(a + b) by ring, Real.rpow_neg ht.le, Real.rpow_add ht]
  have h4 := (rpow_pos_of_pos ht a).ne'
  have h5 := (rpow_pos_of_pos ht b).ne'
  field_simp

private lemma integral_time {a b t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-a) * s ^ (-b) = Ib a b * t ^ (1 - a - b) := by
  rw [scale_eq, Ib, mul_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have h : ∀ᵐ σ : ℝ, σ ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [h] with σ h1 hσ
  rw [uIoc_of_le zero_le_one] at hσ
  rw [smul_eq_mul]
  exact scale_weight ht hσ.1 (lt_of_le_of_ne hσ.2 h1)

/-- a singular bound of the integrand gives a bound of the time convolution -/
private lemma norm_time_le {a b t C : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (ht : 0 < t) {f : ℝ → F} (hf : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ C * ((t - s) ^ (-a) * s ^ (-b))) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ C * Ib a b * t ^ (1 - a - b) := by
  have h1 := (intervalIntegrable_time ha ha1 hb hb1 ht).const_mul C
  have h2 : ∀ᵐ s : ℝ, s ∈ Ioc 0 t → ‖f s‖ ≤ C * ((t - s) ^ (-a) * s ^ (-b)) := by
    have h : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [h] with s h1 hs
    exact hf s ⟨hs.1, lt_of_le_of_ne hs.2 h1⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.le h2 h1).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_time ht, mul_assoc]

omit [NormedSpace ℝ F] in
private lemma intervalIntegrable_of_le {a b t C : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hb1 : b < 1)
    (ht : 0 < t) {f : ℝ → F} (hc : ContinuousOn f (Ioo 0 t))
    (hf : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ C * ((t - s) ^ (-a) * s ^ (-b))) :
    IntervalIntegrable f volume 0 t := by
  have h1 := (intervalIntegrable_time ha ha1 hb hb1 ht).const_mul C
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at h1 ⊢
  exact Integrable.mono' h1 (hc.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono hf)

/-- continuity of singular time convolutions -/
private lemma continuousOn_time {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {T a b C : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    {K : ℝ → ℝ → X → F}
    (hK : ContinuousOn (fun p : (ℝ × ℝ) × X => K p.1.1 p.1.2 p.2)
      ({q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} ×ˢ S))
    (hb' : ∀ t s x, 0 < s → s < t → t ≤ T → x ∈ S →
      ‖K t s x‖ ≤ C * ((t - s) ^ (-a) * s ^ (-b))) :
    ContinuousOn (fun p : ℝ × X => ∫ s in (0 : ℝ)..p.1, K p.1 s p.2) (Ioc 0 T ×ˢ S) := by
  have e : ∀ p : ℝ × X, ∫ s in (0 : ℝ)..p.1, K p.1 s p.2
      = ∫ σ in (0 : ℝ)..1, p.1 • K p.1 (p.1 * σ) p.2 := fun p => scale_eq _
  simp only [e]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  replace ht₀ : 0 < t₀ ∧ t₀ ≤ T := ht₀
  have hne : ∀ᵐ σ : ℝ, σ ≠ 1 := by simp [ae_iff, measure_singleton]
  have hmem : ∀ p ∈ Ioc 0 T ×ˢ S, ∀ σ ∈ Ioo (0 : ℝ) 1,
      ((p.1, p.1 * σ), p.2) ∈ ({q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T} ×ˢ S) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ σ hσ
    have h1 : (0 : ℝ) < t := ht.1
    exact ⟨⟨mul_pos h1 hσ.1, by simp only []; nlinarith [hσ.2], ht.2⟩, hx⟩
  have hpow : ContinuousAt (fun t : ℝ => t ^ (1 - a - b)) t₀ :=
    continuousAt_id.rpow_const (Or.inl ht₀.1.ne')
  have ev : ∀ᶠ p : ℝ × X in 𝓝[Ioc 0 T ×ˢ S] (t₀, x₀), p.1 ^ (1 - a - b) < t₀ ^ (1 - a - b) + 1 := by
    have h1 : ContinuousAt (fun p : ℝ × X => p.1 ^ (1 - a - b)) (t₀, x₀) :=
      ContinuousAt.comp (f := fun p : ℝ × X => p.1) (x := (t₀, x₀)) hpow continuousAt_fst
    exact nhdsWithin_le_nhds (h1.eventually_lt continuousAt_const (by simp only []; linarith))
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun σ => |C| * (t₀ ^ (1 - a - b) + 1) * sw a b σ) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with p hp
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine continuousOn_const.smul ?_
    exact hK.comp (f := fun σ : ℝ => ((p.1, p.1 * σ), p.2)) (by fun_prop) fun σ hσ => hmem p hp σ hσ
  · filter_upwards [self_mem_nhdsWithin, ev] with p hp hp2
    filter_upwards [hne] with σ h1 hσ
    rw [uIoc_of_le zero_le_one] at hσ
    have hσ' : σ ∈ Ioo (0 : ℝ) 1 := ⟨hσ.1, lt_of_le_of_ne hσ.2 h1⟩
    have h2 := hmem p hp σ hσ'
    have hp0 : (0 : ℝ) < p.1 := hp.1.1
    have h3 := hb' p.1 (p.1 * σ) p.2 h2.1.1 h2.1.2.1 h2.1.2.2 h2.2
    rw [norm_smul, Real.norm_of_nonneg hp0.le]
    have h4 : 0 ≤ sw a b σ := mul_nonneg (rpow_nonneg (by linarith [hσ'.2]) _)
      (rpow_nonneg hσ'.1.le _)
    calc p.1 * ‖K p.1 (p.1 * σ) p.2‖
        ≤ p.1 * (C * ((p.1 - p.1 * σ) ^ (-a) * (p.1 * σ) ^ (-b))) := by gcongr
      _ = C * (p.1 ^ (1 - a - b) * sw a b σ) := by
          rw [← scale_weight hp0 hσ'.1 hσ'.2]; ring
      _ ≤ |C| * (p.1 ^ (1 - a - b) * sw a b σ) := by
          refine mul_le_mul_of_nonneg_right (le_abs_self C) ?_
          exact mul_nonneg (rpow_nonneg hp0.le _) h4
      _ ≤ |C| * ((t₀ ^ (1 - a - b) + 1) * sw a b σ) := by gcongr
      _ = _ := by ring
  · exact (intervalIntegrable_sw ha ha1 hb hb1).const_mul _
  · filter_upwards [hne] with σ h1 hσ
    rw [uIoc_of_le zero_le_one] at hσ
    have hσ' : σ ∈ Ioo (0 : ℝ) 1 := ⟨hσ.1, lt_of_le_of_ne hσ.2 h1⟩
    have h2 : ContinuousOn (fun p : ℝ × X => p.1 • K p.1 (p.1 * σ) p.2) (Ioc 0 T ×ˢ S) := by
      refine continuousOn_fst.smul ?_
      exact hK.comp (f := fun p : ℝ × X => ((p.1, p.1 * σ), p.2)) (by fun_prop)
        fun p hp => hmem p hp σ hσ'
    exact h2 (t₀, x₀) ⟨ht₀, hx₀⟩

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- unit coordinate vectors -/
private noncomputable abbrev ei (i : Fin n) : EE n := EuclideanSpace.single i 1

private lemma norm_ei (i : Fin n) : ‖(ei i : EE n)‖ = 1 := by simp [ei]

private lemma tr_smulRight_self (p : EE n →L[ℝ] ℝ) : tr (p.smulRight p) = ‖p‖ ^ 2 := by
  obtain ⟨v, rfl⟩ : ∃ v, ip n v = p :=
    ⟨(InnerProductSpace.toDual ℝ (EE n)).symm p, ContinuousLinearMap.ext fun w => by
      rw [ip_apply, InnerProductSpace.toDual_symm_apply]⟩
  rw [norm_ip_apply, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, _root_.smul_apply]
  simp only [ip_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  ring

namespace Geo

variable (o : Geo Ω)

private noncomputable def d1 (x : EE n) : EE n →L[ℝ] ℝ := fderiv ℝ o.del x
private noncomputable def d2 (x : EE n) : Bil n := fderiv ℝ (fderiv ℝ o.del) x

private lemma d1_smooth : ContDiff ℝ ∞ (fderiv ℝ o.del) := o.del_smooth.fderiv_right (by simp)
private lemma d2_smooth : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ o.del)) :=
  o.d1_smooth.fderiv_right (by simp)
private lemma hasFDerivAt_del (x : EE n) : HasFDerivAt o.del (o.d1 x) x :=
  (o.del_smooth.differentiable (by simp) x).hasFDerivAt
private lemma hasFDerivAt_d1 (x : EE n) : HasFDerivAt o.d1 (o.d2 x) x :=
  (o.d1_smooth.differentiable (by simp) x).hasFDerivAt

private lemma del_ne {x : EE n} (h : signedDist Ω x ≠ 0) : o.del x ≠ 0 := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 := odd_pos o.r_pos (s := -signedDist Ω x) (by linarith)
    rw [odd_neg] at h2
    rw [del]; linarith
  · exact (odd_pos o.r_pos h1).ne'

private lemma del_far {x : EE n} (hx : 3 * o.r < |signedDist Ω x|) :
    o.del =ᶠ[𝓝 x] fun _ => o.r * SignType.sign (signedDist Ω x) := by
  have hr := o.r_pos
  have h0 : signedDist Ω x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hx; linarith
  have h2 : ∀ᶠ y in 𝓝 x, SignType.sign (signedDist Ω y) = SignType.sign (signedDist Ω x) := by
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · filter_upwards [(isOpen_lt continuous_sd continuous_const).mem_nhds h3] with y hy
      rw [sign_neg hy, sign_neg h3]
    · filter_upwards [(isOpen_lt continuous_const continuous_sd).mem_nhds h3] with y hy
      rw [sign_pos hy, sign_pos h3]
  filter_upwards [eventually_far hx, h2] with y hy hy2
  rw [del, odd, cut_eq_zero hr (by linarith), hy2]
  ring

private lemma d1_far {x : EE n} (hx : 3 * o.r < |signedDist Ω x|) : o.d1 x = 0 := by
  rw [d1, (o.del_far hx).fderiv_eq]; simp

/-- first coefficient of the defect -/
private noncomputable def a1 (x : EE n) : ℝ := (‖o.d1 x‖ ^ 2 - 1) / o.del x ^ 2
/-- second coefficient of the defect -/
private noncomputable def a2 (x : EE n) : ℝ := tr (o.d2 x)

private lemma norm_d1_near {x : EE n} (hx : |signedDist Ω x| < o.r) : ‖o.d1 x‖ = 1 :=
  o.norm_grad_del hx

private lemma a1_smooth : ContDiff ℝ ∞ o.a1 := by
  have h1 : ContDiff ℝ ∞ fun x => ‖o.d1 x‖ ^ 2 - 1 := by
    have h2 : (fun x => ‖o.d1 x‖ ^ 2 - 1) = fun x => trL n ((o.d1 x).smulRight (o.d1 x)) - 1 := by
      funext x; rw [trL_apply, tr_smulRight_self]
    rw [h2]
    exact ((trL n).contDiff.comp (o.d1_smooth.smulRight o.d1_smooth)).sub contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : |signedDist Ω x| < o.r
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_tube (Ω := Ω) o.r).mem_nhds h] with y hy
    rw [a1, o.norm_d1_near hy]; simp
  · have h0 : signedDist Ω x ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; exact h o.r_pos
    exact h1.contDiffAt.div (o.del_smooth.contDiffAt.pow 2) (pow_ne_zero 2 (o.del_ne h0))

private lemma exists_defect_const : ∃ A : ℝ, 1 ≤ A ∧ (∀ x, |o.a1 x| ≤ A) ∧ (∀ x, |o.a2 x| ≤ A) ∧
    (∀ x y, |o.a1 x - o.a1 y| ≤ A * ‖x - y‖) ∧ (∀ x y, |o.a2 x - o.a2 y| ≤ A * ‖x - y‖) ∧
    (∀ x, ‖o.d1 x‖ ≤ A) ∧ (∀ x, ‖o.d2 x‖ ≤ A) ∧ (∀ x y, |o.del x - o.del y| ≤ A * ‖x - y‖) := by
  have hr := o.r_pos
  have s2 : ContDiff ℝ ∞ o.a2 := by
    have : o.a2 = fun x => trL n (o.d2 x) := funext fun x => (trL_apply _).symm
    rw [this]; exact (trL n).contDiff.comp o.d2_smooth
  have c1 : HasCompactSupport o.d1 := o.fderiv_del_supp
  have c2 : HasCompactSupport o.d2 := o.fderiv_del_supp.fderiv ℝ
  have c3 : HasCompactSupport o.a2 := by
    have : o.a2 = fun x => trL n (o.d2 x) := funext fun x => (trL_apply _).symm
    rw [this]; exact c2.comp_left (g := trL n) (map_zero _)
  have c4 : HasCompactSupport fun x => o.a1 x + 1 / o.r ^ 2 := o.compact_of_tube fun x hx => by
    have h0 : signedDist Ω x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hx; linarith
    have h1 : o.del x = o.r * SignType.sign (signedDist Ω x) := (o.del_far hx).eq_of_nhds
    have h2 : ((SignType.sign (signedDist Ω x) : SignType) : ℝ) ^ 2 = 1 := by
      rcases lt_or_gt_of_ne h0 with h3 | h3
      · rw [sign_neg h3]; simp
      · rw [sign_pos h3]; simp
    rw [a1, o.d1_far hx, h1, mul_pow, h2]; simp; ring
  have s4 : ContDiff ℝ ∞ fun x => o.a1 x + 1 / o.r ^ 2 := o.a1_smooth.add contDiff_const
  obtain ⟨A1, h1⟩ := c4.exists_bound_of_continuous s4.continuous
  obtain ⟨A2, h2⟩ := c3.exists_bound_of_continuous s2.continuous
  obtain ⟨L1, k1⟩ := s4.lipschitzWith_of_hasCompactSupport c4 (by simp)
  obtain ⟨L2, k2⟩ := s2.lipschitzWith_of_hasCompactSupport c3 (by simp)
  obtain ⟨A3, h3⟩ := c1.exists_bound_of_continuous o.d1_smooth.continuous
  obtain ⟨A4, h4⟩ := c2.exists_bound_of_continuous o.d2_smooth.continuous
  have p1 := (norm_nonneg _).trans (h1 0)
  have p2 := (norm_nonneg _).trans (h2 0)
  have p3 := (norm_nonneg _).trans (h3 0)
  have p4 := (norm_nonneg _).trans (h4 0)
  have q1 : (0 : ℝ) ≤ L1 := L1.coe_nonneg
  have q2 : (0 : ℝ) ≤ L2 := L2.coe_nonneg
  have hr2 : 0 < 1 / o.r ^ 2 := by positivity
  set A : ℝ := 1 + (A1 + 1 / o.r ^ 2) + A2 + L1 + L2 + A3 + A4 with hA
  have e1 : (L1 : ℝ) ≤ A := by linarith
  have e2 : (L2 : ℝ) ≤ A := by linarith
  refine ⟨A, by linarith, fun x => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_,
    fun x => ?_, fun x y => ?_⟩
  · have h5 := h1 x
    rw [Real.norm_eq_abs] at h5
    have h6 : o.a1 x = (o.a1 x + 1 / o.r ^ 2) - 1 / o.r ^ 2 := by ring
    rw [h6]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hr2]; linarith
  · have h5 := h2 x
    rw [Real.norm_eq_abs] at h5; linarith
  · have h5 := k1.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, add_sub_add_right_eq_sub] at h5
    exact h5.trans (by gcongr)
  · have h5 := k2.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h5
    exact h5.trans (by gcongr)
  · linarith [h3 x, show ‖o.d1 x‖ = ‖fderiv ℝ o.del x‖ from rfl]
  · linarith [h4 x]
  · refine (sub_le_of_deriv o.hasFDerivAt_del h3 x y).trans ?_
    have : A3 ≤ A := by linarith
    gcongr

/-- the profile argument -/
private noncomputable def sg (t : ℝ) (x : EE n) : ℝ := (√t)⁻¹ * o.del x

private noncomputable def q (t : ℝ) (x : EE n) : ℝ := Gc (o.sg t x)
private noncomputable def q1 (t : ℝ) (x : EE n) : EE n →L[ℝ] ℝ := (gd (o.sg t x) * (√t)⁻¹) • o.d1 x
private noncomputable def q2 (t : ℝ) (x : EE n) : Bil n :=
  (gd (o.sg t x) * (√t)⁻¹) • o.d2 x +
    ((-(o.sg t x / 2) * gd (o.sg t x)) * (√t)⁻¹ * (√t)⁻¹) • (o.d1 x).smulRight (o.d1 x)
private noncomputable def qt (t : ℝ) (x : EE n) : ℝ :=
  gd (o.sg t x) * (-(1 / 2) * (√t)⁻¹ ^ 3 * o.del x)

/-- the defect of the profile in the heat equation -/
private noncomputable def Es (t : ℝ) (x : EE n) : ℝ :=
  gt (o.sg t x) * o.a1 x - gd (o.sg t x) * (√t)⁻¹ * o.a2 x

private lemma hasFDerivAt_sg (t : ℝ) (x : EE n) : HasFDerivAt (o.sg t) ((√t)⁻¹ • o.d1 x) x :=
  (o.hasFDerivAt_del x).const_mul _

private lemma hasFDerivAt_q (t : ℝ) (x : EE n) : HasFDerivAt (o.q t) (o.q1 t x) x := by
  refine ((hasDerivAt_Gc (o.sg t x)).comp_hasFDerivAt x (o.hasFDerivAt_sg t x)).congr_fderiv ?_
  rw [q1, smul_smul]

private lemma hasFDerivAt_q1 (t : ℝ) (x : EE n) : HasFDerivAt (o.q1 t) (o.q2 t x) x := by
  have h1 := ((hasDerivAt_gd (o.sg t x)).comp_hasFDerivAt x (o.hasFDerivAt_sg t x)).mul_const
    ((√t)⁻¹)
  refine (h1.smul (o.hasFDerivAt_d1 x)).congr_fderiv ?_
  rw [q2]
  congr 1
  ext v w
  simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

private lemma tr_q2 (t : ℝ) (x : EE n) : tr (o.q2 t x) = gd (o.sg t x) * (√t)⁻¹ * o.a2 x +
    (-(o.sg t x / 2) * gd (o.sg t x)) * (√t)⁻¹ * (√t)⁻¹ * ‖o.d1 x‖ ^ 2 := by
  rw [q2, ← trL_apply, map_add, map_smul, map_smul, trL_apply, trL_apply, tr_smulRight_self]
  simp only [smul_eq_mul, a2]

private lemma Es_eq (t : ℝ) (x : EE n) : o.Es t x = o.qt t x - tr (o.q2 t x) := by
  rw [tr_q2, Es, qt, gt]
  by_cases h : signedDist Ω x = 0
  · have h1 : o.del x = 0 := by rw [del, h]; exact odd_eq o.r_pos (by simpa using o.r_pos.le)
    have h2 : o.sg t x = 0 := by rw [sg, h1, mul_zero]
    rw [h2, h1]; simp
  · have h1 := o.del_ne h
    rw [a1]
    generalize gd (o.sg t x) = γ
    rw [sg]
    field_simp
    ring

private lemma hasDerivAt_q_time {t : ℝ} (ht : 0 < t) (x : EE n) :
    HasDerivAt (fun s => o.q s x) (o.qt t x) t := by
  have hs : √t ≠ 0 := (sqrt_pos.2 ht).ne'
  have h1 : HasDerivAt (fun s => o.sg s x) (-(1 / 2) * (√t)⁻¹ ^ 3 * o.del x) t := by
    have h2 := ((Real.hasDerivAt_sqrt ht.ne').inv hs).mul_const (o.del x)
    refine h2.congr_deriv ?_
    field_simp
  exact (hasDerivAt_Gc (o.sg t x)).comp t h1

private lemma abs_q_le (t : ℝ) (x : EE n) : |o.q t x| ≤ 1 := by
  rw [q, abs_of_nonneg (Gc_nonneg _)]; exact Gc_le_one _

private lemma continuous_sg (t : ℝ) : Continuous (o.sg t) :=
  continuous_const.mul o.del_smooth.continuous
private lemma continuous_q (t : ℝ) : Continuous (o.q t) := continuous_Gc.comp (o.continuous_sg t)

private lemma continuous_q2 (t : ℝ) : Continuous (o.q2 t) := by
  have h1 := o.continuous_sg t
  have h2 := continuous_gd.comp h1
  have h3 : Continuous o.d1 := o.d1_smooth.continuous
  have h4 : Continuous o.d2 := o.d2_smooth.continuous
  have h5 : Continuous fun x => (o.d1 x).smulRight (o.d1 x) :=
    (o.d1_smooth.smulRight o.d1_smooth).continuous
  exact ((h2.mul continuous_const).smul h4).add
    (((((h1.div_const 2).neg.mul h2).mul continuous_const).mul continuous_const).smul h5)

private lemma bdd_q (t : ℝ) : Bdd (o.q t) 1 :=
  ⟨(o.continuous_q t).aestronglyMeasurable, o.abs_q_le t⟩

private lemma continuous_qt (t : ℝ) : Continuous (o.qt t) :=
  (continuous_gd.comp (o.continuous_sg t)).mul (continuous_const.mul o.del_smooth.continuous)

private lemma abs_qt_le {t : ℝ} (ht : 0 < t) (x : EE n) : |o.qt t x| ≤ 100 / t := by
  have h1 := (gd_moments (o.sg t x)).2.1
  have hs : √t ≠ 0 := (sqrt_pos.2 ht).ne'
  have h2 : o.qt t x = -(1 / 2) * (o.sg t x * gd (o.sg t x)) / t := by
    rw [qt]; generalize gd (o.sg t x) = γ
    rw [sg]
    have h3 : √t ^ 2 = t := sq_sqrt ht.le
    rw [div_eq_mul_inv, ← h3, Real.sqrt_sq (sqrt_nonneg t)]
    field_simp
  rw [h2, abs_div, abs_of_pos ht, abs_mul, abs_mul, abs_of_pos (gd_pos _)]
  have h3 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num [abs_of_neg]
  rw [h3]
  gcongr
  linarith

private lemma exists_Es_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, 0 < t → (∀ x, |o.Es t x| ≤ C * wA t) ∧
    (∀ x y, |o.Es t x - o.Es t y| ≤ C * wB t * ‖x - y‖) ∧
    (∀ x, ‖o.q1 t x‖ ≤ C / √t) := by
  obtain ⟨A, hA, b1, b2, l1, l2, b3, b4, l3⟩ := o.exists_defect_const
  refine ⟨1000 * A ^ 2, by nlinarith, fun t ht => ?_⟩
  have hs : 0 < √t := sqrt_pos.2 ht
  set s := (√t)⁻¹ with hsd
  have hs0 : 0 < s := by positivity
  have hwA : wA t = 1 + s := by rw [wA, one_div]
  have hwB : wB t = 2 * (1 + s ^ 2) := by rw [wB, hsd, inv_pow, sq_sqrt ht.le, one_div]
  have hA2 : A ≤ A ^ 2 := by nlinarith
  refine ⟨fun x => ?_, fun x y => ?_, fun x => ?_⟩
  · rw [Es, hwA]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (gd_pos _), abs_of_pos hs0]
    have h1 := mul_le_mul (abs_gt_le (o.sg t x)) (b1 x) (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (gd_moments (o.sg t x)).1 hs0.le) (b2 x)
      (abs_nonneg _) (by positivity)
    have h3 : 200 * s * A ≤ 200 * s * A ^ 2 := by gcongr
    nlinarith [mul_nonneg hs0.le (sq_nonneg A)]
  · set D := ‖x - y‖
    have hD : 0 ≤ D := norm_nonneg _
    have hσ : |o.sg t x - o.sg t y| ≤ s * (A * D) := by
      rw [sg, sg, ← mul_sub, abs_mul, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left (l3 x y) hs0.le
    have g1 : |gt (o.sg t x) - gt (o.sg t y)| ≤ 400 * (s * (A * D)) :=
      (gt_lip _ _).trans (mul_le_mul_of_nonneg_left hσ (by norm_num))
    have g2 : |gd (o.sg t x) - gd (o.sg t y)| ≤ 200 * (s * (A * D)) :=
      (gd_lip _ _).trans (mul_le_mul_of_nonneg_left hσ (by norm_num))
    have g3 : |gd (o.sg t y)| ≤ 200 := by
      rw [abs_of_pos (gd_pos _)]; exact (gd_moments _).1
    have e : o.Es t x - o.Es t y = ((gt (o.sg t x) - gt (o.sg t y)) * o.a1 x
        + gt (o.sg t y) * (o.a1 x - o.a1 y)) - s * ((gd (o.sg t x) - gd (o.sg t y)) * o.a2 x
        + gd (o.sg t y) * (o.a2 x - o.a2 y)) := by simp only [Es]; ring
    rw [e, hwB]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul s, abs_of_pos hs0]
    have f1 := (abs_add_le ((gt (o.sg t x) - gt (o.sg t y)) * o.a1 x)
      (gt (o.sg t y) * (o.a1 x - o.a1 y)))
    have f2 := (abs_add_le ((gd (o.sg t x) - gd (o.sg t y)) * o.a2 x)
      (gd (o.sg t y) * (o.a2 x - o.a2 y)))
    rw [abs_mul, abs_mul] at f1 f2
    have k1 := mul_le_mul g1 (b1 x) (abs_nonneg _) (by positivity)
    have k2 := mul_le_mul (abs_gt_le (o.sg t y)) (l1 x y) (abs_nonneg _) (by norm_num)
    have k3 := mul_le_mul g2 (b2 x) (abs_nonneg _) (by positivity)
    have k4 := mul_le_mul g3 (l2 x y) (abs_nonneg _) (by norm_num)
    have k5 := mul_le_mul_of_nonneg_left (f2.trans (add_le_add k3 k4)) hs0.le
    refine (add_le_add (f1.trans (add_le_add k1 k2)) k5).trans ?_
    have e1 : 400 * (s * (A * D)) * A + 200 * (A * D) + s * (200 * (s * (A * D)) * A
        + 200 * (A * D)) = (400 * A ^ 2 * s + 200 * A + 200 * A ^ 2 * s ^ 2 + 200 * A * s) * D := by
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ hD
    have m1 : A * s ≤ A ^ 2 * s := by gcongr
    have m2 : A ^ 2 * (2 * s) ≤ A ^ 2 * (1 + s ^ 2) := by
      gcongr; nlinarith [sq_nonneg (s - 1)]
    nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg s)]
  · rw [q1, norm_smul, Real.norm_of_nonneg (by have := gd_pos (o.sg t x); positivity),
      div_eq_mul_inv, ← hsd]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (gd_moments (o.sg t x)).1 hs0.le) (b3 x)
      (norm_nonneg _) (by positivity)
    nlinarith [mul_nonneg hs0.le (sq_nonneg A)]

private lemma continuous_Es (t : ℝ) : Continuous (o.Es t) := by
  have h : o.Es t = fun x => o.qt t x - trL n (o.q2 t x) := by
    funext x; rw [Es_eq, trL_apply]
  rw [h]
  exact (o.continuous_qt t).sub ((trL n).continuous.comp (o.continuous_q2 t))

private lemma continuousOn_Es_time (x : EE n) : ContinuousOn (fun t => o.Es t x) (Ioi 0) := by
  have h1 : ContinuousOn (fun t : ℝ => (√t)⁻¹) (Ioi 0) :=
    Real.continuous_sqrt.continuousOn.inv₀ fun t ht => (sqrt_pos.2 ht).ne'
  have h2 : ContinuousOn (fun t : ℝ => o.sg t x) (Ioi 0) := h1.mul continuousOn_const
  have h3 : Continuous gt := by
    unfold gt; exact (by fun_prop : Continuous fun s : ℝ => s ^ 3 / 2).mul continuous_gd
  exact ((h3.comp_continuousOn h2).mul continuousOn_const).sub
    (((continuous_gd.comp_continuousOn h2).mul h1).mul continuousOn_const)

include o in
/-- the frontier is a null set -/
private lemma volume_frontier : volume (frontier Ω) = 0 := by
  set p : EE n → EE n := fun x => (1 / 2 : ℝ) • (x + o.rho x)
  have h1 : p '' frontier Ω = frontier Ω := by
    refine Set.ext fun y => ⟨?_, fun hy => ⟨y, hy, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [p, o.rho_frontier hx, ← two_smul ℝ x, smul_smul]
      norm_num; exact hx
    · simp only [p, o.rho_frontier hy, ← two_smul ℝ y, smul_smul]
      norm_num
  rw [← h1]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
    (f' := fun x => (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (EE n) + fderiv ℝ o.rho x))
    (fun x _ => (((hasFDerivAt_id x).add (o.hasFDerivAt_rho x)).const_smul
      (1 / 2 : ℝ)).hasFDerivWithinAt) fun x hx => ?_
  have h2 : ‖o.nu x‖ = 1 := o.norm_nu_frontier hx
  have h3 : ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (EE n) + fderiv ℝ o.rho x)) (o.nu x) = 0 := by
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
      o.fderiv_rho_frontier hx, real_inner_self_eq_norm_sq, h2]
    module
  by_contra hdet
  have h5 : IsUnit (LinearMap.det (((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (EE n)
      + fderiv ℝ o.rho x) : EE n →L[ℝ] EE n) : EE n →ₗ[ℝ] EE n)) := isUnit_iff_ne_zero.2 hdet
  have h6 : Function.Injective (((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (EE n)
      + fderiv ℝ o.rho x) : EE n →L[ℝ] EE n) : EE n →ₗ[ℝ] EE n) :=
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 h5)).injective
  have h7 : o.nu x = 0 := h6 (by
    rw [map_zero]; exact h3)
  rw [h7, norm_zero] at h2
  exact zero_ne_one h2

end Geo

/-- integration by parts against the Gaussian -/
private lemma ibp {q : EE n → ℝ} {q1 : EE n → EE n →L[ℝ] ℝ} {q2 : EE n → Bil n} {M : ℝ}
    (h1 : ∀ x, HasFDerivAt q (q1 x) x) (h2 : ∀ x, HasFDerivAt q1 (q2 x) x) (hc : Continuous q2)
    (b0 : ∀ x, |q x| ≤ M) (b1 : ∀ x, ‖q1 x‖ ≤ M) (b2 : ∀ x, ‖q2 x‖ ≤ M) {τ : ℝ} (hτ : 0 < τ)
    (x : EE n) : ∫ y, q y • dtG τ (x - y) = ∫ y, tr (q2 y) • G τ (x - y) := by
  have c0 : Continuous q := continuous_iff_continuousAt.2 fun z => (h1 z).continuousAt
  have c1 : Continuous q1 := continuous_iff_continuousAt.2 fun z => (h2 z).continuousAt
  have hM : 0 ≤ M := (abs_nonneg _).trans (b0 0)
  have B0 : Bdd q M := ⟨c0.aestronglyMeasurable, b0⟩
  have B1 : ∀ i, Bdd (fun y => q1 y (ei i)) M := fun i =>
    ⟨(c1.clm_apply continuous_const).aestronglyMeasurable, fun y => by
      have := (q1 y).le_of_opNorm_le (b1 y) (ei i)
      rwa [norm_ei, mul_one, Real.norm_eq_abs] at this⟩
  have B2 : ∀ i, Bdd (fun y => q2 y (ei i) (ei i)) M := fun i =>
    ⟨((hc.clm_apply continuous_const).clm_apply continuous_const).aestronglyMeasurable, fun y => by
      have h3 := (q2 y).le_of_opNorm_le (b2 y) (ei i)
      have h4 := (q2 y (ei i)).le_of_opNorm_le h3 (ei i)
      rwa [norm_ei, mul_one, mul_one, Real.norm_eq_abs] at h4⟩
  have hsub : ∀ y : EE n, HasFDerivAt (fun y : EE n => x - y)
      (-(ContinuousLinearMap.id ℝ (EE n))) y := fun y => by
    simpa using (hasFDerivAt_id y).const_sub x
  have g0 : ∀ y, HasFDerivAt (fun y => G τ (x - y))
      ((dG τ (x - y)).comp (-(ContinuousLinearMap.id ℝ (EE n)))) y := fun y =>
    (hasFDerivAt_G hτ (x - y)).comp y (hsub y)
  have g1 : ∀ i y, HasFDerivAt (fun y => dG τ (x - y) (ei i))
      ((ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)).comp
        ((d2G τ (x - y)).comp (-(ContinuousLinearMap.id ℝ (EE n))))) y := fun i y =>
    (ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)).hasFDerivAt.comp y
      ((hasFDerivAt_dG hτ (x - y)).comp y (hsub y))
  have key : ∀ i, ∫ y, q y * d2G τ (x - y) (ei i) (ei i)
      = ∫ y, q2 y (ei i) (ei i) * G τ (x - y) := by
    intro i
    have i1 : Integrable fun y => q y * d2G τ (x - y) (ei i) (ei i) := by
      have := ((int_d2G hτ B0 x).apply_continuousLinearMap (ei i)).apply_continuousLinearMap (ei i)
      exact this.congr (Eventually.of_forall fun y => rfl)
    have i2 : Integrable fun y => q1 y (ei i) * dG τ (x - y) (ei i) := by
      have := (int_dG hτ (B1 i) x).apply_continuousLinearMap (ei i)
      exact this.congr (Eventually.of_forall fun y => rfl)
    have i3 : Integrable fun y => q y * dG τ (x - y) (ei i) := by
      have := (int_dG hτ B0 x).apply_continuousLinearMap (ei i)
      exact this.congr (Eventually.of_forall fun y => rfl)
    have i4 : Integrable fun y => q2 y (ei i) (ei i) * G τ (x - y) := int_G hτ (B2 i) x
    have i5 : Integrable fun y => q1 y (ei i) * G τ (x - y) := int_G hτ (B1 i) x
    have f0 : ∀ y, fderiv ℝ q y (ei i) = q1 y (ei i) := fun y => by rw [(h1 y).fderiv]
    have f1 : ∀ y, fderiv ℝ (fun y => q1 y (ei i)) y (ei i) = q2 y (ei i) (ei i) := fun y => by
      have := (ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)).hasFDerivAt.comp y (h2 y)
      have h3 : HasFDerivAt (fun y => q1 y (ei i)) _ y := this
      rw [h3.fderiv]; rfl
    have f2 : ∀ y, fderiv ℝ (fun y => G τ (x - y)) y (ei i) = -(dG τ (x - y) (ei i)) := fun y => by
      rw [(g0 y).fderiv]; simp
    have f3 : ∀ y, fderiv ℝ (fun y => dG τ (x - y) (ei i)) y (ei i)
        = -(d2G τ (x - y) (ei i) (ei i)) := fun y => by
      rw [(g1 i y).fderiv]; simp
    have s1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := q)
      (g := fun y => dG τ (x - y) (ei i)) (v := ei i) (by simpa only [f0] using i2)
      (by simp only [f3, mul_neg]; exact i1.neg) i3 (fun y _ => (h1 y).differentiableAt)
      fun y _ => (g1 i y).differentiableAt
    have s2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => q1 y (ei i)) (g := fun y => G τ (x - y)) (v := ei i)
      (by simpa only [f1] using i4) (by simp only [f2, mul_neg]; exact i2.neg) i5
      (fun y _ => ((ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)).hasFDerivAt.comp y
        (h2 y)).differentiableAt) fun y _ => (g0 y).differentiableAt
    simp only [f0, f1, f2, f3, mul_neg, integral_neg, neg_inj] at s1 s2
    rw [s1, s2]
  have t1 : ∀ y, q y • dtG τ (x - y) = ∑ i, q y * d2G τ (x - y) (ei i) (ei i) := fun y => by
    rw [← tr_d2G hτ, tr, smul_eq_mul, Finset.mul_sum]
  have t2 : ∀ y, tr (q2 y) • G τ (x - y) = ∑ i, q2 y (ei i) (ei i) * G τ (x - y) := fun y => by
    rw [tr, smul_eq_mul, Finset.sum_mul]
  simp only [t1, t2]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => key i
  · exact fun i _ => int_G hτ (B2 i) x
  · intro i _
    have := ((int_d2G hτ B0 x).apply_continuousLinearMap (ei i)).apply_continuousLinearMap (ei i)
    exact this.congr (Eventually.of_forall fun y => rfl)

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma one_div_sqrt {s : ℝ} (hs : 0 < s) : 1 / √s = s ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.le, one_div]

private lemma one_div_self {s : ℝ} (_hs : 0 < s) : 1 / s = s ^ (-1 : ℝ) := by
  rw [Real.rpow_neg_one, one_div]

/-- comparison of powers on a bounded interval -/
private lemma rpow_le_of_le {s T a b : ℝ} (hs : 0 < s) (hsT : s ≤ T) (hab : a ≤ b) :
    s ^ (-a) ≤ T ^ (b - a) * s ^ (-b) := by
  have h : s ^ (-a) = s ^ (b - a) * s ^ (-b) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.le hsT (by linarith))
    (rpow_nonneg hs.le _)

private lemma wA_le {s T : ℝ} (hs : 0 < s) (hsT : s ≤ T) :
    wA s ≤ (1 + T ^ (1 / 2 : ℝ)) * s ^ (-(1 / 2) : ℝ) := by
  have h1 := rpow_le_of_le hs hsT (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [neg_zero, Real.rpow_zero, sub_zero] at h1
  rw [wA, one_div_sqrt hs]; linarith

private lemma wB_le {s T : ℝ} (hs : 0 < s) (hsT : s ≤ T) :
    wB s ≤ 2 * (1 + T) * s ^ (-1 : ℝ) := by
  have h1 := rpow_le_of_le hs hsT (show (0 : ℝ) ≤ 1 by norm_num)
  rw [neg_zero, Real.rpow_zero, sub_zero, Real.rpow_one] at h1
  rw [wB, one_div_self hs]; linarith

/-- the geometric mean of two singular bounds -/
private lemma le_mean {τ s A x : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hA : 0 ≤ A)
    (h1 : x ≤ A * (τ ^ (-1 : ℝ) * s ^ (-(1 / 2) : ℝ)))
    (h2 : x ≤ A * (τ ^ (-(1 / 2) : ℝ) * s ^ (-1 : ℝ))) :
    x ≤ A * (τ ^ (-(3 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ)) := by
  rcases le_total s τ with h | h
  · refine h1.trans (mul_le_mul_of_nonneg_left ?_ hA)
    have e1 : τ ^ (-1 : ℝ) = τ ^ (-(3 / 4) : ℝ) * τ ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add hτ]; norm_num
    have e2 : s ^ (-(3 / 4) : ℝ) = s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add hs]; norm_num
    rw [e1, e2]
    have h3 : τ ^ (-(1 / 4) : ℝ) ≤ s ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hs h (by norm_num)
    have p1 : 0 < τ ^ (-(3 / 4) : ℝ) := rpow_pos_of_pos hτ _
    have p2 : 0 < s ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos hs _
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos p1 p2).le]
  · refine h2.trans (mul_le_mul_of_nonneg_left ?_ hA)
    have e1 : s ^ (-1 : ℝ) = s ^ (-(3 / 4) : ℝ) * s ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add hs]; norm_num
    have e2 : τ ^ (-(3 / 4) : ℝ) = τ ^ (-(1 / 2) : ℝ) * τ ^ (-(1 / 4) : ℝ) := by
      rw [← Real.rpow_add hτ]; norm_num
    rw [e1, e2]
    have h3 : s ^ (-(1 / 4) : ℝ) ≤ τ ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hτ h (by norm_num)
    have p1 : 0 < s ^ (-(3 / 4) : ℝ) := rpow_pos_of_pos hs _
    have p2 : 0 < τ ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos hτ _
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos p2 p1).le]

namespace Geo

variable (o : Geo Ω)

/-- the indicator of the domain -/
private noncomputable def one (_ : Geo Ω) : EE n → ℝ := Ω.indicator fun _ => 1

private lemma one_mem {x : EE n} (hx : x ∈ Ω) : o.one x = 1 := indicator_of_mem hx _
private lemma one_not_mem {x : EE n} (hx : x ∉ Ω) : o.one x = 0 := indicator_of_notMem hx _

private lemma bdd_one : Bdd o.one 1 := by
  refine ⟨(measurable_const.indicator o.dom.isOpen.measurableSet).aestronglyMeasurable,
    fun y => ?_⟩
  by_cases hy : y ∈ Ω
  · rw [o.one_mem hy]; simp
  · rw [o.one_not_mem hy]; simp

/-- the Duhamel path between the indicator and the profile -/
private lemma hasDerivAt_psi {t s₀ : ℝ} (h0 : 0 < s₀) (h1 : s₀ < t) (x : EE n) :
    HasDerivAt (fun s => H0 (t - s) (o.q s) x) (H0 (t - s₀) (o.Es s₀) x) s₀ := by
  have h3 := cG_pos (n := n)
  set τ := t - s₀ with hτd
  have hτ : 0 < τ := by rw [hτd]; linarith
  set D : ℝ := (cG n) ^ 3 * exp (1 / (8 * (2 * τ)))
  set K : ℝ := 100 / (s₀ / 2) * cG n + (2 + n) * cG n / (τ / 2)
  have hS : Ioo (s₀ - min (s₀ / 2) (τ / 2)) (s₀ + τ / 2) ∈ 𝓝 s₀ :=
    Ioo_mem_nhds (by have : 0 < min (s₀ / 2) (τ / 2) := by positivity
                     linarith) (by linarith)
  have hSs : ∀ s ∈ Ioo (s₀ - min (s₀ / 2) (τ / 2)) (s₀ + τ / 2),
      s₀ / 2 < s ∧ τ / 2 < t - s ∧ t - s < 2 * τ := by
    intro s hs
    have h5 := min_le_left (s₀ / 2) (τ / 2)
    have h6 := min_le_right (s₀ / 2) (τ / 2)
    have h7 : t = τ + s₀ := by rw [hτd]; ring
    refine ⟨by linarith [hs.1], by linarith [hs.2], by linarith [hs.1]⟩
  have key : HasDerivAt (fun s => H0 (t - s) (o.q s) x)
      (∫ y, (o.qt s₀ y • G (t - s₀) (x - y) - o.q s₀ y • dtG (t - s₀) (x - y))) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun y => K * (D * G (4 * (2 * τ)) (x - y)))
      (F := fun s y => o.q s y • G (t - s) (x - y))
      (F' := fun s y => o.qt s y • G (t - s) (x - y) - o.q s y • dtG (t - s) (x - y))
      hS ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hS] with s hs
      obtain ⟨p1, p2, p3⟩ := hSs s hs
      exact aesm_conv (continuous_G (by linarith)) (o.bdd_q s).meas x
    · exact int_G hτ (o.bdd_q s₀) x
    · exact (aesm_conv (continuous_G hτ) (o.continuous_qt s₀).aestronglyMeasurable x).sub
        (aesm_conv (continuous_dtG hτ) (o.bdd_q s₀).meas x)
    · refine Eventually.of_forall fun y s hs => ?_
      obtain ⟨p1, p2, p3⟩ := hSs s hs
      have hs0 : 0 < s := by linarith
      have hts : 0 < t - s := by linarith
      have g2 := G_nonneg (n := n) (t := 2 * (t - s)) (by linarith) (x - y)
      have b1 : ‖o.qt s y • G (t - s) (x - y)‖
          ≤ 100 / (s₀ / 2) * cG n * G (2 * (t - s)) (x - y) := by
        rw [norm_smul, Real.norm_of_nonneg (G_nonneg hts _), Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul ((o.abs_qt_le hs0 y).trans ?_) (G_le_double hts _) (G_nonneg hts _)
          (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) p1.le
      have b2 : ‖o.q s y • dtG (t - s) (x - y)‖
          ≤ (2 + n) * cG n / (τ / 2) * G (2 * (t - s)) (x - y) := by
        rw [norm_smul, Real.norm_eq_abs]
        have := mul_le_mul (o.abs_q_le s y) (abs_dtG_le hts (x - y)) (norm_nonneg _) zero_le_one
        refine this.trans ?_
        rw [one_mul]
        refine mul_le_mul_of_nonneg_right ?_ g2
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) p2.le
      have h8 := G_shift_le (n := n) (t₀ := 2 * τ) (by linarith) (t := 2 * (t - s))
        (by linarith) (by linarith) (x := x) (x' := x) (y := y) (by simp)
      refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left h8 (by positivity)
    · exact ((integrable_G_sub (by positivity) x).const_mul D).const_mul _
    · refine Eventually.of_forall fun y s hs => ?_
      obtain ⟨p1, p2, p3⟩ := hSs s hs
      have hs0 : 0 < s := by linarith
      have hts : 0 < t - s := by linarith
      have d1 : HasDerivAt (fun s => G (t - s) (x - y)) (dtG (t - s) (x - y) * (-1)) s :=
        (hasDerivAt_G_time hts (x - y)).comp s (by
          simpa using (hasDerivAt_id s).const_sub t)
      refine ((o.hasDerivAt_q_time hs0 y).mul d1).congr_deriv ?_
      simp only [smul_eq_mul]; ring
  convert key using 1
  have B : ∃ M, (∀ y, |o.q s₀ y| ≤ M) ∧ (∀ y, ‖o.q1 s₀ y‖ ≤ M) ∧ ∀ y, ‖o.q2 s₀ y‖ ≤ M := by
    obtain ⟨A, hA, -, -, -, -, b3, b4, -⟩ := o.exists_defect_const
    have hs : 0 < (√s₀)⁻¹ := inv_pos.2 (sqrt_pos.2 h0)
    set c := (√s₀)⁻¹
    have hA0 : 0 ≤ A := by linarith
    refine ⟨1 + 200 * c * A + 200 * c * c * (A * A), fun y => ?_, fun y => ?_, fun y => ?_⟩
    · have := o.abs_q_le s₀ y
      have : 0 ≤ 200 * c * A + 200 * c * c * (A * A) := by positivity
      linarith
    · rw [q1, norm_smul, Real.norm_of_nonneg (by have := gd_pos (o.sg s₀ y); positivity)]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (gd_moments (o.sg s₀ y)).1 hs.le) (b3 y)
        (norm_nonneg _) (by positivity)
      have : 0 ≤ 200 * c * c * (A * A) := by positivity
      linarith
    · have hg := (gd_pos (o.sg s₀ y)).le
      have g1 := gd_moments (o.sg s₀ y)
      rw [q2]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
        Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_div, abs_of_nonneg hg, abs_two, abs_of_pos hs]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_right g1.1 hs.le) (b4 y)
        (norm_nonneg _) (by positivity)
      have h4 : |o.sg s₀ y| / 2 * gd (o.sg s₀ y) ≤ 200 := by
        have : 0 ≤ |o.sg s₀ y| * gd (o.sg s₀ y) := by positivity
        linarith [g1.2.1]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hs.le) hs.le)
        (mul_le_mul (b3 y) (b3 y) (norm_nonneg _) hA0) (by positivity) (by positivity)
      linarith
  obtain ⟨M, m0, m1, m2⟩ := B
  have hI := ibp (o.hasFDerivAt_q s₀) (o.hasFDerivAt_q1 s₀) (o.continuous_q2 s₀) m0 m1 m2 hτ x
  have i1 : Integrable fun y => o.qt s₀ y • G τ (x - y) :=
    int_G hτ ⟨(o.continuous_qt s₀).aestronglyMeasurable, o.abs_qt_le h0⟩ x
  have i2 : Integrable fun y => o.q s₀ y • dtG τ (x - y) :=
    integrable_conv (continuous_dtG hτ) (t := 2 * τ) (by positivity) (abs_dtG_le hτ) (o.bdd_q s₀) x
  have ctr : Continuous fun y => tr (o.q2 s₀ y) := by
    have : (fun y => tr (o.q2 s₀ y)) = fun y => trL n (o.q2 s₀ y) :=
      funext fun y => (trL_apply _).symm
    rw [this]; exact (trL n).continuous.comp (o.continuous_q2 s₀)
  have i3 : Integrable fun y => tr (o.q2 s₀ y) • G τ (x - y) :=
    int_G hτ (M := ‖trL n‖ * M) ⟨ctr.aestronglyMeasurable, fun y => by
      rw [← trL_apply, ← Real.norm_eq_abs]
      exact ((trL n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (m2 y) (norm_nonneg _))⟩ x
  rw [integral_sub i1 i2, hI, ← integral_sub i1 i3, H0]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Es_eq, sub_smul]

private lemma tendsto_psi_zero {t : ℝ} (ht : 0 < t) (x : EE n) :
    Tendsto (fun s => H0 (t - s) (o.q s) x) (𝓝[>] 0) (𝓝 (H0 t o.one x)) := by
  set D : ℝ := (cG n) ^ 3 * exp (1 / (8 * t))
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 (t / 2) := Ioo_mem_nhdsGT (by positivity)
  refine tendsto_integral_filter_of_dominated_convergence (fun y => 1 * (D * G (4 * t) (x - y)))
    ?_ ?_ ?_ ?_
  · filter_upwards [ev] with s hs
    exact aesm_conv (continuous_G (by linarith [hs.2])) (o.bdd_q s).meas x
  · filter_upwards [ev] with s hs
    refine Eventually.of_forall fun y => ?_
    have hts : 0 < t - s := by linarith [hs.2]
    rw [norm_smul, Real.norm_of_nonneg (G_nonneg hts _)]
    exact mul_le_mul (o.abs_q_le s y) (G_shift_le ht (by linarith [hs.2]) (by linarith [hs.1])
      (by simp)) (G_nonneg hts _) zero_le_one
  · exact ((integrable_G_sub (by positivity) x).const_mul D).const_mul _
  · have hnull : ∀ᵐ y : EE n, y ∉ frontier Ω := measure_eq_zero_iff_ae_notMem.1 o.volume_frontier
    filter_upwards [hnull] with y hy
    have h1 : Tendsto (fun s => G (t - s) (x - y)) (𝓝[>] 0) (𝓝 (G t (x - y))) := by
      have h2 : ContinuousAt (fun s : ℝ => G (t - s) (x - y)) 0 := by
        have h3 : ContinuousAt (fun s => G s (x - y)) (t - 0) := by
          rw [sub_zero]; exact (hasDerivAt_G_time ht (x - y)).continuousAt
        exact ContinuousAt.comp (f := fun s : ℝ => t - s) h3 (by fun_prop)
      have h4 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h4
    refine Tendsto.smul ?_ h1
    have hinv : Tendsto (fun s : ℝ => (√s)⁻¹) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [Real.sqrt_zero] at this
      · filter_upwards [self_mem_nhdsWithin] with s hs using sqrt_pos.2 hs
    by_cases hyO : y ∈ Ω
    · rw [o.one_mem hyO]
      exact tendsto_Gc_atTop.comp (hinv.atTop_mul_const (o.del_pos hyO))
    · have hyK : y ∉ closure Ω := fun h => hy ⟨h, by rwa [o.dom.isOpen.interior_eq]⟩
      rw [o.one_not_mem hyO]
      exact tendsto_Gc_atBot.comp (hinv.atTop_mul_const_of_neg (o.del_neg hyK))

private lemma tendsto_psi_t {t : ℝ} (ht : 0 < t) (x : EE n) :
    Tendsto (fun s => H0 (t - s) (o.q s) x) (𝓝[<] t) (𝓝 (o.q t x)) := by
  obtain ⟨C, hC, hE⟩ := o.exists_Es_bound
  have ev : ∀ᶠ s : ℝ in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT ht
  have h1 : Tendsto (fun s => o.q s x) (𝓝[<] t) (𝓝 (o.q t x)) :=
    (o.hasDerivAt_q_time ht x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s => H0 (t - s) (o.q s) x - o.q s x) (𝓝[<] t) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => C / √s * (cG n * (2 * √(t - s)))) ?_ ?_
    · filter_upwards [ev] with s hs
      refine H0_sub_le (by linarith [hs.2]) (o.bdd_q s) (by positivity) ?_ x
      exact fun x y => sub_le_of_deriv (o.hasFDerivAt_q s) (hE s hs.1).2.2 x y
    · have h3 : ContinuousAt (fun s => C / √s * (cG n * (2 * √(t - s)))) t := by
        refine ContinuousAt.mul (ContinuousAt.div continuousAt_const
          Real.continuous_sqrt.continuousAt (sqrt_pos.2 ht).ne') ?_
        fun_prop
      have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
      simpa using h4
  have h3 := h2.add h1
  simpa using h3

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

section time

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma time_eq {t : ℝ} (ht : 0 ≤ t) (f : ℝ → F) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in Ioo 0 t, f s := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

/-- differentiation of a singular time convolution -/
private lemma hasFDerivAt_time {U : Set (EE n)} (hU : IsOpen U) {t a b C a' b' C' : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (ha' : 0 ≤ a') (ha1' : a' < 1) (hb' : 0 ≤ b') (hb1' : b' < 1)
    {K : ℝ → EE n → F} {K' : ℝ → EE n → EE n →L[ℝ] F}
    (hd : ∀ s ∈ Ioo 0 t, ∀ x ∈ U, HasFDerivAt (K s) (K' s x) x)
    (hc : ∀ x ∈ U, ContinuousOn (fun s => K s x) (Ioo 0 t))
    (hc' : ∀ x ∈ U, ContinuousOn (fun s => K' s x) (Ioo 0 t))
    (hB : ∀ s ∈ Ioo 0 t, ∀ x ∈ U, ‖K s x‖ ≤ C * ((t - s) ^ (-a) * s ^ (-b)))
    (hB' : ∀ s ∈ Ioo 0 t, ∀ x ∈ U, ‖K' s x‖ ≤ C' * ((t - s) ^ (-a') * s ^ (-b')))
    {x₀ : EE n} (hx : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ s in (0 : ℝ)..t, K s x) (∫ s in (0 : ℝ)..t, K' s x₀) x₀ := by
  simp only [time_eq ht.le]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioo 0 t))
    (F := fun x s => K s x) (F' := fun x s => K' s x)
    (bound := fun s => C' * ((t - s) ^ (-a') * s ^ (-b'))) (hU.mem_nhds hx) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hx] with x hx
      using (hc x hx).aestronglyMeasurable measurableSet_Ioo
  · have h1 := intervalIntegrable_of_le ha ha1 hb hb1 ht (hc x₀ hx) fun s hs => hB s hs x₀ hx
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at h1
  · exact (hc' x₀ hx).aestronglyMeasurable measurableSet_Ioo
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs x hx => hB' s hs x hx
  · have h1 := (intervalIntegrable_time ha' ha1' hb' hb1' ht).const_mul C'
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at h1
  · exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs x hx => hd s hs x hx

private lemma continuousOn_JH_slice {g : ℝ → EE n → ℝ} {M : ℝ → ℝ} {t : ℝ}
    (hM : ContinuousOn M (Ioo 0 t)) (hg : ∀ s ∈ Ioo 0 t, Bdd (g s) (M s))
    (hgc : ∀ y, ContinuousOn (fun s => g s y) (Ioo 0 t)) (x : EE n) :
    ContinuousOn (fun s => JH (t - s) (g s) x) (Ioo 0 t) :=
  (continuousOn_JH_param hM hg hgc).comp (f := fun s => ((t - s, s), x)) (by fun_prop)
    fun _ hs => ⟨⟨sub_pos.2 hs.2, hs⟩, mem_univ _⟩

private lemma continuousOn_wA : ContinuousOn wA (Ioi 0) := by
  unfold wA
  exact continuousOn_const.add (continuousOn_const.div Real.continuous_sqrt.continuousOn
    fun t ht => (sqrt_pos.2 ht).ne')

private lemma wA_nonneg (t : ℝ) : 0 ≤ wA t := by unfold wA; positivity

end time

namespace Geo

variable {n : ℕ} {Ω : Set (EE n)} (o : Geo Ω)

private lemma exists_err_bound (T : ℝ) (hT : 0 < T) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t,
    ∀ x,
    ‖H0 (t - s) (o.Es s) x‖ ≤ A * ((t - s) ^ (-0 : ℝ) * s ^ (-(1 / 2) : ℝ)) ∧
    ‖H1 (t - s) (o.Es s) x‖ ≤ A * ((t - s) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)) ∧
    ‖H2 (t - s) (o.Es s) x‖ ≤ A * ((t - s) ^ (-(3 / 4) : ℝ) * s ^ (-(3 / 4) : ℝ)) := by
  obtain ⟨C, hC, hE⟩ := o.exists_Es_bound
  have hc := one_le_cG (n := n)
  have hT2 : 0 ≤ T ^ (1 / 2 : ℝ) := by positivity
  set D := 2 * (1 + T + T ^ (1 / 2 : ℝ)) with hD
  have hD1 : 1 ≤ D := by linarith
  have hcD : 0 ≤ C * D := by positivity
  refine ⟨33 * cG n * (C * D), by positivity, fun t ht s hs x => ?_⟩
  have hs0 : 0 < s := hs.1
  have hτ : 0 < t - s := sub_pos.2 hs.2
  have hsT : s ≤ T := hs.2.le.trans ht.2
  obtain ⟨e1, e2, -⟩ := hE s hs0
  have B : Bdd (o.Es s) (C * wA s) := ⟨(o.continuous_Es s).aestronglyMeasurable, e1⟩
  have ps : 0 < s ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos hs0 _
  have ps1 : 0 < s ^ (-1 : ℝ) := rpow_pos_of_pos hs0 _
  have pt : 0 < (t - s) ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos hτ _
  have pt1 : 0 < (t - s) ^ (-1 : ℝ) := rpow_pos_of_pos hτ _
  have wa : C * wA s ≤ C * D * s ^ (-(1 / 2) : ℝ) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((wA_le hs0 hsT).trans ?_) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) ps.le
  have wb : C * wB s ≤ C * D * s ^ (-1 : ℝ) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((wB_le hs0 hsT).trans ?_) (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) ps1.le
  have r2 := one_div_sqrt hτ
  have r1 := one_div_self hτ
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_zero, Real.rpow_zero, one_mul]
    refine (abs_H0_le hτ B x).trans (wa.trans (mul_le_mul_of_nonneg_right ?_ ps.le))
    nlinarith
  · refine (norm_H1_le hτ B x).trans ?_
    calc cG n / √(t - s) * (C * wA s) = cG n * (t - s) ^ (-(1 / 2) : ℝ) * (C * wA s) := by
          rw [← r2]; ring
      _ ≤ cG n * (t - s) ^ (-(1 / 2) : ℝ) * (C * D * s ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left wa (by positivity)
      _ = 1 * cG n * (C * D) * ((t - s) ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ _ := by gcongr; norm_num
  · refine le_mean hτ hs0 (by positivity) ?_ ?_
    · refine (norm_H2_le hτ B x).trans ?_
      calc 3 * cG n / (t - s) * (C * wA s) = 3 * cG n * (t - s) ^ (-1 : ℝ) * (C * wA s) := by
            rw [← r1]; ring
        _ ≤ 3 * cG n * (t - s) ^ (-1 : ℝ) * (C * D * s ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left wa (by positivity)
        _ = 3 * cG n * (C * D) * ((t - s) ^ (-1 : ℝ) * s ^ (-(1 / 2) : ℝ)) := by ring
        _ ≤ _ := by gcongr; norm_num
    · have hwB : 0 ≤ C * wB s := by unfold wB; positivity
      refine (norm_H2_le_lip hτ B hwB e2 x).trans ?_
      calc 33 * cG n / √(t - s) * (C * wB s)
          = 33 * cG n * (t - s) ^ (-(1 / 2) : ℝ) * (C * wB s) := by rw [← r2]; ring
        _ ≤ 33 * cG n * (t - s) ^ (-(1 / 2) : ℝ) * (C * D * s ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left wb (by positivity)
        _ = _ := by ring

private lemma continuousOn_JH_Es (t : ℝ) (x : EE n) :
    ContinuousOn (fun s => JH (t - s) (o.Es s) x) (Ioo 0 t) := by
  obtain ⟨C, hC, hE⟩ := o.exists_Es_bound
  exact continuousOn_JH_slice (M := fun s => C * wA s)
    (continuousOn_const.mul (continuousOn_wA.mono fun s hs => hs.1))
    (fun s hs => ⟨(o.continuous_Es s).aestronglyMeasurable, (hE s hs.1).1⟩)
    (fun y => (o.continuousOn_Es_time y).mono fun s hs => hs.1) x

/-- the heat potential of the domain is the profile up to a small error -/
private lemma exists_one_bound (T : ℝ) (hT : 0 < T) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T, ∀ x,
    ‖o.q t x - H0 t o.one x‖ ≤ A * t ^ (1 / 2 : ℝ) ∧
    ‖o.q1 t x - H1 t o.one x‖ ≤ A * t ^ (0 : ℝ) ∧
    ‖o.q2 t x - H2 t o.one x‖ ≤ A * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨A, hA, hb⟩ := o.exists_err_bound T hT
  have i1 := Ib_nonneg 0 (1 / 2)
  have i2 := Ib_nonneg (1 / 2) (1 / 2)
  have i3 := Ib_nonneg (3 / 4) (3 / 4)
  refine ⟨A * (Ib 0 (1 / 2) + Ib (1 / 2) (1 / 2) + Ib (3 / 4) (3 / 4)), by positivity,
    fun t ht x => ?_⟩
  have ht0 : 0 < t := ht.1
  have Bs : ∀ s ∈ Ioo 0 t, ∃ M, Bdd (o.Es s) M := fun s hs => by
    obtain ⟨C, hC, hE⟩ := o.exists_Es_bound
    exact ⟨_, (o.continuous_Es s).aestronglyMeasurable, (hE s hs.1).1⟩
  have c0 : ∀ x, ContinuousOn (fun s => H0 (t - s) (o.Es s) x) (Ioo 0 t) := fun x =>
    (o.continuousOn_JH_Es t x).fst
  have c1 : ∀ x, ContinuousOn (fun s => H1 (t - s) (o.Es s) x) (Ioo 0 t) := fun x =>
    (o.continuousOn_JH_Es t x).snd.fst
  have c2 : ∀ x, ContinuousOn (fun s => H2 (t - s) (o.Es s) x) (Ioo 0 t) := fun x =>
    (o.continuousOn_JH_Es t x).snd.snd
  have d0 : ∀ x, o.q t x - H0 t o.one x = ∫ s in (0 : ℝ)..t, H0 (t - s) (o.Es s) x := by
    intro x
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht0
      (fun s hs => o.hasDerivAt_psi hs.1 hs.2 x) ?_ (o.tendsto_psi_zero ht0 x)
      (o.tendsto_psi_t ht0 x)).symm
    exact intervalIntegrable_of_le (a := 0) (b := 1 / 2) le_rfl one_pos (by norm_num)
      (by norm_num) ht0 (c0 x) fun s hs => (hb t ht s hs x).1
  have d1 : ∀ x, o.q1 t x - H1 t o.one x = ∫ s in (0 : ℝ)..t, H1 (t - s) (o.Es s) x := by
    intro x
    have h1 := hasFDerivAt_time (K := fun s x => H0 (t - s) (o.Es s) x)
      (K' := fun s x => H1 (t - s) (o.Es s) x) isOpen_univ ht0 (a := 0) (b := 1 / 2) (a' := 1 / 2)
      (b' := 1 / 2) le_rfl one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun s hs x _ => by
        obtain ⟨M, hM⟩ := Bs s hs
        exact hasFDerivAt_H0 (sub_pos.2 hs.2) hM x)
      (fun x _ => c0 x) (fun x _ => c1 x) (fun s hs x _ => (hb t ht s hs x).1)
      (fun s hs x _ => (hb t ht s hs x).2.1) (mem_univ x)
    simp only [← d0] at h1
    exact ((o.hasFDerivAt_q t x).sub (hasFDerivAt_H0 ht0 o.bdd_one x)).unique h1
  have d2 : ∀ x, o.q2 t x - H2 t o.one x = ∫ s in (0 : ℝ)..t, H2 (t - s) (o.Es s) x := by
    intro x
    have h1 := hasFDerivAt_time (K := fun s x => H1 (t - s) (o.Es s) x)
      (K' := fun s x => H2 (t - s) (o.Es s) x) isOpen_univ ht0 (a := 1 / 2) (b := 1 / 2)
      (a' := 3 / 4) (b' := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun s hs x _ => by
        obtain ⟨M, hM⟩ := Bs s hs
        exact hasFDerivAt_H1 (sub_pos.2 hs.2) hM x)
      (fun x _ => c1 x) (fun x _ => c2 x) (fun s hs x _ => (hb t ht s hs x).2.1)
      (fun s hs x _ => (hb t ht s hs x).2.2) (mem_univ x)
    simp only [← d1] at h1
    exact ((o.hasFDerivAt_q1 t x).sub (hasFDerivAt_H1 ht0 o.bdd_one x)).unique h1
  have p0 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
  have p1 : 0 ≤ t ^ (0 : ℝ) := by positivity
  have p2 : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [d0]
    refine (norm_time_le (a := 0) (b := 1 / 2) le_rfl one_pos (by norm_num) (by norm_num) ht0
      fun s hs => (hb t ht s hs x).1).trans ?_
    rw [show (1 - 0 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) p0
  · rw [d1]
    refine (norm_time_le (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht0 fun s hs => (hb t ht s hs x).2.1).trans ?_
    rw [show (1 - 1 / 2 - 1 / 2 : ℝ) = 0 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) p1
  · rw [d2]
    refine (norm_time_le (a := 3 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ht0 fun s hs => (hb t ht s hs x).2.2).trans ?_
    rw [show (1 - 3 / 4 - 3 / 4 : ℝ) = -(1 / 2) by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) p2

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

namespace Geo

variable {n : ℕ} {Ω : Set (EE n)} (o : Geo Ω)

private lemma chi_eventually_one {x : EE n} (hK : x ∈ closure Ω) (hx : signedDist Ω x < o.r) :
    o.chi =ᶠ[𝓝 x] fun _ => 1 := by
  have h0 := o.dom.mem_closure_iff.1 hK
  filter_upwards [(isOpen_tube (Ω := Ω) o.r).mem_nhds (by rwa [mem_ofPred, abs_of_nonneg h0])]
    with y hy using cut_eq_one o.r_pos (le_of_lt hy)

private lemma sym_q (t : ℝ) : o.sym (o.q t) = fun y => 1 + (1 - o.chi y) * (o.q t y - 1) := by
  refine funext fun y => ?_
  by_cases h : o.chi y = 0
  · simp [sym, h]
  · have h1 : o.q t (o.rho y) = 1 - o.q t y := by
      rw [q, sg, o.del_rho h, mul_neg, Gc_neg]; rfl
    rw [sym, h1]; ring

private lemma far_bound {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A) (h1 : ∀ x, ‖o.d1 x‖ ≤ A)
    (h2 : ∀ x, ‖o.d2 x‖ ≤ A) {x : EE n} (hx : o.r ≤ o.del x) :
    |o.q t x - 1| ≤ 200 / o.r * √t ∧ ‖o.q1 t x‖ ≤ 200 / o.r * A ∧
      ‖o.q2 t x‖ ≤ 200 / o.r * A + 100 / o.r ^ 2 * A ^ 2 := by
  have hr := o.r_pos
  have hs : 0 < √t := sqrt_pos.2 ht
  have hd : 0 < o.del x := hr.trans_le hx
  set i := (√t)⁻¹ with hi
  have hi0 : 0 < i := by positivity
  set σ := o.sg t x with hσ
  have hσe : σ = i * o.del x := rfl
  have hσ0 : 0 < σ := by rw [hσe]; positivity
  have hir : i ≤ σ / o.r := by
    rw [le_div_iff₀ hr, hσe]; exact mul_le_mul_of_nonneg_left hx hi0.le
  obtain ⟨-, m1, -, m3, -⟩ := gd_moments σ
  rw [abs_of_pos hσ0] at m1 m3
  have hg := (gd_pos σ).le
  have k1 : gd σ * i ≤ 200 / o.r := by
    calc gd σ * i ≤ gd σ * (σ / o.r) := mul_le_mul_of_nonneg_left hir hg
      _ = σ * gd σ / o.r := by ring
      _ ≤ 200 / o.r := by gcongr
  have k2 : σ / 2 * gd σ * i * i ≤ 100 / o.r ^ 2 := by
    calc σ / 2 * gd σ * i * i ≤ σ / 2 * gd σ * (σ / o.r) * (σ / o.r) := by gcongr
      _ = σ ^ 3 * gd σ / (2 * o.r ^ 2) := by field_simp
      _ ≤ 200 / (2 * o.r ^ 2) := by gcongr
      _ = _ := by field_simp; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h3 : |o.q t x - 1| = 1 - Gc σ := by
      have h5 : 0 ≤ 1 - Gc σ := sub_nonneg.2 (Gc_le_one _)
      rw [abs_sub_comm]
      exact abs_of_nonneg h5
    rw [h3]
    refine (one_sub_Gc_le hσ0).trans ?_
    have h4 : o.r * i ≤ σ := by rw [hσe, mul_comm]; exact mul_le_mul_of_nonneg_left hx hi0.le
    calc 200 / σ ≤ 200 / (o.r * i) := by gcongr
      _ = _ := by rw [hi]; field_simp
  · rw [q1, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul k1 (h1 x) (norm_nonneg _) (by positivity)
  · rw [q2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul k1 (h2 x) (norm_nonneg _) (by positivity)
    · rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
      have h5 : |-(σ / 2) * gd σ * i * i| = σ / 2 * gd σ * i * i := by
        rw [neg_mul, neg_mul, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      change |-(σ / 2) * gd σ * i * i| * _ ≤ _
      rw [h5, sq A]
      exact mul_le_mul k2 (mul_le_mul (h1 x) (h1 x) (norm_nonneg _) hA) (by positivity)
        (by positivity)

/-- the symmetrised profile is almost constant -/
private lemma exists_sym_bound (T : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
    |o.sym (o.q t) x - 1| ≤ A * √t ∧
    ‖o.q1 t x + o.M1 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x))‖ ≤ A ∧
    ‖o.q2 t x + o.M2 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x))‖ ≤ A := by
  have hr := o.r_pos
  obtain ⟨A, hA, -, -, -, -, b1, b2, -⟩ := o.exists_defect_const
  have K1 : HasCompactSupport (fderiv ℝ o.chi) :=
      o.compact_of_tube (F := EE n →L[ℝ] ℝ) fun x hx => by
      rw [(o.chi_eventually_zero (by linarith)).fderiv_eq]; simp
  obtain ⟨C1, hC1⟩ := K1.exists_bound_of_continuous o.dchi_smooth.continuous
  have K2 : HasCompactSupport (fderiv ℝ (fderiv ℝ o.chi)) :=
      o.compact_of_tube (F := EE n →L[ℝ] EE n →L[ℝ] ℝ) fun x hx => by
      have h := Filter.EventuallyEq.fderiv (𝕜 := ℝ) (o.chi_eventually_zero (x := x) (by linarith))
      rw [h.fderiv_eq]; simp
  obtain ⟨C2, hC2⟩ := K2.exists_bound_of_continuous o.d2chi_smooth.continuous
  have hC1' := (norm_nonneg _).trans (hC1 0)
  have hC2' := (norm_nonneg _).trans (hC2 0)
  set B := 200 / o.r * A + 100 / o.r ^ 2 * A ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have hB1 : 200 / o.r * A ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨200 / o.r + (B + C1) + (B + C1 * B + (C2 + B * C1)), by positivity,
    fun t ht x hK => ?_⟩
  have ht0 : 0 < t := ht.1
  set S1 := fun x => o.q1 t x + o.M1 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x))
  have s1 : ∀ y, HasFDerivAt (o.sym (o.q t)) (S1 y) y := o.hasFDerivAt_sym (o.hasFDerivAt_q t)
  have s2 : HasFDerivAt S1 (o.q2 t x + o.M2 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x))) x :=
    o.hasFDerivAt_sym1 (o.hasFDerivAt_q t) (o.hasFDerivAt_q1 t) x
  have hchi1 : |1 - o.chi x| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [o.chi_le_one x])]; linarith [o.chi_nonneg x]
  by_cases hx : signedDist Ω x < o.r
  · have e1 := o.chi_eventually_one hK hx
    have e2 : o.sym (o.q t) =ᶠ[𝓝 x] fun _ => 1 := by
      rw [sym_q]
      filter_upwards [e1] with y hy
      rw [hy]; ring
    have e3 : S1 =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [e2.eventuallyEq_nhds] with y hy
      exact (s1 y).unique ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hy)
    have e4 := s2.unique ((hasFDerivAt_const (0 : EE n →L[ℝ] ℝ) x).congr_of_eventuallyEq e3)
    have e5 : o.q1 t x + o.M1 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x)) = 0 := e3.eq_of_nhds
    rw [e4, e5, e2.eq_of_nhds, sub_self, abs_zero, norm_zero, norm_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  · have hd : o.r ≤ o.del x := le_odd hr (not_lt.1 hx)
    obtain ⟨f0, f1, f2⟩ := o.far_bound ht0 (by linarith) b1 b2 hd
    have f0' : |o.q t x - 1| ≤ 1 := by
      have h3 : 0 ≤ o.q t x := Gc_nonneg _
      have h4 : o.q t x ≤ 1 := Gc_le_one _
      rw [abs_le]; constructor <;> linarith
    have n1 : ∀ y, HasFDerivAt (o.sym (o.q t))
        ((1 - o.chi y) • o.q1 t y + (o.q t y - 1) • (-(fderiv ℝ o.chi y))) y := fun y => by
      rw [sym_q]
      exact (((o.hasFDerivAt_chi y).const_sub 1).mul ((o.hasFDerivAt_q t y).sub_const
        1)).const_add 1
    have n1' : S1 = fun y => (1 - o.chi y) • o.q1 t y + (o.q t y - 1) • (-(fderiv ℝ o.chi y)) :=
      funext fun y => (s1 y).unique (n1 y)
    have n2 : HasFDerivAt S1 (((1 - o.chi x) • o.q2 t x
        + (-(fderiv ℝ o.chi x)).smulRight (o.q1 t x)) + ((o.q t x - 1) •
          (-(fderiv ℝ (fderiv ℝ o.chi) x)) + (o.q1 t x).smulRight (-(fderiv ℝ o.chi x)))) x := by
      rw [n1']
      exact (((o.hasFDerivAt_chi x).const_sub 1).smul (o.hasFDerivAt_q1 t x)).add
        (((o.hasFDerivAt_q t x).sub_const 1).smul (o.hasFDerivAt_dchi x).neg)
    have e5 : o.q1 t x + o.M1 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x)) = _ := congrFun n1' x
    refine ⟨?_, ?_, ?_⟩
    · rw [sym_q]
      have h3 : 1 + (1 - o.chi x) * (o.q t x - 1) - 1 = (1 - o.chi x) * (o.q t x - 1) := by ring
      rw [h3, abs_mul]
      have h4 := mul_le_mul hchi1 f0 (abs_nonneg _) zero_le_one
      refine h4.trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC1' hB0, mul_nonneg hB0 hC1'])
        (sqrt_nonneg _)
    · rw [e5]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      have h3 := mul_le_mul hchi1 (f1.trans hB1) (norm_nonneg _) zero_le_one
      have h4 := mul_le_mul f0' (hC1 x) (norm_nonneg _) zero_le_one
      have : 0 ≤ 200 / o.r := by positivity
      linarith [mul_nonneg hC1' hB0, mul_nonneg hB0 hC1']
    · rw [s2.unique n2]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
        ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_smulRight_apply,
        norm_neg]
      have h3 := mul_le_mul hchi1 f2 (norm_nonneg _) zero_le_one
      have h4 := mul_le_mul f0' (hC2 x) (norm_nonneg _) zero_le_one
      have h5 := mul_le_mul (hC1 x) (f1.trans hB1) (norm_nonneg _) hC1'
      have h6 := mul_le_mul (f1.trans hB1) (hC1 x) (norm_nonneg _) hB0
      have : 0 ≤ 200 / o.r := by positivity
      linarith

/-- the parametrix applied to the indicator of the domain -/
private lemma exists_unit_bound (T : ℝ) (hT : 0 < T) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T,
    ∀ x ∈ closure Ω,
    |o.P0 t o.one x - 1| ≤ A * t ^ (1 / 2 : ℝ) ∧ ‖o.P1 t o.one x‖ ≤ A ∧
    ‖o.P2 t o.one x‖ ≤ A * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨A, hA, h1⟩ := o.exists_one_bound T hT
  obtain ⟨B, hB, h2⟩ := o.exists_sym_bound T
  obtain ⟨C, hC, c1, c2, -⟩ := o.exists_coef_bound
  set D := T ^ (1 / 2 : ℝ) with hD
  have hD0 : 0 < D := rpow_pos_of_pos hT _
  refine ⟨B + 2 * A + (B + (A + C * (A * D + A))) + (B * D + (A + C * (A * T + A * D + A))),
    by positivity, fun t ht x hK => ?_⟩
  have ht0 : 0 < t := ht.1
  have r0 : t ^ (0 : ℝ) = 1 := Real.rpow_zero _
  have rp : 0 < t ^ (-(1 / 2) : ℝ) := rpow_pos_of_pos ht0 _
  have rh : 0 < t ^ (1 / 2 : ℝ) := rpow_pos_of_pos ht0 _
  have r1 : 1 ≤ D * t ^ (-(1 / 2) : ℝ) := by
    have := rpow_le_of_le ht0 ht.2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [neg_zero, Real.rpow_zero, sub_zero] at this
  have r2 : t ^ (1 / 2 : ℝ) ≤ T * t ^ (-(1 / 2) : ℝ) := by
    have := rpow_le_of_le ht0 ht.2 (show (-(1 / 2) : ℝ) ≤ 1 / 2 by norm_num)
    rwa [neg_neg, show (1 / 2 - -(1 / 2) : ℝ) = 1 by norm_num, Real.rpow_one] at this
  have r3 : t ^ (1 / 2 : ℝ) ≤ D := Real.rpow_le_rpow ht0.le ht.2 (by norm_num)
  obtain ⟨a0, a1, a2⟩ := h1 t ht x
  obtain ⟨b0, b1, b2⟩ := h1 t ht (o.rho x)
  obtain ⟨s0, s1, s2⟩ := h2 t ht x hK
  rw [Real.sqrt_eq_rpow] at s0
  rw [r0, mul_one] at a1 b1
  set J : Jet n := jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x) - JH t o.one (o.rho x) with hJ
  have j1 : |J.1| ≤ A * t ^ (1 / 2 : ℝ) := b0
  have j2 : ‖J.2.1‖ ≤ A := b1
  have j3 : ‖J.2.2‖ ≤ A * t ^ (-(1 / 2) : ℝ) := b2
  have q1' : 0 ≤ A * D := by positivity
  have q2' : 0 ≤ C * (A * D + A) := by positivity
  have q3' : 0 ≤ C * (A * T + A * D + A) := by positivity
  have q4' : 0 ≤ B * D := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : o.P0 t o.one x - 1 = (o.sym (o.q t) x - 1) - (o.q t x - H0 t o.one x)
        - o.chi x * (o.q t (o.rho x) - H0 t o.one (o.rho x)) := by
      rw [P0, sym]; ring
    rw [e]
    have h3 : |o.chi x * (o.q t (o.rho x) - H0 t o.one (o.rho x))| ≤ A * t ^ (1 / 2 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (o.chi_nonneg x)]
      have := mul_le_mul (o.chi_le_one x) b0 (norm_nonneg _) zero_le_one
      rwa [one_mul] at this
    calc _ ≤ B * t ^ (1 / 2 : ℝ) + A * t ^ (1 / 2 : ℝ) + A * t ^ (1 / 2 : ℝ) :=
          (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add s0 a0)) h3)
      _ = (B + 2 * A) * t ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) rh.le
  · have e : o.P1 t o.one x = (o.q1 t x + o.M1 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x)))
        - (o.q1 t x - H1 t o.one x) - o.M1 x J := by
      rw [P1, hJ, map_sub]; abel
    rw [e]
    have h3 : ‖o.M1 x J‖ ≤ C * (A * D + A) := (c1 x J).trans <|
      mul_le_mul_of_nonneg_left (add_le_add (j1.trans (mul_le_mul_of_nonneg_left r3 hA)) j2)
        (by linarith)
    calc _ ≤ B + A + C * (A * D + A) :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add s1 a1)) h3)
      _ ≤ _ := by linarith
  · have e : o.P2 t o.one x = (o.q2 t x + o.M2 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x)))
        - (o.q2 t x - H2 t o.one x) - o.M2 x J := by
      rw [P2, hJ, map_sub]; abel
    rw [e]
    have h4 : ‖J‖ ≤ (A * T + A * D + A) * t ^ (-(1 / 2) : ℝ) := by
      refine prod3_norm_le ?_ ?_ ?_
      · refine j1.trans ((mul_le_mul_of_nonneg_left r2 hA).trans ?_)
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) rp.le
      · refine j2.trans ?_
        calc A = A * 1 := (mul_one A).symm
          _ ≤ A * (D * t ^ (-(1 / 2) : ℝ)) := mul_le_mul_of_nonneg_left r1 hA
          _ = A * D * t ^ (-(1 / 2) : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hT.le]) rp.le
      · exact j3.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA hT.le]) rp.le)
    have h3 : ‖o.M2 x J‖ ≤ C * ((A * T + A * D + A) * t ^ (-(1 / 2) : ℝ)) :=
      (c2 x J).trans (mul_le_mul_of_nonneg_left h4 (by linarith))
    have s2' : ‖o.q2 t x + o.M2 x (jet (o.q t) (o.q1 t) (o.q2 t) (o.rho x))‖
        ≤ B * D * t ^ (-(1 / 2) : ℝ) := s2.trans (by nlinarith)
    calc _ ≤ B * D * t ^ (-(1 / 2) : ℝ) + A * t ^ (-(1 / 2) : ℝ)
          + C * ((A * T + A * D + A) * t ^ (-(1 / 2) : ℝ)) :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add s2' a2)) h3)
      _ = (B * D + A + C * (A * T + A * D + A)) * t ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) rp.le

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- integration of a Gaussian kernel against Hölder data -/
private lemma holder_int {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : EE n → F}
    {g : EE n → ℝ} {t β W L : ℝ} (ht : 0 < t) (hβ : 0 < β) (hβ1 : β ≤ 1) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (x : EE n) (hk : ∀ y ∈ Ω, ‖k y‖ ≤ W * G (18 * t) (x - y))
    (hg : ∀ y ∈ Ω, |g y| ≤ L * ‖x - y‖ ^ β) (h0 : ∀ y ∉ Ω, g y = 0) :
    ‖∫ y, g y • k y‖ ≤ 9 * cG n * W * L * t ^ (β / 2) := by
  have h36 : 0 < 2 * (18 * t) := by positivity
  have hc := cG_pos (n := n)
  have h1 : ∀ y, ‖g y • k y‖
      ≤ L * W * (cG n * (2 * √(18 * t)) ^ β) * G (2 * (18 * t)) (x - y) := by
    intro y
    by_cases hy : y ∈ Ω
    · rw [norm_smul, Real.norm_eq_abs]
      calc |g y| * ‖k y‖ ≤ (L * ‖x - y‖ ^ β) * (W * G (18 * t) (x - y)) :=
            mul_le_mul (hg y hy) (hk y hy) (norm_nonneg _) (by positivity)
        _ = L * W * (‖x - y‖ ^ β * G (18 * t) (x - y)) := by ring
        _ ≤ L * W * (cG n * (2 * √(18 * t)) ^ β * G (2 * (18 * t)) (x - y)) :=
            mul_le_mul_of_nonneg_left (rpow_mul_G_le (by positivity) hβ hβ1 _) (by positivity)
        _ = _ := by ring
    · rw [h0 y hy, zero_smul, norm_zero]
      exact mul_nonneg (by positivity) (G_nonneg h36 _)
  have h2 := norm_integral_le_of_norm_le ((integrable_G_sub h36 x).const_mul _)
    (Eventually.of_forall h1)
  rw [integral_const_mul, integral_G_sub h36, mul_one] at h2
  have h3 : (2 * √(18 * t)) ^ β ≤ 9 * t ^ (β / 2) := by
    have e : √(18 * t) = √18 * √t := Real.sqrt_mul (by norm_num) t
    rw [e, ← mul_assoc, Real.mul_rpow (by positivity) (sqrt_nonneg _)]
    have e2 : √t ^ β = t ^ (β / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring
    rw [e2]
    have h4 : 2 * √18 ≤ 9 := by
      have : √18 ≤ 9 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 * √18) ^ β ≤ 9 ^ β := Real.rpow_le_rpow (by positivity) h4 hβ.le
      _ ≤ 9 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1
      _ = 9 := Real.rpow_one _
  refine h2.trans ?_
  calc L * W * (cG n * (2 * √(18 * t)) ^ β) ≤ L * W * (cG n * (9 * t ^ (β / 2))) := by gcongr
    _ = _ := by ring

namespace Geo

variable (o : Geo Ω)

/-- the parametrix on Hölder data -/
private lemma exists_holder_bound (T : ℝ) (hT : 0 < T) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (g : EE n → ℝ) (M L : ℝ), Bdd (Ω.indicator g) M → 0 ≤ L →
      ∀ x ∈ closure Ω, |g x| ≤ M → (∀ y ∈ Ω, |g y - g x| ≤ L * ‖x - y‖ ^ β) → ∀ t ∈ Ioc 0 T,
      |o.P0 t (Ω.indicator g) x - g x| ≤ A * (L * t ^ (β / 2) + M * t ^ (1 / 2 : ℝ)) ∧
      ‖o.P1 t (Ω.indicator g) x‖ ≤ A * (L * t ^ (β / 2 - 1 / 2) + M) ∧
      ‖o.P2 t (Ω.indicator g) x‖ ≤ A * (L * t ^ (β / 2 - 1) + M * t ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨C, hC, hk⟩ := o.exists_kernel_bound
  obtain ⟨A1, hA1, hu⟩ := o.exists_unit_bound T hT
  have hc := cG_pos (n := n)
  set D := 2 * (1 + T + T ^ (1 / 2 : ℝ)) with hD
  have hT2 : 0 ≤ T ^ (1 / 2 : ℝ) := by positivity
  have hD1 : 1 ≤ D := by linarith
  refine ⟨9 * cG n * C * D + A1, by positivity, fun g M L hg hL x hK hx hH t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  obtain ⟨u0, u1, u2⟩ := hu t ht x hK
  obtain ⟨p0, p1, p2, -⟩ := o.P_sub_mul ht0 hg o.bdd_one (g x) x
  set gc : EE n → ℝ := fun y => Ω.indicator g y - g x * o.one y with hgc
  have hgB := hg.sub_mul o.bdd_one (g x)
  have g1 : ∀ y ∈ Ω, |gc y| ≤ L * ‖x - y‖ ^ β := fun y hy => by
    simp only [hgc, indicator_of_mem hy, o.one_mem hy, mul_one]; exact hH y hy
  have g2 : ∀ y ∉ Ω, gc y = 0 := fun y hy => by
    simp only [hgc, indicator_of_notMem hy, o.one_not_mem hy, mul_zero, sub_zero]
  have hM : 0 ≤ M := hg.nonneg
  have wa : wA t ≤ D * t ^ (-(1 / 2) : ℝ) :=
    (wA_le ht0 ht.2).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have wb : wB t ≤ D * t ^ (-1 : ℝ) :=
    (wB_le ht0 ht.2).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hwA := wA_nonneg t
  have hwB : 0 ≤ wB t := by unfold wB; positivity
  have b0 := holder_int (k := fun y => o.k0 t x y) ht0 hβ hβ1 (by linarith : 0 ≤ C) hL x
    (fun y hy => (hk x hK y hy t ht0).1) g1 g2
  have b1 := holder_int (k := fun y => o.k1 t x y) ht0 hβ hβ1 (by positivity : 0 ≤ C * wA t) hL x
    (fun y hy => (hk x hK y hy t ht0).2.1) g1 g2
  have b2 := holder_int (k := fun y => o.k2 t x y) ht0 hβ hβ1 (by positivity : 0 ≤ C * wB t) hL x
    (fun y hy => (hk x hK y hy t ht0).2.2.1) g1 g2
  rw [← o.P0_eq ht0 hgB, p0, Real.norm_eq_abs] at b0
  rw [← o.P1_eq ht0 hgB, p1] at b1
  rw [← o.P2_eq ht0 hgB, p2] at b2
  have hE : 0 ≤ 9 * cG n * C := by positivity
  have hED : 9 * cG n * C ≤ 9 * cG n * C * D := le_mul_of_one_le_right hE hD1
  have r0 : 0 ≤ t ^ (β / 2) := by positivity
  have r1 : t ^ (-(1 / 2) : ℝ) * t ^ (β / 2) = t ^ (β / 2 - 1 / 2) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  have r2 : t ^ (-1 : ℝ) * t ^ (β / 2) = t ^ (β / 2 - 1) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  have r3 : 0 ≤ t ^ (β / 2 - 1 / 2) := by positivity
  have r4 : 0 ≤ t ^ (β / 2 - 1) := by positivity
  have r5 : 0 ≤ t ^ (1 / 2 : ℝ) := by positivity
  have r6 : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
  have hED0 : 0 ≤ 9 * cG n * C * D := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : o.P0 t (Ω.indicator g) x - g x = (o.P0 t (Ω.indicator g) x - g x * o.P0 t o.one x)
        + g x * (o.P0 t o.one x - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h3 := mul_le_mul hx u0 (abs_nonneg _) hM
    have h4 : 9 * cG n * C * L * t ^ (β / 2) ≤ 9 * cG n * C * D * (L * t ^ (β / 2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hED (by positivity)
    have h5 : 0 ≤ 9 * cG n * C * D * (M * t ^ (1 / 2 : ℝ)) := by positivity
    have h6 : 0 ≤ A1 * (L * t ^ (β / 2)) := by positivity
    calc _ ≤ _ := add_le_add (b0.trans h4) h3
      _ ≤ _ := by linarith
  · have e : o.P1 t (Ω.indicator g) x = (o.P1 t (Ω.indicator g) x - g x • o.P1 t o.one x)
        + g x • o.P1 t o.one x := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h3 := mul_le_mul hx u1 (norm_nonneg _) hM
    have h4 : 9 * cG n * (C * wA t) * L * t ^ (β / 2)
        ≤ 9 * cG n * C * D * (L * t ^ (β / 2 - 1 / 2)) := by
      calc _ = 9 * cG n * C * L * t ^ (β / 2) * wA t := by ring
        _ ≤ 9 * cG n * C * L * t ^ (β / 2) * (D * t ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left wa (by positivity)
        _ = 9 * cG n * C * D * (L * (t ^ (-(1 / 2) : ℝ) * t ^ (β / 2))) := by ring
        _ = _ := by rw [r1]
    have h5 : 0 ≤ 9 * cG n * C * D * M := by positivity
    have h6 : 0 ≤ A1 * (L * t ^ (β / 2 - 1 / 2)) := by positivity
    calc _ ≤ _ := add_le_add (b1.trans h4) h3
      _ ≤ _ := by linarith
  · have e : o.P2 t (Ω.indicator g) x = (o.P2 t (Ω.indicator g) x - g x • o.P2 t o.one x)
        + g x • o.P2 t o.one x := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h3 := mul_le_mul hx u2 (norm_nonneg _) hM
    have h4 : 9 * cG n * (C * wB t) * L * t ^ (β / 2)
        ≤ 9 * cG n * C * D * (L * t ^ (β / 2 - 1)) := by
      calc _ = 9 * cG n * C * L * t ^ (β / 2) * wB t := by ring
        _ ≤ 9 * cG n * C * L * t ^ (β / 2) * (D * t ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left wb (by positivity)
        _ = 9 * cG n * C * D * (L * (t ^ (-1 : ℝ) * t ^ (β / 2))) := by ring
        _ = _ := by rw [r2]
    have h5 : 0 ≤ 9 * cG n * C * D * (M * t ^ (-(1 / 2) : ℝ)) := by positivity
    have h6 : 0 ≤ A1 * (L * t ^ (β / 2 - 1)) := by positivity
    calc _ ≤ _ := add_le_add (b2.trans h4) h3
      _ ≤ _ := by linarith

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private noncomputable def dot (p q : EE n →L[ℝ] ℝ) : ℝ := ∑ i, p (ei i) * q (ei i)

private lemma sum_ei (v : EE n) : ∑ i, v i • (ei i : EE n) = v := by
  simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

private lemma dot_ip (v : EE n) (q : EE n →L[ℝ] ℝ) : dot (ip n v) q = q v := by
  have h1 : q v = ∑ i, v i * q (ei i) := by
    nth_rewrite 1 [← sum_ei v]
    rw [map_sum]; simp only [map_smul, smul_eq_mul]
  rw [h1, dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ip_apply, EuclideanSpace.inner_single_right]; simp

private lemma exists_ip (p : EE n →L[ℝ] ℝ) : ∃ v, ip n v = p :=
  ⟨(InnerProductSpace.toDual ℝ (EE n)).symm p, ContinuousLinearMap.ext fun w => by
    rw [ip_apply, InnerProductSpace.toDual_symm_apply]⟩

private lemma abs_dot_le (p q : EE n →L[ℝ] ℝ) : |dot p q| ≤ ‖p‖ * ‖q‖ := by
  obtain ⟨v, rfl⟩ := exists_ip p
  rw [dot_ip, norm_ip_apply, mul_comm, ← Real.norm_eq_abs]
  exact q.le_opNorm v

private lemma dot_comm (p q : EE n →L[ℝ] ℝ) : dot p q = dot q p :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma tr_smulRight (p q : EE n →L[ℝ] ℝ) : tr (p.smulRight q) = dot p q := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]

private lemma dot_smul_left (c : ℝ) (p q : EE n →L[ℝ] ℝ) : dot (c • p) q = c * dot p q := by
  simp only [dot, Finset.mul_sum, _root_.smul_apply, smul_eq_mul, mul_assoc]

private lemma dot_sub_right (p q r : EE n →L[ℝ] ℝ) : dot p (q - r) = dot p q - dot p r := by
  simp only [dot, _root_.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma dot_add_right (p q r : EE n →L[ℝ] ℝ) : dot p (q + r) = dot p q + dot p r := by
  simp only [dot, _root_.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_neg_right (p q : EE n →L[ℝ] ℝ) : dot p (-q) = -dot p q := by
  simp only [dot, _root_.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma continuous_dot : Continuous fun p :
    (EE n →L[ℝ] ℝ) × (EE n →L[ℝ] ℝ) => dot p.1 p.2 := by
  unfold dot
  refine continuous_finsetSum _ fun i _ => ?_
  exact (continuous_fst.clm_apply continuous_const).mul (continuous_snd.clm_apply continuous_const)

private lemma tr_smul (c : ℝ) (A : Bil n) : tr (c • A) = c * tr A := by
  rw [← trL_apply, map_smul, trL_apply, smul_eq_mul]

private lemma tr_sub (A B : Bil n) : tr (A - B) = tr A - tr B := by
  rw [← trL_apply, map_sub, trL_apply, trL_apply]

private lemma tr_add' (A B : Bil n) : tr (A + B) = tr A + tr B := by
  rw [← trL_apply, map_add, trL_apply, trL_apply]

namespace Geo

variable (o : Geo Ω)

include o in
/-- derivatives which extend continuously are derivatives up to the boundary -/
private lemma hasFDerivWithinAt_closure {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EE n → F} {f' : EE n → EE n →L[ℝ] F} (hf : ∀ x ∈ Ω, HasFDerivAt f (f' x) x)
    (cf : ContinuousOn f (closure Ω)) (cf' : ContinuousOn f' (closure Ω)) {x : EE n}
    (hx : x ∈ closure Ω) : HasFDerivWithinAt f (f' x) (closure Ω) x := by
  obtain ⟨r₂, hr₂, hq⟩ := o.quasiconvex
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (cf' x hx) (c / 10) (by positivity)
  have ev : ∀ᶠ y in 𝓝[closure Ω] x, y ∈ closure Ω ∧ dist y x < min r₂ (δ / 8) :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by positivity)))
  filter_upwards [ev] with y hy
  have h1 : ‖x - y‖ ≤ r₂ := by
    rw [← dist_eq_norm, dist_comm]; exact (hy.2.trans_le (min_le_left _ _)).le
  have h2 : 8 * ‖x - y‖ < δ := by
    have := hy.2.trans_le (min_le_right _ _)
    rw [dist_comm, dist_eq_norm] at this; linarith
  have h3 := hq F (fun z => f z - f' x z) (c / 10) (by positivity)
    (cf.sub (f' x).continuous.continuousOn) x hx y hy.1 h1 (by
      intro a b hab ha hb
      have h4 : ∀ z ∈ segment ℝ a b, HasFDerivWithinAt (fun z => f z - f' x z) (f' z - f' x)
          (segment ℝ a b) z := fun z hz =>
        ((hf z (hab hz)).sub (f' x).hasFDerivAt).hasFDerivWithinAt
      have h5 : ∀ z ∈ segment ℝ a b, ‖f' z - f' x‖ ≤ c / 10 := fun z hz => by
        have h6 : z ∈ Metric.closedBall x (8 * ‖x - y‖) :=
          (convex_closedBall x _).segment_subset (by rwa [mem_closedBall_iff_norm])
            (by rwa [mem_closedBall_iff_norm]) hz
        rw [← dist_eq_norm]
        exact (hδ' (subset_closure (hab hz)) ((Metric.mem_closedBall.1 h6).trans_lt h2)).le
      exact (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le h4 h5
        (right_mem_segment ℝ a b) (left_mem_segment ℝ a b))
  have h7 : f y - f x - f' x (y - x) = -((f x - f' x x) - (f y - f' x y)) := by
    rw [map_sub]; abel
  rw [h7, norm_neg, norm_sub_rev y x]
  refine h3.trans (le_of_eq (by ring))

include o in
/-- Lipschitz bound near the boundary for functions with bounded derivative -/
private lemma exists_lip_near {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EE n → F} {f' : EE n → EE n →L[ℝ] F}
    (hf : ∀ x ∈ closure Ω, HasFDerivWithinAt f (f' x) (closure Ω) x)
    (cf' : ContinuousOn f' (closure Ω)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ r₂ > 0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ r₂ →
      ‖f x - f y‖ ≤ B * ‖x - y‖ := by
  obtain ⟨r₂, hr₂, hq⟩ := o.quasiconvex
  obtain ⟨B, hB⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn cf'
  refine ⟨10 * |B|, by positivity, r₂, hr₂, fun x hx y hy hxy => ?_⟩
  refine hq F f |B| (abs_nonneg _) (fun z hz => (hf z hz).continuousWithinAt) x hx y hy hxy ?_
  intro a b hab _ _
  exact (convex_segment a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf z (subset_closure (hab hz))).mono (hab.trans subset_closure))
    (fun z hz => (hB z (subset_closure (hab hz))).trans (le_abs_self B))
    (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)

end Geo

/-- smooth step -/
private noncomputable def stp (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

private lemma stp_smooth : ContDiff ℝ ∞ stp := Real.smoothTransition.contDiff.comp (by fun_prop)
private lemma stp_zero {s : ℝ} (h : s ≤ 1) : stp s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private lemma stp_one {s : ℝ} (h : 2 ≤ s) : stp s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
private lemma stp_nonneg (s : ℝ) : 0 ≤ stp s := Real.smoothTransition.nonneg _
private lemma stp_le (s : ℝ) : stp s ≤ 1 := Real.smoothTransition.le_one _

private lemma deriv_stp_zero {s : ℝ} (h : s < 1 ∨ 2 < s) : deriv stp s = 0 := by
  rcases h with h | h
  · have : stp =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy using stp_zero (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : stp =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy using stp_one (le_of_lt hy)
    rw [this.deriv_eq]; simp

private lemma exists_deriv_stp_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ s, |deriv stp s| ≤ L := by
  have hc : Continuous (deriv stp) := stp_smooth.continuous_deriv (by simp)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|L|, abs_nonneg _, fun s => ?_⟩
  by_cases h : s ∈ Icc (1 : ℝ) 2
  · exact (hL s h).trans (le_abs_self L)
  · rw [deriv_stp_zero (by
      by_contra h2; push Not at h2; exact h h2), abs_zero]
    exact abs_nonneg _

namespace Geo

variable (o : Geo Ω)

include o in
private lemma measurableSet : MeasurableSet Ω := o.dom.isOpen.measurableSet

include o in
private lemma volume_ne_top : volume Ω ≠ ⊤ := (o.dom.bdd.measure_lt_top).ne

include o in
private lemma integrableOn_of_continuousOn {f : EE n → ℝ} (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn f Ω :=
  (hf.integrableOn_compact o.dom.isCompact_closure).mono_set subset_closure

private lemma del_eq_sd {x : EE n} (h0 : 0 < signedDist Ω x) (h : o.del x < o.r) :
    o.del x = signedDist Ω x := by
  refine odd_eq o.r_pos ?_
  rw [abs_of_pos h0]
  by_contra h1
  exact absurd (le_odd o.r_pos (not_le.1 h1).le) (not_le.2 h)

private lemma d1_eq_nu {x : EE n} (h : |signedDist Ω x| < o.r) : o.d1 x = ip n (o.nu x) := by
  have hr := o.r_pos
  have h1 : o.del =ᶠ[𝓝 x] signedDist Ω := by
    filter_upwards [(isOpen_tube (Ω := Ω) o.r).mem_nhds h] with y hy
    exact odd_eq hr (le_of_lt hy)
  rw [d1, h1.fderiv_eq, (o.col.hasFDerivAt_sd (by linarith)).fderiv, o.nu_eq (by linarith)]

-- a long chain of explicit limits
set_option maxHeartbeats 1000000 in
-- the cutoff argument combines many smoothness and integrability facts
/-- the divergence of a tangential vector field has zero integral -/
private lemma flux {X : EE n → EE n →L[ℝ] ℝ} {X' : EE n → Bil n}
    (h1 : ∀ x ∈ closure Ω, HasFDerivWithinAt X (X' x) (closure Ω) x)
    (hc : ContinuousOn X' (closure Ω)) (hν : ∀ x ∈ frontier Ω, X x (o.nu x) = 0) :
    ∫ x in Ω, tr (X' x) = 0 := by
  have hr := o.r_pos
  have cX : ContinuousOn X (closure Ω) := fun x hx => (h1 x hx).continuousWithinAt
  -- the normal component is `O(d)`
  obtain ⟨B, hB, r₂, hr₂, hBn⟩ := o.exists_lip_near
    (f := fun x => X x (o.nu x))
    (f' := fun x => (X x).comp (fderiv ℝ o.nu x) + (X' x).flip (o.nu x))
    (fun x hx => (h1 x hx).clm_apply
      ((o.nu_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt))
    (by
      have c1 : ContinuousOn (fun x => fderiv ℝ o.nu x) (closure Ω) :=
        (o.nu_smooth.continuous_fderiv (by simp)).continuousOn
      refine (cX.clm_comp c1).add ?_
      have c2 : ContinuousOn (fun x => (X' x).flip) (closure Ω) :=
        (ContinuousLinearMap.flipₗᵢ ℝ (EE n) (EE n) ℝ).continuous.comp_continuousOn hc
      exact c2.clm_apply o.nu_smooth.continuous.continuousOn)
  obtain ⟨L, hL, hL'⟩ := exists_deriv_stp_bound
  obtain ⟨A, hA⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn
    ((trL n).continuous.comp_continuousOn hc)
  simp only [Function.comp, trL_apply, Real.norm_eq_abs] at hA
  have ctr : ContinuousOn (fun x => tr (X' x)) (closure Ω) :=
    ((trL n).continuous.comp_continuousOn hc).congr fun x _ => (trL_apply _).symm
  set ζ : ℝ → EE n → ℝ := fun ε x => stp (ε⁻¹ * o.del x)
  set ζ1 : ℝ → EE n → EE n →L[ℝ] ℝ := fun ε x => (deriv stp (ε⁻¹ * o.del x) * ε⁻¹) • o.d1 x
  have hζ : ∀ ε x, HasFDerivAt (ζ ε) (ζ1 ε x) x := by
    intro ε x
    have h2 : HasDerivAt stp (deriv stp (ε⁻¹ * o.del x)) (ε⁻¹ * o.del x) :=
      (stp_smooth.differentiable (by simp) _).hasDerivAt
    refine (h2.comp_hasFDerivAt x ((o.hasFDerivAt_del x).const_mul ε⁻¹)).congr_fderiv ?_
    rw [smul_smul]
  have cζ1 : ∀ ε, Continuous (ζ1 ε) := fun ε => by
    have h3 : Continuous (deriv stp) := stp_smooth.continuous_deriv (by simp)
    exact ((h3.comp (continuous_const.mul o.del_smooth.continuous)).mul continuous_const).smul
      o.d1_smooth.continuous
  have cζ : ∀ ε, Continuous (ζ ε) := fun ε =>
    continuous_iff_continuousAt.2 fun x => (hζ ε x).continuousAt
  set F : ℝ → EE n → ℝ := fun ε x => dot (ζ1 ε x) (X x) + ζ ε x * tr (X' x) with hF
  -- vanishing of the regularized integrals
  have key : ∀ ε, 0 < ε → ∫ x in Ω, F ε x = 0 := by
    intro ε hε
    have hζ0 : ∀ x ∉ Ω, ζ ε =ᶠ[𝓝 x] fun _ => 0 := by
      intro x hx
      have h2 : o.del x < ε := by
        by_cases h3 : signedDist Ω x = 0
        · have : o.del x = 0 := by rw [del, h3]; exact odd_eq hr (by simpa using hr.le)
          rw [this]; exact hε
        · refine (o.del_neg fun h4 => hx (o.dom.mem_iff.2 ?_)).trans hε
          exact lt_of_le_of_ne (o.dom.mem_closure_iff.1 h4) (Ne.symm h3)
      filter_upwards [(isOpen_lt o.del_smooth.continuous continuous_const).mem_nhds h2] with y hy
      refine stp_zero ?_
      rw [inv_mul_le_iff₀ hε, mul_one]; exact le_of_lt hy
    have hcomp : ∀ i, ∫ x in Ω, (ζ1 ε x (ei i) * X x (ei i) + ζ ε x * X' x (ei i) (ei i)) = 0 := by
      intro i
      set g : EE n → ℝ := fun x => ζ ε x * X x (ei i)
      set g' : EE n → EE n →L[ℝ] ℝ := fun x =>
        Ω.indicator (fun x => ζ ε x • ((ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)).comp (X' x))
          + X x (ei i) • ζ1 ε x) x
      have hg : ∀ x, HasFDerivAt g (g' x) x := by
        intro x
        by_cases hx : x ∈ Ω
        · have h2 : HasFDerivAt X (X' x) x :=
            (h1 x (subset_closure hx)).hasFDerivAt
              (mem_of_superset (o.dom.isOpen.mem_nhds hx) subset_closure)
          have h3 := (hζ ε x).mul
            ((ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)).hasFDerivAt.comp x h2)
          simp only [g', indicator_of_mem hx]
          exact h3
        · simp only [g', indicator_of_notMem hx]
          refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
          filter_upwards [hζ0 x hx] with y hy
          simp only [g, hy, zero_mul]
      have ig : Integrable g := by
        have h2 : g = Ω.indicator g := by
          refine funext fun x => ?_
          by_cases hx : x ∈ Ω
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx]; simp only [g, (hζ0 x hx).eq_of_nhds, zero_mul]
        rw [h2, integrable_indicator_iff o.measurableSet]
        exact o.integrableOn_of_continuousOn
          ((cζ ε).continuousOn.mul (cX.clm_apply continuousOn_const))
      have eg : (fun x => fderiv ℝ g x (ei i)) = Ω.indicator
          (fun x => ζ1 ε x (ei i) * X x (ei i) + ζ ε x * X' x (ei i) (ei i)) := by
        refine funext fun x => ?_
        rw [(hg x).fderiv]
        by_cases hx : x ∈ Ω
        · simp only [g', indicator_of_mem hx, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
          ring
        · simp only [g', indicator_of_notMem hx, _root_.zero_apply]
      have cg : ContinuousOn (fun x => ζ1 ε x (ei i) * X x (ei i) + ζ ε x * X' x (ei i) (ei i))
          (closure Ω) :=
        (((cζ1 ε).continuousOn.clm_apply continuousOn_const).mul
          (cX.clm_apply continuousOn_const)).add ((cζ ε).continuousOn.mul
          ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const))
      have ig' : Integrable fun x => fderiv ℝ g x (ei i) := by
        rw [eg, integrable_indicator_iff o.measurableSet]
        exact o.integrableOn_of_continuousOn cg
      have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (f := fun _ : EE n => (1 : ℝ)) (g := g) (v := ei i) (by simp) (by simpa using ig')
        (by simpa using ig) (fun x _ => differentiableAt_const _)
        (fun x _ => (hg x).differentiableAt)
      simp only [one_mul, fderiv_const_apply, _root_.zero_apply, zero_mul, integral_zero,
        neg_zero] at h4
      rw [← integral_indicator o.measurableSet, ← eg]
      exact h4
    have h5 : ∀ x, F ε x = ∑ i, (ζ1 ε x (ei i) * X x (ei i) + ζ ε x * X' x (ei i) (ei i)) := by
      intro x
      simp only [hF, dot, tr, Finset.mul_sum, Finset.sum_add_distrib]
    simp only [h5]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => hcomp i
    · intro i _
      exact o.integrableOn_of_continuousOn
        ((((cζ1 ε).continuousOn.clm_apply continuousOn_const).mul
          (cX.clm_apply continuousOn_const)).add ((cζ ε).continuousOn.mul
          ((hc.clm_apply continuousOn_const).clm_apply continuousOn_const)))
  -- passage to the limit
  have lim : Tendsto (fun ε => ∫ x in Ω, F ε x) (𝓝[>] 0) (𝓝 (∫ x in Ω, tr (X' x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * L * B + |A|) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun ε => ?_
      refine ContinuousOn.aestronglyMeasurable ?_ o.measurableSet
      refine ContinuousOn.add ?_ ((cζ ε).continuousOn.mul (ctr.mono subset_closure))
      exact continuous_dot.comp_continuousOn ((cζ1 ε).continuousOn.prodMk
        (cX.mono subset_closure))
    · have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (min r₂ o.r / 2) :=
        Ioo_mem_nhdsGT (by positivity)
      filter_upwards [ev] with ε hε
      refine (ae_restrict_mem o.measurableSet).mono fun x hx => ?_
      have hd := o.dom.mem_iff.1 hx
      have hxK := subset_closure hx
      have e1 : |ζ ε x * tr (X' x)| ≤ |A| := by
        rw [abs_mul, abs_of_nonneg (stp_nonneg _)]
        have := mul_le_mul (stp_le (ε⁻¹ * o.del x)) (hA x hxK) (abs_nonneg _) zero_le_one
        exact this.trans (by rw [one_mul]; exact le_abs_self A)
      have e2 : |dot (ζ1 ε x) (X x)| ≤ 2 * L * B := by
        have hε0 : 0 < ε := hε.1
        by_cases h2 : 2 < ε⁻¹ * o.del x
        · simp only [ζ1, deriv_stp_zero (Or.inr h2), zero_mul, zero_smul]
          have : dot (0 : EE n →L[ℝ] ℝ) (X x) = 0 := by simp [dot]
          rw [this, abs_zero]; positivity
        · have h3 : o.del x ≤ 2 * ε := by
            rw [not_lt, inv_mul_le_iff₀ hε0] at h2; linarith
          have h4 : 2 * ε < min r₂ o.r := by linarith [hε.2]
          have h5 : o.del x = signedDist Ω x :=
            o.del_eq_sd hd (h3.trans_lt (h4.trans_le (min_le_right _ _)))
          have h6 : |signedDist Ω x| < o.r := by
            rw [abs_of_pos hd, ← h5]; exact h3.trans_lt (h4.trans_le (min_le_right _ _))
          obtain ⟨y, hy, hxy⟩ := o.foot hxK
          have h7 := hBn x hxK y hy.1 (by
            rw [hxy, ← h5]; exact (h3.trans_lt (h4.trans_le (min_le_left _ _))).le)
          rw [hν y hy, sub_zero, hxy, ← h5, Real.norm_eq_abs] at h7
          simp only [ζ1]
          rw [o.d1_eq_nu h6, dot_smul_left, dot_ip, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hε0)]
          calc |deriv stp (ε⁻¹ * o.del x)| * ε⁻¹ * |X x (o.nu x)|
              ≤ L * ε⁻¹ * (B * (2 * ε)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right (hL' _) (by positivity))
                  (h7.trans (mul_le_mul_of_nonneg_left h3 hB)) (abs_nonneg _) (by positivity)
            _ = 2 * L * B := by field_simp
      rw [Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add e2 e1)
    · exact integrableOn_const o.volume_ne_top
    · refine (ae_restrict_mem o.measurableSet).mono fun x hx => ?_
      have hd := o.del_pos hx
      refine tendsto_const_nhds.congr' ?_
      have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (o.del x / 2) := Ioo_mem_nhdsGT (by positivity)
      filter_upwards [ev] with ε hε
      have hε0 : 0 < ε := hε.1
      have h2 : 2 < ε⁻¹ * o.del x := by
        rw [lt_inv_mul_iff₀ hε0]; linarith [hε.2]
      have h3 : dot (0 : EE n →L[ℝ] ℝ) (X x) = 0 := by simp [dot]
      simp only [hF, ζ1, ζ, deriv_stp_zero (Or.inr h2), zero_mul, zero_smul, stp_one h2.le, one_mul,
        h3, zero_add]
  have lim2 : Tendsto (fun ε => ∫ x in Ω, F ε x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using (key ε hε).symm
  exact tendsto_nhds_unique lim lim2

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- the time triangle -/
private def Tri (T : ℝ) : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T}

/-- densities with a power weight at the initial time -/
private structure Dat (Ω : Set (EE n)) (T θ N : ℝ) (ψ : ℝ → EE n → ℝ) : Prop where
  c : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  b : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω, |ψ s x| ≤ N * s ^ (-θ)

/-- weighted Hölder bound in space -/
private def Hol (Ω : Set (EE n)) (T γ β L : ℝ) (ψ : ℝ → EE n → ℝ) : Prop :=
  ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |ψ s x - ψ s y| ≤ L * s ^ (-γ) * ‖x - y‖ ^ β

/-- zero extension of a slice -/
private noncomputable def ex (Ω : Set (EE n)) (ψ : ℝ → EE n → ℝ) (s : ℝ) : EE n → ℝ :=
  Ω.indicator (ψ s)

namespace Geo

variable (o : Geo Ω)

private noncomputable def V0 (ψ : ℝ → EE n → ℝ) (t : ℝ) (x : EE n) : ℝ :=
  ∫ s in (0 : ℝ)..t, o.P0 (t - s) (ex Ω ψ s) x
private noncomputable def V1 (ψ : ℝ → EE n → ℝ) (t : ℝ) (x : EE n) : EE n →L[ℝ] ℝ :=
  ∫ s in (0 : ℝ)..t, o.P1 (t - s) (ex Ω ψ s) x
private noncomputable def V2 (ψ : ℝ → EE n → ℝ) (t : ℝ) (x : EE n) : Bil n :=
  ∫ s in (0 : ℝ)..t, o.P2 (t - s) (ex Ω ψ s) x
private noncomputable def VR (ψ : ℝ → EE n → ℝ) (t : ℝ) (x : EE n) : ℝ :=
  ∫ s in (0 : ℝ)..t, o.PR (t - s) (ex Ω ψ s) x

variable {T θ N γ β L : ℝ} {ψ : ℝ → EE n → ℝ}

include o in
private lemma bdd_ex (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    Bdd (ex Ω ψ s) (N * s ^ (-θ)) := by
  have hc : ContinuousOn (ψ s) (closure Ω) :=
    h.c.comp (f := fun y => (s, y)) (by fun_prop) fun _ hy => ⟨hs, hy⟩
  refine ⟨?_, fun y => ?_⟩
  · exact (aestronglyMeasurable_indicator_iff o.measurableSet).2
      ((hc.mono subset_closure).aestronglyMeasurable o.measurableSet)
  · by_cases hy : y ∈ Ω
    · rw [ex, indicator_of_mem hy]; exact h.b s hs y (subset_closure hy)
    · rw [ex, indicator_of_notMem hy, abs_zero]
      exact mul_nonneg hN (rpow_nonneg hs.1.le _)

private lemma ex_zero {s : ℝ} : ∀ y ∉ Ω, ex Ω ψ s y = 0 := fun _ hy => indicator_of_notMem hy _

private lemma continuousOn_ex (h : Dat Ω T θ N ψ) (y : EE n) :
    ContinuousOn (fun s => ex Ω ψ s y) (Ioc 0 T) := by
  by_cases hy : y ∈ Ω
  · simp only [ex, indicator_of_mem hy]
    exact h.c.comp (f := fun s => (s, y)) (by fun_prop) fun _ hs => ⟨hs, subset_closure hy⟩
  · simp only [ex, indicator_of_notMem hy]; exact continuousOn_const

include o in
private lemma cont_JH (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) :
    ContinuousOn (fun p : (ℝ × ℝ) × EE n => JH (p.1.1 - p.1.2) (ex Ω ψ p.1.2) p.2)
      (Tri T ×ˢ univ) := by
  have h1 : ContinuousOn (fun s : ℝ => N * s ^ (-θ)) (Ioc 0 T) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt hs.1))
  refine (continuousOn_JH_param h1 (fun s hs => o.bdd_ex h hN hs) (continuousOn_ex h)).comp
    (f := fun p : (ℝ × ℝ) × EE n => ((p.1.1 - p.1.2, p.1.2), p.2)) (by fun_prop) ?_
  rintro ⟨⟨t, s⟩, x⟩ ⟨⟨h2, h3, h4⟩, -⟩
  exact ⟨⟨sub_pos.2 h3, h2, h3.le.trans h4⟩, mem_univ _⟩

private lemma cont_JH_rho (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) :
    ContinuousOn (fun p : (ℝ × ℝ) × EE n => JH (p.1.1 - p.1.2) (ex Ω ψ p.1.2) (o.rho p.2))
      (Tri T ×ˢ univ) :=
  (o.cont_JH h hN).comp (f := fun p : (ℝ × ℝ) × EE n => (p.1, o.rho p.2))
    (continuous_fst.prodMk (o.rho_smooth.continuous.comp continuous_snd)).continuousOn
    fun _ hp => ⟨hp.1, mem_univ _⟩

private lemma cont_P0 (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) :
    ContinuousOn (fun p : (ℝ × ℝ) × EE n => o.P0 (p.1.1 - p.1.2) (ex Ω ψ p.1.2) p.2)
      (Tri T ×ˢ univ) :=
  (o.cont_JH h hN).fst.add
    ((o.chi_smooth.continuous.comp continuous_snd).continuousOn.mul (o.cont_JH_rho h hN).fst)

private lemma cont_P1 (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) :
    ContinuousOn (fun p : (ℝ × ℝ) × EE n => o.P1 (p.1.1 - p.1.2) (ex Ω ψ p.1.2) p.2)
      (Tri T ×ˢ univ) :=
  (o.cont_JH h hN).snd.fst.add
    ((o.M1_smooth.continuous.comp continuous_snd).continuousOn.clm_apply (o.cont_JH_rho h hN))

private lemma cont_P2 (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) :
    ContinuousOn (fun p : (ℝ × ℝ) × EE n => o.P2 (p.1.1 - p.1.2) (ex Ω ψ p.1.2) p.2)
      (Tri T ×ˢ univ) :=
  (o.cont_JH h hN).snd.snd.add
    ((o.M2_smooth.continuous.comp continuous_snd).continuousOn.clm_apply (o.cont_JH_rho h hN))

private lemma cont_PR (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) :
    ContinuousOn (fun p : (ℝ × ℝ) × EE n => o.PR (p.1.1 - p.1.2) (ex Ω ψ p.1.2) p.2)
      (Tri T ×ˢ univ) :=
  (o.MR_smooth.continuous.comp continuous_snd).continuousOn.clm_apply (o.cont_JH_rho h hN)

/-- time slices of functions on the triangle -/
private lemma tri_slice {F : Type*} [NormedAddCommGroup F] {k : ℝ → ℝ → EE n → F}
    (h : ContinuousOn (fun p : (ℝ × ℝ) × EE n => k p.1.1 p.1.2 p.2) (Tri T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : EE n) : ContinuousOn (fun s => k t s x) (Ioo 0 t) :=
  h.comp (f := fun s => ((t, s), x)) (by fun_prop) fun _ hs => ⟨⟨hs.1, hs.2, ht.2⟩, mem_univ _⟩

/-- pointwise bounds of the integrands -/
private lemma exists_V_bound (T : ℝ) (hT : 0 < T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (θ N : ℝ) (ψ : ℝ → EE n → ℝ), Dat Ω T θ N ψ → 0 ≤ N →
    ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω,
    ‖o.P0 (t - s) (ex Ω ψ s) x‖ ≤ C * N * ((t - s) ^ (-0 : ℝ) * s ^ (-θ)) ∧
    ‖o.P1 (t - s) (ex Ω ψ s) x‖ ≤ C * N * ((t - s) ^ (-(1 / 2) : ℝ) * s ^ (-θ)) ∧
    ‖o.PR (t - s) (ex Ω ψ s) x‖ ≤ C * N * ((t - s) ^ (-(1 / 2) : ℝ) * s ^ (-θ)) := by
  obtain ⟨C, hC, hk⟩ := o.exists_GA_bound
  have hT2 : 0 ≤ T ^ (1 / 2 : ℝ) := by positivity
  set D := 1 + T ^ (1 / 2 : ℝ) with hD
  have hD1 : 1 ≤ D := by linarith
  refine ⟨C * D, by nlinarith, fun θ N ψ h hN t ht s hs x hx => ?_⟩
  have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
  have hτ : 0 < t - s := sub_pos.2 hs.2
  have hB := o.bdd_ex h hN hs'
  obtain ⟨b0, b1, -, b3⟩ := hk _ _ hB ex_zero x hx _ hτ
  have g1 := GA_le (t := 18 * (t - s)) (by positivity) hB x
  have g0 := GA_nonneg (t := 18 * (t - s)) (by positivity) (ex Ω ψ s) x
  have wa : wA (t - s) ≤ D * (t - s) ^ (-(1 / 2) : ℝ) :=
    wA_le hτ (by linarith [hs.1, ht.2])
  have p1 : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) := by positivity
  have p2 : 0 ≤ N * s ^ (-θ) := mul_nonneg hN (rpow_nonneg hs.1.le _)
  have aux : C * wA (t - s) * GA (18 * (t - s)) (ex Ω ψ s) x
      ≤ C * D * N * ((t - s) ^ (-(1 / 2) : ℝ) * s ^ (-θ)) := by
    calc _ ≤ C * (D * (t - s) ^ (-(1 / 2) : ℝ)) * (N * s ^ (-θ)) := by
          have := wA_nonneg (t - s)
          gcongr
      _ = _ := by ring
  refine ⟨?_, b1.trans aux, b3.trans aux⟩
  rw [neg_zero, Real.rpow_zero, one_mul]
  refine b0.trans ?_
  calc C * GA (18 * (t - s)) (ex Ω ψ s) x ≤ C * (N * s ^ (-θ)) := by gcongr
    _ ≤ C * D * (N * s ^ (-θ)) := mul_le_mul_of_nonneg_right (by nlinarith) p2
    _ = _ := by ring

private lemma exists_V2_bound (T : ℝ) (hT : 0 < T) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) : ∃ C : ℝ,
    0 ≤ C ∧
    ∀ (θ N γ L : ℝ) (ψ : ℝ → EE n → ℝ), Dat Ω T θ N ψ → 0 ≤ N → Hol Ω T γ β L ψ → 0 ≤ L → θ ≤ γ →
    ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω,
    ‖o.P2 (t - s) (ex Ω ψ s) x‖ ≤ C * (N * T ^ (γ - θ) + L)
      * ((t - s) ^ (-(1 - β / 2)) * s ^ (-γ)) := by
  obtain ⟨A, hA, hk⟩ := o.exists_holder_bound T hT β hβ hβ1
  set D := 1 + T ^ (1 / 2 - β / 2) with hD
  have hD0 : 0 ≤ T ^ (1 / 2 - β / 2) := by positivity
  refine ⟨A * D, by positivity, fun θ N γ L ψ h hN hH hL hθ t ht s hs x hx => ?_⟩
  have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
  have hτ : t - s ∈ Ioc 0 T := ⟨sub_pos.2 hs.2, by linarith [hs.1, ht.2]⟩
  have hs0 : 0 < s := hs.1
  have q1 : 0 ≤ s ^ (-γ) := rpow_nonneg hs0.le _
  have q2 : 0 ≤ (t - s) ^ (-(1 - β / 2)) := rpow_nonneg hτ.1.le _
  have q3 : 0 ≤ T ^ (γ - θ) := by positivity
  have hb := (hk (ψ s) _ _ (o.bdd_ex h hN hs') (mul_nonneg hL q1) x hx (h.b s hs' x hx)
    (fun y hy => by
      rw [norm_sub_rev]; exact hH s hs' y (subset_closure hy) x hx) (t - s) hτ).2.2
  have e1 : (t - s) ^ (β / 2 - 1) = (t - s) ^ (-(1 - β / 2)) := by congr 1; ring
  have e2 : s ^ (-θ) ≤ T ^ (γ - θ) * s ^ (-γ) := rpow_le_of_le hs0 hs'.2 hθ
  have e3 : (t - s) ^ (-(1 / 2) : ℝ) ≤ T ^ (1 / 2 - β / 2) * (t - s) ^ (-(1 - β / 2)) := by
    have := rpow_le_of_le hτ.1 hτ.2 (show (1 / 2 : ℝ) ≤ 1 - β / 2 by linarith)
    rwa [show (1 - β / 2 - 1 / 2 : ℝ) = 1 / 2 - β / 2 by ring] at this
  rw [e1] at hb
  refine hb.trans ?_
  have hNT : 0 ≤ N * T ^ (γ - θ) := by positivity
  have q4 : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) := rpow_nonneg hτ.1.le _
  have q5 : 0 ≤ s ^ (-θ) := rpow_nonneg hs0.le _
  have e5 : L + N * T ^ (γ - θ) * T ^ (1 / 2 - β / 2) ≤ D * (N * T ^ (γ - θ) + L) := by
    rw [hD]; nlinarith [mul_nonneg hL hD0]
  calc A * (L * s ^ (-γ) * (t - s) ^ (-(1 - β / 2)) + N * s ^ (-θ) * (t - s) ^ (-(1 / 2) : ℝ))
      ≤ A * (L * s ^ (-γ) * (t - s) ^ (-(1 - β / 2)) + N * (T ^ (γ - θ) * s ^ (-γ))
        * (T ^ (1 / 2 - β / 2) * (t - s) ^ (-(1 - β / 2)))) := by gcongr
    _ = A * (L + N * T ^ (γ - θ) * T ^ (1 / 2 - β / 2))
        * ((t - s) ^ (-(1 - β / 2)) * s ^ (-γ)) := by
        ring
    _ ≤ A * D * (N * T ^ (γ - θ) + L) * ((t - s) ^ (-(1 - β / 2)) * s ^ (-γ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg q2 q1)
        rw [mul_assoc A D]
        exact mul_le_mul_of_nonneg_left e5 hA

section calculus

variable (hN : 0 ≤ N) (h : Dat Ω T θ N ψ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
include hN h hθ hθ1

private lemma continuousOn_V0 : ContinuousOn (fun p : ℝ × EE n => o.V0 ψ p.1 p.2)
    (Ioc 0 T ×ˢ closure Ω) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, hb⟩ := o.exists_V_bound T hT
    exact continuousOn_time (K := fun t s x => o.P0 (t - s) (ex Ω ψ s) x) le_rfl one_pos hθ hθ1
      ((o.cont_P0 h hN).mono (prod_mono subset_rfl (subset_univ _)))
      fun t s x h1 h2 h3 h4 => (hb θ N ψ h hN t ⟨h1.trans h2, h3⟩ s ⟨h1, h2⟩ x h4).1
  · rw [Ioc_eq_empty hT, empty_prod]; exact continuousOn_empty _

private lemma continuousOn_V1 : ContinuousOn (fun p : ℝ × EE n => o.V1 ψ p.1 p.2)
    (Ioc 0 T ×ˢ closure Ω) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, hb⟩ := o.exists_V_bound T hT
    exact continuousOn_time (K := fun t s x => o.P1 (t - s) (ex Ω ψ s) x) (by norm_num)
      (by norm_num) hθ hθ1 ((o.cont_P1 h hN).mono (prod_mono subset_rfl (subset_univ _)))
      fun t s x h1 h2 h3 h4 => (hb θ N ψ h hN t ⟨h1.trans h2, h3⟩ s ⟨h1, h2⟩ x h4).2.1
  · rw [Ioc_eq_empty hT, empty_prod]; exact continuousOn_empty _

private lemma continuousOn_VR : ContinuousOn (fun p : ℝ × EE n => o.VR ψ p.1 p.2)
    (Ioc 0 T ×ˢ closure Ω) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, hb⟩ := o.exists_V_bound T hT
    exact continuousOn_time (K := fun t s x => o.PR (t - s) (ex Ω ψ s) x) (by norm_num)
      (by norm_num) hθ hθ1 ((o.cont_PR h hN).mono (prod_mono subset_rfl (subset_univ _)))
      fun t s x h1 h2 h3 h4 => (hb θ N ψ h hN t ⟨h1.trans h2, h3⟩ s ⟨h1, h2⟩ x h4).2.2
  · rw [Ioc_eq_empty hT, empty_prod]; exact continuousOn_empty _

private lemma hasFDerivAt_V0 {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n} (hx : x ∈ Ω) :
    HasFDerivAt (o.V0 ψ t) (o.V1 ψ t x) x := by
  obtain ⟨C, hC, hb⟩ := o.exists_V_bound T (ht.1.trans_le ht.2)
  exact hasFDerivAt_time (K := fun s x => o.P0 (t - s) (ex Ω ψ s) x)
    (K' := fun s x => o.P1 (t - s) (ex Ω ψ s) x) o.dom.isOpen ht.1 le_rfl one_pos hθ hθ1
    (by norm_num) (by norm_num) hθ hθ1
    (fun s hs x _ => o.hasFDerivAt_P0 (sub_pos.2 hs.2)
      (o.bdd_ex h hN ⟨hs.1, hs.2.le.trans ht.2⟩) x)
    (fun x _ => tri_slice (k := fun t s x => o.P0 (t - s) (ex Ω ψ s) x)
      (o.cont_P0 h hN) ht x) (fun x _ => tri_slice (k := fun t s x => o.P1 (t - s) (ex Ω ψ s) x)
      (o.cont_P1 h hN) ht x)
    (fun s hs x hx => (hb θ N ψ h hN t ht s hs x (subset_closure hx)).1)
    (fun s hs x hx => (hb θ N ψ h hN t ht s hs x (subset_closure hx)).2.1) hx

variable (hH : Hol Ω T γ β L ψ) (hL : 0 ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : θ ≤ γ) (hγ1 : γ < 1)
include hH hL hβ hβ1 hγ hγ1

omit hθ1 in
private lemma continuousOn_V2 : ContinuousOn (fun p : ℝ × EE n => o.V2 ψ p.1 p.2)
    (Ioc 0 T ×ˢ closure Ω) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, hb⟩ := o.exists_V2_bound T hT β hβ hβ1
    exact continuousOn_time (K := fun t s x => o.P2 (t - s) (ex Ω ψ s) x) (by linarith)
      (by linarith) (hθ.trans hγ) hγ1
      ((o.cont_P2 h hN).mono (prod_mono subset_rfl (subset_univ _)))
      fun t s x h1 h2 h3 h4 => hb θ N γ L ψ h hN hH hL hγ t ⟨h1.trans h2, h3⟩ s ⟨h1, h2⟩ x h4
  · rw [Ioc_eq_empty hT, empty_prod]; exact continuousOn_empty _

private lemma hasFDerivAt_V1 {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n} (hx : x ∈ Ω) :
    HasFDerivAt (o.V1 ψ t) (o.V2 ψ t x) x := by
  obtain ⟨C, hC, hb⟩ := o.exists_V_bound T (ht.1.trans_le ht.2)
  obtain ⟨C', hC', hb'⟩ := o.exists_V2_bound T (ht.1.trans_le ht.2) β hβ hβ1
  exact hasFDerivAt_time (K := fun s x => o.P1 (t - s) (ex Ω ψ s) x)
    (K' := fun s x => o.P2 (t - s) (ex Ω ψ s) x) o.dom.isOpen ht.1 (by norm_num) (by norm_num)
    hθ hθ1 (by linarith) (by linarith) (hθ.trans hγ) hγ1
    (fun s hs x _ => o.hasFDerivAt_P1 (sub_pos.2 hs.2)
      (o.bdd_ex h hN ⟨hs.1, hs.2.le.trans ht.2⟩) x)
    (fun x _ => tri_slice (k := fun t s x => o.P1 (t - s) (ex Ω ψ s) x)
      (o.cont_P1 h hN) ht x) (fun x _ => tri_slice (k := fun t s x => o.P2 (t - s) (ex Ω ψ s) x)
      (o.cont_P2 h hN) ht x)
    (fun s hs x hx => (hb θ N ψ h hN t ht s hs x (subset_closure hx)).2.1)
    (fun s hs x hx => hb' θ N γ L ψ h hN hH hL hγ t ht s hs x (subset_closure hx)) hx

end calculus

private lemma V1_normal (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) (hθ : 0 ≤ θ) (hθ1 : θ < 1) {t : ℝ}
    (ht : t ∈ Ioc 0 T) {x : EE n} (hx : x ∈ frontier Ω) : o.V1 ψ t x (o.nu x) = 0 := by
  obtain ⟨C, hC, hb⟩ := o.exists_V_bound T (ht.1.trans_le ht.2)
  have h1 : IntervalIntegrable (fun s => o.P1 (t - s) (ex Ω ψ s) x) volume 0 t :=
    intervalIntegrable_of_le (by norm_num) (by norm_num) hθ hθ1 ht.1
      (tri_slice (k := fun t s x => o.P1 (t - s) (ex Ω ψ s) x) (o.cont_P1 h hN) ht x)
      fun s hs => (hb θ N ψ h hN t ht s hs x hx.1).2.1
  rw [V1, ContinuousLinearMap.intervalIntegral_apply h1]
  simp only [o.P1_normal _ _ hx, intervalIntegral.integral_zero]

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open Set Topology BoundedContinuousFunction

/-- a weighted fixed point theorem for linear Volterra equations -/
private theorem volterra {Y : Type*} [TopologicalSpace Y] {S : Set Y} {ω : Y → ℝ}
    (hω : ContinuousOn ω S) (hp : ∀ y ∈ S, 0 < ω y) (L : (Y → ℝ) → Y → ℝ) {Φ0 : Y → ℝ}
    (c0 : ContinuousOn Φ0 S) {M0 : ℝ} (hM0 : 0 ≤ M0) (b0 : ∀ y ∈ S, |Φ0 y| ≤ M0 * ω y)
    (hL : ∀ ψ M, 0 ≤ M → ContinuousOn ψ S → (∀ y ∈ S, |ψ y| ≤ M * ω y) →
      ContinuousOn (L ψ) S ∧ ∀ y ∈ S, |L ψ y| ≤ M / 2 * ω y)
    (hsub : ∀ ψ ψ' M M', ContinuousOn ψ S → (∀ y ∈ S, |ψ y| ≤ M * ω y) → ContinuousOn ψ' S →
      (∀ y ∈ S, |ψ' y| ≤ M' * ω y) → ∀ y ∈ S, L (fun z => ψ z - ψ' z) y = L ψ y - L ψ' y) :
    ∃ Φ : Y → ℝ, ContinuousOn Φ S ∧ (∀ y ∈ S, |Φ y| ≤ 2 * M0 * ω y) ∧
      ∀ y ∈ S, Φ y = Φ0 y + L Φ y := by
  classical
  let e : (S →ᵇ ℝ) → Y → ℝ := fun φ y => if h : y ∈ S then ω y * φ ⟨y, h⟩ else 0
  have ev : ∀ φ (y : S), e φ y = ω y * φ y := fun φ y => by simp [e, y.2]
  have ec : ∀ φ, ContinuousOn (e φ) S := fun φ => by
    rw [continuousOn_iff_continuous_domRestrict] at hω ⊢
    have : S.domRestrict (e φ) = fun y => S.domRestrict ω y * φ y := funext fun y => ev φ y
    rw [this]; exact hω.mul φ.continuous
  have eb : ∀ φ, ∀ y ∈ S, |e φ y| ≤ ‖φ‖ * ω y := fun φ y hy => by
    rw [ev φ ⟨y, hy⟩, abs_mul, abs_of_pos (hp y hy), mul_comm]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm _) (hp y hy).le
  have cT : ∀ φ, Continuous fun y : S => (Φ0 y + L (e φ) y) / ω y := fun φ => by
    have h1 := (hL (e φ) _ (norm_nonneg φ) (ec φ) (eb φ)).1
    have h2 := (c0.add h1).div hω fun y hy => (hp y hy).ne'
    exact continuousOn_iff_continuous_domRestrict.1 h2
  have bT : ∀ φ (y : S), ‖(Φ0 y + L (e φ) y) / ω y‖ ≤ M0 + ‖φ‖ / 2 := fun φ y => by
    have h1 := (hL (e φ) _ (norm_nonneg φ) (ec φ) (eb φ)).2 y y.2
    have h3 := hp y y.2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h3, div_le_iff₀ h3]
    calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (b0 y y.2) h1)
      _ = _ := by ring
  let T : (S →ᵇ ℝ) → (S →ᵇ ℝ) := fun φ =>
    BoundedContinuousFunction.ofNormedAddCommGroup _ (cT φ) _ (bT φ)
  have Tv : ∀ φ y, T φ y = (Φ0 y + L (e φ) y) / ω y := fun φ y => rfl
  have hT : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun φ φ' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun y => ?_
    have h3 := hp y y.2
    have h4 := hsub (e φ) (e φ') _ _ (ec φ) (eb φ) (ec φ') (eb φ') y y.2
    have h5 : (fun z => e φ z - e φ' z) = e (φ - φ') := by
      refine funext fun z => ?_
      by_cases hz : z ∈ S
      · simp only [e, hz, dite_eq_left, _root_.sub_apply]; ring
      · simp [e, hz]
    rw [h5] at h4
    have h6 := (hL (e (φ - φ')) _ (norm_nonneg _) (ec _) (eb _)).2 y y.2
    rw [_root_.sub_apply, Tv, Tv, ← sub_div, add_sub_add_left_eq_sub, ← h4,
      Real.norm_eq_abs, abs_div, abs_of_pos h3, div_le_iff₀ h3]
    refine h6.trans (le_of_eq ?_)
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring
  set φ := hT.fixedPoint
  have hφ : T φ = φ := hT.fixedPoint_isFixedPt
  have h1 : ∀ y : S, φ y = (Φ0 y + L (e φ) y) / ω y := fun y => by
    rw [← Tv, hφ]
  have h2 : ‖φ‖ ≤ 2 * M0 := by
    have h3 : ‖φ‖ ≤ M0 + ‖φ‖ / 2 := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun y => ?_
      rw [h1 y]; exact bT φ y
    linarith
  refine ⟨e φ, ec φ, fun y hy => (eb φ y hy).trans
    (mul_le_mul_of_nonneg_right h2 (hp y hy).le), fun y hy => ?_⟩
  rw [ev φ ⟨y, hy⟩, h1 ⟨y, hy⟩, mul_div_cancel₀ _ (hp y hy).ne']

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma exp_neg_le {x : ℝ} (hx : 0 < x) : exp (-x) ≤ x ^ (-(1 / 8) : ℝ) := by
  have h1 : x ^ (1 / 8 : ℝ) ≤ exp x := by
    calc x ^ (1 / 8 : ℝ) ≤ (exp x) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow hx.le (by linarith [add_one_le_exp x]) (by norm_num)
      _ = exp (x * (1 / 8)) := (Real.exp_mul x _).symm
      _ ≤ exp x := exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.rpow_neg hx.le]
  exact inv_anti₀ (rpow_pos_of_pos hx _) h1

/-- time convolution with an exponential weight -/
private lemma norm_time_exp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a θ t Q μ : ℝ}
    (ha : 0 ≤ a) (ha1 : a + 1 / 8 < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (ht : 0 < t) (hμ : 0 < μ)
    (hQ : 0 ≤ Q) {f : ℝ → F}
    (hf : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ Q * ((t - s) ^ (-a) * (s ^ (-θ) * exp (μ * s)))) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ Q * (exp (μ * t) * μ ^ (-(1 / 8) : ℝ)) * Ib (a + 1 / 8) θ
      * t ^ (1 - (a + 1 / 8) - θ) := by
  refine norm_time_le (by linarith) ha1 hθ hθ1 ht fun s hs => (hf s hs).trans ?_
  have hτ : 0 < t - s := sub_pos.2 hs.2
  have e1 : exp (μ * s) = exp (μ * t) * exp (-(μ * (t - s))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 := exp_neg_le (mul_pos hμ hτ)
  rw [Real.mul_rpow hμ.le hτ.le] at e2
  have e3 : (t - s) ^ (-(a + 1 / 8)) = (t - s) ^ (-a) * (t - s) ^ (-(1 / 8) : ℝ) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  have p1 : 0 ≤ (t - s) ^ (-a) := rpow_nonneg hτ.le _
  have p2 : 0 ≤ s ^ (-θ) := rpow_nonneg hs.1.le _
  rw [e1, e3]
  calc Q * ((t - s) ^ (-a) * (s ^ (-θ) * (exp (μ * t) * exp (-(μ * (t - s))))))
      ≤ Q * ((t - s) ^ (-a) * (s ^ (-θ) * (exp (μ * t)
        * (μ ^ (-(1 / 8) : ℝ) * (t - s) ^ (-(1 / 8) : ℝ))))) := by gcongr
    _ = _ := by ring

namespace Geo

variable (o : Geo Ω)

private lemma exists_simple_bound (T : ℝ) (hT : 0 < T) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g : EE n → ℝ) (M : ℝ), Bdd g M → (∀ y ∉ Ω, g y = 0) → ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T,
    ‖o.P0 t g x‖ ≤ C * M ∧ ‖o.P1 t g x‖ ≤ C * M * t ^ (-(1 / 2) : ℝ) ∧
    ‖o.PR t g x‖ ≤ C * M * t ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC, hk⟩ := o.exists_GA_bound
  have hT2 : 0 ≤ T ^ (1 / 2 : ℝ) := by positivity
  set D := 1 + T ^ (1 / 2 : ℝ) with hD
  have hD1 : 1 ≤ D := by linarith
  refine ⟨C * D, by nlinarith, fun g M hg h0 x hx t ht => ?_⟩
  have ht0 : 0 < t := ht.1
  obtain ⟨b0, b1, -, b3⟩ := hk _ _ hg h0 x hx _ ht0
  have g1 := GA_le (t := 18 * t) (by positivity) hg x
  have g0 := GA_nonneg (t := 18 * t) (by positivity) g x
  have wa : wA t ≤ D * t ^ (-(1 / 2) : ℝ) := wA_le ht0 ht.2
  have p1 : 0 ≤ t ^ (-(1 / 2) : ℝ) := by positivity
  have hM := hg.nonneg
  have aux : C * wA t * GA (18 * t) g x ≤ C * D * M * t ^ (-(1 / 2) : ℝ) := by
    calc _ ≤ C * (D * t ^ (-(1 / 2) : ℝ)) * M := by
          have := wA_nonneg t
          gcongr
      _ = _ := by ring
  refine ⟨?_, b1.trans aux, b3.trans aux⟩
  refine b0.trans ?_
  calc C * GA (18 * t) g x ≤ C * M := by gcongr
    _ ≤ C * D * M := mul_le_mul_of_nonneg_right (by nlinarith) hM

private lemma ex_sub (ψ ψ' : ℝ → EE n → ℝ) (s : ℝ) :
    ex Ω (fun s y => ψ s y - ψ' s y) s = fun y => ex Ω ψ s y - 1 * ex Ω ψ' s y := by
  refine funext fun y => ?_
  by_cases hy : y ∈ Ω
  · simp only [ex, indicator_of_mem hy, one_mul]
  · simp only [ex, indicator_of_notMem hy, one_mul, sub_zero]

variable {T θ N N' : ℝ} {ψ ψ' : ℝ → EE n → ℝ}

private lemma V_sub (h : Dat Ω T θ N ψ) (h' : Dat Ω T θ N' ψ') (hN : 0 ≤ N) (hN' : 0 ≤ N')
    (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n} (hx : x ∈ closure Ω) :
    o.V0 (fun s y => ψ s y - ψ' s y) t x = o.V0 ψ t x - o.V0 ψ' t x ∧
    o.V1 (fun s y => ψ s y - ψ' s y) t x = o.V1 ψ t x - o.V1 ψ' t x ∧
    o.VR (fun s y => ψ s y - ψ' s y) t x = o.VR ψ t x - o.VR ψ' t x := by
  obtain ⟨C, hC, hb⟩ := o.exists_V_bound T (ht.1.trans_le ht.2)
  have i0 : ∀ {N ψ}, Dat Ω T θ N ψ → 0 ≤ N →
      IntervalIntegrable (fun s => o.P0 (t - s) (ex Ω ψ s) x) volume 0 t := fun {N ψ} h hN =>
    intervalIntegrable_of_le le_rfl one_pos hθ hθ1 ht.1
      (tri_slice (k := fun t s x => o.P0 (t - s) (ex Ω ψ s) x) (o.cont_P0 h hN) ht x)
      fun s hs => (hb θ N ψ h hN t ht s hs x hx).1
  have i1 : ∀ {N ψ}, Dat Ω T θ N ψ → 0 ≤ N →
      IntervalIntegrable (fun s => o.P1 (t - s) (ex Ω ψ s) x) volume 0 t := fun {N ψ} h hN =>
    intervalIntegrable_of_le (by norm_num) (by norm_num) hθ hθ1 ht.1
      (tri_slice (k := fun t s x => o.P1 (t - s) (ex Ω ψ s) x) (o.cont_P1 h hN) ht x)
      fun s hs => (hb θ N ψ h hN t ht s hs x hx).2.1
  have i2 : ∀ {N ψ}, Dat Ω T θ N ψ → 0 ≤ N →
      IntervalIntegrable (fun s => o.PR (t - s) (ex Ω ψ s) x) volume 0 t := fun {N ψ} h hN =>
    intervalIntegrable_of_le (by norm_num) (by norm_num) hθ hθ1 ht.1
      (tri_slice (k := fun t s x => o.PR (t - s) (ex Ω ψ s) x) (o.cont_PR h hN) ht x)
      fun s hs => (hb θ N ψ h hN t ht s hs x hx).2.2
  have key : ∀ s ∈ Ioo 0 t, _ := fun s hs =>
    o.P_sub_mul (sub_pos.2 hs.2) (o.bdd_ex h hN ⟨hs.1, hs.2.le.trans ht.2⟩)
      (o.bdd_ex h' hN' ⟨hs.1, hs.2.le.trans ht.2⟩) 1 x
  refine ⟨?_, ?_, ?_⟩
  · rw [V0, V0, V0, ← intervalIntegral.integral_sub (i0 h hN) (i0 h' hN'), time_eq ht.1.le,
      time_eq ht.1.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [ex_sub]
    rw [(key s hs).1, one_mul]
  · rw [V1, V1, V1, ← intervalIntegral.integral_sub (i1 h hN) (i1 h' hN'), time_eq ht.1.le,
      time_eq ht.1.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [ex_sub]
    rw [(key s hs).2.1, one_smul]
  · rw [VR, VR, VR, ← intervalIntegral.integral_sub (i2 h hN) (i2 h' hN'), time_eq ht.1.le,
      time_eq ht.1.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    simp only [ex_sub]
    rw [(key s hs).2.2.2, one_mul]

/-- existence of the density of the solution -/
private theorem exists_density (T : ℝ) (hT : 0 < T) (B : ℝ) (hB : 0 ≤ B) (θ : ℝ) (hθ : 1 / 2 ≤ θ)
    (hθ1 : θ ≤ 3 / 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ) (b : ℝ → EE n → EE n →L[ℝ] ℝ)
      (c F : ℝ → EE n → ℝ) (g : EE n → ℝ), 0 ≤ N →
      ContinuousOn (fun p : ℝ × EE n => b p.1 p.2) (Ioc 0 T ×ˢ closure Ω) →
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖b t x‖ ≤ B) → Dat Ω T θ B c → Dat Ω T θ N F →
      Bdd (Ω.indicator g) N →
      ∃ Φ : ℝ → EE n → ℝ, Dat Ω T θ (C * N) Φ ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
        Φ t x = -(o.PR t (Ω.indicator g) x + o.VR Φ t x)
          + dot (b t x) (o.P1 t (Ω.indicator g) x + o.V1 Φ t x)
          + c t x * (o.P0 t (Ω.indicator g) x + o.V0 Φ t x) + F t x := by
  obtain ⟨C, hC, hk⟩ := o.exists_simple_bound T hT
  have hC0 : 0 ≤ C := by linarith
  have I1 := Ib_nonneg (1 / 2 + 1 / 8) θ
  have I2 := Ib_nonneg (0 + 1 / 8) θ
  have T1 : 0 ≤ T ^ (3 / 8 : ℝ) := by positivity
  have T2 : 0 ≤ T ^ (7 / 8 - θ) := by positivity
  have T3 : 0 ≤ T ^ (θ - 1 / 2) := by positivity
  set Q := C * Ib (1 / 2 + 1 / 8) θ * T ^ (3 / 8 : ℝ) * (1 + B)
    + B * (C * Ib (0 + 1 / 8) θ * T ^ (7 / 8 - θ)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set μ := (2 * Q + 1) ^ (8 : ℝ) with hμd
  have hμ : 0 < μ := by positivity
  have hμ8 : μ ^ (-(1 / 8) : ℝ) = 1 / (2 * Q + 1) := by
    rw [hμd, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  have hQμ : μ ^ (-(1 / 8) : ℝ) * Q ≤ 1 / 2 := by
    rw [hμ8, one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  set Q0 := C * T ^ (θ - 1 / 2) * (1 + B) + B * C + 1 with hQ0'
  have hQ00 : 0 ≤ Q0 := by positivity
  refine ⟨2 * Q0 * exp (μ * T), by positivity, fun N b c F g hN cb bb hc hF hg => ?_⟩
  set S : Set (ℝ × EE n) := Ioc 0 T ×ˢ closure Ω with hS
  set wt : ℝ × EE n → ℝ := fun p => p.1 ^ (-θ) * exp (μ * p.1) with hwt
  have wc0 : ContinuousOn wt S := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact continuousOn_fst.rpow_const fun p hp => Or.inl (ne_of_gt hp.1.1)
  have wp0 : ∀ p ∈ S, 0 < wt p := fun p hp => mul_pos (rpow_pos_of_pos hp.1.1 _) (exp_pos _)
  have h0θ : 0 ≤ θ := by linarith
  have hθ1' : θ < 1 := by linarith
  -- data generated by weighted functions
  have dat : ∀ ψ M, 0 ≤ M → ContinuousOn ψ S → (∀ p ∈ S, |ψ p| ≤ M * wt p) →
      Dat Ω T θ (M * exp (μ * T)) (fun s y => ψ (s, y)) := fun ψ M hM hψ hb =>
    ⟨hψ, fun s hs x hx => (hb (s, x) ⟨hs, hx⟩).trans (by
      have p1 : 0 ≤ s ^ (-θ) := rpow_nonneg hs.1.le _
      have p2 : exp (μ * s) ≤ exp (μ * T) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hμ.le)
      calc M * (s ^ (-θ) * exp (μ * s)) ≤ M * (s ^ (-θ) * exp (μ * T)) := by gcongr
        _ = _ := by ring)⟩
  set L : (ℝ × EE n → ℝ) → ℝ × EE n → ℝ := fun ψ p =>
    -(o.VR (fun s y => ψ (s, y)) p.1 p.2) + dot (b p.1 p.2) (o.V1 (fun s y => ψ (s, y)) p.1 p.2)
      + c p.1 p.2 * o.V0 (fun s y => ψ (s, y)) p.1 p.2 with hL
  set Φ0 : ℝ × EE n → ℝ := fun p => -(o.PR p.1 (Ω.indicator g) p.2)
    + dot (b p.1 p.2) (o.P1 p.1 (Ω.indicator g) p.2) + c p.1 p.2 * o.P0 p.1 (Ω.indicator g) p.2
    + F p.1 p.2 with hΦ0
  have gz : ∀ y ∉ Ω, Ω.indicator g y = 0 := fun y hy => indicator_of_notMem hy _
  have sS : S ⊆ Ioi 0 ×ˢ univ := prod_mono (fun t ht => ht.1) (subset_univ _)
  have c0 : ContinuousOn Φ0 S :=
    (((((o.continuousOn_PR hg).mono sS).neg).add
      (continuous_dot.comp_continuousOn (cb.prodMk ((o.continuousOn_P1 hg).mono sS)))).add
      (hc.c.mul ((o.continuousOn_P0 hg).mono sS))).add hF.c
  have b0 : ∀ p ∈ S, |Φ0 p| ≤ Q0 * N * wt p := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    replace ht : t ∈ Ioc 0 T := ht
    replace hx : x ∈ closure Ω := hx
    obtain ⟨a0, a1, a2⟩ := hk _ _ hg gz x hx t ht
    have p1 : 0 ≤ t ^ (-θ) := rpow_nonneg ht.1.le _
    have p2 : 1 ≤ exp (μ * t) := one_le_exp (mul_nonneg hμ.le ht.1.le)
    have p3 : t ^ (-(1 / 2) : ℝ) ≤ T ^ (θ - 1 / 2) * t ^ (-θ) := rpow_le_of_le ht.1 ht.2 hθ
    have hCN : 0 ≤ C * N := by positivity
    have e1 : ‖o.PR t (Ω.indicator g) x‖ ≤ C * N * (T ^ (θ - 1 / 2) * t ^ (-θ)) :=
      a2.trans (mul_le_mul_of_nonneg_left p3 hCN)
    have e2 : |dot (b t x) (o.P1 t (Ω.indicator g) x)|
        ≤ B * (C * N * (T ^ (θ - 1 / 2) * t ^ (-θ))) :=
      (abs_dot_le _ _).trans (mul_le_mul (bb t ht x hx)
        (a1.trans (mul_le_mul_of_nonneg_left p3 hCN)) (norm_nonneg _) hB)
    have e3 : |c t x * o.P0 t (Ω.indicator g) x| ≤ B * t ^ (-θ) * (C * N) := by
      rw [abs_mul]; exact mul_le_mul (hc.b t ht x hx) a0 (abs_nonneg _) (by positivity)
    have e4 := hF.b t ht x hx
    rw [Real.norm_eq_abs] at e1
    calc |Φ0 (t, x)| ≤ C * N * (T ^ (θ - 1 / 2) * t ^ (-θ))
          + B * (C * N * (T ^ (θ - 1 / 2) * t ^ (-θ))) + B * t ^ (-θ) * (C * N)
          + N * t ^ (-θ) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ?_ e2)) e3)) e4)
          rw [abs_neg]; exact e1
      _ = Q0 * N * t ^ (-θ) * 1 := by rw [hQ0']; ring
      _ ≤ Q0 * N * t ^ (-θ) * exp (μ * t) := by gcongr
      _ = _ := by rw [hwt]; ring
  have hLL : ∀ ψ M, 0 ≤ M → ContinuousOn ψ S → (∀ p ∈ S, |ψ p| ≤ M * wt p) →
      ContinuousOn (L ψ) S ∧ ∀ p ∈ S, |L ψ p| ≤ M / 2 * wt p := by
    intro ψ M hM hψ hb
    have hd := dat ψ M hM hψ hb
    have hMe : 0 ≤ M * exp (μ * T) := by positivity
    refine ⟨(((o.continuousOn_VR hMe hd h0θ hθ1').neg).add (continuous_dot.comp_continuousOn
      (cb.prodMk (o.continuousOn_V1 hMe hd h0θ hθ1')))).add
        (hc.c.mul (o.continuousOn_V0 hMe hd h0θ hθ1')), ?_⟩
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    replace ht : t ∈ Ioc 0 T := ht
    replace hx : x ∈ closure Ω := hx
    have ht0 : 0 < t := ht.1
    have bd : ∀ s ∈ Ioo 0 t, Bdd (ex Ω (fun s y => ψ (s, y)) s) (M * (s ^ (-θ) * exp (μ * s))) := by
      intro s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      refine ⟨(o.bdd_ex hd hMe hs').meas, fun y => ?_⟩
      by_cases hy : y ∈ Ω
      · rw [ex, indicator_of_mem hy]; exact hb (s, y) ⟨hs', subset_closure hy⟩
      · rw [ex, indicator_of_notMem hy, abs_zero]
        exact mul_nonneg hM (mul_nonneg (rpow_nonneg hs.1.le _) (exp_pos _).le)
    have hin : ∀ s ∈ Ioo 0 t, t - s ∈ Ioc 0 T := fun s hs =>
      ⟨sub_pos.2 hs.2, by linarith [hs.1, ht.2]⟩
    have hCM : 0 ≤ C * M := by positivity
    have k0 : ‖o.V0 (fun s y => ψ (s, y)) t x‖ ≤ _ :=
      norm_time_exp_le (a := 0) (Q := C * M) le_rfl (by norm_num) h0θ hθ1' ht0 hμ hCM
        fun s hs => (hk _ _ (bd s hs) ex_zero x hx _ (hin s hs)).1.trans (le_of_eq (by
          rw [neg_zero, Real.rpow_zero]; ring))
    have k1 : ‖o.V1 (fun s y => ψ (s, y)) t x‖ ≤ _ :=
      norm_time_exp_le (a := 1 / 2) (Q := C * M) (by norm_num) (by norm_num) h0θ hθ1' ht0 hμ hCM
        fun s hs => (hk _ _ (bd s hs) ex_zero x hx _ (hin s hs)).2.1.trans (le_of_eq (by ring))
    have k2 : ‖o.VR (fun s y => ψ (s, y)) t x‖ ≤ _ :=
      norm_time_exp_le (a := 1 / 2) (Q := C * M) (by norm_num) (by norm_num) h0θ hθ1' ht0 hμ hCM
        fun s hs => (hk _ _ (bd s hs) ex_zero x hx _ (hin s hs)).2.2.trans (le_of_eq (by ring))
    have t1 : t ^ (1 - (1 / 2 + 1 / 8) - θ) ≤ T ^ (3 / 8 : ℝ) * t ^ (-θ) := by
      have := rpow_le_of_le ht0 ht.2 (show θ - 3 / 8 ≤ θ by linarith)
      rwa [show -(θ - 3 / 8) = 1 - (1 / 2 + 1 / 8) - θ by ring, sub_sub_cancel] at this
    have t2 : t ^ (1 - (0 + 1 / 8) - θ) ≤ T ^ (7 / 8 - θ) := by
      rw [show 1 - (0 + 1 / 8) - θ = 7 / 8 - θ by ring]
      exact Real.rpow_le_rpow ht0.le ht.2 (by linarith)
    have pθ : 0 ≤ t ^ (-θ) := rpow_nonneg ht0.le _
    set m := μ ^ (-(1 / 8) : ℝ)
    have hm : 0 ≤ m := by positivity
    have k0' : ‖o.V0 (fun s y => ψ (s, y)) t x‖
        ≤ C * M * (exp (μ * t) * m) * Ib (0 + 1 / 8) θ * T ^ (7 / 8 - θ) :=
      k0.trans (by gcongr)
    have k1' : ‖o.V1 (fun s y => ψ (s, y)) t x‖
        ≤ C * M * (exp (μ * t) * m) * Ib (1 / 2 + 1 / 8) θ * (T ^ (3 / 8 : ℝ) * t ^ (-θ)) :=
      k1.trans (by gcongr)
    have k2' : ‖o.VR (fun s y => ψ (s, y)) t x‖
        ≤ C * M * (exp (μ * t) * m) * Ib (1 / 2 + 1 / 8) θ * (T ^ (3 / 8 : ℝ) * t ^ (-θ)) :=
      k2.trans (by gcongr)
    have e2 := (abs_dot_le (b t x) (o.V1 (fun s y => ψ (s, y)) t x)).trans
      (mul_le_mul (bb t ht x hx) k1' (norm_nonneg _) hB)
    have e3 : |c t x * o.V0 (fun s y => ψ (s, y)) t x| ≤ B * t ^ (-θ)
        * (C * M * (exp (μ * t) * m) * Ib (0 + 1 / 8) θ * T ^ (7 / 8 - θ)) := by
      rw [abs_mul]; exact mul_le_mul (hc.b t ht x hx) k0' (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs] at k2'
    have k2n := (abs_neg (o.VR (fun s y => ψ (s, y)) t x)).le.trans k2'
    calc |L ψ (t, x)| ≤ _ :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k2n e2)) e3)
      _ = (m * Q) * (M * (t ^ (-θ) * exp (μ * t))) := by rw [hQ]; ring
      _ ≤ 1 / 2 * (M * (t ^ (-θ) * exp (μ * t))) := by gcongr
      _ = _ := by rw [hwt]; ring
  have hsub : ∀ ψ ψ' M M', ContinuousOn ψ S → (∀ p ∈ S, |ψ p| ≤ M * wt p) → ContinuousOn ψ' S →
      (∀ p ∈ S, |ψ' p| ≤ M' * wt p) → ∀ p ∈ S, L (fun z => ψ z - ψ' z) p = L ψ p - L ψ' p := by
    intro ψ ψ' M M' hψ hb hψ' hb' p hp
    have hM : 0 ≤ M := by
      by_contra h
      exact absurd ((abs_nonneg _).trans (hb p hp))
        (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 h) (wp0 p hp)))
    have hM' : 0 ≤ M' := by
      by_contra h
      exact absurd ((abs_nonneg _).trans (hb' p hp))
        (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 h) (wp0 p hp)))
    obtain ⟨s0, s1, s2⟩ := o.V_sub (dat ψ M hM hψ hb) (dat ψ' M' hM' hψ' hb') (by positivity)
      (by positivity) h0θ hθ1' hp.1 hp.2
    simp only [hL]
    rw [s0, s1, s2, dot_sub_right]; ring
  obtain ⟨Φ, hΦc, hΦb, hΦ⟩ := volterra wc0 wp0 L c0 (by positivity) b0 hLL hsub
  refine ⟨fun s y => Φ (s, y), ?_, fun t ht x hx => ?_⟩
  · have := dat Φ (2 * (Q0 * N)) (by positivity) hΦc hΦb
    refine ⟨this.c, fun s hs x hx => (this.b s hs x hx).trans (le_of_eq (by ring))⟩
  · have h1 := hΦ (t, x) ⟨ht, hx⟩
    refine h1.trans ?_
    simp only [hL, hΦ0]
    rw [dot_add_right]; ring

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

section calculus

variable {n : ℕ} {F G H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedAddCommGroup H]

/-- weighted Hölder class -/
private def HolF (Ω : Set (EE n)) (T γ β : ℝ) (ψ : ℝ → EE n → F) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
    ‖ψ s x - ψ s y‖ ≤ L * s ^ (-γ) * ‖x - y‖ ^ β

/-- weighted sup class -/
private def BdF (Ω : Set (EE n)) (T θ : ℝ) (ψ : ℝ → EE n → F) : Prop :=
  ∃ N : ℝ, 0 ≤ N ∧ ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖ψ s x‖ ≤ N * s ^ (-θ)

variable {Ω : Set (EE n)} {T γ γ' β θ θ' : ℝ} {ψ φ : ℝ → EE n → F}

private lemma HolF.mono (h : HolF Ω T γ β ψ) (hγ : γ ≤ γ') : HolF Ω T γ' β ψ := by
  obtain ⟨L, hL, h⟩ := h
  by_cases hT : 0 < T
  · refine ⟨L * T ^ (γ' - γ), by positivity, fun s hs x hx y hy => (h s hs x hx y hy).trans ?_⟩
    have := rpow_le_of_le hs.1 hs.2 hγ
    have hs0 : 0 < s := hs.1
    calc L * s ^ (-γ) * ‖x - y‖ ^ β ≤ L * (T ^ (γ' - γ) * s ^ (-γ')) * ‖x - y‖ ^ β := by gcongr
      _ = _ := by ring
  · exact ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩

private lemma BdF.mono (h : BdF Ω T θ ψ) (hγ : θ ≤ θ') : BdF Ω T θ' ψ := by
  obtain ⟨L, hL, h⟩ := h
  by_cases hT : 0 < T
  · refine ⟨L * T ^ (θ' - θ), by positivity, fun s hs x hx => (h s hs x hx).trans ?_⟩
    have := rpow_le_of_le hs.1 hs.2 hγ
    rw [mul_assoc L]; gcongr
  · exact ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩

private lemma HolF.add (h : HolF Ω T γ β ψ) (h' : HolF Ω T γ β φ) :
    HolF Ω T γ β fun s x => ψ s x + φ s x := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨L', hL', h'⟩ := h'
  refine ⟨L + L', by positivity, fun s hs x hx y hy => ?_⟩
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add (h s hs x hx y hy) (h' s hs x hx y hy)).trans
    (le_of_eq (by ring)))

private lemma HolF.neg (h : HolF Ω T γ β ψ) : HolF Ω T γ β fun s x => -ψ s x := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨L, hL, fun s hs x hx y hy => ?_⟩
  rw [← neg_sub', norm_neg]; exact h s hs x hx y hy

private lemma BdF.add (h : BdF Ω T θ ψ) (h' : BdF Ω T θ φ) :
    BdF Ω T θ fun s x => ψ s x + φ s x := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨L', hL', h'⟩ := h'
  exact ⟨L + L', by positivity, fun s hs x hx => (norm_add_le _ _).trans
    ((add_le_add (h s hs x hx) (h' s hs x hx)).trans (le_of_eq (by ring)))⟩

private lemma BdF.neg (h : BdF Ω T θ ψ) : BdF Ω T θ fun s x => -ψ s x := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, fun s hs x hx => by rw [norm_neg]; exact h s hs x hx⟩

private lemma HolF.congr (h : HolF Ω T γ β ψ) (e : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω, φ s x = ψ s x) :
    HolF Ω T γ β φ := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, fun s hs x hx y hy => by rw [e s hs x hx, e s hs y hy]; exact h s hs x hx y hy⟩

private lemma BdF.congr (h : BdF Ω T θ ψ) (e : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω, φ s x = ψ s x) :
    BdF Ω T θ φ := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, fun s hs x hx => by rw [e s hs x hx]; exact h s hs x hx⟩

private lemma holF_const (c : F) (_hβ : 0 < β) : HolF Ω T γ β fun _ _ => c :=
  ⟨0, le_rfl, fun s hs x _ y _ => by simp⟩

private lemma bdF_const (c : F) : BdF Ω T 0 fun _ _ => c :=
  ⟨‖c‖, norm_nonneg _, fun s hs x _ => by simp⟩

/-- products of weighted Hölder functions -/
private lemma HolF.bil {m : F → G → H} (hm : ∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖)
    (h1 : ∀ a a' b, m a b - m a' b = m (a - a') b) (h2 : ∀ a b b', m a b - m a b' = m a (b - b'))
    {ψ : ℝ → EE n → F} {φ : ℝ → EE n → G} (a1 : HolF Ω T γ β ψ) (b1 : BdF Ω T θ ψ)
    (a2 : HolF Ω T γ' β φ) (b2 : BdF Ω T θ' φ) {δ : ℝ} (d1 : γ + θ' ≤ δ) (d2 : θ + γ' ≤ δ) :
    HolF Ω T δ β fun s x => m (ψ s x) (φ s x) := by
  obtain ⟨L, hL, a1⟩ := a1
  obtain ⟨N, hN, b1⟩ := b1
  obtain ⟨L', hL', a2⟩ := a2
  obtain ⟨N', hN', b2⟩ := b2
  by_cases hT : 0 < T
  · refine ⟨L * N' * T ^ (δ - (γ + θ')) + N * L' * T ^ (δ - (θ + γ')), by positivity,
      fun s hs x hx y hy => ?_⟩
    have e : m (ψ s x) (φ s x) - m (ψ s y) (φ s y)
        = m (ψ s x - ψ s y) (φ s x) + m (ψ s y) (φ s x - φ s y) := by
      rw [← h1, ← h2]; abel
    have p1 := rpow_le_of_le hs.1 hs.2 d1
    have p2 := rpow_le_of_le hs.1 hs.2 d2
    have q1 : s ^ (-(γ + θ')) = s ^ (-γ) * s ^ (-θ') := by
      rw [← Real.rpow_add hs.1]; congr 1; ring
    have q2 : s ^ (-(θ + γ')) = s ^ (-θ) * s ^ (-γ') := by
      rw [← Real.rpow_add hs.1]; congr 1; ring
    have s1 : 0 ≤ s ^ (-γ) := rpow_nonneg hs.1.le _
    have s2 : 0 ≤ s ^ (-γ') := rpow_nonneg hs.1.le _
    have s3 : 0 ≤ s ^ (-θ) := rpow_nonneg hs.1.le _
    have s4 : 0 ≤ ‖x - y‖ ^ β := by positivity
    rw [e]
    calc _ ≤ L * s ^ (-γ) * ‖x - y‖ ^ β * (N' * s ^ (-θ'))
          + N * s ^ (-θ) * (L' * s ^ (-γ') * ‖x - y‖ ^ β) :=
          (norm_add_le _ _).trans (add_le_add
            ((hm _ _).trans (mul_le_mul (a1 s hs x hx y hy) (b2 s hs x hx) (norm_nonneg _)
              (by positivity)))
            ((hm _ _).trans (mul_le_mul (b1 s hs y hy) (a2 s hs x hx y hy) (norm_nonneg _)
              (by positivity))))
      _ = (L * N' * s ^ (-(γ + θ')) + N * L' * s ^ (-(θ + γ'))) * ‖x - y‖ ^ β := by
          rw [q1, q2]; ring
      _ ≤ (L * N' * (T ^ (δ - (γ + θ')) * s ^ (-δ)) + N * L' * (T ^ (δ - (θ + γ')) * s ^ (-δ)))
          * ‖x - y‖ ^ β := by gcongr
      _ = _ := by ring
  · exact ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩

/-- interpolation of a sup bound with a Lipschitz bound -/
private lemma interp {A B : F} {τ a β m d k : ℝ} (hτ : 0 < τ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm : 0 ≤ m)
    (hd : 0 ≤ d) (h1 : ‖A - B‖ ≤ m * τ ^ (-a)) (h2 : ‖A - B‖ ≤ m * τ ^ (-k) * d) :
    ‖A - B‖ ≤ m * τ ^ (-(a + (k - a) * β)) * d ^ β := by
  have e : ‖A - B‖ = ‖A - B‖ ^ (1 - β) * ‖A - B‖ ^ β := by
    rcases (norm_nonneg (A - B)).eq_or_lt with h | h
    · rw [← h]
      by_cases hb : β = 0
      · simp [hb]
      · rw [Real.zero_rpow hb, mul_zero]
    · rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_one]
  have p1 : 0 ≤ τ ^ (-a) := by positivity
  have p2 : 0 ≤ τ ^ (-k) := by positivity
  have k1 := Real.rpow_le_rpow (norm_nonneg _) h1 (sub_nonneg.2 hβ1)
  have k2 := Real.rpow_le_rpow (norm_nonneg _) h2 hβ
  rw [e]
  refine (mul_le_mul k1 k2 (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [Real.mul_rpow hm p1, Real.mul_rpow (by positivity) hd, Real.mul_rpow hm p2,
    ← Real.rpow_mul hτ.le, ← Real.rpow_mul hτ.le]
  have e1 : m ^ (1 - β) * m ^ β = m := by
    rw [← Real.rpow_add_of_nonneg hm (sub_nonneg.2 hβ1) hβ, sub_add_cancel, Real.rpow_one]
  have e2 : τ ^ (-(a + (k - a) * β)) = τ ^ (-a * (1 - β)) * τ ^ (-k * β) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  calc _ = (m ^ (1 - β) * m ^ β) * (τ ^ (-a * (1 - β)) * τ ^ (-k * β)) * d ^ β := by ring
    _ = _ := by rw [e1, e2]

end calculus

private lemma wC_le {s T : ℝ} (hs : 0 < s) (hsT : s ≤ T) :
    wC s ≤ 4 * (T ^ (3 / 2 : ℝ) + 1) * s ^ (-(3 / 2) : ℝ) := by
  have h1 := rpow_le_of_le hs hsT (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  rw [neg_zero, Real.rpow_zero, sub_zero] at h1
  have h2 : 1 / (s * √s) = s ^ (-(3 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg hs.le]
    congr 1
    nth_rw 1 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; norm_num
  rw [wC, h2]; nlinarith

namespace Geo

variable {n : ℕ} {Ω : Set (EE n)} (o : Geo Ω)

/-- Hölder bounds of the parametrix by interpolation -/
private lemma exists_hol_bound (T : ℝ) (hT : 0 < T) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) : ∃ C : ℝ,
    0 ≤ C ∧
    ∀ (g : EE n → ℝ) (M : ℝ), Bdd g M → (∀ y ∉ Ω, g y = 0) → ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
    ∀ t ∈ Ioc 0 T,
    ‖o.P0 t g x - o.P0 t g y‖ ≤ C * M * t ^ (-(3 / 2 * β)) * ‖x - y‖ ^ β ∧
    ‖o.P1 t g x - o.P1 t g y‖ ≤ C * M * t ^ (-(1 / 2 + β)) * ‖x - y‖ ^ β ∧
    ‖o.PR t g x - o.PR t g y‖ ≤ C * M * t ^ (-(1 / 2 + β)) * ‖x - y‖ ^ β := by
  obtain ⟨C, hC, h1⟩ := o.exists_simple_bound T hT
  obtain ⟨C', hC', h2⟩ := o.exists_lip_bound
  have hT2 : 0 ≤ T ^ (3 / 2 : ℝ) := by positivity
  set D := 2 * C + C' * (4 * (T ^ (3 / 2 : ℝ) + 1)) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨D, hD0, fun g M hg h0 x hx y hy t ht => ?_⟩
  obtain ⟨a0, a1, a2⟩ := h1 g M hg h0 x hx t ht
  obtain ⟨b0, b1, b2⟩ := h1 g M hg h0 y hy t ht
  obtain ⟨l0, l1, -, l2⟩ := h2 g M hg x y t ht.1
  have hM := hg.nonneg
  have w := wC_le ht.1 ht.2
  have p1 : 0 ≤ t ^ (-(1 / 2) : ℝ) := rpow_nonneg ht.1.le _
  have p2 : 0 ≤ t ^ (-(3 / 2) : ℝ) := rpow_nonneg ht.1.le _
  have lip : C' * wC t * M * ‖x - y‖ ≤ D * M * t ^ (-(3 / 2) : ℝ) * ‖x - y‖ := by
    calc _ ≤ C' * (4 * (T ^ (3 / 2 : ℝ) + 1) * t ^ (-(3 / 2) : ℝ)) * M * ‖x - y‖ := by gcongr
      _ = (C' * (4 * (T ^ (3 / 2 : ℝ) + 1))) * (M * t ^ (-(3 / 2) : ℝ) * ‖x - y‖) := by ring
      _ ≤ D * (M * t ^ (-(3 / 2) : ℝ) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_right (by rw [hD]; linarith) (by positivity)
      _ = _ := by ring
  have sup : ∀ {F : Type} [NormedAddCommGroup F] {A B : F} {w : ℝ}, 0 ≤ w → ‖A‖ ≤ C * M * w →
      ‖B‖ ≤ C * M * w → ‖A - B‖ ≤ D * M * w := fun {F} _ {A B w} hw h h' => by
    calc _ ≤ C * M * w + C * M * w := (norm_sub_le _ _).trans (add_le_add h h')
      _ = (2 * C) * (M * w) := by ring
      _ ≤ D * (M * w) := mul_le_mul_of_nonneg_right (by
          rw [hD]; linarith [show 0 ≤ C' * (4 * (T ^ (3 / 2 : ℝ) + 1)) by positivity])
          (by positivity)
      _ = _ := by ring
  have hDM : 0 ≤ D * M := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have := interp (a := 0) ht.1 hβ hβ1 hDM (norm_nonneg (x - y))
      (sup (A := o.P0 t g x) (B := o.P0 t g y) (rpow_nonneg ht.1.le _)
        (by rw [neg_zero, Real.rpow_zero, mul_one]; exact a0)
        (by rw [neg_zero, Real.rpow_zero, mul_one]; exact b0)) (l0.trans lip)
    rwa [zero_add, sub_zero] at this
  · have := interp (a := 1 / 2) ht.1 hβ hβ1 hDM (norm_nonneg (x - y)) (sup p1 a1 b1)
      (l1.trans lip)
    rwa [show (3 / 2 - 1 / 2 : ℝ) * β = β by ring] at this
  · have := interp (a := 1 / 2) ht.1 hβ hβ1 hDM (norm_nonneg (x - y)) (sup p1 a2 b2)
      (l2.trans lip)
    rwa [show (3 / 2 - 1 / 2 : ℝ) * β = β by ring] at this

private lemma holF_P {T β M : ℝ} {g : EE n → ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hg : Bdd g M)
    (h0 : ∀ y ∉ Ω, g y = 0) :
    HolF Ω T (3 / 2 * β) β (fun t x => o.P0 t g x) ∧
    HolF Ω T (1 / 2 + β) β (fun t x => o.P1 t g x) ∧
    HolF Ω T (1 / 2 + β) β (fun t x => o.PR t g x) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, h⟩ := o.exists_hol_bound T hT β hβ hβ1
    have hM : 0 ≤ C * M := mul_nonneg hC hg.nonneg
    exact ⟨⟨_, hM, fun s hs x hx y hy => (h g M hg h0 x hx y hy s hs).1⟩,
      ⟨_, hM, fun s hs x hx y hy => (h g M hg h0 x hx y hy s hs).2.1⟩,
      ⟨_, hM, fun s hs x hx y hy => (h g M hg h0 x hx y hy s hs).2.2⟩⟩
  · exact ⟨⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩⟩

private lemma bdF_P {T M : ℝ} {g : EE n → ℝ} (hg : Bdd g M) (h0 : ∀ y ∉ Ω, g y = 0) :
    BdF Ω T 0 (fun t x => o.P0 t g x) ∧ BdF Ω T (1 / 2) (fun t x => o.P1 t g x) ∧
    BdF Ω T (1 / 2) (fun t x => o.PR t g x) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, h⟩ := o.exists_simple_bound T hT
    have hM : 0 ≤ C * M := mul_nonneg (by linarith) hg.nonneg
    exact ⟨⟨_, hM, fun s hs x hx => by
        rw [neg_zero, Real.rpow_zero, mul_one]; exact (h g M hg h0 x hx s hs).1⟩,
      ⟨_, hM, fun s hs x hx => (h g M hg h0 x hx s hs).2.1⟩,
      ⟨_, hM, fun s hs x hx => (h g M hg h0 x hx s hs).2.2⟩⟩
  · exact ⟨⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩⟩

/-- Hölder classes of time convolutions -/
private lemma holF_time {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T a θ β C : ℝ}
    {K : ℝ → ℝ → EE n → F} (ha : 0 ≤ a) (ha1 : a < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hi : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, IntervalIntegrable (fun s => K t s x) volume 0 t)
    (hK : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖K t s x - K t s y‖ ≤ C * ((t - s) ^ (-a) * s ^ (-θ)) * ‖x - y‖ ^ β) :
    HolF Ω T (θ + a - 1) β fun t x => ∫ s in (0 : ℝ)..t, K t s x := by
  refine ⟨C * Ib a θ, mul_nonneg hC (Ib_nonneg _ _), fun t ht x hx y hy => ?_⟩
  rw [← intervalIntegral.integral_sub (hi t ht x hx) (hi t ht y hy)]
  refine (norm_time_le (C := C * ‖x - y‖ ^ β) ha ha1 hθ hθ1 ht.1 fun s hs =>
    (hK t ht s hs x hx y hy).trans (le_of_eq (by ring))).trans (le_of_eq ?_)
  rw [show 1 - a - θ = -(θ + a - 1) by ring]; ring

private lemma bdF_time {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T a θ C : ℝ}
    {K : ℝ → ℝ → EE n → F} (ha : 0 ≤ a) (ha1 : a < 1) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hC : 0 ≤ C)
    (hK : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω,
      ‖K t s x‖ ≤ C * ((t - s) ^ (-a) * s ^ (-θ))) :
    BdF Ω T (θ + a - 1) fun t x => ∫ s in (0 : ℝ)..t, K t s x := by
  refine ⟨C * Ib a θ, mul_nonneg hC (Ib_nonneg _ _), fun t ht x hx => ?_⟩
  refine (norm_time_le ha ha1 hθ hθ1 ht.1 fun s hs => hK t ht s hs x hx).trans (le_of_eq ?_)
  rw [show 1 - a - θ = -(θ + a - 1) by ring]

variable {T θ N γ L : ℝ} {ψ : ℝ → EE n → ℝ}

private lemma int_V (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) (hθ : 0 ≤ θ) (hθ1 : θ < 1) {t : ℝ}
    (ht : t ∈ Ioc 0 T) {x : EE n} (hx : x ∈ closure Ω) :
    IntervalIntegrable (fun s => o.P0 (t - s) (ex Ω ψ s) x) volume 0 t ∧
    IntervalIntegrable (fun s => o.P1 (t - s) (ex Ω ψ s) x) volume 0 t ∧
    IntervalIntegrable (fun s => o.PR (t - s) (ex Ω ψ s) x) volume 0 t := by
  obtain ⟨C, hC, hb⟩ := o.exists_V_bound T (ht.1.trans_le ht.2)
  exact ⟨intervalIntegrable_of_le le_rfl one_pos hθ hθ1 ht.1
      (tri_slice (k := fun t s x => o.P0 (t - s) (ex Ω ψ s) x) (o.cont_P0 h hN) ht x)
      fun s hs => (hb θ N ψ h hN t ht s hs x hx).1,
    intervalIntegrable_of_le (by norm_num) (by norm_num) hθ hθ1 ht.1
      (tri_slice (k := fun t s x => o.P1 (t - s) (ex Ω ψ s) x) (o.cont_P1 h hN) ht x)
      fun s hs => (hb θ N ψ h hN t ht s hs x hx).2.1,
    intervalIntegrable_of_le (by norm_num) (by norm_num) hθ hθ1 ht.1
      (tri_slice (k := fun t s x => o.PR (t - s) (ex Ω ψ s) x) (o.cont_PR h hN) ht x)
      fun s hs => (hb θ N ψ h hN t ht s hs x hx).2.2⟩

private lemma holF_V {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 4) (h : Dat Ω T θ N ψ) (hN : 0 ≤ N)
    (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) :
    HolF Ω T (θ + 3 / 2 * β - 1) β (o.V0 ψ) ∧ HolF Ω T (θ + (1 / 2 + β) - 1) β (o.V1 ψ) ∧
    HolF Ω T (θ + (1 / 2 + β) - 1) β (o.VR ψ) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, hb⟩ := o.exists_hol_bound T hT β hβ (by linarith)
    have key : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, _ :=
      fun t ht s hs x hx y hy =>
        hb _ _ (o.bdd_ex h hN ⟨hs.1, hs.2.le.trans ht.2⟩) ex_zero x hx y hy (t - s)
          ⟨sub_pos.2 hs.2, by linarith [hs.1, ht.2]⟩
    exact ⟨holF_time (K := fun t s x => o.P0 (t - s) (ex Ω ψ s) x) (by linarith) (by linarith) hθ
        hθ1 (mul_nonneg hC hN) (fun t ht x hx => (o.int_V h hN hθ hθ1 ht hx).1)
        fun t ht s hs x hx y hy => ((key t ht s hs x hx y hy).1).trans (le_of_eq (by ring)),
      holF_time (K := fun t s x => o.P1 (t - s) (ex Ω ψ s) x) (by linarith) (by linarith) hθ
        hθ1 (mul_nonneg hC hN) (fun t ht x hx => (o.int_V h hN hθ hθ1 ht hx).2.1)
        fun t ht s hs x hx y hy => ((key t ht s hs x hx y hy).2.1).trans (le_of_eq (by ring)),
      holF_time (K := fun t s x => o.PR (t - s) (ex Ω ψ s) x) (by linarith) (by linarith) hθ
        hθ1 (mul_nonneg hC hN) (fun t ht x hx => (o.int_V h hN hθ hθ1 ht hx).2.2)
        fun t ht s hs x hx y hy => ((key t ht s hs x hx y hy).2.2).trans (le_of_eq (by ring))⟩
  · exact ⟨⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩⟩

private lemma bdF_V (h : Dat Ω T θ N ψ) (hN : 0 ≤ N) (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    BdF Ω T (θ + 0 - 1) (o.V0 ψ) ∧ BdF Ω T (θ + 1 / 2 - 1) (o.V1 ψ) ∧
    BdF Ω T (θ + 1 / 2 - 1) (o.VR ψ) := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, hb⟩ := o.exists_V_bound T hT
    have hCN : 0 ≤ C * N := by positivity
    exact ⟨bdF_time (K := fun t s x => o.P0 (t - s) (ex Ω ψ s) x) le_rfl one_pos hθ hθ1 hCN
        fun t ht s hs x hx => (hb θ N ψ h hN t ht s hs x hx).1,
      bdF_time (K := fun t s x => o.P1 (t - s) (ex Ω ψ s) x) (by norm_num) (by norm_num) hθ hθ1 hCN
        fun t ht s hs x hx => (hb θ N ψ h hN t ht s hs x hx).2.1,
      bdF_time (K := fun t s x => o.PR (t - s) (ex Ω ψ s) x) (by norm_num) (by norm_num) hθ hθ1 hCN
        fun t ht s hs x hx => (hb θ N ψ h hN t ht s hs x hx).2.2⟩
  · exact ⟨⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩⟩

private lemma dot_sub_left (p q r : EE n →L[ℝ] ℝ) : dot (p - q) r = dot p r - dot q r := by
  rw [dot_comm, dot_sub_right, dot_comm r p, dot_comm r q]

/-- the density inherits the Hölder regularity of the coefficients -/
private theorem holF_density {β B : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 12) (hθ : 1 / 2 ≤ θ)
    (hθ1 : θ ≤ 3 / 4)
    {b : ℝ → EE n → EE n →L[ℝ] ℝ} {c F : ℝ → EE n → ℝ} {g : EE n → ℝ} {Φ : ℝ → EE n → ℝ} {M : ℝ}
    (hb : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖b t x‖ ≤ B) (hB : 0 ≤ B) (hbH : HolF Ω T (1 / 8) β b)
    (hc : BdF Ω T θ c) (hcH : HolF Ω T θ β c) (hF : HolF Ω T θ β F)
    (hg : Bdd (Ω.indicator g) M) (hΦ : Dat Ω T θ N Φ) (hN : 0 ≤ N)
    (e : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
        Φ t x = -(o.PR t (Ω.indicator g) x + o.VR Φ t x)
          + dot (b t x) (o.P1 t (Ω.indicator g) x + o.V1 Φ t x)
          + c t x * (o.P0 t (Ω.indicator g) x + o.V0 Φ t x) + F t x) :
    HolF Ω T (θ + 1 / 8) β Φ := by
  have gz : ∀ y ∉ Ω, Ω.indicator g y = 0 := fun y hy => indicator_of_notMem hy _
  obtain ⟨p0, p1, p2⟩ := o.holF_P (T := T) hβ (by linarith) hg gz
  obtain ⟨q0, q1, q2⟩ := o.bdF_P (T := T) hg gz
  obtain ⟨v0, v1, v2⟩ := o.holF_V hβ (by linarith) hΦ hN (by linarith) (by linarith)
  obtain ⟨w0, w1, w2⟩ := o.bdF_V hΦ hN (by linarith) (by linarith)
  have hb0 : BdF Ω T 0 b := ⟨B, hB, fun s hs x hx => by
    rw [neg_zero, Real.rpow_zero, mul_one]; exact hb s hs x hx⟩
  have h1 : HolF Ω T (θ + 1 / 8) β fun t x => -(o.PR t (Ω.indicator g) x + o.VR Φ t x) :=
    ((p2.mono (by linarith)).add (v2.mono (by linarith))).neg
  have h2 : HolF Ω T (θ + 1 / 8) β fun t x => dot (b t x) (o.P1 t (Ω.indicator g) x + o.V1 Φ t x) :=
    HolF.bil (m := fun p q => dot p q) (fun p q => abs_dot_le p q)
      (fun p q r => (dot_sub_left p q r).symm) (fun p q r => (dot_sub_right p q r).symm) hbH hb0
      ((p1.mono (show 1 / 2 + β ≤ θ + 1 / 8 by linarith)).add (v1.mono (by linarith)))
      (q1.add (w1.mono (by linarith))) (by linarith) (by linarith)
  have h3 : HolF Ω T (θ + 1 / 8) β fun t x => c t x * (o.P0 t (Ω.indicator g) x + o.V0 Φ t x) :=
    HolF.bil (m := fun p q : ℝ => p * q) (fun p q => (norm_mul p q).le)
      (fun p q r => (sub_mul p q r).symm) (fun p q r => (mul_sub p q r).symm) hcH hc
      ((p0.mono (show 3 / 2 * β ≤ 1 / 8 by linarith)).add (v0.mono (by linarith)))
      (q0.add (w0.mono (by linarith))) (by linarith) (by linarith)
  exact (((h1.add h2).add h3).add (hF.mono (by linarith))).congr e

/-- Hölder regularity of the second derivatives -/
private lemma holF_V2 {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (h : Dat Ω T θ N ψ) (hN : 0 ≤ N)
    (hθ : 0 ≤ θ)
    (hH : HolF Ω T γ β ψ) (hγ : θ ≤ γ) (hγ1 : γ < 1) :
    HolF Ω T γ (β / 4) (o.V2 ψ) ∧ BdF Ω T γ (o.V2 ψ) := by
  by_cases hT : 0 < T
  · obtain ⟨L, hL, hH⟩ := hH
    obtain ⟨C, hC, hb⟩ := o.exists_V2_bound T hT β hβ hβ1
    obtain ⟨C', hC', h2⟩ := o.exists_lip_bound
    set E := C * (N * T ^ (γ - θ) + L) with hE
    have hE0 : 0 ≤ E := by positivity
    have hT2 : 0 ≤ T ^ (3 / 2 : ℝ) := by positivity
    set W := 4 * (T ^ (3 / 2 : ℝ) + 1) with hW
    set D := 2 * E + C' * W * N * T ^ (γ - θ) with hD
    have hW0 : 0 ≤ W := by positivity
    have hD0 : 0 ≤ D := by positivity
    have hb' : ∀ t ∈ Ioc 0 T, ∀ s ∈ Ioo 0 t, ∀ x ∈ closure Ω,
        ‖o.P2 (t - s) (ex Ω ψ s) x‖ ≤ E * ((t - s) ^ (-(1 - β / 2)) * s ^ (-γ)) :=
      fun t ht s hs x hx => hb θ N γ L ψ h hN hH hL hγ t ht s hs x hx
    have hi : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
        IntervalIntegrable (fun s => o.P2 (t - s) (ex Ω ψ s) x) volume 0 t := fun t ht x hx =>
      intervalIntegrable_of_le (by linarith) (by linarith) (hθ.trans hγ) hγ1 ht.1
        (tri_slice (k := fun t s x => o.P2 (t - s) (ex Ω ψ s) x) (o.cont_P2 h hN) ht x)
        fun s hs => hb' t ht s hs x hx
    constructor
    · refine (holF_time (K := fun t s x => o.P2 (t - s) (ex Ω ψ s) x)
        (a := (1 - β / 2) + (3 / 2 - (1 - β / 2)) * (β / 4)) (by nlinarith) (by nlinarith)
        (hθ.trans hγ) hγ1 hD0 hi fun t ht s hs x hx y hy => ?_).mono (by nlinarith)
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      have hτ : 0 < t - s := sub_pos.2 hs.2
      have hτT : t - s ≤ T := by linarith [hs.1, ht.2]
      have s1 : 0 ≤ s ^ (-γ) := rpow_nonneg hs.1.le _
      have s2 : s ^ (-θ) ≤ T ^ (γ - θ) * s ^ (-γ) := rpow_le_of_le hs.1 hs'.2 hγ
      have p1 : 0 ≤ (t - s) ^ (-(1 - β / 2)) := by positivity
      have p2 : 0 ≤ (t - s) ^ (-(3 / 2) : ℝ) := by positivity
      have b1 : ‖o.P2 (t - s) (ex Ω ψ s) x - o.P2 (t - s) (ex Ω ψ s) y‖
          ≤ D * s ^ (-γ) * (t - s) ^ (-(1 - β / 2)) := by
        calc _ ≤ E * ((t - s) ^ (-(1 - β / 2)) * s ^ (-γ))
              + E * ((t - s) ^ (-(1 - β / 2)) * s ^ (-γ)) :=
              (norm_sub_le _ _).trans (add_le_add (hb' t ht s hs x hx) (hb' t ht s hs y hy))
          _ = 2 * E * (s ^ (-γ) * (t - s) ^ (-(1 - β / 2))) := by ring
          _ ≤ D * (s ^ (-γ) * (t - s) ^ (-(1 - β / 2))) :=
              mul_le_mul_of_nonneg_right (by
                rw [hD]; linarith [show 0 ≤ C' * W * N * T ^ (γ - θ) by positivity])
                (by positivity)
          _ = _ := by ring
      have b2 : ‖o.P2 (t - s) (ex Ω ψ s) x - o.P2 (t - s) (ex Ω ψ s) y‖
          ≤ D * s ^ (-γ) * (t - s) ^ (-(3 / 2) : ℝ) * ‖x - y‖ := by
        have w := wC_le hτ hτT
        have hpos : 0 ≤ s ^ (-θ) := rpow_nonneg hs.1.le _
        calc _ ≤ C' * wC (t - s) * (N * s ^ (-θ)) * ‖x - y‖ :=
              (h2 _ _ (o.bdd_ex h hN hs') x y _ hτ).2.2.1
          _ ≤ C' * (W * (t - s) ^ (-(3 / 2) : ℝ)) * (N * (T ^ (γ - θ) * s ^ (-γ))) * ‖x - y‖ := by
              gcongr
          _ = (C' * W * N * T ^ (γ - θ)) * (s ^ (-γ) * (t - s) ^ (-(3 / 2) : ℝ) * ‖x - y‖) := by
              ring
          _ ≤ D * (s ^ (-γ) * (t - s) ^ (-(3 / 2) : ℝ) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_right (by rw [hD]; linarith) (by positivity)
          _ = _ := by ring
      refine (interp (a := 1 - β / 2) (β := β / 4) hτ (by linarith) (by linarith) (by positivity)
        (norm_nonneg _) b1 b2).trans
        (le_of_eq (by ring))
    · exact (bdF_time (K := fun t s x => o.P2 (t - s) (ex Ω ψ s) x) (by linarith) (by linarith)
        (hθ.trans hγ) hγ1 hE0 hb').mono (by linarith)
  · exact ⟨⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩⟩

/-- the parametrix on Lipschitz data -/
private lemma lip_data {β M Lg : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {g : EE n → ℝ}
    (hg : Bdd (Ω.indicator g) M) (hgM : ∀ x ∈ closure Ω, |g x| ≤ M) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |g x - g y| ≤ Lg * ‖x - y‖) :
    BdF Ω T (1 / 2) (fun t x => o.P2 t (Ω.indicator g) x) ∧
    HolF Ω T (1 / 2 + β) β (fun t x => o.P2 t (Ω.indicator g) x) ∧
    BdF Ω T 0 (fun t x => o.P1 t (Ω.indicator g) x) ∧
    HolF Ω T (3 / 2 * β) β (fun t x => o.P1 t (Ω.indicator g) x) := by
  by_cases hT : 0 < T
  · obtain ⟨A, hA, hh⟩ := o.exists_holder_bound T hT 1 one_pos le_rfl
    obtain ⟨C', hC', h2⟩ := o.exists_lip_bound
    have hM := hg.nonneg
    have key : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
        ‖o.P1 t (Ω.indicator g) x‖ ≤ A * (Lg + M) * t ^ (-0 : ℝ) ∧
        ‖o.P2 t (Ω.indicator g) x‖ ≤ A * (Lg + M) * t ^ (-(1 / 2) : ℝ) := fun t ht x hx => by
      obtain ⟨-, k1, k2⟩ := hh g M Lg hg hLg x hx (hgM x hx) (fun y hy => by
        rw [Real.rpow_one, norm_sub_rev]; exact hL y (subset_closure hy) x hx) t ht
      norm_num at k1 k2 ⊢
      exact ⟨k1, k2.trans (le_of_eq (by ring))⟩
    have hT2 : 0 ≤ T ^ (3 / 2 : ℝ) := by positivity
    set W := 4 * (T ^ (3 / 2 : ℝ) + 1) with hW
    have hW0 : 0 ≤ W := by positivity
    set D := 2 * (A * (Lg + M)) + C' * W * M with hD
    have hE0 : 0 ≤ A * (Lg + M) := by positivity
    have hD0 : 0 ≤ D := by positivity
    have sup : ∀ {F : Type} [NormedAddCommGroup F] {A' B : F} {w : ℝ}, 0 ≤ w →
        ‖A'‖ ≤ A * (Lg + M) * w → ‖B‖ ≤ A * (Lg + M) * w → ‖A' - B‖ ≤ D * w :=
      fun {F} _ {A' B w} hw h h' => by
        calc _ ≤ A * (Lg + M) * w + A * (Lg + M) * w := (norm_sub_le _ _).trans (add_le_add h h')
          _ = 2 * (A * (Lg + M)) * w := by ring
          _ ≤ D * w := mul_le_mul_of_nonneg_right (by
              rw [hD]; linarith [show 0 ≤ C' * W * M by positivity]) hw
    have lip : ∀ t ∈ Ioc 0 T, ∀ x y : EE n,
        C' * wC t * M * ‖x - y‖ ≤ D * t ^ (-(3 / 2) : ℝ) * ‖x - y‖ := fun t ht x y => by
      have w := wC_le ht.1 ht.2
      have p2 : 0 ≤ t ^ (-(3 / 2) : ℝ) := rpow_nonneg ht.1.le _
      calc _ ≤ C' * (W * t ^ (-(3 / 2) : ℝ)) * M * ‖x - y‖ := by gcongr
        _ = (C' * W * M) * (t ^ (-(3 / 2) : ℝ) * ‖x - y‖) := by ring
        _ ≤ D * (t ^ (-(3 / 2) : ℝ) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_right (by rw [hD]; linarith) (by positivity)
        _ = _ := by ring
    refine ⟨⟨_, hE0, fun t ht x hx => (key t ht x hx).2⟩, ⟨D, hD0, fun t ht x hx y hy => ?_⟩,
      ⟨_, hE0, fun t ht x hx => (key t ht x hx).1⟩, ⟨D, hD0, fun t ht x hx y hy => ?_⟩⟩
    · have := interp (a := 1 / 2) ht.1 hβ hβ1 hD0 (norm_nonneg (x - y))
        (sup (rpow_nonneg ht.1.le _) (key t ht x hx).2 (key t ht y hy).2)
        ((h2 _ _ hg x y t ht.1).2.2.1.trans (lip t ht x y))
      rwa [show (3 / 2 - 1 / 2 : ℝ) * β = β by ring] at this
    · have := interp (a := 0) ht.1 hβ hβ1 hD0 (norm_nonneg (x - y))
        (sup (rpow_nonneg ht.1.le _) (key t ht x hx).1 (key t ht y hy).1)
        ((h2 _ _ hg x y t ht.1).2.1.trans (lip t ht x y))
      rwa [zero_add, sub_zero] at this
  · exact ⟨⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩,
      ⟨0, le_rfl, fun s hs => absurd (hs.1.trans_le hs.2) hT⟩⟩

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set

/-- Fubini on the time triangle for singular kernels -/
private lemma tri_swap {q : ℝ → ℝ → ℝ} {t a b C : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 ≤ b)
    (hb1 : b < 1)
    (hq : ContinuousOn (fun p : ℝ × ℝ => q p.1 p.2) {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ t})
    (hB : ∀ r s, 0 < s → s < r → r ≤ t → |q r s| ≤ C * ((r - s) ^ (-a) * s ^ (-b))) :
    ∫ s in (0 : ℝ)..t, ∫ r in s..t, q r s = ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, q r s := by
  set ν : Measure ℝ := volume.restrict (Ioo 0 t) with hν
  set A : Set (ℝ × ℝ) := {p | p.2 < p.1} with hA
  have mA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  set Q : ℝ × ℝ → ℝ := A.indicator fun p => q p.1 p.2 with hQ
  have hs1 : ∀ r ∈ Ioo 0 t, ∀ s ∈ Ioo 0 r, ‖q r s‖ ≤ C * ((r - s) ^ (-a) * s ^ (-b)) :=
    fun r hr s hs => hB r s hs.1 hs.2 hr.2.le
  have cs : ∀ r ∈ Ioo 0 t, ContinuousOn (q r) (Ioo 0 r) := fun r hr =>
    hq.comp (f := fun s => (r, s)) (by fun_prop) fun s hs => ⟨hs.1, hs.2, hr.2.le⟩
  have is1 : ∀ r ∈ Ioo 0 t, IntegrableOn (q r) (Ioo 0 r) := fun r hr => by
    have h1 := intervalIntegrable_of_le ha ha1 hb hb1 hr.1 (cs r hr) (hs1 r hr)
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le] at h1
  have e1 : ∀ r, (fun s => Q (r, s)) = (Iio r).indicator (q r) := fun r => by
    ext s; simp only [hQ, hA, indicator, mem_ofPred_eq, mem_Iio]
  have e2 : ∀ s, (fun r => Q (r, s)) = (Ioi s).indicator fun r => q r s := fun s => by
    ext r; simp only [hQ, hA, indicator, mem_ofPred_eq, mem_Ioi]
  have r1 : ∀ r ∈ Ioo 0 t, ν.restrict (Iio r) = volume.restrict (Ioo 0 r) := fun r hr => by
    rw [hν, Measure.restrict_restrict measurableSet_Iio]
    congr 1; ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hr.2⟩⟩
  have r2 : ∀ s ∈ Ioo 0 t, ν.restrict (Ioi s) = volume.restrict (Ioo s t) := fun s hs => by
    rw [hν, Measure.restrict_restrict measurableSet_Ioi]
    congr 1; ext r; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs.1.trans h.1, h.2⟩⟩
  have mQ : AEStronglyMeasurable Q (ν.prod ν) := by
    rw [hν, Measure.prod_restrict, hQ, aestronglyMeasurable_indicator_iff mA,
      Measure.restrict_restrict mA]
    refine (hq.mono ?_).aestronglyMeasurable
      (mA.inter (measurableSet_Ioo.prod measurableSet_Ioo))
    rintro ⟨r, s⟩ ⟨h1, h2, h3⟩
    exact ⟨h3.1, h1, h2.2.le⟩
  have iQ : Integrable Q (ν.prod ν) := by
    refine (integrable_prod_iff mQ).2 ⟨?_, ?_⟩
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
      rw [e1 r, integrable_indicator_iff measurableSet_Iio, IntegrableOn, r1 r hr]
      exact is1 r hr
    · have hd : Integrable (fun r : ℝ => C * Ib a b * r ^ (1 - a - b)) ν := by
        have h1 : IntervalIntegrable (fun r : ℝ => r ^ (1 - a - b)) volume 0 t :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at h1
        exact h1.const_mul _
      refine hd.mono' mQ.norm.integral_prod_right' ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
      have h2 : (fun s => ‖Q (r, s)‖) = (Iio r).indicator fun s => ‖q r s‖ := by
        ext s; rw [show Q (r, s) = (Iio r).indicator (q r) s from congrFun (e1 r) s]
        exact norm_indicator_eq_indicator_norm _ _
      rw [h2, integral_indicator measurableSet_Iio, r1 r hr, ← time_eq hr.1.le]
      exact norm_time_le ha ha1 hb hb1 hr.1 fun s hs => by rw [norm_norm]; exact hs1 r hr s hs
  have key := integral_integral_swap (f := fun r s => Q (r, s)) iQ
  have k1 : ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, q r s = ∫ r, ∫ s, Q (r, s) ∂ν ∂ν := by
    rw [time_eq ht.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [e1 r, integral_indicator measurableSet_Iio, r1 r hr, ← time_eq hr.1.le]
  have k2 : ∫ s in (0 : ℝ)..t, ∫ r in s..t, q r s = ∫ s, ∫ r, Q (r, s) ∂ν ∂ν := by
    rw [time_eq ht.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [e2 s, integral_indicator measurableSet_Ioi, r2 s hs,
      intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo]
  rw [k1, k2, key]

/-- absorption of a small multiple of an unknown bound -/
private lemma absorb {Y : Type*} {S : Set Y} {f wt : Y → ℝ} {P0 A : ℝ}
    (h0 : ∀ y ∈ S, f y ≤ P0 * wt y) (hP0 : 0 ≤ P0) (hA : 0 ≤ A) (hwt : ∀ y ∈ S, 0 ≤ wt y)
    (h : ∀ P, 0 ≤ P → (∀ y ∈ S, f y ≤ P * wt y) → ∀ y ∈ S, f y ≤ (A + P / 2) * wt y) :
    ∀ y ∈ S, f y ≤ 2 * A * wt y := by
  have key : ∀ j : ℕ, ∀ y ∈ S, f y ≤ (2 * A + P0 * (1 / 2) ^ j) * wt y := by
    intro j
    induction j with
    | zero => exact fun y hy => (h0 y hy).trans (mul_le_mul_of_nonneg_right (by
        rw [pow_zero, mul_one]; linarith) (hwt y hy))
    | succ j ih =>
        intro y hy
        refine (h _ (by positivity) ih y hy).trans (le_of_eq ?_)
        rw [pow_succ]; ring
  intro y hy
  have l1 : Tendsto (fun j : ℕ => (2 * A + P0 * (1 / 2 : ℝ) ^ j) * wt y) atTop
      (𝓝 ((2 * A + P0 * 0) * wt y)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul P0
      |>.const_add _).mul_const _
  rw [mul_zero, add_zero] at l1
  exact ge_of_tendsto' l1 fun j => key j y hy

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma abs_tr_le (B : Bil n) : |tr B| ≤ ‖trL n‖ * ‖B‖ := by
  rw [← trL_apply, ← Real.norm_eq_abs]; exact (trL n).le_opNorm B

private lemma slice_x {F : Type*} [NormedAddCommGroup F] {S : Set ℝ} {ψ : ℝ → EE n → F}
    (hc : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (S ×ˢ closure Ω)) {x : EE n}
    (hx : x ∈ closure Ω) : ContinuousOn (fun s => ψ s x) S :=
  hc.comp (f := fun s => (s, x)) (by fun_prop) fun _ hs => ⟨hs, hx⟩

private lemma slice_t {F : Type*} [NormedAddCommGroup F] {S : Set ℝ} {ψ : ℝ → EE n → F}
    (hc : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (S ×ˢ closure Ω)) {t : ℝ}
    (ht : t ∈ S) : ContinuousOn (ψ t) (closure Ω) :=
  hc.comp (f := fun x => (t, x)) (by fun_prop) fun _ hx => ⟨ht, hx⟩

private lemma int_of_BdF {T θ : ℝ} {ψ : ℝ → EE n → ℝ}
    (hc : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (Ioc 0 T ×ˢ closure Ω))
    (hb : BdF Ω T θ ψ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n}
    (hx : x ∈ closure Ω) : IntervalIntegrable (fun s => ψ s x) volume 0 t := by
  obtain ⟨N, hN, hb⟩ := hb
  refine intervalIntegrable_of_le (a := 0) (C := N) le_rfl one_pos hθ hθ1 ht.1
    ((slice_x hc hx).mono fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩) fun s hs => ?_
  rw [neg_zero, Real.rpow_zero, one_mul]
  exact hb s ⟨hs.1, hs.2.le.trans ht.2⟩ x hx

namespace Geo

variable (o : Geo Ω)

section time

variable {T θ N γ β L : ℝ} {ψ : ℝ → EE n → ℝ}

private lemma contOn_trV2 (hN : 0 ≤ N) (h : Dat Ω T θ N ψ) (hθ : 0 ≤ θ)
    (hH : Hol Ω T γ β L ψ) (hL : 0 ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : θ ≤ γ) (hγ1 : γ < 1) :
    ContinuousOn (fun p : ℝ × EE n => tr (o.V2 ψ p.1 p.2)) (Ioc 0 T ×ˢ closure Ω) := by
  simp only [← trL_apply]
  exact (trL n).continuous.comp_continuousOn
    (o.continuousOn_V2 hN h hθ hH hL hβ hβ1 hγ hγ1)

/-- the integrated heat equation for the volume potential -/
private lemma time_id (hN : 0 ≤ N) (h : Dat Ω T θ N ψ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hH : Hol Ω T γ β L ψ) (hL : 0 ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : θ ≤ γ) (hγ1 : γ < 1)
    {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n} (hx : x ∈ closure Ω) :
    o.V0 ψ t x = ∫ r in (0 : ℝ)..t, (ψ r x + (tr (o.V2 ψ r x) + o.VR ψ r x)) := by
  have ht0 : 0 < t := ht.1
  have hT : 0 < T := ht0.trans_le ht.2
  obtain ⟨C, hC, hb⟩ := o.exists_V_bound T hT
  obtain ⟨C2, hC2, hb2⟩ := o.exists_V2_bound T hT β hβ hβ1
  obtain ⟨A, hA, hh⟩ := o.exists_holder_bound T hT β hβ hβ1
  set E := C2 * (N * T ^ (γ - θ) + L) with hE
  have hE0 : 0 ≤ E := by positivity
  set Cq := ‖trL n‖ * E + C * N * (T ^ (1 - β / 2 - 1 / 2) * T ^ (γ - θ)) with hCq
  set q : ℝ → ℝ → ℝ := fun r s => tr (o.P2 (r - s) (ex Ω ψ s) x) + o.PR (r - s) (ex Ω ψ s) x with hq
  have hsT : ∀ s ∈ Ioo 0 t, s ∈ Ioc 0 T := fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩
  have qB : ∀ r s, 0 < s → s < r → r ≤ t →
      |q r s| ≤ Cq * ((r - s) ^ (-(1 - β / 2)) * s ^ (-γ)) := by
    intro r s h1 h2 h3
    have hr : r ∈ Ioc 0 T := ⟨h1.trans h2, h3.trans ht.2⟩
    have hτ : 0 < r - s := sub_pos.2 h2
    have b1 := hb2 θ N γ L ψ h hN hH hL hγ r hr s ⟨h1, h2⟩ x hx
    have b2 := (hb θ N ψ h hN r hr s ⟨h1, h2⟩ x hx).2.2
    have e1 := rpow_le_of_le hτ (show r - s ≤ T by linarith [hr.2])
      (show (1 / 2 : ℝ) ≤ 1 - β / 2 by linarith)
    have e2 := rpow_le_of_le h1 (h2.le.trans hr.2) hγ
    have p1 : 0 ≤ (r - s) ^ (-(1 / 2) : ℝ) := by positivity
    have p2 : 0 ≤ s ^ (-θ) := by positivity
    have p3 : 0 ≤ (r - s) ^ (-(1 - β / 2)) := by positivity
    calc |q r s| ≤ ‖trL n‖ * (E * ((r - s) ^ (-(1 - β / 2)) * s ^ (-γ)))
          + C * N * ((T ^ (1 - β / 2 - 1 / 2) * (r - s) ^ (-(1 - β / 2)))
            * (T ^ (γ - θ) * s ^ (-γ))) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_tr_le _).trans
            (mul_le_mul_of_nonneg_left b1 (norm_nonneg _))) (b2.trans ?_))
          gcongr
      _ = _ := by rw [hCq]; ring
  have qc : ContinuousOn (fun p : ℝ × ℝ => q p.1 p.2) {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ t} := by
    have m : MapsTo (fun p : ℝ × ℝ => (p, x)) {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ t}
        (Tri T ×ˢ univ) := fun p hp => ⟨⟨hp.1, hp.2.1, hp.2.2.trans ht.2⟩, mem_univ _⟩
    have c : ContinuousOn (fun p : ℝ × ℝ => (p, x)) {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ t} := by
      fun_prop
    have k1 := (trL n).continuous.comp_continuousOn ((o.cont_P2 h hN).comp c m)
    have k2 := (o.cont_PR h hN).comp c m
    simp only [hq, ← trL_apply]
    exact k1.add k2
  -- integration of the kernel in the outer time
  have step1 : ∀ s ∈ Ioo 0 t, ∫ r in s..t, q r s = o.P0 (t - s) (ex Ω ψ s) x - ψ s x := by
    intro s hs
    have hB := o.bdd_ex h hN (hsT s hs)
    have hd : ∀ r, s < r → HasDerivAt (fun r => o.P0 (r - s) (ex Ω ψ s) x) (q r s) r :=
      fun r hr => (o.hasDerivAt_P0_time (sub_pos.2 hr) hB x).comp_sub_const r s
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.2
      (fun r hr => hd r hr.1) ?_ ?_ ?_
    · have h1 : IntervalIntegrable (fun r : ℝ => (r - s) ^ (-(1 - β / 2))) volume s t := by
        have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - s)
          (r := -(1 - β / 2)) (by linarith)).comp_sub_right s
        rwa [zero_add, sub_add_cancel] at this
      have h2 := h1.const_mul (Cq * s ^ (-γ))
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le] at h2 ⊢
      have h3 : ∀ r ∈ Ioo s t, ‖q r s‖ ≤ Cq * s ^ (-γ) * (r - s) ^ (-(1 - β / 2)) := fun r hr =>
        (qB r s hs.1 hr.1 hr.2.le).trans (le_of_eq (by ring))
      refine Integrable.mono' h2 ?_ ((ae_restrict_mem measurableSet_Ioo).mono h3)
      have h4 : ContinuousOn (fun r => q r s) (Ioo s t) :=
        qc.comp (f := fun r => (r, s)) (by fun_prop) fun r hr => ⟨hs.1, hr.1, hr.2.le⟩
      exact h4.aestronglyMeasurable measurableSet_Ioo
    · have hs' := hsT s hs
      have hM : 0 ≤ N * s ^ (-θ) := mul_nonneg hN (rpow_nonneg hs.1.le _)
      have q1 : 0 ≤ L * s ^ (-γ) := mul_nonneg hL (rpow_nonneg hs.1.le _)
      have l1 : Tendsto (fun r => A * (L * s ^ (-γ) * (r - s) ^ (β / 2)
          + N * s ^ (-θ) * (r - s) ^ (1 / 2 : ℝ))) (𝓝[>] s) (𝓝 0) := by
        have c1 : Continuous fun r : ℝ => A * (L * s ^ (-γ) * (r - s) ^ (β / 2)
            + N * s ^ (-θ) * (r - s) ^ (1 / 2 : ℝ)) := by
          have h1 : Continuous fun r : ℝ => (r - s) ^ (β / 2) :=
            (continuous_id.sub continuous_const).rpow_const fun _ => Or.inr (by linarith)
          have h2 : Continuous fun r : ℝ => (r - s) ^ (1 / 2 : ℝ) :=
            (continuous_id.sub continuous_const).rpow_const fun _ => Or.inr (by norm_num)
          fun_prop
        have := (c1.tendsto s).mono_left (nhdsWithin_le_nhds (s := Ioi s))
        rwa [sub_self, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num), mul_zero,
          mul_zero, add_zero, mul_zero] at this
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
        fun _ => norm_nonneg _) ?_ l1)
      filter_upwards [Ioo_mem_nhdsGT hs.2] with r hr
      exact (hh (ψ s) _ _ hB q1 x hx (h.b s hs' x hx) (fun y hy => by
        rw [norm_sub_rev]; exact hH s hs' y (subset_closure hy) x hx) (r - s)
          ⟨sub_pos.2 hr.1, by linarith [hr.2, hs.1, ht.2]⟩).1
    · exact (hd t hs.2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hγ0 : 0 ≤ γ := hθ.trans hγ
  have iP := (o.int_V h hN hθ hθ1 ht hx).1
  have iψ : IntervalIntegrable (fun s => ψ s x) volume 0 t :=
    int_of_BdF h.c ⟨N, hN, fun s hs x hx => h.b s hs x hx⟩ hθ hθ1 ht hx
  have hH' : HolF Ω T γ β ψ := ⟨L, hL, fun s hs x hx y hy => hH s hs x hx y hy⟩
  have i2 : IntervalIntegrable (fun r => tr (o.V2 ψ r x)) volume 0 t := by
    refine int_of_BdF (ψ := fun r x => tr (o.V2 ψ r x))
      (o.contOn_trV2 hN h hθ hH hL hβ hβ1 hγ hγ1) ?_ hγ0 hγ1 ht hx
    obtain ⟨N', hN', k⟩ := (o.holF_V2 hβ hβ1 h hN hθ hH' hγ hγ1).2
    exact ⟨‖trL n‖ * N', by positivity, fun s hs x hx => (abs_tr_le _).trans
      ((mul_le_mul_of_nonneg_left (k s hs x hx) (norm_nonneg _)).trans (le_of_eq (by ring)))⟩
  have iR : IntervalIntegrable (fun r => o.VR ψ r x) volume 0 t :=
    int_of_BdF (o.continuousOn_VR hN h hθ hθ1)
      ((o.bdF_V h hN hθ hθ1).2.2.mono (show θ + 1 / 2 - 1 ≤ θ by linarith)) hθ hθ1 ht hx
  have sw := tri_swap ht0 (by linarith) (by linarith) hγ0 hγ1 qc qB
  have inner : ∀ r ∈ Ioo 0 t, ∫ s in (0 : ℝ)..r, q r s = tr (o.V2 ψ r x) + o.VR ψ r x := by
    intro r hr
    have hr' : r ∈ Ioc 0 T := ⟨hr.1, hr.2.le.trans ht.2⟩
    have j2 : IntervalIntegrable (fun s => o.P2 (r - s) (ex Ω ψ s) x) volume 0 r :=
      intervalIntegrable_of_le (by linarith) (by linarith) hγ0 hγ1 hr.1
        (tri_slice (k := fun t s x => o.P2 (t - s) (ex Ω ψ s) x) (o.cont_P2 h hN) hr' x)
        fun s hs => hb2 θ N γ L ψ h hN hH hL hγ r hr' s hs x hx
    have j3 := (o.int_V h hN hθ hθ1 hr' hx).2.2
    have j4 : IntervalIntegrable (fun s => tr (o.P2 (r - s) (ex Ω ψ s) x)) volume 0 r := by
      simp only [← trL_apply]
      exact ⟨(trL n).integrable_comp j2.1, (trL n).integrable_comp j2.2⟩
    rw [hq, intervalIntegral.integral_add j4 j3]
    congr 1
    simp only [← trL_apply]
    exact (trL n).intervalIntegral_comp_comm j2
  have o1 : ∫ s in (0 : ℝ)..t, ∫ r in s..t, q r s = o.V0 ψ t x - ∫ s in (0 : ℝ)..t, ψ s x := by
    rw [V0, ← intervalIntegral.integral_sub iP iψ, time_eq ht0.le, time_eq ht0.le]
    exact setIntegral_congr_fun measurableSet_Ioo step1
  have o2 : ∫ r in (0 : ℝ)..t, ∫ s in (0 : ℝ)..r, q r s
      = ∫ r in (0 : ℝ)..t, (tr (o.V2 ψ r x) + o.VR ψ r x) := by
    rw [time_eq ht0.le, time_eq ht0.le]
    exact setIntegral_congr_fun measurableSet_Ioo inner
  rw [intervalIntegral.integral_add iψ (i2.add iR), ← o2, ← sw, o1]; ring

private lemma hasDerivAt_V0_time (hN : 0 ≤ N) (h : Dat Ω T θ N ψ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hH : Hol Ω T γ β L ψ) (hL : 0 ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : θ ≤ γ) (hγ1 : γ < 1)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {x : EE n} (hx : x ∈ closure Ω) :
    HasDerivAt (fun s => o.V0 ψ s x) (ψ t x + (tr (o.V2 ψ t x) + o.VR ψ t x)) t := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hγ0 : 0 ≤ γ := hθ.trans hγ
  have hH' : HolF Ω T γ β ψ := ⟨L, hL, fun s hs x hx y hy => hH s hs x hx y hy⟩
  have cG : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2 + (tr (o.V2 ψ p.1 p.2) + o.VR ψ p.1 p.2))
      (Ioc 0 T ×ˢ closure Ω) := h.c.add ((o.contOn_trV2 hN h hθ hH hL hβ hβ1 hγ hγ1).add
        (o.continuousOn_VR hN h hθ hθ1))
  have hint : IntervalIntegrable (fun r => ψ r x + (tr (o.V2 ψ r x) + o.VR ψ r x)) volume 0 t := by
    refine int_of_BdF (θ := γ) (ψ := fun r x => ψ r x + (tr (o.V2 ψ r x) + o.VR ψ r x)) cG
      ?_ hγ0 hγ1 ht' hx
    obtain ⟨N', hN', k⟩ := (o.holF_V2 hβ hβ1 h hN hθ hH' hγ hγ1).2
    have a1 : BdF Ω T γ fun r x => tr (o.V2 ψ r x) :=
      ⟨‖trL n‖ * N', by positivity, fun s hs x hx => (abs_tr_le _).trans
        ((mul_le_mul_of_nonneg_left (k s hs x hx) (norm_nonneg _)).trans (le_of_eq (by ring)))⟩
    have a2 : BdF Ω T θ ψ := ⟨N, hN, fun s hs x hx => h.b s hs x hx⟩
    exact (a2.mono hγ).add (a1.add
      ((o.bdF_V h hN hθ hθ1).2.2.mono (show θ + 1 / 2 - 1 ≤ γ by linarith)))
  have cs := (slice_x (ψ := fun r x => ψ r x + (tr (o.V2 ψ r x) + o.VR ψ r x)) cG hx).mono
    Ioo_subset_Ioc_self
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    (cs.stronglyMeasurableAtFilter isOpen_Ioo t ht) (cs.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact o.time_id hN h hθ hθ1 hH hL hβ hβ1 hγ hγ1 ⟨hs.1, hs.2.le⟩ hx

end time

/-- the parametrix approximates continuous data uniformly -/
private lemma P0_init {g : EE n → ℝ} (hg : ContinuousOn g (closure Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ x ∈ closure Ω, |o.P0 t (Ω.indicator g) x - g x| ≤ ε := by
  have hK := o.dom.isCompact_closure
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  have gb : ∀ x ∈ closure Ω, |g x| ≤ M' := fun x hx => (hM x hx).trans (le_max_left _ _)
  obtain ⟨C, hC, hk⟩ := o.exists_GA_bound
  obtain ⟨A, hA, hu⟩ := o.exists_unit_bound 1 one_pos
  set ε1 := ε / (3 * C) with hε1
  have hε10 : 0 < ε1 := by positivity
  obtain ⟨δ1, hδ1, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg) ε1 hε10
  set L := 2 * M' / δ1 with hL
  have hL0 : 0 ≤ L := by positivity
  have mod : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |g y - g x| ≤ ε1 + L * ‖x - y‖ := by
    intro x hx y hy
    by_cases h : dist y x < δ1
    · have h1 := (huc y hy x hx h).le
      rw [Real.dist_eq] at h1
      have : 0 ≤ L * ‖x - y‖ := by positivity
      linarith
    · rw [dist_eq_norm, norm_sub_rev, not_lt] at h
      have h2 : 2 * M' ≤ L * ‖x - y‖ := by
        rw [hL, div_mul_eq_mul_div, le_div_iff₀ hδ1]; gcongr
      have h3 : |g y - g x| ≤ M' + M' := (abs_sub _ _).trans (add_le_add (gb y hy) (gb x hx))
      linarith
  have hB : Bdd (Ω.indicator g) M' := by
    refine ⟨(aestronglyMeasurable_indicator_iff o.measurableSet).2
      ((hg.mono subset_closure).aestronglyMeasurable o.measurableSet), fun y => ?_⟩
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]; exact gb y (subset_closure hy)
    · rw [indicator_of_notMem hy, abs_zero]; exact hM0
  set Q := C * L * (cG n * (2 * √18)) + M' * A with hQ
  have hc := cG_pos (n := n)
  have hQ0 : 0 ≤ Q := by positivity
  have hs18 : (0 : ℝ) ≤ √18 := sqrt_nonneg _
  refine ⟨min 1 ((ε / (3 * (Q + 1))) ^ 2), by positivity, fun t ht x hx => ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t ∈ Ioc 0 1 := ⟨ht0, ht.2.le.trans (min_le_left _ _)⟩
  have hsq : √t ≤ ε / (3 * (Q + 1)) :=
    Real.sqrt_le_iff.2 ⟨by positivity, ht.2.le.trans (min_le_right _ _)⟩
  have e0 := (o.P_sub_mul ht0 hB o.bdd_one (g x) x).1
  set h : EE n → ℝ := fun y => Ω.indicator g y - g x * o.one y with hh
  have hhB : Bdd h (M' + |g x| * 1) := hB.sub_mul o.bdd_one (g x)
  have h0 : ∀ y ∉ Ω, h y = 0 := fun y hy => by
    simp only [hh, indicator_of_notMem hy, o.one_not_mem hy, mul_zero, sub_zero]
  have h36 : 0 < 18 * t := by positivity
  have hp : ∀ y, |h y| * G (18 * t) (x - y) ≤ ε1 * G (18 * t) (x - y)
      + L * (cG n * (2 * √(18 * t))) * G (2 * (18 * t)) (x - y) := by
    intro y
    have p1 := G_nonneg h36 (x - y)
    have p2 := G_nonneg (show 0 < 2 * (18 * t) by positivity) (x - y)
    have m1 := rpow_mul_G_le h36 one_pos le_rfl (x - y)
    rw [Real.rpow_one, Real.rpow_one] at m1
    by_cases hy : y ∈ Ω
    · have : |h y| ≤ ε1 + L * ‖x - y‖ := by
        simp only [hh, indicator_of_mem hy, o.one_mem hy, mul_one]
        exact mod x hx y (subset_closure hy)
      calc _ ≤ (ε1 + L * ‖x - y‖) * G (18 * t) (x - y) := by gcongr
        _ = ε1 * G (18 * t) (x - y) + L * (‖x - y‖ * G (18 * t) (x - y)) := by ring
        _ ≤ _ := by rw [mul_assoc L]; gcongr
    · rw [h0 y hy, abs_zero, zero_mul]; positivity
  have h36' : 0 < 2 * (18 * t) := by positivity
  have ga : GA (18 * t) h x ≤ ε1 + L * (cG n * (2 * √(18 * t))) := by
    have i1 := (integrable_G_sub h36 x).const_mul ε1
    have i2 := (integrable_G_sub h36' x).const_mul (L * (cG n * (2 * √(18 * t))))
    refine (integral_mono (integrable_abs_mul_G h36 hhB x) (i1.add i2) hp).trans (le_of_eq ?_)
    rw [integral_add' i1 i2, integral_const_mul, integral_const_mul, integral_G_sub h36,
      integral_G_sub h36', mul_one, mul_one]
  have b1 := (hk h _ hhB h0 x hx t ht0).1.trans (mul_le_mul_of_nonneg_left ga (by linarith))
  have b2 := (hu t ht1 x hx).1
  rw [← Real.sqrt_eq_rpow] at b2
  have e1 : o.P0 t (Ω.indicator g) x - g x = o.P0 t h x + g x * (o.P0 t o.one x - 1) := by
    rw [e0]; ring
  have hq1 : √(18 * t) = √18 * √t := Real.sqrt_mul (by norm_num) t
  have e3 : C * ε1 = ε / 3 := by rw [hε1]; field_simp
  have hst : 0 ≤ √t := sqrt_nonneg _
  calc |o.P0 t (Ω.indicator g) x - g x|
      ≤ C * (ε1 + L * (cG n * (2 * √(18 * t)))) + M' * (A * √t) := by
        rw [e1]
        refine (abs_add_le _ _).trans (add_le_add b1 ?_)
        rw [abs_mul]; exact mul_le_mul (gb x hx) b2 (abs_nonneg _) hM0
    _ = ε / 3 + Q * √t := by rw [mul_add, e3, hq1, hQ]; ring
    _ ≤ ε / 3 + (Q + 1) * (ε / (3 * (Q + 1))) := by
        gcongr; linarith
    _ = ε / 3 + ε / 3 := by congr 1; field_simp
    _ ≤ ε := by linarith

/-- classical solutions of a Neumann problem with prescribed time derivative -/
private structure Cls (T : ℝ) (U : ℝ → EE n → ℝ) (U1 : ℝ → EE n → EE n →L[ℝ] ℝ)
    (U2 : ℝ → EE n → Bil n)
    (R : ℝ → EE n → ℝ) : Prop where
  c0 : ContinuousOn (fun p : ℝ × EE n => U p.1 p.2) (Icc 0 T ×ˢ closure Ω)
  c1 : ContinuousOn (fun p : ℝ × EE n => U1 p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  c2 : ContinuousOn (fun p : ℝ × EE n => U2 p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  cR : ContinuousOn (fun p : ℝ × EE n => R p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  d1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, HasFDerivWithinAt (U t) (U1 t x) (closure Ω) x
  d2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, HasFDerivWithinAt (U1 t) (U2 t x) (closure Ω) x
  dt : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, HasDerivAt (fun s => U s x) (R t x) t
  bU : ∀ t ∈ Ioc 0 T, ∀ x ∈ frontier Ω, U1 t x (o.nu x) = 0

/-- the solution with initial value `g` and density `Φ` -/
private noncomputable def So (g : EE n → ℝ) (Φ : ℝ → EE n → ℝ) (t : ℝ) (x : EE n) : ℝ :=
  if t ≤ 0 then g x else o.P0 t (Ω.indicator g) x + o.V0 Φ t x

private noncomputable def So1 (g : EE n → ℝ) (Φ : ℝ → EE n → ℝ) (t : ℝ) (x : EE n) : EE n →L[ℝ] ℝ :=
  o.P1 t (Ω.indicator g) x + o.V1 Φ t x

private noncomputable def So2 (g : EE n → ℝ) (Φ : ℝ → EE n → ℝ) (t : ℝ) (x : EE n) : Bil n :=
  o.P2 t (Ω.indicator g) x + o.V2 Φ t x

private lemma So_pos {g : EE n → ℝ} {Φ : ℝ → EE n → ℝ} {t : ℝ} (ht : 0 < t) (x : EE n) :
    o.So g Φ t x = o.P0 t (Ω.indicator g) x + o.V0 Φ t x := ite_eq_right (not_le.2 ht)

private lemma So_zero {g : EE n → ℝ} {Φ : ℝ → EE n → ℝ} (x : EE n) : o.So g Φ 0 x = g x :=
  ite_eq_left le_rfl

include o in
private lemma bdd_ind {g : EE n → ℝ} (hg : ContinuousOn g (closure Ω)) {M : ℝ}
    (hM : ∀ x ∈ closure Ω, |g x| ≤ M) : Bdd (Ω.indicator g) M := by
  refine ⟨(aestronglyMeasurable_indicator_iff o.measurableSet).2
    ((hg.mono subset_closure).aestronglyMeasurable o.measurableSet), fun y => ?_⟩
  obtain ⟨z, hz⟩ := o.dom.ne
  by_cases hy : y ∈ Ω
  · rw [indicator_of_mem hy]; exact hM y (subset_closure hy)
  · rw [indicator_of_notMem hy, abs_zero]
    exact (abs_nonneg _).trans (hM z (subset_closure hz))

/-- the density gives a classical solution -/
private theorem cls_So {T θ N γ β L M : ℝ} {g : EE n → ℝ} {Φ : ℝ → EE n → ℝ}
    {b : ℝ → EE n → EE n →L[ℝ] ℝ}
    {c F : ℝ → EE n → ℝ} (hg : ContinuousOn g (closure Ω)) (hM : ∀ x ∈ closure Ω, |g x| ≤ M)
    (hN : 0 ≤ N) (h : Dat Ω T θ N Φ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hH : Hol Ω T γ β L Φ) (hL : 0 ≤ L) (hβ : 0 < β) (hβ1 : β ≤ 1) (hγ : θ ≤ γ) (hγ1 : γ < 1)
    (e : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
        Φ t x = -(o.PR t (Ω.indicator g) x + o.VR Φ t x)
          + dot (b t x) (o.P1 t (Ω.indicator g) x + o.V1 Φ t x)
          + c t x * (o.P0 t (Ω.indicator g) x + o.V0 Φ t x) + F t x) :
    o.Cls T (o.So g Φ) (o.So1 g Φ) (o.So2 g Φ) fun t x =>
      tr (o.So2 g Φ t x) + (dot (b t x) (o.So1 g Φ t x) + c t x * o.So g Φ t x + F t x) := by
  have hB := o.bdd_ind hg hM
  have sS : Ioc 0 T ×ˢ closure Ω ⊆ Ioi 0 ×ˢ (univ : Set (EE n)) :=
    prod_mono (fun t ht => ht.1) (subset_univ _)
  have cP : ContinuousOn (fun p : ℝ × EE n => o.P0 p.1 (Ω.indicator g) p.2 + o.V0 Φ p.1 p.2)
      (Ioc 0 T ×ˢ closure Ω) :=
    ((o.continuousOn_P0 hB).mono sS).add (o.continuousOn_V0 hN h hθ hθ1)
  have c1 : ContinuousOn (fun p : ℝ × EE n => o.So1 g Φ p.1 p.2) (Ioc 0 T ×ˢ closure Ω) :=
    ((o.continuousOn_P1 hB).mono sS).add (o.continuousOn_V1 hN h hθ hθ1)
  have c2 : ContinuousOn (fun p : ℝ × EE n => o.So2 g Φ p.1 p.2) (Ioc 0 T ×ˢ closure Ω) :=
    ((o.continuousOn_P2 hB).mono sS).add (o.continuousOn_V2 hN h hθ hH hL hβ hβ1 hγ hγ1)
  have ctr : Continuous (tr : Bil n → ℝ) := by
    have : (tr : Bil n → ℝ) = trL n := funext fun B => (trL_apply B).symm
    rw [this]; exact (trL n).continuous
  have cS : ContinuousOn (fun p : ℝ × EE n => o.So g Φ p.1 p.2) (Ioc 0 T ×ˢ closure Ω) :=
    cP.congr fun p hp => o.So_pos hp.1.1 p.2
  -- the right-hand side in terms of the density
  have eR : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
      tr (o.So2 g Φ t x) + (dot (b t x) (o.So1 g Φ t x) + c t x * o.So g Φ t x + F t x)
      = (tr (o.P2 t (Ω.indicator g) x) + o.PR t (Ω.indicator g) x)
        + (Φ t x + (tr (o.V2 Φ t x) + o.VR Φ t x)) := by
    intro t ht x hx
    rw [So2, So1, o.So_pos ht.1, tr_add', e t ht x hx]; ring
  refine ⟨?_, c1, c2, ?_, fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht x hx => ?_,
    fun t ht x hx => ?_⟩
  · rintro ⟨t0, x0⟩ ⟨ht0, hx0⟩
    replace ht0 : t0 ∈ Icc 0 T := ht0
    replace hx0 : x0 ∈ closure Ω := hx0
    rcases ht0.1.eq_or_lt with h0 | h0
    · subst h0
      by_cases hT : 0 < T
      swap
      · refine ((hg.comp (f := Prod.snd) (s := Icc 0 T ×ˢ closure Ω) (by fun_prop)
          fun p hp => hp.2).congr fun p hp => ?_) (0, x0) ⟨ht0, hx0⟩
        exact ite_eq_left (hp.1.2.trans (not_lt.1 hT))
      obtain ⟨N', hN', kV⟩ := (o.bdF_V h hN hθ hθ1).1
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ1, hδ1, k1⟩ := o.P0_init hg (show 0 < ε / 4 by linarith)
      obtain ⟨δ2, hδ2, k2⟩ := Metric.continuousOn_iff.1 hg x0 hx0 (ε / 4) (by linarith)
      have l3 : Tendsto (fun t : ℝ => N' * t ^ (-(θ + 0 - 1))) (𝓝 0) (𝓝 0) := by
        have : Continuous fun t : ℝ => N' * t ^ (-(θ + 0 - 1)) :=
          continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))
        have h3 := this.tendsto 0
        rwa [Real.zero_rpow (by linarith), mul_zero] at h3
      obtain ⟨δ3, hδ3, k3⟩ := Metric.tendsto_nhds_nhds.1 l3 (ε / 4) (by linarith)
      refine ⟨min δ1 (min δ2 δ3), by positivity, ?_⟩
      rintro ⟨t, x⟩ ⟨ht, hx⟩ hd
      replace ht : t ∈ Icc 0 T := ht
      replace hx : x ∈ closure Ω := hx
      rw [Prod.dist_eq, max_lt_iff] at hd
      obtain ⟨d1, d2⟩ := hd
      have a2 := k2 x hx (d2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      change dist (o.So g Φ t x) (o.So g Φ 0 x0) < ε
      rw [o.So_zero]
      rcases ht.1.eq_or_lt with h1 | h1
      · rw [← h1, o.So_zero]; linarith
      · rw [o.So_pos h1]
        have d1' : dist t 0 < _ := d1
        have dt : t < δ1 := by
          have := d1'.trans_le (min_le_left _ _)
          rwa [Real.dist_eq, sub_zero, abs_of_pos h1] at this
        have a1 := k1 t ⟨h1, dt⟩ x hx
        have a3 := k3 (d1'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        have a4 := kV t ⟨h1, ht.2⟩ x hx
        rw [Real.dist_eq, sub_zero] at a3
        rw [Real.dist_eq] at a2 ⊢
        have a5 := a4.trans ((le_abs_self _).trans a3.le)
        rw [Real.norm_eq_abs] at a5
        calc |o.P0 t (Ω.indicator g) x + o.V0 Φ t x - g x0|
            = |(o.P0 t (Ω.indicator g) x - g x) + o.V0 Φ t x + (g x - g x0)| := by congr 1; ring
          _ ≤ ε / 4 + ε / 4 + ε / 4 := (abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add a1 a5)) a2.le)
          _ < ε := by linarith
    · have hc := cS (t0, x0) ⟨⟨h0, ht0.2⟩, hx0⟩
      refine hc.mono_of_mem_nhdsWithin ?_
      have : (Ioi (0 : ℝ) ×ˢ (univ : Set (EE n))) ∈ 𝓝 (t0, x0) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨h0, mem_univ _⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with p hp hq
      exact ⟨⟨hp.1, hq.1.2⟩, hq.2⟩
  · refine ContinuousOn.congr (f := fun p : ℝ × EE n =>
      (tr (o.P2 p.1 (Ω.indicator g) p.2) + o.PR p.1 (Ω.indicator g) p.2)
        + (Φ p.1 p.2 + (tr (o.V2 Φ p.1 p.2) + o.VR Φ p.1 p.2))) ?_
      fun p hp => eR p.1 hp.1 p.2 hp.2
    exact ((ctr.comp_continuousOn ((o.continuousOn_P2 hB).mono sS)).add
      ((o.continuousOn_PR hB).mono sS)).add
      (h.c.add ((o.contOn_trV2 hN h hθ hH hL hβ hβ1 hγ hγ1).add
        (o.continuousOn_VR hN h hθ hθ1)))
  · have hfun : o.So g Φ t = fun x => o.P0 t (Ω.indicator g) x + o.V0 Φ t x :=
      funext fun x => o.So_pos ht.1 x
    exact o.hasFDerivWithinAt_closure (f' := o.So1 g Φ t) (fun x hx => by
      rw [hfun]; exact (o.hasFDerivAt_P0 ht.1 hB x).add (o.hasFDerivAt_V0 hN h hθ hθ1 ht hx))
      (slice_t cS ht) (slice_t c1 ht) hx
  · exact o.hasFDerivWithinAt_closure (f' := o.So2 g Φ t) (fun x hx =>
      (o.hasFDerivAt_P1 ht.1 hB x).add
        (o.hasFDerivAt_V1 hN h hθ hθ1 hH hL hβ hβ1 hγ hγ1 ht hx))
      (slice_t c1 ht) (slice_t c2 ht) hx
  · have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
    simp only [eR t ht' x hx]
    refine ((o.hasDerivAt_P0_time ht.1 hB x).add
      (o.hasDerivAt_V0_time hN h hθ hθ1 hH hL hβ hβ1 hγ hγ1 ht hx)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
    exact o.So_pos hs x
  · rw [So1, _root_.add_apply, o.P1_normal _ _ hx, o.V1_normal h hN hθ hθ1 ht hx, add_zero]

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

namespace Geo

variable {n : ℕ} {Ω : Set (EE n)} (o : Geo Ω)

private lemma hasFDerivAt_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EE n → F}
    {f' : EE n → EE n →L[ℝ] F} (h : ∀ z, HasFDerivAt f (f' z) z) (x y : EE n) :
    HasFDerivAt (fun z => f (z - x)) (f' (y - x)) y := by
  have := (h (y - x)).comp y ((hasFDerivAt_id y).sub_const x)
  exact this.congr_fderiv (ContinuousLinearMap.comp_id _)

private lemma hasFDerivAt_k0 {τ : ℝ} (hτ : 0 < τ) (x y : EE n) :
    HasFDerivAt (fun y => o.k0 τ y x) (o.k1 τ y x) y :=
  o.hasFDerivAt_sym (f := fun z => G τ (z - x)) (f1 := fun z => dG τ (z - x))
    (f2 := fun z => d2G τ (z - x)) (fun z => hasFDerivAt_shift (hasFDerivAt_G hτ) x z) y

private lemma hasFDerivAt_k1 {τ : ℝ} (hτ : 0 < τ) (x y : EE n) :
    HasFDerivAt (fun y => o.k1 τ y x) (o.k2 τ y x) y :=
  o.hasFDerivAt_sym1 (f := fun z => G τ (z - x)) (f1 := fun z => dG τ (z - x))
    (f2 := fun z => d2G τ (z - x)) (fun z => hasFDerivAt_shift (hasFDerivAt_G hτ) x z)
    (fun z => hasFDerivAt_shift (hasFDerivAt_dG hτ) x z) y

private lemma k1_normal (τ : ℝ) (x : EE n) {y : EE n} (hy : y ∈ frontier Ω) :
    o.k1 τ y x (o.nu y) = 0 :=
  o.sym1_normal (f := fun z => G τ (z - x)) (f1 := fun z => dG τ (z - x))
    (f2 := fun z => d2G τ (z - x)) hy

private lemma hasDerivAt_k0_time {τ : ℝ} (hτ : 0 < τ) (x y : EE n) :
    HasDerivAt (fun τ => o.k0 τ y x) (tr (o.k2 τ y x) + o.kr τ y x) τ := by
  have h1 := (hasDerivAt_G_time hτ (y - x)).add
    ((hasDerivAt_G_time hτ (o.rho y - x)).const_mul (o.chi y))
  refine h1.congr_deriv ?_
  have h2 := o.tr_sym2 (f2 := fun z => d2G τ (z - x)) y (JG τ (o.rho y - x))
  have h3 : o.k2 τ y x = d2G τ (y - x) + o.M2 y (JG τ (o.rho y - x)) := rfl
  rw [h3, h2, kr]
  simp only [JG, tr_d2G hτ]; ring

private lemma continuousOn_JG_rho (x : EE n) :
    ContinuousOn (fun p : ℝ × EE n => JG p.1 (o.rho p.2 - x)) (Ioi 0 ×ˢ univ) := by
  have h1 : Continuous fun p : ℝ × EE n => (p.1, o.rho p.2 - x) :=
    continuous_fst.prodMk ((o.rho_smooth.continuous.comp continuous_snd).sub continuous_const)
  exact (continuousOn_G.prodMk (continuousOn_dG.prodMk continuousOn_d2G)).comp h1.continuousOn
    fun p hp => ⟨hp.1, mem_univ _⟩

private lemma continuousOn_shift {F : Type*} [NormedAddCommGroup F] {k : ℝ → EE n → F}
    (h : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioi 0 ×ˢ univ)) (x : EE n) :
    ContinuousOn (fun p : ℝ × EE n => k p.1 (p.2 - x)) (Ioi 0 ×ˢ univ) :=
  h.comp (f := fun p : ℝ × EE n => (p.1, p.2 - x)) (by fun_prop) fun _ hp => ⟨hp.1, mem_univ _⟩

private lemma continuousOn_k0 (x : EE n) :
    ContinuousOn (fun p : ℝ × EE n => o.k0 p.1 p.2 x) (Ioi 0 ×ˢ univ) :=
  (continuousOn_shift continuousOn_G x).add
    ((o.chi_smooth.continuous.comp continuous_snd).continuousOn.mul (o.continuousOn_JG_rho x).fst)

private lemma continuousOn_k1 (x : EE n) :
    ContinuousOn (fun p : ℝ × EE n => o.k1 p.1 p.2 x) (Ioi 0 ×ˢ univ) :=
  (continuousOn_shift continuousOn_dG x).add
    ((o.M1_smooth.continuous.comp continuous_snd).continuousOn.clm_apply (o.continuousOn_JG_rho x))

private lemma continuousOn_k2 (x : EE n) :
    ContinuousOn (fun p : ℝ × EE n => o.k2 p.1 p.2 x) (Ioi 0 ×ˢ univ) :=
  (continuousOn_shift continuousOn_d2G x).add
    ((o.M2_smooth.continuous.comp continuous_snd).continuousOn.clm_apply (o.continuousOn_JG_rho x))

private lemma continuousOn_kr (x : EE n) :
    ContinuousOn (fun p : ℝ × EE n => o.kr p.1 p.2 x) (Ioi 0 ×ˢ univ) :=
  (o.MR_smooth.continuous.comp continuous_snd).continuousOn.clm_apply (o.continuousOn_JG_rho x)

/-- the slice of a jointly continuous kernel -/
private lemma slice {F : Type*} [NormedAddCommGroup F] {k : ℝ → EE n → F} {S : Set ℝ}
    {K : Set (EE n)}
    (h : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (S ×ˢ K)) {τ : ℝ} (hτ : τ ∈ S) :
    ContinuousOn (k τ) K :=
  h.comp (f := fun y => (τ, y)) (by fun_prop) fun _ hy => ⟨hτ, hy⟩

/-- Classical solution of `U_t = Δ U + div h + F` with evolution equation on `(0, T)` and
spatial derivatives and zero-flux boundary conditions on `(0, T]`. -/
private structure Sol (T : ℝ) (U : ℝ → EE n → ℝ) (U1 : ℝ → EE n → EE n →L[ℝ] ℝ)
    (U2 : ℝ → EE n → Bil n)
    (h : ℝ → EE n → EE n →L[ℝ] ℝ) (h1 : ℝ → EE n → Bil n) (F : ℝ → EE n → ℝ) : Prop where
  c0 : ContinuousOn (fun p : ℝ × EE n => U p.1 p.2) (Icc 0 T ×ˢ closure Ω)
  c1 : ContinuousOn (fun p : ℝ × EE n => U1 p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  c2 : ContinuousOn (fun p : ℝ × EE n => U2 p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  ch : ContinuousOn (fun p : ℝ × EE n => h p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  ch1 : ContinuousOn (fun p : ℝ × EE n => h1 p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  cF : ContinuousOn (fun p : ℝ × EE n => F p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  d1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, HasFDerivWithinAt (U t) (U1 t x) (closure Ω) x
  d2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, HasFDerivWithinAt (U1 t) (U2 t x) (closure Ω) x
  dh : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, HasFDerivWithinAt (h t) (h1 t x) (closure Ω) x
  eq : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
    HasDerivAt (fun s => U s x) (tr (U2 t x) + tr (h1 t x) + F t x) t
  bU : ∀ t ∈ Ioc 0 T, ∀ x ∈ frontier Ω, U1 t x (o.nu x) = 0
  bh : ∀ t ∈ Ioc 0 T, ∀ x ∈ frontier Ω, h t x (o.nu x) = 0

variable {T : ℝ} {U : ℝ → EE n → ℝ} {U1 : ℝ → EE n → EE n →L[ℝ] ℝ} {U2 : ℝ → EE n → Bil n}
  {h : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 : ℝ → EE n → Bil n} {F : ℝ → EE n → ℝ}

/-- the integrand of the representation formula -/
private noncomputable def ker (U : ℝ → EE n → ℝ) (h : ℝ → EE n → EE n →L[ℝ] ℝ) (F : ℝ → EE n → ℝ)
    (l t : ℝ) (x : EE n) (s : ℝ) (y : EE n) : ℝ :=
  (F s y + l * U s y) * o.k0 (t - s) y x - dot (o.k1 (t - s) y x) (h s y)
    - U s y * o.kr (t - s) y x

/-- Green's identity on a time slice -/
private lemma green (H : o.Sol T U U1 U2 h h1 F) {s τ : ℝ} (hs : s ∈ Ioc 0 T) (hτ : 0 < τ)
    (x : EE n) :
    ∫ y in Ω, ((tr (U2 s y) + tr (h1 s y)) * o.k0 τ y x - U s y * tr (o.k2 τ y x)
      + dot (o.k1 τ y x) (h s y)) = 0 := by
  have s0 : ContinuousOn (U s) (closure Ω) := slice (H.c0.mono
    (prod_mono Ioc_subset_Icc_self subset_rfl)) hs
  have s1 := slice H.c1 hs
  have s2 := slice H.c2 hs
  have sh := slice H.ch hs
  have sh1 := slice H.ch1 hs
  have q0 := (slice (k := fun τ y => o.k0 τ y x) (o.continuousOn_k0 x)
    (mem_Ioi.2 hτ)).mono (subset_univ (closure Ω))
  have q1 := (slice (k := fun τ y => o.k1 τ y x) (o.continuousOn_k1 x)
    (mem_Ioi.2 hτ)).mono (subset_univ (closure Ω))
  have q2 := (slice (k := fun τ y => o.k2 τ y x) (o.continuousOn_k2 x)
    (mem_Ioi.2 hτ)).mono (subset_univ (closure Ω))
  have sm : ∀ {p q : EE n → EE n →L[ℝ] ℝ}, ContinuousOn p (closure Ω) →
      ContinuousOn q (closure Ω) → ContinuousOn (fun y => (p y).smulRight (q y)) (closure Ω) := by
    intro p q hp hq
    exact (ContinuousLinearMap.smulRightL ℝ (EE n) (EE n →L[ℝ] ℝ)).continuous₂.comp_continuousOn
      (hp.prodMk hq)
  have key := o.flux
    (X := fun y => o.k0 τ y x • U1 s y - U s y • o.k1 τ y x + o.k0 τ y x • h s y)
    (X' := fun y => (o.k0 τ y x • U2 s y + (o.k1 τ y x).smulRight (U1 s y))
      - (U s y • o.k2 τ y x + (U1 s y).smulRight (o.k1 τ y x))
      + (o.k0 τ y x • h1 s y + (o.k1 τ y x).smulRight (h s y)))
    (fun y hy => by
      have e0 := (o.hasFDerivAt_k0 hτ x y).hasFDerivWithinAt (s := closure Ω)
      have e1 := (o.hasFDerivAt_k1 hτ x y).hasFDerivWithinAt (s := closure Ω)
      exact ((e0.smul (H.d2 s hs y hy)).sub ((H.d1 s hs y hy).smul e1)).add
        (e0.smul (H.dh s hs y hy)))
    (((q0.smul s2).add (sm q1 s1)).sub ((s0.smul q2).add (sm s1 q1))
      |>.add ((q0.smul sh1).add (sm q1 sh)))
    (fun y hy => by
      simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, H.bU s hs y hy,
        H.bh s hs y hy, o.k1_normal τ x hy, smul_zero, sub_zero, add_zero])
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) key
  simp only [tr_add', tr_sub, tr_smul, tr_smulRight]
  rw [dot_comm (U1 s y)]; ring

-- a long explicit computation with many continuity side conditions
set_option maxHeartbeats 1000000 in
-- the derivative of the pairing combines many differentiability facts
private lemma hasDerivAt_pair (H : o.Sol T U U1 U2 h h1 F) {t s : ℝ} (hs : s ∈ Ioo 0 t) (ht : t ≤ T)
    (l : ℝ) (x : EE n) :
    HasDerivAt (fun s => exp (-l * (t - s)) * ∫ y in Ω, U s y * o.k0 (t - s) y x)
      (exp (-l * (t - s)) * ∫ y in Ω, o.ker U h F l t x s y) s := by
  obtain ⟨hs0, hst⟩ := hs
  have hK := o.dom.isCompact_closure
  set S : Set ℝ := Icc (s / 2) ((s + t) / 2) with hS
  have hSi : ∀ r ∈ S, r ∈ Ioo 0 t := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hST : ∀ r ∈ S, r ∈ Ioc 0 T := fun r hr => ⟨(hSi r hr).1, (hSi r hr).2.le.trans ht⟩
  have hSm : S ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  set V : ℝ → EE n → ℝ := fun r y => (tr (U2 r y) + tr (h1 r y) + F r y) * o.k0 (t - r) y x
    - U r y * (tr (o.k2 (t - r) y x) + o.kr (t - r) y x) with hV
  have sub : ∀ {F' : Type} [NormedAddCommGroup F'] {k : ℝ → EE n → F'},
      ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioi 0 ×ˢ univ) →
      ContinuousOn (fun p : ℝ × EE n => k (t - p.1) p.2) (S ×ˢ closure Ω) := fun hk =>
    hk.comp (f := fun p : ℝ × EE n => (t - p.1, p.2)) (by fun_prop)
      fun p hp => ⟨sub_pos.2 (hSi _ hp.1).2, mem_univ _⟩
  have trc : ∀ {A : ℝ × EE n → Bil n} {Z : Set (ℝ × EE n)}, ContinuousOn A Z →
      ContinuousOn (fun p => tr (A p)) Z := fun hA =>
    ((trL n).continuous.comp_continuousOn hA).congr fun x _ => (trL_apply _).symm
  have m1 : S ×ˢ closure Ω ⊆ Ioc 0 T ×ˢ closure Ω := prod_mono hST subset_rfl
  have m0 : S ×ˢ closure Ω ⊆ Icc 0 T ×ˢ closure Ω :=
    prod_mono (fun r hr => Ioc_subset_Icc_self (hST r hr)) subset_rfl
  have k0c := sub (k := fun τ y => o.k0 τ y x) (o.continuousOn_k0 x)
  have k2c := sub (k := fun τ y => o.k2 τ y x) (o.continuousOn_k2 x)
  have krc := sub (k := fun τ y => o.kr τ y x) (o.continuousOn_kr x)
  have cV : ContinuousOn (fun p : ℝ × EE n => V p.1 p.2) (S ×ˢ closure Ω) :=
    ((((trc (H.c2.mono m1)).add (trc (H.ch1.mono m1))).add (H.cF.mono m1)).mul k0c).sub
      ((H.c0.mono m0).mul ((trc k2c).add krc))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn cV
  have cW : ContinuousOn (fun p : ℝ × EE n => U p.1 p.2 * o.k0 (t - p.1) p.2 x)
      (S ×ˢ closure Ω) := (H.c0.mono m0).mul k0c
  have hsS : s ∈ S := mem_of_mem_nhds hSm
  have main : HasDerivAt (fun s => ∫ y in Ω, U s y * o.k0 (t - s) y x) (∫ y in Ω, V s y) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => B)
      (F := fun s y => U s y * o.k0 (t - s) y x) (F' := V) hSm ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hSm] with r hr
      exact ((slice (k := fun r y => U r y * o.k0 (t - r) y x) cW hr).mono
        subset_closure).aestronglyMeasurable o.measurableSet
    · exact o.integrableOn_of_continuousOn
        (slice (k := fun r y => U r y * o.k0 (t - r) y x) cW hsS)
    · exact ((slice cV hsS).mono subset_closure).aestronglyMeasurable o.measurableSet
    · exact (ae_restrict_mem o.measurableSet).mono fun y hy r hr =>
        hB (r, y) ⟨hr, subset_closure hy⟩
    · exact integrableOn_const o.volume_ne_top
    · refine (ae_restrict_mem o.measurableSet).mono fun y hy r hr => ?_
      have a1 := H.eq r ⟨(hSi r hr).1, (hSi r hr).2.trans_le ht⟩ y hy
      have a2 := (o.hasDerivAt_k0_time (sub_pos.2 (hSi r hr).2) x y).comp r
        ((hasDerivAt_id r).const_sub t)
      refine (a1.mul a2).congr_deriv ?_
      simp only [hV, Function.comp]; ring
  have e1 : HasDerivAt (fun s => exp (-l * (t - s))) (exp (-l * (t - s)) * l) s := by
    have := (((hasDerivAt_id s).const_sub t).const_mul (-l)).exp
    refine this.congr_deriv ?_
    simp only [id]; ring
  refine (e1.mul main).congr_deriv ?_
  have g := o.green H (hST s hsS) (sub_pos.2 hst) x
  have iV := o.integrableOn_of_continuousOn (slice cV hsS)
  have iW := o.integrableOn_of_continuousOn
    (slice (k := fun r y => U r y * o.k0 (t - r) y x) cW hsS)
  have cg : ContinuousOn (fun y => (tr (U2 s y) + tr (h1 s y)) * o.k0 (t - s) y x
      - U s y * tr (o.k2 (t - s) y x) + dot (o.k1 (t - s) y x) (h s y)) (closure Ω) := by
    have k1c := sub (k := fun τ y => o.k1 τ y x) (o.continuousOn_k1 x)
    have s0 : ContinuousOn (U s) (closure Ω) := slice (H.c0.mono m0) hsS
    have s2 : ContinuousOn (fun y => tr (U2 s y)) (closure Ω) :=
      slice (k := fun r y => tr (U2 r y)) (trc (H.c2.mono m1)) hsS
    have s3 : ContinuousOn (fun y => tr (h1 s y)) (closure Ω) :=
      slice (k := fun r y => tr (h1 r y)) (trc (H.ch1.mono m1)) hsS
    have sh : ContinuousOn (h s) (closure Ω) := slice (H.ch.mono m1) hsS
    have z0 : ContinuousOn (fun y => o.k0 (t - s) y x) (closure Ω) :=
      slice (k := fun r y => o.k0 (t - r) y x) k0c hsS
    have z1 : ContinuousOn (fun y => o.k1 (t - s) y x) (closure Ω) :=
      slice (k := fun r y => o.k1 (t - r) y x) k1c hsS
    have z2 : ContinuousOn (fun y => tr (o.k2 (t - s) y x)) (closure Ω) :=
      slice (k := fun r y => tr (o.k2 (t - r) y x)) (trc k2c) hsS
    exact (((s2.add s3).mul z0).sub (s0.mul z2)).add
      (continuous_dot.comp_continuousOn (z1.prodMk sh))
  have ig := o.integrableOn_of_continuousOn cg
  have e2 : ∫ y in Ω, o.ker U h F l t x s y = l * (∫ y in Ω, U s y * o.k0 (t - s) y x)
      + (∫ y in Ω, V s y) - ∫ y in Ω, ((tr (U2 s y) + tr (h1 s y)) * o.k0 (t - s) y x
      - U s y * tr (o.k2 (t - s) y x) + dot (o.k1 (t - s) y x) (h s y)) := by
    have a1 : ∫ y in Ω, (l * (U s y * o.k0 (t - s) y x) + V s y)
        = l * (∫ y in Ω, U s y * o.k0 (t - s) y x) + ∫ y in Ω, V s y := by
      rw [integral_add (iW.const_mul l) iV, integral_const_mul]
    have a2 : ∫ y in Ω, ((l * (U s y * o.k0 (t - s) y x) + V s y)
        - ((tr (U2 s y) + tr (h1 s y)) * o.k0 (t - s) y x
      - U s y * tr (o.k2 (t - s) y x) + dot (o.k1 (t - s) y x) (h s y)))
        = (∫ y in Ω, (l * (U s y * o.k0 (t - s) y x) + V s y))
        - ∫ y in Ω, ((tr (U2 s y) + tr (h1 s y)) * o.k0 (t - s) y x
      - U s y * tr (o.k2 (t - s) y x) + dot (o.k1 (t - s) y x) (h s y)) :=
      integral_sub ((iW.const_mul l).add iV) ig
    rw [← a1, ← a2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ker, hV]; ring
  rw [e2, g]; ring

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

namespace Geo

variable {n : ℕ} {Ω : Set (EE n)} (o : Geo Ω)

private lemma int_G_left {t : ℝ} (ht : 0 < t) (x : EE n) : Integrable fun y => G t (y - x) := by
  simpa only [G_sub_comm t x] using integrable_G_sub ht x

private lemma setInt_G_le {t : ℝ} (ht : 0 < t) (x : EE n) : ∫ y in Ω, G t (y - x) ≤ 1 := by
  have h1 : ∫ y, G t (y - x) = 1 := by
    simpa only [G_sub_comm t x] using integral_G_sub ht x
  rw [← h1]
  exact setIntegral_le_integral (int_G_left ht x) (Eventually.of_forall fun y => G_nonneg ht _)

/-- the adjoint kernel has almost unit mass -/
private lemma exists_mass_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ω, ∀ t, 0 < t →
    |(∫ y in Ω, o.k0 t y x) - 1| ≤ C * √t / signedDist Ω x := by
  have hc := cG_pos (n := n)
  have h9 := c9_pos (n := n)
  refine ⟨2 * cG n * (1 + c9 n), by positivity, fun x hx t ht => ?_⟩
  have hd : 0 < signedDist Ω x := o.dom.mem_iff.1 hx
  set d := signedDist Ω x
  have h2t : 0 < 2 * t := by positivity
  have h18 : 0 < 18 * t := by positivity
  set A := cG n * (2 * √t) / d with hA
  have hA0 : 0 ≤ A := by positivity
  have mom : ∀ z : EE n, d ≤ ‖z‖ → G t z ≤ A * G (2 * t) z := by
    intro z hz
    have h1 := G_moment ht z (exp_moment1 ht (r := ‖z‖))
    have h2 := G_nonneg ht z
    calc G t z ≤ ‖z‖ / d * G t z := le_mul_of_one_le_left h2 ((one_le_div hd).2 hz)
      _ = ‖z‖ * G t z / d := by ring
      _ ≤ cG n * (2 * √t) * G (2 * t) z / d := by gcongr
      _ = _ := by rw [hA]; ring
  have iG := int_G_left ht x
  have total : (∫ y in Ω, G t (y - x)) + ∫ y in Ωᶜ, G t (y - x) = 1 := by
    rw [integral_add_compl o.measurableSet iG]
    simpa only [G_sub_comm t x] using integral_G_sub ht x
  have cR : Continuous fun y => o.chi y * G t (o.rho y - x) :=
    o.chi_smooth.continuous.mul ((continuous_G ht).comp
      (o.rho_smooth.continuous.sub continuous_const))
  have iR : IntegrableOn (fun y => o.chi y * G t (o.rho y - x)) Ω :=
    o.integrableOn_of_continuousOn cR.continuousOn
  have e1 : (∫ y in Ω, o.k0 t y x) - 1
      = (∫ y in Ω, o.chi y * G t (o.rho y - x)) - ∫ y in Ωᶜ, G t (y - x) := by
    simp only [k0]
    rw [integral_add iG.integrableOn iR]; linarith
  have b1 : ∫ y in Ωᶜ, G t (y - x) ≤ A := by
    calc ∫ y in Ωᶜ, G t (y - x) ≤ ∫ y in Ωᶜ, A * G (2 * t) (y - x) := by
          refine setIntegral_mono_on iG.integrableOn ((int_G_left h2t x).const_mul A).integrableOn
            o.measurableSet.compl fun y hy => mom _ ?_
          have h3 := abs_sd_sub_le (Ω := Ω) x y
          have h4 : signedDist Ω y ≤ 0 := not_lt.1 fun h => hy (o.dom.mem_iff.2 h)
          rw [norm_sub_rev] at h3
          linarith [le_abs_self (signedDist Ω x - signedDist Ω y)]
      _ = A * ∫ y in Ωᶜ, G (2 * t) (y - x) := integral_const_mul _ _
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left (setInt_G_le h2t x) hA0
      _ = A := mul_one A
  have b2 : ∫ y in Ω, o.chi y * G t (o.rho y - x) ≤ A * c9 n := by
    calc ∫ y in Ω, o.chi y * G t (o.rho y - x) ≤ ∫ y in Ω, A * c9 n * G (18 * t) (y - x) := by
          refine setIntegral_mono_on iR ((int_G_left h18 x).const_mul _).integrableOn
            o.measurableSet fun y hy => ?_
          by_cases hy0 : o.chi y = 0
          · rw [hy0, zero_mul]; exact mul_nonneg (by positivity) (G_nonneg h18 _)
          · have h2 : |signedDist Ω y| ≤ 2 * o.r := by linarith [o.abs_lt_of_chi hy0, o.r_pos]
            obtain ⟨-, h3⟩ := o.rho_dist (subset_closure hy) h2 hx
            have h4 : d ≤ ‖o.rho y - x‖ := by
              have h5 := abs_sd_sub_le (Ω := Ω) x (o.rho y)
              rw [norm_sub_rev, o.sd_rho h2] at h5
              have h6 := o.dom.mem_iff.1 hy
              have h7 := le_abs_self (signedDist Ω x - -signedDist Ω y)
              linarith
            have h5 := G_nonneg ht (o.rho y - x)
            calc o.chi y * G t (o.rho y - x) ≤ G t (o.rho y - x) :=
                  mul_le_of_le_one_left h5 (o.chi_le_one y)
              _ ≤ A * G (2 * t) (o.rho y - x) := mom _ h4
              _ ≤ A * (c9 n * G (18 * t) (y - x)) :=
                  mul_le_mul_of_nonneg_left (G_spread ht h3) hA0
              _ = _ := by ring
      _ = A * c9 n * ∫ y in Ω, G (18 * t) (y - x) := integral_const_mul _ _
      _ ≤ A * c9 n * 1 := mul_le_mul_of_nonneg_left (setInt_G_le h18 x) (by positivity)
      _ = _ := mul_one _
  have b3 : 0 ≤ ∫ y in Ωᶜ, G t (y - x) := integral_nonneg fun y => G_nonneg ht _
  have b4 : 0 ≤ ∫ y in Ω, o.chi y * G t (o.rho y - x) :=
    integral_nonneg fun y => mul_nonneg (o.chi_nonneg y) (G_nonneg ht _)
  have e2 : 2 * cG n * (1 + c9 n) * √t / d = A + A * c9 n := by rw [hA]; ring
  rw [e1, e2, abs_le]
  constructor <;> nlinarith

private lemma integrableOn_k0 {t : ℝ} (ht : 0 < t) (x : EE n) :
    IntegrableOn (fun y => o.k0 t y x) Ω :=
  o.integrableOn_of_continuousOn ((slice (k := fun τ y => o.k0 τ y x) (o.continuousOn_k0 x)
    (mem_Ioi.2 ht)).mono (subset_univ _))

variable {T : ℝ} {U : ℝ → EE n → ℝ} {U1 : ℝ → EE n → EE n →L[ℝ] ℝ} {U2 : ℝ → EE n → Bil n}
  {h : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 : ℝ → EE n → Bil n} {F : ℝ → EE n → ℝ}

/-- the adjoint kernel concentrates at the target point -/
private lemma tendsto_pair_top (cU : ContinuousOn (fun p : ℝ × EE n => U p.1 p.2) (Icc 0 T ×ˢ
    closure Ω))
    {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n} (hx : x ∈ Ω) :
    Tendsto (fun s => ∫ y in Ω, U s y * o.k0 (t - s) y x) (𝓝[<] t) (𝓝 (U t x)) := by
  obtain ⟨C, hC, hk⟩ := o.exists_kernel_bound
  obtain ⟨C', hC', hm⟩ := o.exists_mass_bound
  have hc := cG_pos (n := n)
  have hd : 0 < signedDist Ω x := o.dom.mem_iff.1 hx
  set d := signedDist Ω x
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod o.dom.isCompact_closure).exists_bound_of_continuousOn cU
  have hxK := subset_closure hx
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (t, x) ⟨Ioc_subset_Icc_self ht, hxK⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 cU (t, x) ⟨Ioc_subset_Icc_self ht, hxK⟩
    (ε / (4 * C)) (by positivity)
  set E := 2 * B / δ * C * (cG n * (2 * √18)) + B * C' / d with hE
  have hE0 : 0 ≤ E := by positivity
  have ev1 : ∀ᶠ s : ℝ in 𝓝[<] t, s ∈ Ioo (max 0 (t - δ)) t :=
    Ioo_mem_nhdsLT (max_lt ht.1 (by linarith))
  have ev2 : ∀ᶠ s : ℝ in 𝓝[<] t, E * √(t - s) < ε / 4 := by
    have h1 : ContinuousAt (fun s : ℝ => E * √(t - s)) t := by fun_prop
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))
    simp only [sub_self, sqrt_zero, mul_zero] at h2
    exact h2.eventually_lt_const (by positivity)
  filter_upwards [ev1, ev2] with s hs hs2
  have hs0 : 0 < s := (le_max_left _ _).trans_lt hs.1
  have hsδ : t - δ < s := (le_max_right _ _).trans_lt hs.1
  have hτ : 0 < t - s := sub_pos.2 hs.2
  set τ := t - s with hτd
  have h18 : 0 < 18 * τ := by positivity
  have hsT : s ∈ Icc 0 T := ⟨hs0.le, hs.2.le.trans ht.2⟩
  have cs : ContinuousOn (U s) (closure Ω) := slice cU hsT
  have ck := (slice (k := fun τ y => o.k0 τ y x) (o.continuousOn_k0 x)
    (mem_Ioi.2 hτ)).mono (subset_univ (closure Ω))
  have i1 : IntegrableOn (fun y => U s y * o.k0 τ y x) Ω :=
    o.integrableOn_of_continuousOn (cs.mul ck)
  have ik := o.integrableOn_k0 hτ x
  have e1 : (∫ y in Ω, U s y * o.k0 τ y x) - U t x
      = (∫ y in Ω, (U s y - U t x) * o.k0 τ y x) + U t x * ((∫ y in Ω, o.k0 τ y x) - 1) := by
    simp only [sub_mul]
    rw [integral_sub i1 (ik.const_mul _), integral_const_mul]; ring
  have hpt : ∀ y ∈ Ω, ‖(U s y - U t x) * o.k0 τ y x‖ ≤ ε / (4 * C) * C * G (18 * τ) (y - x)
      + 2 * B / δ * C * (cG n * (2 * √(18 * τ)) * G (2 * (18 * τ)) (y - x)) := by
    intro y hy
    have hyK := subset_closure hy
    have g0 := G_nonneg h18 (y - x)
    have g1 : ‖y - x‖ * G (18 * τ) (y - x) ≤ cG n * (2 * √(18 * τ)) * G (2 * (18 * τ)) (y - x) :=
      G_moment h18 _ (exp_moment1 h18)
    have g2 : |U s y - U t x| ≤ ε / (4 * C) + 2 * B / δ * ‖y - x‖ := by
      by_cases hyx : ‖y - x‖ < δ
      · have h3 := hδ' (s, y) ⟨hsT, hyK⟩ (by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, by rwa [dist_eq_norm]⟩
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos hτ]; linarith)
        rw [Real.dist_eq] at h3
        have : 0 ≤ 2 * B / δ * ‖y - x‖ := by positivity
        linarith
      · have h3 := hB (s, y) ⟨hsT, hyK⟩
        have h4 := hB (t, x) ⟨Ioc_subset_Icc_self ht, hxK⟩
        rw [Real.norm_eq_abs] at h3 h4
        have h5 : 2 * B ≤ 2 * B / δ * ‖y - x‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left (not_lt.1 hyx) (by positivity)
        have h6 := abs_sub (U s y) (U t x)
        have : 0 ≤ ε / (4 * C) := by positivity
        linarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |U s y - U t x| * |o.k0 τ y x|
        ≤ (ε / (4 * C) + 2 * B / δ * ‖y - x‖) * (C * G (18 * τ) (y - x)) :=
          mul_le_mul g2 (hk y hyK x hx τ hτ).1 (abs_nonneg _) (by positivity)
      _ = ε / (4 * C) * C * G (18 * τ) (y - x)
          + 2 * B / δ * C * (‖y - x‖ * G (18 * τ) (y - x)) := by ring
      _ ≤ _ := by gcongr
  have h36 : 0 < 2 * (18 * τ) := by positivity
  have j1 : IntegrableOn (fun y => ε / (4 * C) * C * G (18 * τ) (y - x)) Ω :=
    ((int_G_left h18 x).const_mul _).integrableOn
  have j2 : IntegrableOn (fun y => 2 * B / δ * C *
      (cG n * (2 * √(18 * τ)) * G (2 * (18 * τ)) (y - x))) Ω :=
    (((int_G_left h36 x).const_mul _).const_mul _).integrableOn
  have b1 : ‖∫ y in Ω, (U s y - U t x) * o.k0 τ y x‖ ≤ ε / 4
      + 2 * B / δ * C * (cG n * (2 * √(18 * τ))) := by
    refine (norm_integral_le_of_norm_le (j1.add j2)
      ((ae_restrict_mem o.measurableSet).mono hpt)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul]
    have a1 := setInt_G_le (Ω := Ω) h18 x
    have a2 := setInt_G_le (Ω := Ω) h36 x
    have q1 : ε / (4 * C) * C = ε / 4 := by field_simp
    refine add_le_add ?_ ?_
    · rw [q1]; exact mul_le_of_le_one_right (by positivity) a1
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_of_le_one_right (by positivity) a2
  have b2 : |U t x * ((∫ y in Ω, o.k0 τ y x) - 1)| ≤ B * (C' * √τ / d) := by
    rw [abs_mul]
    exact mul_le_mul (hB (t, x) ⟨Ioc_subset_Icc_self ht, hxK⟩) (hm x hx τ hτ) (abs_nonneg _) hB0
  rw [Real.dist_eq, e1]
  have e2 : √(18 * τ) = √18 * √τ := Real.sqrt_mul (by norm_num) τ
  rw [e2] at b1
  have e3 : 2 * B / δ * C * (cG n * (2 * (√18 * √τ))) + B * (C' * √τ / d) = E * √τ := by
    rw [hE]; ring
  rw [Real.norm_eq_abs] at b1
  refine (abs_add_le _ _).trans_lt ?_
  linarith

/-- the pairing is continuous at the initial time -/
private lemma tendsto_pair_bot (cU : ContinuousOn (fun p : ℝ × EE n => U p.1 p.2) (Icc 0 T ×ˢ
    closure Ω))
    {t : ℝ} (ht : t ∈ Ioc 0 T) (x : EE n) :
    Tendsto (fun s => ∫ y in Ω, U s y * o.k0 (t - s) y x) (𝓝[>] 0)
      (𝓝 (∫ y in Ω, U 0 y * o.k0 t y x)) := by
  have ht0 : 0 < t := ht.1
  have cW : ContinuousOn (fun p : ℝ × EE n => U p.1 p.2 * o.k0 (t - p.1) p.2 x)
      (Icc 0 (t / 2) ×ˢ closure Ω) := by
    refine (cU.mono (prod_mono (Icc_subset_Icc_right (by linarith [ht.2])) subset_rfl)).mul ?_
    exact (o.continuousOn_k0 x).comp (f := fun p : ℝ × EE n => (t - p.1, p.2)) (by fun_prop)
      fun p hp => ⟨by have := hp.1.2; change 0 < t - p.1; linarith, mem_univ _⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod o.dom.isCompact_closure).exists_bound_of_continuousOn cW
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 (t / 2) := Ioo_mem_nhdsGT (by linarith)
  have h0 : (0 : ℝ) ∈ Icc 0 (t / 2) := ⟨le_rfl, by linarith⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
  · filter_upwards [ev] with s hs
    exact ((slice (k := fun r y => U r y * o.k0 (t - r) y x) cW
      (Ioo_subset_Icc_self hs)).mono subset_closure).aestronglyMeasurable o.measurableSet
  · filter_upwards [ev] with s hs
    exact (ae_restrict_mem o.measurableSet).mono fun y hy =>
      hB (s, y) ⟨Ioo_subset_Icc_self hs, subset_closure hy⟩
  · exact integrableOn_const o.volume_ne_top
  · refine (ae_restrict_mem o.measurableSet).mono fun y hy => ?_
    have h1 := cW (0, y) ⟨h0, subset_closure hy⟩
    have h2 : Tendsto (fun s : ℝ => (s, y)) (𝓝[>] 0) (𝓝[Icc 0 (t / 2) ×ˢ closure Ω] (0, y)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk continuous_const).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [ev] with s hs using ⟨Ioo_subset_Icc_self hs, subset_closure hy⟩
    have h3 := h1.tendsto.comp h2
    simp only [sub_zero] at h3
    exact h3

/-- the representation formula -/
private theorem rep (H : o.Sol T U U1 U2 h h1 F) {t : ℝ} (ht : t ∈ Ioc 0 T) (l : ℝ) {x : EE n}
    (hx : x ∈ Ω) {a b C : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1)
    (hB : ∀ s ∈ Ioo 0 t, |exp (-l * (t - s)) * ∫ y in Ω, o.ker U h F l t x s y|
      ≤ C * ((t - s) ^ (-a) * s ^ (-b))) :
    U t x = exp (-l * t) * (∫ y in Ω, U 0 y * o.k0 t y x)
      + ∫ s in (0 : ℝ)..t, exp (-l * (t - s)) * ∫ y in Ω, o.ker U h F l t x s y := by
  have ht0 : 0 < t := ht.1
  have hd : ∀ s ∈ Ioo 0 t, _ := fun s hs => o.hasDerivAt_pair H hs ht.2 l x
  have hint : IntervalIntegrable
      (fun s => exp (-l * (t - s)) * ∫ y in Ω, o.ker U h F l t x s y) volume 0 t := by
    have h3 := (intervalIntegrable_time ha ha1 hb hb1 ht0).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le] at h3 ⊢
    refine Integrable.mono' h3 ?_ ((ae_restrict_mem measurableSet_Ioo).mono hB)
    refine ((measurable_deriv (fun s => exp (-l * (t - s))
      * ∫ y in Ω, U s y * o.k0 (t - s) y x)).aestronglyMeasurable).congr ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hd s hs).deriv
  have cexp : Continuous fun s : ℝ => exp (-l * (t - s)) := by fun_prop
  have l0 : Tendsto (fun s => exp (-l * (t - s)) * ∫ y in Ω, U s y * o.k0 (t - s) y x) (𝓝[>] 0)
      (𝓝 (exp (-l * t) * ∫ y in Ω, U 0 y * o.k0 t y x)) := by
    have h3 := (cexp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [sub_zero] at h3
    exact h3.mul (o.tendsto_pair_bot H.c0 ht x)
  have l1 : Tendsto (fun s => exp (-l * (t - s)) * ∫ y in Ω, U s y * o.k0 (t - s) y x) (𝓝[<] t)
      (𝓝 (U t x)) := by
    have h3 := (cexp.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
    rw [sub_self, mul_zero, exp_zero] at h3
    have h4 := h3.mul (o.tendsto_pair_top H.c0 ht hx)
    rwa [one_mul] at h4
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht0 hd hint l0 l1
  rw [key]; ring

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- upper bounds pass to the closure -/
private lemma le_closure {f : EE n → ℝ} {c : ℝ} (hf : ContinuousOn f (closure Ω))
    (h : ∀ y ∈ Ω, f y ≤ c)
    {x : EE n} (hx : x ∈ closure Ω) : f x ≤ c :=
  closure_minimal (s := f '' Ω) (t := Iic c) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy) isClosed_Iic
    (((hf x hx).mono subset_closure).mem_closure_image hx)

namespace Geo

variable (o : Geo Ω)

private lemma contOn_G {τ : ℝ} (hτ : 0 < τ) (x : EE n) (S : Set (EE n)) :
    ContinuousOn (fun y => G τ (y - x)) S :=
  ((continuous_G hτ).comp (continuous_id.sub continuous_const)).continuousOn

/-- upper bound of the integrand of the representation formula -/
private lemma exists_ker_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : ℝ → EE n → ℝ) (h : ℝ → EE n → EE n →L[ℝ] ℝ)
    (F : ℝ → EE n → ℝ) (l t s : ℝ) (x : EE n), s < t → x ∈ Ω → ContinuousOn (U s) (closure Ω) →
    ContinuousOn (h s) (closure Ω) → ContinuousOn (F s) (closure Ω) → ∀ p q : EE n → ℝ,
    ContinuousOn p (closure Ω) → ContinuousOn q (closure Ω) →
    (∀ y ∈ Ω, F s y + l * U s y ≤ p y) → (∀ y ∈ Ω, 0 ≤ p y) → (∀ y ∈ Ω, ‖h s y‖ + |U s y| ≤ q y) →
    ∫ y in Ω, o.ker U h F l t x s y ≤ C * ((∫ y in Ω, p y * G (18 * (t - s)) (y - x))
      + wA (t - s) * ∫ y in Ω, q y * G (18 * (t - s)) (y - x)) := by
  obtain ⟨C, hC, hk⟩ := o.exists_kernel_bound
  refine ⟨C, hC, fun U h F l t s x hst hx cU ch cF p q cp cq hp hp0 hq => ?_⟩
  have hτ : 0 < t - s := sub_pos.2 hst
  have hτ' : 0 < 18 * (t - s) := by positivity
  have k0c : ContinuousOn (fun y => o.k0 (t - s) y x) (closure Ω) :=
    (slice (k := fun τ y => o.k0 τ y x) (o.continuousOn_k0 x) (mem_Ioi.2 hτ)).mono (subset_univ _)
  have k1c : ContinuousOn (fun y => o.k1 (t - s) y x) (closure Ω) :=
    (slice (k := fun τ y => o.k1 τ y x) (o.continuousOn_k1 x) (mem_Ioi.2 hτ)).mono (subset_univ _)
  have krc : ContinuousOn (fun y => o.kr (t - s) y x) (closure Ω) :=
    (slice (k := fun τ y => o.kr τ y x) (o.continuousOn_kr x) (mem_Ioi.2 hτ)).mono (subset_univ _)
  have cker : ContinuousOn (o.ker U h F l t x s) (closure Ω) :=
    (((cF.add (continuousOn_const.mul cU)).mul k0c).sub
      (continuous_dot.comp_continuousOn (k1c.prodMk ch))).sub (cU.mul krc)
  have ip : IntegrableOn (fun y => p y * G (18 * (t - s)) (y - x)) Ω :=
    o.integrableOn_of_continuousOn (cp.mul (contOn_G hτ' x _))
  have iq : IntegrableOn (fun y => q y * G (18 * (t - s)) (y - x)) Ω :=
    o.integrableOn_of_continuousOn (cq.mul (contOn_G hτ' x _))
  have hw := wA_nonneg (t - s)
  have hle : ∀ y ∈ Ω, o.ker U h F l t x s y ≤ C * (p y * G (18 * (t - s)) (y - x))
      + C * wA (t - s) * (q y * G (18 * (t - s)) (y - x)) := by
    intro y hy
    obtain ⟨b0, b1, -, b3⟩ := hk y (subset_closure hy) x hx _ hτ
    have hG := G_nonneg hτ' (y - x)
    have k0p : 0 ≤ o.k0 (t - s) y x := add_nonneg (G_nonneg hτ _)
      (mul_nonneg (o.chi_nonneg y) (G_nonneg hτ _))
    have e1 : (F s y + l * U s y) * o.k0 (t - s) y x ≤ p y * (C * G (18 * (t - s)) (y - x)) :=
      (mul_le_mul_of_nonneg_right (hp y hy) k0p).trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans b0) (hp0 y hy))
    have e2 : -dot (o.k1 (t - s) y x) (h s y) ≤ C * wA (t - s) * G (18 * (t - s)) (y - x)
        * ‖h s y‖ :=
      (neg_le_abs _).trans ((abs_dot_le _ _).trans
        (mul_le_mul_of_nonneg_right b1 (norm_nonneg _)))
    have e3 : -(U s y * o.kr (t - s) y x) ≤ |U s y| * (C * wA (t - s) * G (18 * (t - s)) (y - x)) :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left b3 (abs_nonneg _))
    have e4 : (‖h s y‖ + |U s y|) * (C * wA (t - s) * G (18 * (t - s)) (y - x))
        ≤ q y * (C * wA (t - s) * G (18 * (t - s)) (y - x)) :=
      mul_le_mul_of_nonneg_right (hq y hy) (by positivity)
    rw [ker]
    linarith [show (‖h s y‖ + |U s y|) * (C * wA (t - s) * G (18 * (t - s)) (y - x))
      = C * wA (t - s) * G (18 * (t - s)) (y - x) * ‖h s y‖
        + |U s y| * (C * wA (t - s) * G (18 * (t - s)) (y - x)) by ring]
  refine (setIntegral_mono_on (o.integrableOn_of_continuousOn cker)
    ((ip.const_mul C).add (iq.const_mul (C * wA (t - s)))) o.measurableSet hle).trans (le_of_eq ?_)
  rw [integral_add' (ip.const_mul C) (iq.const_mul _), integral_const_mul, integral_const_mul]
  ring

private lemma ker_neg (U : ℝ → EE n → ℝ) (h : ℝ → EE n → EE n →L[ℝ] ℝ) (F : ℝ → EE n → ℝ)
    (l t s : ℝ)
    (x y : EE n) : o.ker (fun s y => -U s y) (fun s y => -h s y) (fun s y => -F s y) l t x s y
      = -o.ker U h F l t x s y := by
  simp only [ker, dot_neg_right]; ring

/-- two-sided bound with constants -/
private lemma exists_ker_abs : ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : ℝ → EE n → ℝ) (h : ℝ → EE n → EE n →L[ℝ] ℝ)
    (F : ℝ → EE n → ℝ) (l t s : ℝ) (x : EE n), s < t → x ∈ Ω → ContinuousOn (U s) (closure Ω) →
    ContinuousOn (h s) (closure Ω) → ContinuousOn (F s) (closure Ω) → ∀ p q : ℝ, 0 ≤ p →
    (∀ y ∈ Ω, |F s y + l * U s y| ≤ p) → (∀ y ∈ Ω, ‖h s y‖ + |U s y| ≤ q) →
    |∫ y in Ω, o.ker U h F l t x s y| ≤ C * (p + wA (t - s) * q) := by
  obtain ⟨C, hC, hk⟩ := o.exists_ker_bound
  refine ⟨C, hC, fun U h F l t s x hst hx cU ch cF p q hp0 hp hq => ?_⟩
  have hτ' : 0 < 18 * (t - s) := by linarith [sub_pos.2 hst]
  have hw := wA_nonneg (t - s)
  obtain ⟨z, hz⟩ := o.dom.ne
  have hq0 : 0 ≤ q := le_trans (by positivity) (hq z hz)
  have i1 := setInt_G_le (Ω := Ω) hτ' x
  have hb : C * ((∫ y in Ω, p * G (18 * (t - s)) (y - x))
      + wA (t - s) * ∫ y in Ω, q * G (18 * (t - s)) (y - x)) ≤ C * (p + wA (t - s) * q) := by
    rw [integral_const_mul, integral_const_mul]
    have a1 := mul_le_mul_of_nonneg_left i1 hp0
    have a2 := mul_le_mul_of_nonneg_left i1 hq0
    rw [mul_one] at a1 a2
    gcongr
  refine abs_le.2 ⟨?_, ?_⟩
  · have h2 := hk (fun s y => -U s y) (fun s y => -h s y) (fun s y => -F s y) l t s x hst hx cU.neg
      ch.neg cF.neg (fun _ => p) (fun _ => q) continuousOn_const continuousOn_const
      (fun y hy => by
        have := (abs_le.1 (hp y hy)).1
        linarith) (fun _ _ => hp0) (fun y hy => by rw [norm_neg, abs_neg]; exact hq y hy)
    simp only [ker_neg, integral_neg] at h2
    linarith
  · exact (hk U h F l t s x hst hx cU ch cF (fun _ => p) (fun _ => q) continuousOn_const
      continuousOn_const (fun y hy => (le_abs_self _).trans (hp y hy)) (fun _ _ => hp0) hq).trans hb

variable {T : ℝ} {U : ℝ → EE n → ℝ} {U1 : ℝ → EE n → EE n →L[ℝ] ℝ} {U2 : ℝ → EE n → Bil n}
  {h : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 : ℝ → EE n → Bil n} {F : ℝ → EE n → ℝ}

private lemma Sol.cU (H : o.Sol T U U1 U2 h h1 F) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ContinuousOn (U s) (closure Ω) :=
  H.c0.comp (f := fun y => (s, y)) (by fun_prop) fun _ hy => ⟨⟨hs.1.le, hs.2⟩, hy⟩

private lemma Sol.cU0 (H : o.Sol T U U1 U2 h h1 F) (hT : 0 ≤ T) : ContinuousOn (U 0) (closure Ω) :=
  H.c0.comp (f := fun y => (0, y)) (by fun_prop) fun _ hy => ⟨⟨le_rfl, hT⟩, hy⟩

private lemma Sol.ch' (H : o.Sol T U U1 U2 h h1 F) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ContinuousOn (h s) (closure Ω) :=
  H.ch.comp (f := fun y => (s, y)) (by fun_prop) fun _ hy => ⟨hs, hy⟩

private lemma Sol.cF' (H : o.Sol T U U1 U2 h h1 F) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ContinuousOn (F s) (closure Ω) :=
  H.cF.comp (f := fun y => (s, y)) (by fun_prop) fun _ hy => ⟨hs, hy⟩

/-- a continuous function on a compact cylinder is bounded -/
private lemma Sol.bound (H : o.Sol T U U1 U2 h h1 F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, |U s y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod o.dom.isCompact_closure).exists_bound_of_continuousOn H.c0
  exact ⟨max M 0, le_max_right _ _, fun s hs y hy => (hM (s, y) ⟨hs, hy⟩).trans (le_max_left _ _)⟩

/-- the representation formula for bounded data -/
private lemma rep1 (H : o.Sol T U U1 U2 h h1 F)
    {B : ℝ} (hh : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B)
    (hF : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y| ≤ B) {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n}
    (hx : x ∈ Ω) : U t x = exp (-1 * t) * (∫ y in Ω, U 0 y * o.k0 t y x)
      + ∫ s in (0 : ℝ)..t, exp (-1 * (t - s)) * ∫ y in Ω, o.ker U h F 1 t x s y := by
  obtain ⟨M, hM, hU⟩ := H.bound
  obtain ⟨C, hC, hk⟩ := o.exists_ker_abs
  have hB : 0 ≤ B := (norm_nonneg _).trans (hh t ht x (subset_closure hx))
  have hT2 : 0 ≤ T ^ (1 / 2 : ℝ) := rpow_nonneg (ht.1.le.trans ht.2) _
  refine o.rep H ht 1 hx (a := 1 / 2) (b := 0)
    (C := C * ((B + M) * T ^ (1 / 2 : ℝ) + (1 + T ^ (1 / 2 : ℝ)) * (B + M))) (by norm_num)
    (by norm_num) le_rfl one_pos fun s hs => ?_
  have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
  have hτ : 0 < t - s := sub_pos.2 hs.2
  have hτT : t - s ≤ T := by linarith [hs.1, ht.2]
  have k := hk U h F 1 t s x hs.2 hx (H.cU o hs') (H.ch' o hs') (H.cF' o hs') (B + M) (B + M)
    (by positivity) (fun y hy => by
      rw [one_mul]
      exact (abs_add_le _ _).trans (add_le_add (hF s hs' y (subset_closure hy))
        (hU s ⟨hs'.1.le, hs'.2⟩ y (subset_closure hy))))
    (fun y hy => add_le_add (hh s hs' y (subset_closure hy))
        (hU s ⟨hs'.1.le, hs'.2⟩ y (subset_closure hy)))
  have w := wA_le hτ hτT
  have w0 := rpow_le_of_le hτ hτT (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [neg_zero, Real.rpow_zero, sub_zero] at w0
  have e1 : exp (-1 * (t - s)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have p1 : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) := by positivity
  rw [abs_mul, abs_of_pos (exp_pos _), neg_zero, Real.rpow_zero, mul_one]
  have hBM : 0 ≤ B + M := by positivity
  calc _ ≤ 1 * (C * ((B + M) * 1 + wA (t - s) * (B + M))) := by
        rw [mul_one (B + M)]; exact mul_le_mul e1 k (abs_nonneg _) zero_le_one
    _ ≤ 1 * (C * ((B + M) * (T ^ (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2) : ℝ))
          + (1 + T ^ (1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2) : ℝ) * (B + M))) := by gcongr
    _ = _ := by ring

private lemma exists_init_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : EE n → ℝ) (M : ℝ),
    ContinuousOn g (closure Ω) →
    (∀ y ∈ closure Ω, |g y| ≤ M) → ∀ x ∈ Ω, ∀ t, 0 < t → |∫ y in Ω, g y * o.k0 t y x| ≤ C * M := by
  obtain ⟨C, hC, hk⟩ := o.exists_kernel_bound
  refine ⟨C, hC, fun g M cg hg x hx t ht => ?_⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg x (subset_closure hx))
  have ht' : 0 < 18 * t := by positivity
  have i1 : IntegrableOn (fun y => M * C * G (18 * t) (y - x)) Ω :=
    ((int_G_left ht' x).const_mul _).integrableOn
  have h2 := norm_integral_le_of_norm_le (μ := volume.restrict Ω) (f := fun y => g y * o.k0 t y x)
    i1 ((ae_restrict_mem o.measurableSet).mono fun y hy => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hg y (subset_closure hy)) (hk y (subset_closure hy) x hx t ht).1
        (norm_nonneg _) hM)
  rw [integral_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (setInt_G_le (Ω := Ω) ht' x)
    (show 0 ≤ M * C by positivity)
  rw [Real.norm_eq_abs] at h2
  linarith

set_option maxHeartbeats 1000000 in
-- the absorption argument carries a long list of quantified bounds
/-- weighted sup bound for solutions -/
private theorem exists_weighted (T : ℝ) (hT : 0 < T) (B' : ℝ) (hB' : 0 ≤ B') : ∃ C : ℝ, 0 ≤ C ∧
    ∃ μ0 : ℝ,
    1 ≤ μ0 ∧ ∀ (U : ℝ → EE n → ℝ) (U1 : ℝ → EE n → EE n →L[ℝ] ℝ) (U2 : ℝ → EE n → Bil n)
    (h : ℝ → EE n → EE n →L[ℝ] ℝ) (h1 : ℝ → EE n → Bil n) (F : ℝ → EE n → ℝ),
    o.Sol T U U1 U2 h h1 F → ∀ B M A : ℝ, (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B) →
    (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y| ≤ B) → (∀ y ∈ closure Ω, |U 0 y| ≤ M) → 0 ≤ A →
    ∀ μ, μ0 ≤ μ → (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y + U s y| ≤ A * exp (μ * s)) →
    (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ A * exp (μ * s) + B' * |U s y|) →
    ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
      |U t x| ≤ (C * M + C * μ ^ (-(1 / 8) : ℝ) * A) * exp (μ * t) := by
  obtain ⟨C, hC, hk⟩ := o.exists_ker_abs
  obtain ⟨C1, hC1, hi⟩ := o.exists_init_bound
  have hT2 : 0 ≤ T ^ (1 / 2 : ℝ) := by positivity
  set D := T ^ (1 / 2 : ℝ) + (1 + T ^ (1 / 2 : ℝ)) with hD
  have I1 := Ib_nonneg (1 / 2 + 1 / 8) 0
  set K := 2 * C * D * Ib (1 / 2 + 1 / 8) 0 * T ^ (3 / 8 : ℝ) with hK
  have hD0 : 0 ≤ D := by positivity
  have hK0 : 0 ≤ K := by positivity
  set m := 2 * K * (1 + B') + 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; linarith [show 0 ≤ 2 * K * (1 + B') by positivity]
  refine ⟨2 * (C1 + K), by positivity, m ^ (8 : ℝ), Real.one_le_rpow hm1 (by norm_num),
    fun U U1 U2 h h1 F H B M A hh hF hM hA μ hμ hFU hhU => ?_⟩
  have hμ1 : (1 : ℝ) ≤ μ := (Real.one_le_rpow hm1 (by norm_num : (0 : ℝ) ≤ 8)).trans hμ
  have hμ0 : 0 < μ := by linarith
  have hμ8 : μ ^ (-(1 / 8) : ℝ) ≤ 1 / m := by
    have e : m = (m ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_mul (show (0 : ℝ) ≤ m by linarith)]; norm_num
    rw [Real.rpow_neg hμ0.le, show 1 / m = m⁻¹ from one_div m]
    refine inv_anti₀ (show (0 : ℝ) < m by linarith) ?_
    nth_rw 1 [e]
    exact Real.rpow_le_rpow (by positivity) hμ (by norm_num)
  set η := μ ^ (-(1 / 8) : ℝ) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηK : η * (K * (1 + B')) ≤ 1 / 2 := by
    have : 1 / m * (K * (1 + B')) ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), hm]; linarith
    exact (mul_le_mul_of_nonneg_right hμ8 (by positivity)).trans this
  obtain ⟨z, hz⟩ := o.dom.ne
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (subset_closure hz))
  obtain ⟨P0, hP0, hU⟩ := H.bound
  have key : ∀ p ∈ Ioc 0 T ×ˢ closure Ω, |U p.1 p.2|
      ≤ 2 * (C1 * M + K * η * A) * exp (μ * p.1) := by
    refine absorb (f := fun p : ℝ × EE n => |U p.1 p.2|) (wt := fun p => exp (μ * p.1)) (P0 := P0)
      (fun p hp => ?_) hP0 (by positivity) (fun p _ => (exp_pos _).le) ?_
    · have h1 := hU p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 hp.2
      have h2 : 1 ≤ exp (μ * p.1) := one_le_exp (mul_nonneg hμ0.le hp.1.1.le)
      nlinarith
    · rintro P hP hPU ⟨t, x⟩ ⟨ht, hx⟩
      replace ht : t ∈ Ioc 0 T := ht
      replace hx : x ∈ closure Ω := hx
      change |U t x| ≤ _
      refine le_closure (f := fun x => |U t x|) (H.cU o ht).abs (fun x hx => ?_) hx
      have ht0 : 0 < t := ht.1
      rw [o.rep1 H hh hF ht hx]
      have e2 : exp (-1 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have b1 : |exp (-1 * t) * ∫ y in Ω, U 0 y * o.k0 t y x| ≤ C1 * M := by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        have := hi (U 0) M (H.cU0 o hT.le) hM x hx t ht0
        calc _ ≤ 1 * (C1 * M) := mul_le_mul e2 this (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have b2 := norm_time_exp_le (a := 1 / 2) (θ := 0) (Q := C * D * (2 * A + (1 + B') * P))
        (by norm_num) (by norm_num) le_rfl one_pos ht0 hμ0 (by positivity)
        (f := fun s => exp (-1 * (t - s)) * ∫ y in Ω, o.ker U h F 1 t x s y) fun s hs => by
          have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
          have hτ : 0 < t - s := sub_pos.2 hs.2
          have hτT : t - s ≤ T := by linarith [hs.1, ht.2]
          have pU : ∀ y ∈ Ω, |U s y| ≤ P * exp (μ * s) := fun y hy =>
            hPU (s, y) ⟨hs', subset_closure hy⟩
          have k := hk U h F 1 t s x hs.2 hx (H.cU o hs') (H.ch' o hs') (H.cF' o hs')
            (A * exp (μ * s)) (A * exp (μ * s) + (1 + B') * (P * exp (μ * s))) (by positivity)
            (fun y hy => by rw [one_mul]; exact hFU s hs' y (subset_closure hy))
            (fun y hy => by
              have h3 := hhU s hs' y (subset_closure hy)
              have h4 := mul_le_mul_of_nonneg_left (pU y hy) hB'
              have h5 := pU y hy
              linarith)
          have w := wA_le hτ hτT
          have w0 := rpow_le_of_le hτ hτT (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          rw [neg_zero, Real.rpow_zero, sub_zero] at w0
          have e1 : exp (-1 * (t - s)) ≤ 1 := exp_le_one_iff.2 (by linarith)
          have p1 : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) := by positivity
          have p3 : 0 ≤ exp (μ * s) := (exp_pos _).le
          have q1 : A * exp (μ * s) ≤ (2 * A + (1 + B') * P) * exp (μ * s) :=
            mul_le_mul_of_nonneg_right (by
              linarith [show 0 ≤ (1 + B') * P by positivity]) p3
          have q2 : A * exp (μ * s) + (1 + B') * (P * exp (μ * s))
              ≤ (2 * A + (1 + B') * P) * exp (μ * s) := by
            linarith [show 0 ≤ A * exp (μ * s) by positivity,
              show (2 * A + (1 + B') * P) * exp (μ * s) = A * exp (μ * s) + (A * exp (μ * s)
                + (1 + B') * (P * exp (μ * s))) by ring]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), neg_zero, Real.rpow_zero, one_mul]
          have hw := wA_nonneg (t - s)
          set X := (2 * A + (1 + B') * P) * exp (μ * s) with hX
          have hX0 : 0 ≤ X := by positivity
          calc _ ≤ 1 * (C * (X * 1 + wA (t - s) * X)) := by
                rw [mul_one X]
                exact mul_le_mul e1 (k.trans (by gcongr)) (abs_nonneg _) zero_le_one
            _ ≤ 1 * (C * (X * (T ^ (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2) : ℝ))
                  + (1 + T ^ (1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2) : ℝ) * X)) := by gcongr
            _ = _ := by rw [hX, hD]; ring
      have t1 : t ^ (1 - (1 / 2 + 1 / 8) - 0 : ℝ) ≤ T ^ (3 / 8 : ℝ) := by
        rw [show (1 - (1 / 2 + 1 / 8) - 0 : ℝ) = 3 / 8 by norm_num]
        exact Real.rpow_le_rpow ht0.le ht.2 (by norm_num)
      have ex1 : 1 ≤ exp (μ * t) := one_le_exp (mul_nonneg hμ0.le ht0.le)
      have b3 := b2.trans (mul_le_mul_of_nonneg_left t1 (by positivity))
      rw [Real.norm_eq_abs] at b3
      have hCM : 0 ≤ C1 * M := by positivity
      calc _ ≤ C1 * M * exp (μ * t) + C * D * (2 * A + (1 + B') * P) * (exp (μ * t) * η)
            * Ib (1 / 2 + 1 / 8) 0 * T ^ (3 / 8 : ℝ) :=
            (abs_add_le _ _).trans (add_le_add (b1.trans (le_mul_of_one_le_right hCM ex1)) b3)
        _ = (C1 * M + K * η * A + η * (K * (1 + B')) * P / 2) * exp (μ * t) := by rw [hK]; ring
        _ ≤ (C1 * M + K * η * A + P / 2) * exp (μ * t) := by
            refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
            nlinarith
  intro t ht x hx
  refine (key (t, x) ⟨ht, hx⟩).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  have h5 : 0 ≤ K * M := by positivity
  have h6 : 0 ≤ C1 * (η * A) := by positivity
  nlinarith

/-- solutions of the homogeneous problem vanish -/
private theorem sol_zero {T : ℝ} (H : o.Sol T U U1 U2 h h1 F) {B B' : ℝ}
    (hh : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B)
    (hF : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y| ≤ B) (hB' : 0 ≤ B')
    (h0 : ∀ y ∈ closure Ω, U 0 y = 0) (hFU : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, F s y + U s y = 0)
    (hhU : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B' * |U s y|) {t : ℝ} (ht : t ∈ Ioc 0 T)
    {x : EE n} (hx : x ∈ closure Ω) : U t x = 0 := by
  obtain ⟨C, hC, μ0, hμ0, k⟩ := o.exists_weighted T (ht.1.trans_le ht.2) B' hB'
  have := k U U1 U2 h h1 F H B 0 0 hh hF (fun y hy => by rw [h0 y hy, abs_zero]) le_rfl μ0 le_rfl
    (fun s hs y hy => by rw [hFU s hs y hy, abs_zero, zero_mul])
    (fun s hs y hy => by rw [zero_mul, zero_add]; exact hhU s hs y hy) t ht x hx
  rw [mul_zero, mul_zero, add_zero, zero_mul] at this
  exact abs_nonpos_iff.1 this

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma norm_time_le2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b a' b' t C C' : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b) (hb1 : b < 1) (ha' : 0 ≤ a') (ha1' : a' < 1)
    (hb' : 0 ≤ b') (hb1' : b' < 1) (ht : 0 < t) {f : ℝ → F}
    (hf : ∀ s ∈ Ioo 0 t, ‖f s‖ ≤ C * ((t - s) ^ (-a) * s ^ (-b))
      + C' * ((t - s) ^ (-a') * s ^ (-b'))) :
    ‖∫ s in (0 : ℝ)..t, f s‖
      ≤ C * Ib a b * t ^ (1 - a - b) + C' * Ib a' b' * t ^ (1 - a' - b') := by
  have i1 := (intervalIntegrable_time ha ha1 hb hb1 ht).const_mul C
  have i2 := (intervalIntegrable_time ha' ha1' hb' hb1' ht).const_mul C'
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f) ht.le
    (g := fun s => C * ((t - s) ^ (-a) * s ^ (-b)) + C' * ((t - s) ^ (-a') * s ^ (-b'))) (by
      have h2 : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff]
      filter_upwards [h2] with s hs hs'
      exact hf s ⟨hs'.1, lt_of_le_of_ne hs'.2 hs⟩) (i1.add i2)
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_time ht, integral_time ht]
  ring

private lemma GA_add_le {σ M M' Z : ℝ} (hσ : 0 < σ) {g g' : EE n → ℝ} (hg : Bdd g M)
    (hg' : Bdd g' M')
    (h : ∀ y, |g y| ≤ |g' y| + Z) (x : EE n) : GA σ g x ≤ GA σ g' x + Z := by
  have i1 := integrable_abs_mul_G hσ hg x
  have i2 := integrable_abs_mul_G hσ hg' x
  have i3 := (integrable_G_sub hσ x).const_mul Z
  calc GA σ g x ≤ ∫ y, (|g' y| * G σ (x - y) + Z * G σ (x - y)) :=
        integral_mono i1 (i2.add i3) fun y => by
          have := mul_le_mul_of_nonneg_right (h y) (G_nonneg hσ (x - y))
          rw [add_mul] at this; exact this
    _ = _ := by rw [integral_add i2 i3, integral_const_mul, integral_G_sub hσ, mul_one, GA]

namespace Geo

variable (o : Geo Ω)

variable {T : ℝ} {U U' : ℝ → EE n → ℝ} {U1 U1' : ℝ → EE n → EE n →L[ℝ] ℝ}
  {U2 U2' : ℝ → EE n → Bil n}
  {h h' : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 h1' : ℝ → EE n → Bil n} {F F' : ℝ → EE n → ℝ}

private lemma Sol.sub (H : o.Sol T U U1 U2 h h1 F) (H' : o.Sol T U' U1' U2' h' h1' F') :
    o.Sol T (fun s y => U s y - U' s y) (fun s y => U1 s y - U1' s y)
      (fun s y => U2 s y - U2' s y) (fun s y => h s y - h' s y) (fun s y => h1 s y - h1' s y)
      (fun s y => F s y - F' s y) where
  c0 := H.c0.sub H'.c0
  c1 := H.c1.sub H'.c1
  c2 := H.c2.sub H'.c2
  ch := H.ch.sub H'.ch
  ch1 := H.ch1.sub H'.ch1
  cF := H.cF.sub H'.cF
  d1 := fun t ht x hx => (H.d1 t ht x hx).sub (H'.d1 t ht x hx)
  d2 := fun t ht x hx => (H.d2 t ht x hx).sub (H'.d2 t ht x hx)
  dh := fun t ht x hx => (H.dh t ht x hx).sub (H'.dh t ht x hx)
  eq := fun t ht x hx => ((H.eq t ht x hx).sub (H'.eq t ht x hx)).congr_deriv (by
    rw [tr_sub, tr_sub]; ring)
  bU := fun t ht x hx => by
    rw [_root_.sub_apply, H.bU t ht x hx, H'.bU t ht x hx, sub_zero]
  bh := fun t ht x hx => by
    rw [_root_.sub_apply, H.bh t ht x hx, H'.bh t ht x hx, sub_zero]

private lemma tr_zero : tr (0 : Bil n) = 0 := by simp [tr]

/-- a classical solution without drift, seen as a solution in divergence form -/
private lemma Cls.toSol {R : ℝ → EE n → ℝ} (H : o.Cls T U U1 U2 R)
    (cF : ContinuousOn (fun p : ℝ × EE n => F p.1 p.2) (Ioc 0 T ×ˢ closure Ω))
    (e : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, R t x = tr (U2 t x) + F t x) :
    o.Sol T U U1 U2 (fun _ _ => 0) (fun _ _ => 0) F where
  c0 := H.c0
  c1 := H.c1
  c2 := H.c2
  ch := continuousOn_const
  ch1 := continuousOn_const
  cF := cF
  d1 := H.d1
  d2 := H.d2
  dh := fun t _ x _ => hasFDerivWithinAt_const _ _ _
  eq := fun t ht x hx => (H.dt t ht x (subset_closure hx)).congr_deriv (by
    rw [e t ht x hx, tr_zero, add_zero])
  bU := H.bU
  bh := fun _ _ _ _ => rfl

/-- solvability of the damped heat equation -/
private theorem heat_solver {T K : ℝ} (hT : 0 < T) {g : EE n → ℝ} (cg : ContinuousOn g (closure Ω))
    {k : ℝ → EE n → ℝ}
    (ck : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioc 0 T ×ˢ closure Ω))
    (hk : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |k t x| ≤ K) (hH : HolF Ω T (9 / 16) (1 / 32) k) :
    ∃ N Φ, 0 ≤ N ∧ Dat Ω T (1 / 2) N Φ ∧ HolF Ω T (9 / 16 + 1 / 8) (1 / 32) Φ ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
        Φ t x = k t x - (o.PR t (Ω.indicator g) x + o.VR Φ t x) - o.So g Φ t x) ∧
      o.Cls T (o.So g Φ) (o.So1 g Φ) (o.So2 g Φ)
        fun t x => tr (o.So2 g Φ t x) + (k t x - o.So g Φ t x) := by
  obtain ⟨M, hM⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn cg
  obtain ⟨z, hz⟩ := o.dom.ne
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (subset_closure hz))
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hk T ⟨hT, le_rfl⟩ z (subset_closure hz))
  have p1 : ∀ θ : ℝ, 0 ≤ θ → ∀ s ∈ Ioc 0 T, 1 ≤ T ^ θ * s ^ (-θ) := fun θ hθ s hs => by
    have := rpow_le_of_le hs.1 hs.2 hθ
    rwa [neg_zero, Real.rpow_zero, sub_zero] at this
  set B := T ^ (1 / 2 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  set N := K * B + M with hN
  have hN0 : 0 ≤ N := by positivity
  obtain ⟨C, hC, hd⟩ := o.exists_density T hT B hB0 (1 / 2) le_rfl (by norm_num)
  have bg : Bdd (Ω.indicator g) M := o.bdd_ind cg hM
  have DF : Dat Ω T (1 / 2) N k := ⟨ck, fun s hs x hx => by
    have h1 := p1 (1 / 2) (by norm_num) s hs
    have h2 : 0 ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hs.1.le _
    calc _ ≤ K * (B * s ^ (-(1 / 2) : ℝ)) := (hk s hs x hx).trans (le_mul_of_one_le_right hK0 h1)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) h2⟩
  have Dc : Dat Ω T (1 / 2) B (fun _ _ => (-1 : ℝ)) := ⟨continuousOn_const, fun s hs x _ => by
    rw [abs_neg, abs_one]; exact p1 (1 / 2) (by norm_num) s hs⟩
  obtain ⟨Φ, D, e⟩ := hd N (fun _ _ => 0) (fun _ _ => -1) k g hN0 continuousOn_const
    (fun t _ x _ => by rw [norm_zero]; exact hB0) Dc DF ⟨bg.meas, fun y => (bg.le y).trans (by
      rw [hN]; linarith [show 0 ≤ K * B by positivity])⟩
  have hCN : 0 ≤ C * N := by positivity
  have D' : Dat Ω T (9 / 16) (C * N * T ^ (1 / 16 : ℝ)) Φ := ⟨D.c, fun s hs x hx => by
    refine (D.b s hs x hx).trans ?_
    have := rpow_le_of_le hs.1 hs.2 (show (1 / 2 : ℝ) ≤ 9 / 16 by norm_num)
    rw [show (9 / 16 - 1 / 2 : ℝ) = 1 / 16 by norm_num] at this
    calc _ ≤ C * N * (T ^ (1 / 16 : ℝ) * s ^ (-(9 / 16) : ℝ)) := mul_le_mul_of_nonneg_left this hCN
      _ = _ := by ring⟩
  have HΦ : HolF Ω T (9 / 16 + 1 / 8) (1 / 32) Φ :=
    o.holF_density (B := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (b := fun _ _ => 0) (c := fun _ _ => -1) (F := k) (g := g)
      (fun _ _ _ _ => by rw [norm_zero]) le_rfl (holF_const _ (by norm_num))
      ((bdF_const (Ω := Ω) (T := T) (-1 : ℝ)).mono (by norm_num)) (holF_const _ (by norm_num)) hH
      bg D' (by positivity) e
  have e' : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω,
      Φ t x = k t x - (o.PR t (Ω.indicator g) x + o.VR Φ t x) - o.So g Φ t x := fun t ht x hx => by
    rw [e t ht x hx, o.So_pos ht.1]; simp only [dot, _root_.zero_apply, zero_mul,
      Finset.sum_const_zero]; ring
  refine ⟨C * N, Φ, hCN, D, HΦ, e', ?_⟩
  obtain ⟨L, hL, hL'⟩ := HΦ
  have c := o.cls_So (θ := 1 / 2) (γ := 9 / 16 + 1 / 8) (β := 1 / 32) cg hM hCN D (by norm_num)
    (by norm_num) hL' hL (by norm_num) (by norm_num) (by norm_num) (by norm_num) e
  refine ⟨c.c0, c.c1, c.c2, ?_, c.d1, c.d2, fun t ht x hx => (c.dt t ht x hx).congr_deriv ?_, c.bU⟩
  · refine c.cR.congr fun p hp => ?_
    simp only [dot, _root_.zero_apply, zero_mul, Finset.sum_const_zero]; ring
  · simp only [dot, _root_.zero_apply, zero_mul, Finset.sum_const_zero]; ring

/-- a solution of the damped heat equation is the constructed one -/
private lemma heat_unique {k : ℝ → EE n → ℝ} (H : o.Sol T U U1 U2 (fun _ _ => 0) (fun _ _ => 0)
    fun s y => k s y - U s y) (H' : o.Sol T U' U1' U2' (fun _ _ => 0) (fun _ _ => 0)
    fun s y => k s y - U' s y) (h0 : ∀ y ∈ closure Ω, U 0 y = U' 0 y) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∀ x ∈ closure Ω, U t x = U' t x) ∧ ∀ x ∈ closure Ω, U1 t x = U1' t x := by
  obtain ⟨M, hM, hb⟩ := (H.sub o H').bound
  have e0 : ∀ x ∈ closure Ω, U t x = U' t x := fun x hx => by
    refine sub_eq_zero.1 (o.sol_zero (H.sub o H') (B := M) (B' := 0) (fun s _ y _ => by
      rw [sub_zero, norm_zero]; exact hM) (fun s hs y hy => ?_) le_rfl
      (fun y hy => sub_eq_zero.2 (h0 y hy)) (fun s _ y _ => by ring)
      (fun s _ y _ => by rw [sub_zero, norm_zero, zero_mul]) ht hx)
    rw [show k s y - U s y - (k s y - U' s y) = -(U s y - U' s y) by ring, abs_neg]
    exact hb s ⟨hs.1.le, hs.2⟩ y hy
  exact ⟨e0, fun x hx => (o.uniqueDiffOn x hx).eq (H.d1 t ht x hx)
    ((H'.d1 t ht x hx).congr e0 (e0 x hx))⟩

/-- **Gradient lemma**: on a short window, if `|U| ≤ Q` and the Gaussian averages of the source
`k` are bounded by `Q * σ ^ (-a)`, then `‖U1 t x - o.P1 t (Ω.indicator (U 0)) x‖ ≤ C * Q` (with
the zero extension of `U 0` outside `Ω`). -/
private theorem grad_local (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1 / 2) : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧
    ∃ C : ℝ,
    0 ≤ C ∧ ∀ (δ : ℝ) (U : ℝ → EE n → ℝ) (U1 : ℝ → EE n → EE n →L[ℝ] ℝ) (U2 : ℝ → EE n → Bil n)
    (k : ℝ → EE n → ℝ) (K Q : ℝ), δ ≤ δ0 →
    o.Sol δ U U1 U2 (fun _ _ => 0) (fun _ _ => 0) (fun s y => k s y - U s y) →
    ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioc 0 δ ×ˢ closure Ω) →
    (∀ t ∈ Ioc 0 δ, ∀ x ∈ closure Ω, |k t x| ≤ K) → HolF Ω δ (9 / 16) (1 / 32) k →
    (∀ s ∈ Icc 0 δ, ∀ y ∈ closure Ω, |U s y| ≤ Q) →
    (∀ s ∈ Ioc 0 δ, ∀ σ, 0 < σ → σ ≤ 18 → ∀ x ∈ closure Ω, GA σ (ex Ω k s) x ≤ Q * σ ^ (-a)) →
    ∀ t ∈ Ioc 0 δ, ∀ x ∈ closure Ω, ‖U1 t x - o.P1 t (Ω.indicator (U 0)) x‖ ≤ C * Q := by
  obtain ⟨C, hC, hG⟩ := o.exists_GA_bound
  set D := 2 * C with hD
  have hD0 : 0 ≤ D := by positivity
  have I0 := Ib_nonneg (1 / 2 + a) (1 / 2)
  have I1 := Ib_nonneg (1 / 2 + a) 0
  have I2 := Ib_nonneg (1 / 2) (1 / 2)
  set q := 2 * (D * Ib (1 / 2 + a) (1 / 2)) + 1 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith [mul_nonneg hD0 I0]
  have hpos : 0 < 1 / 2 - a := by linarith
  set δ0 := (1 / q) ^ (1 / (1 / 2 - a)) with hδ0
  have hδ0p : 0 < δ0 := by positivity
  have hδ01 : δ0 ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one (by linarith)).2 hq1)
    (by positivity)
  have hδ02 : δ0 ^ (1 / 2 - a) = 1 / q := by
    rw [hδ0, ← Real.rpow_mul (by positivity), one_div_mul_cancel hpos.ne', Real.rpow_one]
  set A := D + 1 / 2 + 1 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨δ0, hδ0p, hδ01, D * Ib (1 / 2 + a) 0 + D * (2 * A) * Ib (1 / 2) (1 / 2), by positivity,
    fun δ U U1 U2 k K Q hδ H ck hk hH hU hQ t ht x hx => ?_⟩
  have hδp : 0 < δ := ht.1.trans_le ht.2
  have hδ1 : δ ≤ 1 := hδ.trans hδ01
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hU 0 ⟨le_rfl, hδp.le⟩ x hx)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hk t ht x hx)
  have cg : ContinuousOn (U 0) (closure Ω) := H.cU0 o hδp.le
  obtain ⟨N, Φ, hN, DΦ, -, e, cl⟩ := o.heat_solver hδp cg ck hk hH
  have cF : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2 - o.So (U 0) Φ p.1 p.2)
      (Ioc 0 δ ×ˢ closure Ω) := ck.sub (cl.c0.mono (prod_mono Ioc_subset_Icc_self le_rfl))
  have H' := cl.toSol o cF fun t _ x _ => rfl
  have uq := fun s (hs : s ∈ Ioc 0 δ) => o.heat_unique H H' (fun y _ => (o.So_zero y).symm) hs
  have bg : Bdd (Ω.indicator (U 0)) Q := o.bdd_ind cg (hU 0 ⟨le_rfl, hδp.le⟩)
  have g0 : ∀ y ∉ Ω, Ω.indicator (U 0) y = 0 := fun y hy => indicator_of_notMem hy _
  have wA' : ∀ τ, 0 < τ → τ ≤ 1 → wA τ ≤ 2 * τ ^ (-(1 / 2) : ℝ) := fun τ h0 h1 => by
    have := wA_le h0 h1
    rwa [Real.one_rpow, one_add_one_eq_two] at this
  have bk : ∀ s ∈ Ioc 0 δ, Bdd (ex Ω k s) K := fun s hs =>
    o.bdd_ind (slice_t (S := Ioc 0 δ) ck hs) (hk s hs)
  -- averages of the density
  have avg : ∀ P, 0 ≤ P → (∀ p ∈ Ioc 0 δ ×ˢ closure Ω, |Φ p.1 p.2 - k p.1 p.2|
      ≤ P * p.1 ^ (-(1 / 2) : ℝ)) → ∀ s ∈ Ioc 0 δ, ∀ τ, 0 < τ → τ ≤ 1 → ∀ x ∈ closure Ω,
      GA (18 * τ) (ex Ω Φ s) x ≤ Q * τ ^ (-a) + P * s ^ (-(1 / 2) : ℝ) := by
    intro P hP hb s hs τ hτ hτ1 x hx
    have h1 : 0 < 18 * τ := by positivity
    refine (GA_add_le h1 (o.bdd_ex DΦ hN hs) (bk s hs) (Z := P * s ^ (-(1 / 2) : ℝ))
      (fun y => ?_) x).trans (add_le_add_left ?_ _)
    · by_cases hy : y ∈ Ω
      · rw [ex, ex, indicator_of_mem hy, indicator_of_mem hy]
        have h2 := hb (s, y) ⟨hs, subset_closure hy⟩
        have h3 := abs_add_le (k s y) (Φ s y - k s y)
        rw [add_sub_cancel] at h3
        exact h3.trans (add_le_add_right h2 _)
      · rw [ex_zero y hy, ex_zero y hy, abs_zero, zero_add]
        exact mul_nonneg hP (Real.rpow_nonneg hs.1.le _)
    · refine (hQ s hs _ h1 (by linarith) x hx).trans (mul_le_mul_of_nonneg_left ?_ hQ0)
      exact Real.rpow_le_rpow_of_nonpos hτ (by linarith) (by linarith)
  have key : ∀ p ∈ Ioc 0 δ ×ˢ closure Ω, |Φ p.1 p.2 - k p.1 p.2|
      ≤ 2 * (A * Q) * p.1 ^ (-(1 / 2) : ℝ) := by
    refine absorb (P0 := N + K) (fun p hp => ?_) (by positivity) (by positivity)
      (fun p hp => Real.rpow_nonneg hp.1.1.le _) ?_
    · have h1 : 1 ≤ p.1 ^ (-(1 / 2) : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp.1.1 (hp.1.2.trans hδ1) (by norm_num)
      have h2 := DΦ.b p.1 hp.1 p.2 hp.2
      have h3 := hk p.1 hp.1 p.2 hp.2
      calc _ ≤ |Φ p.1 p.2| + |k p.1 p.2| := abs_sub _ _
        _ ≤ N * p.1 ^ (-(1 / 2) : ℝ) + K * p.1 ^ (-(1 / 2) : ℝ) :=
            add_le_add h2 (h3.trans (le_mul_of_one_le_right hK0 h1))
        _ = _ := by ring
    · rintro P hP hb ⟨r, z⟩ ⟨hr, hz⟩
      replace hr : r ∈ Ioc 0 δ := hr
      replace hz : z ∈ closure Ω := hz
      change |Φ r z - k r z| ≤ (A * Q + P / 2) * r ^ (-(1 / 2) : ℝ)
      have hr1 : r ≤ 1 := hr.2.trans hδ1
      set w := r ^ (-(1 / 2) : ℝ) with hw
      have hw1 : 1 ≤ w := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr1 (by norm_num)
      have b1 : |o.PR r (Ω.indicator (U 0)) z| ≤ D * Q * w := by
        refine (hG _ _ bg g0 z hz r hr.1).2.2.2.trans ?_
        have h2 := GA_le (show 0 < 18 * r by linarith [hr.1]) bg z
        have h3 := GA_nonneg (show 0 < 18 * r by linarith [hr.1]) (Ω.indicator (U 0)) z
        calc _ ≤ C * (2 * w) * Q := by
              gcongr
              exact wA' r hr.1 hr1
          _ = _ := by rw [hD]; ring
      have b2 : |o.VR Φ r z|
          ≤ D * (Q + P) * Ib (1 / 2 + a) (1 / 2) * r ^ (1 - (1 / 2 + a) - 1 / 2) := by
        refine norm_time_le (F := ℝ) (a := 1 / 2 + a) (b := 1 / 2) (by linarith) (by linarith)
          (by norm_num) (by norm_num) hr.1 fun s hs => ?_
        have hs' : s ∈ Ioc 0 δ := ⟨hs.1, hs.2.le.trans hr.2⟩
        have hτ : 0 < r - s := sub_pos.2 hs.2
        have hτ1 : r - s ≤ 1 := by linarith [hs.1]
        have h1 := (hG _ _ (o.bdd_ex DΦ hN hs') ex_zero z hz _ hτ).2.2.2
        have h2 := avg P hP hb s hs' _ hτ hτ1 z hz
        have h3 := GA_nonneg (show 0 < 18 * (r - s) by linarith) (ex Ω Φ s) z
        have s1 : 1 ≤ s ^ (-(1 / 2) : ℝ) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 (hs'.2.trans hδ1) (by norm_num)
        have t1 : 1 ≤ (r - s) ^ (-a) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ hτ1 (by linarith)
        have t0 : 0 < (r - s) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hτ _
        have e1 : (r - s) ^ (-(1 / 2 + a)) = (r - s) ^ (-(1 / 2) : ℝ) * (r - s) ^ (-a) := by
          rw [← Real.rpow_add hτ]; congr 1; ring
        rw [Real.norm_eq_abs, e1]
        set X := (r - s) ^ (-a)
        set Y := s ^ (-(1 / 2) : ℝ)
        have h4 : Q * X + P * Y ≤ (Q + P) * (X * Y) := by
          have h5 : X ≤ X * Y := le_mul_of_one_le_right (by linarith) s1
          have h6 : Y ≤ X * Y := le_mul_of_one_le_left (by linarith) t1
          nlinarith [mul_le_mul_of_nonneg_left h5 hQ0, mul_le_mul_of_nonneg_left h6 hP]
        calc _ ≤ C * (2 * (r - s) ^ (-(1 / 2) : ℝ)) * ((Q + P) * (X * Y)) := by
              refine h1.trans ?_
              refine mul_le_mul (mul_le_mul_of_nonneg_left (wA' _ hτ hτ1) (by linarith))
                (h2.trans h4) h3 (by positivity)
          _ = _ := by rw [hD]; ring
      have b3 : r ^ (1 - (1 / 2 + a) - 1 / 2) ≤ w * (1 / q) := by
        rw [show (1 - (1 / 2 + a) - 1 / 2 : ℝ) = -(1 / 2) + (1 / 2 - a) by ring,
          Real.rpow_add hr.1, ← hδ02]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr.1.le (hr.2.trans hδ) hpos.le) (by positivity)
      have b4 : D * Ib (1 / 2 + a) (1 / 2) * (1 / q) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by linarith), hq]; linarith
      have b5 : |o.So (U 0) Φ r z| ≤ Q := by
        rw [← (uq r hr).1 z hz]; exact hU r ⟨hr.1.le, hr.2⟩ z hz
      have b6 : |Φ r z - k r z| ≤ |o.PR r (Ω.indicator (U 0)) z| + |o.VR Φ r z|
          + |o.So (U 0) Φ r z| := by
        rw [e r hr z hz, show k r z - (o.PR r (Ω.indicator (U 0)) z + o.VR Φ r z)
          - o.So (U 0) Φ r z - k r z = -(o.PR r (Ω.indicator (U 0)) z + o.VR Φ r z
          + o.So (U 0) Φ r z) by ring, abs_neg]
        exact abs_add_three _ _ _
      have b7 : D * (Q + P) * Ib (1 / 2 + a) (1 / 2) * r ^ (1 - (1 / 2 + a) - 1 / 2)
          ≤ (Q + P) / 2 * w := by
        calc _ ≤ D * (Q + P) * Ib (1 / 2 + a) (1 / 2) * (w * (1 / q)) := by gcongr
          _ = D * Ib (1 / 2 + a) (1 / 2) * (1 / q) * ((Q + P) * w) := by ring
          _ ≤ 1 / 2 * ((Q + P) * w) := mul_le_mul_of_nonneg_right b4 (by positivity)
          _ = _ := by ring
      have b8 : Q ≤ Q * w := le_mul_of_one_le_right hQ0 hw1
      have hfin : (A * Q + P / 2) * w = D * Q * w + (Q + P) / 2 * w + Q * w := by rw [hA]; ring
      rw [hfin]
      linarith
  rw [(uq t ht).2 x hx, So1, add_sub_cancel_left]
  have ht1 : t ≤ 1 := ht.2.trans hδ1
  have b1 : ‖o.V1 Φ t x‖ ≤ D * Q * Ib (1 / 2 + a) 0 * t ^ (1 - (1 / 2 + a) - 0)
      + D * (2 * (A * Q)) * Ib (1 / 2) (1 / 2) * t ^ (1 - 1 / 2 - 1 / 2 : ℝ) := by
    refine norm_time_le2 (by linarith) (by linarith) le_rfl one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ht.1 fun s hs => ?_
    have hs' : s ∈ Ioc 0 δ := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hτ : 0 < t - s := sub_pos.2 hs.2
    have hτ1 : t - s ≤ 1 := by linarith [hs.1]
    have h1 := (hG _ _ (o.bdd_ex DΦ hN hs') ex_zero x hx _ hτ).2.1
    have h2 := avg _ (by positivity) key s hs' _ hτ hτ1 x hx
    have h3 := GA_nonneg (show 0 < 18 * (t - s) by linarith) (ex Ω Φ s) x
    have t0 : 0 < (t - s) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hτ _
    have e1 : (t - s) ^ (-(1 / 2 + a)) = (t - s) ^ (-(1 / 2) : ℝ) * (t - s) ^ (-a) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    rw [e1, neg_zero, Real.rpow_zero]
    calc _ ≤ C * (2 * (t - s) ^ (-(1 / 2) : ℝ)) * (Q * (t - s) ^ (-a)
            + 2 * (A * Q) * s ^ (-(1 / 2) : ℝ)) :=
          h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left (wA' _ hτ hτ1) (by linarith)) h2 h3
            (by positivity))
      _ = _ := by rw [hD]; ring
  have t1 : t ^ (1 - (1 / 2 + a) - 0) ≤ 1 := Real.rpow_le_one ht.1.le ht1 (by linarith)
  have t2 : t ^ (1 - 1 / 2 - 1 / 2 : ℝ) = 1 := by norm_num
  rw [t2] at b1
  refine b1.trans ?_
  have h4 : D * Q * Ib (1 / 2 + a) 0 * t ^ (1 - (1 / 2 + a) - 0) ≤ D * Q * Ib (1 / 2 + a) 0 * 1 :=
    mul_le_mul_of_nonneg_left t1 (by positivity)
  linarith

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma HolF.win {F : Type*} [NormedAddCommGroup F] {T γ β r δ : ℝ} {ψ : ℝ → EE n → F}
    (h : HolF Ω T γ β ψ) (hγ : 0 ≤ γ) (hr : 0 ≤ r) (hδ : r + δ ≤ T) :
    HolF Ω δ γ β fun s x => ψ (r + s) x := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨L, hL, fun s hs x hx y hy => (h (r + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x hx y
    hy).trans ?_⟩
  have := Real.rpow_le_rpow_of_nonpos hs.1 (show s ≤ r + s by linarith)
    (show -γ ≤ 0 by linarith)
  gcongr

private lemma contOn_win {F : Type*} [NormedAddCommGroup F] {T r δ : ℝ} {ψ : ℝ → EE n → F}
    (h : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (Ioc 0 T ×ˢ closure Ω)) (hr : 0 ≤ r)
    (hδ : r + δ ≤ T) :
    ContinuousOn (fun p : ℝ × EE n => ψ (r + p.1) p.2) (Ioc 0 δ ×ˢ closure Ω) :=
  h.comp (f := fun p : ℝ × EE n => (r + p.1, p.2)) (by fun_prop) fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩

namespace Geo

variable (o : Geo Ω)

variable {T : ℝ} {U U' : ℝ → EE n → ℝ} {U1 U1' : ℝ → EE n → EE n →L[ℝ] ℝ}
  {U2 U2' : ℝ → EE n → Bil n}
  {h h' : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 h1' : ℝ → EE n → Bil n} {F F' : ℝ → EE n → ℝ}

/-- restriction of a solution to a time window -/
private lemma Sol.win (H : o.Sol T U U1 U2 h h1 F) {r δ : ℝ} (hr : 0 ≤ r) (hδ : r + δ ≤ T) :
    o.Sol δ (fun s => U (r + s)) (fun s => U1 (r + s)) (fun s => U2 (r + s)) (fun s => h (r + s))
      (fun s => h1 (r + s)) (fun s => F (r + s)) where
  c0 := H.c0.comp (f := fun p : ℝ × EE n => (r + p.1, p.2)) (by fun_prop) fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  c1 := contOn_win H.c1 hr hδ
  c2 := contOn_win H.c2 hr hδ
  ch := contOn_win H.ch hr hδ
  ch1 := contOn_win H.ch1 hr hδ
  cF := contOn_win H.cF hr hδ
  d1 := fun t ht x hx => H.d1 (r + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  d2 := fun t ht x hx => H.d2 (r + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  dh := fun t ht x hx => H.dh (r + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  eq := fun t ht x hx => by
    have h2 := H.eq (r + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
    exact h2.comp_const_add r t
  bU := fun t ht x hx => H.bU (r + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  bh := fun t ht x hx => H.bh (r + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx

/-- gradient bound for the damped heat equation, uniform in the length of the time interval -/
private theorem grad_global (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : ℝ) (U : ℝ → EE n → ℝ) (U1 : ℝ → EE n → EE n →L[ℝ] ℝ) (U2 : ℝ → EE n → Bil n)
    (k : ℝ → EE n → ℝ) (K Q P : ℝ),
    o.Sol T U U1 U2 (fun _ _ => 0) (fun _ _ => 0) (fun s y => k s y - U s y) →
    ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioc 0 T ×ˢ closure Ω) →
    (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |k t x| ≤ K) → HolF Ω T (9 / 16) (1 / 32) k → 0 ≤ P →
    (∀ s ∈ Ioc 0 1, ∀ x ∈ closure Ω, ‖o.P1 s (Ω.indicator (U 0)) x‖ ≤ P) → ∀ t ∈ Ioc 0 T,
    (∀ s ∈ Icc 0 t, ∀ y ∈ closure Ω, |U s y| ≤ Q) →
    (∀ s ∈ Ioc 0 t, ∀ σ, 0 < σ → σ ≤ 18 → ∀ x ∈ closure Ω, GA σ (ex Ω k s) x ≤ Q * σ ^ (-a)) →
    ∀ x ∈ closure Ω, ‖U1 t x‖ ≤ C * Q + P := by
  obtain ⟨δ0, hδ, hδ1, C, hC, hg⟩ := o.grad_local a ha ha1
  obtain ⟨C1, hC1, hs⟩ := o.exists_simple_bound 1 one_pos
  have hC1' : 0 ≤ C1 := by linarith
  refine ⟨C + C1 * δ0 ^ (-(1 / 2) : ℝ), by positivity,
    fun T U U1 U2 k K Q P H ck hk hH hP hP1 t ht hU hQ x hx => ?_⟩
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hU 0 ⟨le_rfl, ht.1.le⟩ x hx)
  have hp : 0 ≤ C1 * δ0 ^ (-(1 / 2) : ℝ) * Q := by positivity
  by_cases h : t ≤ δ0
  · have H' := H.win o le_rfl (show 0 + t ≤ T by linarith [ht.2])
    simp only [zero_add] at H'
    have h1 := hg t U U1 U2 k K Q h H' (ck.mono (prod_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
      (fun s hs => hk s ⟨hs.1, hs.2.trans ht.2⟩) (by
        have := hH.win (by norm_num) le_rfl (show 0 + t ≤ T by linarith [ht.2])
        simpa only [zero_add] using this) hU hQ t ⟨ht.1, le_rfl⟩ x hx
    have h2 := hP1 t ⟨ht.1, h.trans hδ1⟩ x hx
    have h3 := norm_add_le (U1 t x - o.P1 t (Ω.indicator (U 0)) x) (o.P1 t (Ω.indicator (U 0)) x)
    rw [sub_add_cancel] at h3
    linarith
  · rw [not_le] at h
    have hr : 0 ≤ t - δ0 := by linarith
    have hr' : t - δ0 + δ0 ≤ T := by linarith [ht.2]
    have h1 := hg δ0 _ _ _ (fun s => k (t - δ0 + s)) K Q le_rfl (H.win o hr hr')
      (contOn_win ck hr hr')
      (fun s hs => hk _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (hH.win (by norm_num) hr hr')
      (fun s hs => hU _ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun s hs => hQ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) δ0 ⟨hδ, le_rfl⟩ x hx
    simp only [sub_add_cancel, add_zero] at h1
    have cg : ContinuousOn (U (t - δ0)) (closure Ω) :=
      H.cU o ⟨by linarith, by linarith [ht.2]⟩
    have h2 := (hs _ Q (o.bdd_ind cg (hU _ ⟨hr, by linarith⟩))
      (fun y hy => indicator_of_notMem hy _) x hx δ0 ⟨hδ, hδ1⟩).2.1
    have h3 := norm_add_le (U1 t x - o.P1 δ0 (Ω.indicator (U (t - δ0))) x)
      (o.P1 δ0 (Ω.indicator (U (t - δ0))) x)
    rw [sub_add_cancel] at h3
    linarith

/-- the system with a prescribed conversion rate `k` -/
private structure Sys (κ T : ℝ) (u0 v0 w0 : EE n → ℝ) (k u v w : ℝ → EE n → ℝ)
    (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ) (u2 v2 w2 : ℝ → EE n → Bil n) : Prop where
  su : o.Sol T u u1 u2 (fun s y => -(u s y • v1 s y))
    (fun s y => -((u1 s y).smulRight (v1 s y) + u s y • v2 s y)) (fun s y => κ - k s y - u s y)
  sv : o.Sol T v v1 v2 (fun _ _ => 0) (fun _ _ => 0) (fun s y => k s y - v s y)
  sw : o.Sol T w w1 w2 (fun _ _ => 0) (fun _ _ => 0) (fun s y => v s y - w s y)
  ck : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioc 0 T ×ˢ closure Ω)
  kH : HolF Ω T (9 / 16) (1 / 32) k
  iu : ∀ x ∈ closure Ω, u 0 x = u0 x
  iv : ∀ x ∈ closure Ω, v 0 x = v0 x
  iw : ∀ x ∈ closure Ω, w 0 x = w0 x

private lemma P1_zero {g : EE n → ℝ} (hg : ∀ x ∈ closure Ω, g x = 0) {t : ℝ} (ht : 0 < t)
    (x : EE n) :
    o.P1 t (Ω.indicator g) x = 0 := by
  have e : Ω.indicator g = fun _ => 0 := by
    ext y
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, hg y (subset_closure hy)]
    · rw [indicator_of_notMem hy]
  have b : Bdd (fun _ : EE n => (0 : ℝ)) 0 := ⟨aestronglyMeasurable_const, fun y => by simp⟩
  rw [e, o.P1_eq ht b]
  simp

/-- **stability** of the system with respect to the conversion rate -/
private theorem stab (T : ℝ) (hT : 0 < T) (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∃ μ0 : ℝ, 1 ≤ μ0 ∧
    ∀ (κ : ℝ) (u0 v0 w0 : EE n → ℝ) (k u v w k' u' v' w' : ℝ → EE n → ℝ)
    (u1 v1 w1 u1' v1' w1' : ℝ → EE n → EE n →L[ℝ] ℝ) (u2 v2 w2 u2' v2' w2' : ℝ → EE n → Bil n),
    o.Sys κ T u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 →
    o.Sys κ T u0 v0 w0 k' u' v' w' u1' v1' w1' u2' v2' w2' →
    (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |u' s y| ≤ B) →
    (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖v1 s y‖ ≤ B) → ∀ D μ, 0 ≤ D → μ0 ≤ μ →
    (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |k s y - k' s y| ≤ D * exp (μ * s)) →
    ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |u t x - u' t x| ≤ C * μ ^ (-(1 / 8) : ℝ) * D * exp (μ * t) ∧
      |v t x - v' t x| ≤ C * μ ^ (-(1 / 8) : ℝ) * D * exp (μ * t) ∧
      |w t x - w' t x| ≤ C * μ ^ (-(1 / 8) : ℝ) * D * exp (μ * t) := by
  obtain ⟨C1, hC1, μ1, hμ1, W1⟩ := o.exists_weighted T hT 0 le_rfl
  obtain ⟨C2, hC2, μ2, hμ2, W2⟩ := o.exists_weighted T hT B hB
  obtain ⟨C3, hC3, G3⟩ := o.grad_global 0 le_rfl (by norm_num)
  set c := C3 * (C1 + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨C1 + C1 * C1 + C2 * (B * c + 1), by positivity, max μ1 μ2, hμ1.trans (le_max_left _ _),
    fun κ u0 v0 w0 k u v w k' u' v' w' u1 v1 w1 u1' v1' w1' u2 v2 w2 u2' v2' w2' S S' hu' hv1 D μ hD
      hμ hk t ht x hx => ?_⟩
  have hμa : μ1 ≤ μ := (le_max_left _ _).trans hμ
  have hμb : μ2 ≤ μ := (le_max_right _ _).trans hμ
  have hμ0 : 1 ≤ μ := hμ1.trans hμa
  have hη1 : μ ^ (-(1 / 8) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hμ0 (by norm_num)
  have hη0 : 0 ≤ μ ^ (-(1 / 8) : ℝ) := Real.rpow_nonneg (by linarith) _
  set η := μ ^ (-(1 / 8) : ℝ) with hη
  have em : ∀ s ∈ Ioc 0 T, exp (μ * s) ≤ exp (μ * T) := fun s hs =>
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by linarith))
  -- the difference of the infected cells
  have SV := S.sv.sub o S'.sv
  obtain ⟨Mv, hMv, bV⟩ := SV.bound
  have hV : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |v s y - v' s y| ≤ C1 * η * D * exp (μ * s) := by
    intro s hs y hy
    have := W1 _ _ _ _ _ _ SV (D * exp (μ * T) + Mv) 0 D
      (fun s _ y _ => by rw [sub_zero, norm_zero]; positivity) (fun s hs y hy => by
        have h1 := (hk s hs y hy).trans (mul_le_mul_of_nonneg_left (em s hs) hD)
        have h2 := bV s ⟨hs.1.le, hs.2⟩ y hy
        rw [show k s y - v s y - (k' s y - v' s y) = (k s y - k' s y) - (v s y - v' s y) by ring]
        exact (abs_sub _ _).trans (add_le_add h1 h2))
      (fun y hy => by rw [S.iv y hy, S'.iv y hy, sub_self, abs_zero]) hD μ hμa
      (fun s hs y hy => by
        rw [show k s y - v s y - (k' s y - v' s y) + (v s y - v' s y) = k s y - k' s y by ring]
        exact hk s hs y hy)
      (fun s _ y _ => by rw [sub_zero, norm_zero]; positivity) s hs y hy
    rw [mul_zero, zero_add] at this
    linarith
  have hV0 : ∀ y ∈ closure Ω, v 0 y - v' 0 y = 0 := fun y hy => by
    rw [S.iv y hy, S'.iv y hy, sub_self]
  -- its gradient
  have hG : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖v1 s y - v1' s y‖ ≤ c * (D * exp (μ * s)) := by
    intro s hs y hy
    have H0 : o.Sol T (fun s y => v s y - v' s y) (fun s y => v1 s y - v1' s y)
        (fun s y => v2 s y - v2' s y) (fun _ _ => 0) (fun _ _ => 0)
        (fun s y => (k s y - k' s y) - (v s y - v' s y)) := by
      have h1 := SV
      simp only [sub_zero] at h1
      convert h1 using 3
      ring
    have em' : ∀ r ≤ s, exp (μ * r) ≤ exp (μ * s) := fun r hr =>
      exp_le_exp.2 (mul_le_mul_of_nonneg_left hr (by linarith))
    have hE : 0 ≤ D * exp (μ * s) := by positivity
    have h2 := G3 T _ _ _ (fun s y => k s y - k' s y) (D * exp (μ * T))
      ((C1 + 1) * (D * exp (μ * s))) 0 H0 (S.ck.sub S'.ck) (fun r hr z hz => (hk r hr z hz).trans
        (mul_le_mul_of_nonneg_left (em r hr) hD))
      ((S.kH.add S'.kH.neg).congr fun r _ z _ => sub_eq_add_neg _ _) le_rfl
      (fun r hr z hz => by rw [o.P1_zero hV0 hr.1, norm_zero]) s hs (fun r hr z hz => by
        rcases hr.1.eq_or_lt with h0 | h0
        · rw [← h0, hV0 z hz, abs_zero]; positivity
        · refine (hV r ⟨h0, hr.2.trans hs.2⟩ z hz).trans ?_
          have h3 := em' r hr.2
          calc _ ≤ C1 * 1 * D * exp (μ * s) := by gcongr
            _ ≤ _ := by nlinarith)
      (fun r hr σ hσ _ z hz => by
        have hr' : r ∈ Ioc 0 T := ⟨hr.1, hr.2.trans hs.2⟩
        have bk : Bdd (ex Ω (fun s y => k s y - k' s y) r) (D * exp (μ * s)) :=
          o.bdd_ind (slice_t (S := Ioc 0 T) (ψ := fun s y => k s y - k' s y) (S.ck.sub S'.ck) hr')
            fun z hz => (hk r hr' z hz).trans (mul_le_mul_of_nonneg_left (em' r hr.2) hD)
        rw [neg_zero, Real.rpow_zero, mul_one]
        refine (GA_le hσ bk z).trans ?_
        nlinarith) y hy
    rw [hc]; linarith
  -- the uninfected cells
  have SU := S.su.sub o S'.su
  obtain ⟨Mu, hMu, bU⟩ := SU.bound
  have hh : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖-(u s y • v1 s y) - -(u' s y • v1' s y)‖
      ≤ (B * c + 1) * D * exp (μ * s) + B * |u s y - u' s y| := by
    intro s hs y hy
    have e1 : -(u s y • v1 s y) - -(u' s y • v1' s y)
        = -((u s y - u' s y) • v1 s y + u' s y • (v1 s y - v1' s y)) := by
      rw [sub_smul, smul_sub]; abel
    rw [e1, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h3 := mul_le_mul_of_nonneg_left (hv1 s hs y hy) (abs_nonneg (u s y - u' s y))
    have h4 := mul_le_mul (hu' s hs y hy) (hG s hs y hy) (norm_nonneg _) hB
    have h5 : 0 ≤ D * exp (μ * s) := by positivity
    nlinarith
  have hU : |u t x - u' t x| ≤ C2 * η * ((B * c + 1) * D) * exp (μ * t) := by
    have hA : 0 ≤ (B * c + 1) * D := by positivity
    have hA1 : D ≤ (B * c + 1) * D := by nlinarith [mul_nonneg (mul_nonneg hB hc0) hD]
    have := W2 _ _ _ _ _ _ SU ((B * c + 1) * D * exp (μ * T) + (B + 1) * Mu) 0 ((B * c + 1) * D)
      (fun s hs y hy => by
        have h1 := hh s hs y hy
        have h2 := bU s ⟨hs.1.le, hs.2⟩ y hy
        have h3 := mul_le_mul_of_nonneg_left (em s hs) hA
        have h4 := mul_le_mul_of_nonneg_left h2 hB
        linarith) (fun s hs y hy => by
        have h1 := hk s hs y hy
        have h2 := bU s ⟨hs.1.le, hs.2⟩ y hy
        have h3 := mul_le_mul hA1 (em s hs) (exp_pos _).le hA
        have h4 : 0 ≤ B * Mu := by positivity
        rw [show κ - k s y - u s y - (κ - k' s y - u' s y)
          = -((k s y - k' s y) + (u s y - u' s y)) by ring, abs_neg]
        refine (abs_add_le _ _).trans ?_
        linarith)
      (fun y hy => by rw [S.iu y hy, S'.iu y hy, sub_self, abs_zero]) hA μ hμb
      (fun s hs y hy => by
        rw [show κ - k s y - u s y - (κ - k' s y - u' s y) + (u s y - u' s y)
          = -(k s y - k' s y) by ring, abs_neg]
        exact (hk s hs y hy).trans (mul_le_mul_of_nonneg_right hA1 (exp_pos _).le))
      hh t ht x hx
    rw [mul_zero, zero_add] at this
    exact this
  -- the virus particles
  have SW := S.sw.sub o S'.sw
  obtain ⟨Mw, hMw, bW⟩ := SW.bound
  have hW : |w t x - w' t x| ≤ C1 * η * (C1 * D) * exp (μ * t) := by
    have hV' : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |v s y - v' s y| ≤ C1 * D * exp (μ * s) :=
      fun s hs y hy => (hV s hs y hy).trans (by
        calc _ ≤ C1 * 1 * D * exp (μ * s) := by gcongr
          _ = _ := by ring)
    have := W1 _ _ _ _ _ _ SW (Mv + Mw) 0 (C1 * D)
      (fun s _ y _ => by rw [sub_zero, norm_zero]; positivity) (fun s hs y hy => by
        have h1 := bV s ⟨hs.1.le, hs.2⟩ y hy
        have h2 := bW s ⟨hs.1.le, hs.2⟩ y hy
        rw [show v s y - w s y - (v' s y - w' s y) = (v s y - v' s y) - (w s y - w' s y) by ring]
        exact (abs_sub _ _).trans (add_le_add h1 h2))
      (fun y hy => by rw [S.iw y hy, S'.iw y hy, sub_self, abs_zero]) (by positivity) μ hμa
      (fun s hs y hy => by
        rw [show v s y - w s y - (v' s y - w' s y) + (w s y - w' s y) = v s y - v' s y by ring]
        exact hV' s hs y hy)
      (fun s _ y _ => by rw [sub_zero, norm_zero]; positivity) t ht x hx
    rw [mul_zero, zero_add] at this
    exact this
  have hE : 0 ≤ η * D * exp (μ * t) := by positivity
  have x1 : 0 ≤ C1 * C1 := by positivity
  have x2 : 0 ≤ C2 * (B * c + 1) := by positivity
  have hV' := hV t ht x hx
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg x1 hE, mul_nonneg x2 hE, mul_nonneg hC1 hE]

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma HolF.mono_exp {F : Type*} [NormedAddCommGroup F] {T γ β β' : ℝ} {ψ : ℝ → EE n → F}
    (hΩ : IsCompact (closure Ω)) (h : HolF Ω T γ β ψ) (h0 : 0 < β') (hb : β' ≤ β) :
    HolF Ω T γ β' ψ := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨R, hR⟩ := hΩ.isBounded.exists_norm_le
  have hR1 : 0 ≤ (2 * |R|) ^ (β - β') := by positivity
  refine ⟨L * (2 * |R|) ^ (β - β'), by positivity,
    fun s hs x hx y hy => (h s hs x hx y hy).trans ?_⟩
  rcases (norm_nonneg (x - y)).eq_or_lt with h1 | h1
  · rw [← h1, Real.zero_rpow (by linarith : β ≠ 0), Real.zero_rpow h0.ne']; simp
  · have h2 : ‖x - y‖ ≤ 2 * |R| := by
      have := norm_sub_le x y
      linarith [hR x hx, hR y hy, le_abs_self R]
    have h3 : ‖x - y‖ ^ β = ‖x - y‖ ^ (β - β') * ‖x - y‖ ^ β' := by
      rw [← Real.rpow_add h1]; congr 1; ring
    have h4 := Real.rpow_le_rpow h1.le h2 (show 0 ≤ β - β' by linarith)
    have h5 : 0 ≤ s ^ (-γ) := Real.rpow_nonneg hs.1.le _
    rw [h3]
    calc _ ≤ L * s ^ (-γ) * ((2 * |R|) ^ (β - β') * ‖x - y‖ ^ β') := by gcongr
      _ = _ := by ring

private lemma HolF.tr {T γ β : ℝ} {ψ : ℝ → EE n → Bil n} (h : HolF Ω T γ β ψ) :
    HolF Ω T γ β fun s x => tr (ψ s x) := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨‖trL n‖ * L, by positivity, fun s hs x hx y hy => ?_⟩
  rw [Real.norm_eq_abs, ← tr_sub]
  refine (abs_tr_le _).trans ?_
  calc _ ≤ ‖trL n‖ * (L * s ^ (-γ) * ‖x - y‖ ^ β) :=
        mul_le_mul_of_nonneg_left (h s hs x hx y hy) (norm_nonneg _)
    _ = _ := by ring

private lemma BdF.tr {T θ : ℝ} {ψ : ℝ → EE n → Bil n} (h : BdF Ω T θ ψ) :
    BdF Ω T θ fun s x => tr (ψ s x) := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨‖trL n‖ * L, by positivity, fun s hs x hx => (abs_tr_le _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs x hx) (norm_nonneg _)

private lemma continuous_tr : Continuous (tr : Bil n → ℝ) := by
  have : (tr : Bil n → ℝ) = trL n := funext fun B => (trL_apply B).symm
  rw [this]; exact (trL n).continuous

private lemma BdF.dat {T θ : ℝ} {ψ : ℝ → EE n → ℝ} (h : BdF Ω T θ ψ)
    (c : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (Ioc 0 T ×ˢ closure Ω)) :
    ∃ N, 0 ≤ N ∧ Dat Ω T θ N ψ := by
  obtain ⟨N, hN, h⟩ := h
  exact ⟨N, hN, c, h⟩

private lemma Dat.mono_const {T θ N N' : ℝ} {ψ : ℝ → EE n → ℝ} (h : Dat Ω T θ N ψ) (hN : N ≤ N') :
    Dat Ω T θ N' ψ :=
  ⟨h.c, fun s hs x hx => (h.b s hs x hx).trans
    (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hs.1.le _))⟩

private lemma bdF_of_le {T K : ℝ} (hK : 0 ≤ K) {F : Type*} [NormedAddCommGroup F] {ψ : ℝ → EE n → F}
    (h : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖ψ s x‖ ≤ K) : BdF Ω T 0 ψ :=
  ⟨K, hK, fun s hs x hx => by rw [neg_zero, Real.rpow_zero, mul_one]; exact h s hs x hx⟩

namespace Geo

variable (o : Geo Ω)

private lemma holF_So {T θ N β : ℝ} {g : EE n → ℝ} {Φ : ℝ → EE n → ℝ}
    (cg : ContinuousOn g (closure Ω))
    (hN : 0 ≤ N) (h : Dat Ω T θ N Φ) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 4) :
    HolF Ω T (3 / 2 * β) β (o.So g Φ) := by
  obtain ⟨M, hM⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn cg
  have b := o.bdd_ind cg hM
  have h1 := (o.holF_P (T := T) hβ (by linarith) b fun y hy => indicator_of_notMem hy _).1
  have h2 := (o.holF_V hβ hβ1 h hN hθ hθ1).1
  exact (h1.add (h2.mono (by linarith))).congr fun s hs x _ => o.So_pos hs.1 x

/-- **linear solvability** of the system with a prescribed conversion rate -/
private theorem exists_sys {κ T K Lg : ℝ} (hT : 0 < T) {u0 v0 w0 : EE n → ℝ}
    (cu : ContinuousOn u0 (closure Ω)) (cv : ContinuousOn v0 (closure Ω))
    (cw : ContinuousOn w0 (closure Ω)) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖) {k : ℝ → EE n → ℝ}
    (ck : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioc 0 T ×ˢ closure Ω))
    (hk : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |k t x| ≤ K) (hH : HolF Ω T (9 / 16) (1 / 32) k) :
    ∃ (u v w : ℝ → EE n → ℝ) (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ) (u2 v2 w2 : ℝ → EE n → Bil n),
      o.Sys κ T u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 ∧
      o.Cls T u u1 u2 (fun t x => tr (u2 t x) + (dot (-(v1 t x)) (u1 t x)
        + (-tr (v2 t x) - 1) * u t x + (κ - k t x))) ∧
      o.Cls T v v1 v2 (fun t x => tr (v2 t x) + (k t x - v t x)) ∧
      o.Cls T w w1 w2 (fun t x => tr (w2 t x) + (v t x - w t x)) ∧
      BdF Ω T (3 / 4) (fun t x => -tr (v2 t x) - 1) := by
  have hc := o.dom.isCompact_closure
  obtain ⟨z, hz⟩ := o.dom.ne
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hk T ⟨hT, le_rfl⟩ z (subset_closure hz))
  have sub1 : Ioc 0 T ×ˢ closure Ω ⊆ Icc 0 T ×ˢ closure Ω := prod_mono Ioc_subset_Icc_self le_rfl
  -- infected cells
  obtain ⟨Nv, Φ, hNv, DΦ, HΦ, -, V⟩ := o.heat_solver hT cv ck hk hH
  set v := o.So v0 Φ with hv
  set v1 := o.So1 v0 Φ with hv1
  set v2 := o.So2 v0 Φ with hv2
  have cvv : ContinuousOn (fun p : ℝ × EE n => v p.1 p.2) (Ioc 0 T ×ˢ closure Ω) := V.c0.mono sub1
  obtain ⟨Bv, hBv⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn V.c0
  have Hv : HolF Ω T (9 / 16) (1 / 32) v :=
    (o.holF_So cv hNv DΦ (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num)
  -- virus particles
  obtain ⟨Nw, Φw, hNw, DΦw, -, -, W⟩ := o.heat_solver hT cw cvv (fun t ht x hx =>
    hBv (t, x) ⟨⟨ht.1.le, ht.2⟩, hx⟩) Hv
  -- gradient of the infected cells
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn cv
  have bg : Bdd (Ω.indicator v0) M := o.bdd_ind cv hM
  obtain ⟨g1, g2, g3, g4⟩ := o.lip_data (T := T) (β := 1 / 128) (by norm_num) (by norm_num) bg hM
    hLg hL
  have b1 : BdF Ω T 0 v1 := g3.add ((o.bdF_V DΦ hNv (by norm_num) (by norm_num)).2.1.mono
    (by norm_num))
  have H1 : HolF Ω T (1 / 8) (1 / 128) v1 := (g4.mono (by norm_num)).add
    ((o.holF_V (β := 1 / 128) (by norm_num) (by norm_num) DΦ hNv (by norm_num)
      (by norm_num)).2.1.mono (by norm_num))
  obtain ⟨t1, t2⟩ := o.holF_V2 (θ := 1 / 2) (γ := 9 / 16 + 1 / 8) (β := 1 / 32) (by norm_num)
    (by norm_num) DΦ hNv (by norm_num) HΦ (by norm_num) (by norm_num)
  rw [show (1 / 32 / 4 : ℝ) = 1 / 128 by norm_num] at t1
  have b2 : BdF Ω T (3 / 4) v2 := (g1.mono (by norm_num)).add (t2.mono (by norm_num))
  have H2 : HolF Ω T (3 / 4) (1 / 128) v2 := (g2.mono (by norm_num)).add (t1.mono (by norm_num))
  set c : ℝ → EE n → ℝ := fun t x => -tr (v2 t x) - 1 with hcdef
  have bc : BdF Ω T (3 / 4) c := (b2.tr.neg.add ((bdF_const (-1 : ℝ)).mono (by norm_num))).congr
    fun s _ x _ => sub_eq_add_neg _ _
  have Hc : HolF Ω T (3 / 4) (1 / 128) c :=
    (H2.tr.neg.add (holF_const (-1 : ℝ) (by norm_num))).congr fun s _ x _ => sub_eq_add_neg _ _
  have cc : ContinuousOn (fun p : ℝ × EE n => c p.1 p.2) (Ioc 0 T ×ˢ closure Ω) :=
    (continuous_tr.comp_continuousOn V.c2).neg.sub continuousOn_const
  have cF : ContinuousOn (fun p : ℝ × EE n => κ - k p.1 p.2) (Ioc 0 T ×ˢ closure Ω) :=
    continuousOn_const.sub ck
  have bF : BdF Ω T (3 / 4) fun s x => κ - k s x :=
    (bdF_of_le (K := |κ| + K) (by positivity) fun s hs x hx =>
      (abs_sub _ _).trans (add_le_add_right (hk s hs x hx) _)).mono (by norm_num)
  have HF : HolF Ω T (3 / 4) (1 / 128) fun s x => κ - k s x :=
    ((holF_const κ (by norm_num)).add ((hH.mono_exp hc (by norm_num) (by norm_num)).mono
      (by norm_num)).neg).congr fun s _ x _ => sub_eq_add_neg _ _
  obtain ⟨B1, hB1, b1'⟩ := b1
  simp only [neg_zero, Real.rpow_zero, mul_one] at b1'
  obtain ⟨B2, hB2, Dc⟩ := bc.dat cc
  obtain ⟨B3, hB3, DF⟩ := bF.dat cF
  obtain ⟨Mu, hMu⟩ := hc.exists_bound_of_continuousOn cu
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu z (subset_closure hz))
  have bu : Bdd (Ω.indicator u0) Mu := o.bdd_ind cu hMu
  obtain ⟨C, hC, hd⟩ := o.exists_density T hT (B1 + B2) (by positivity) (3 / 4) (by norm_num) le_rfl
  obtain ⟨Ψ, DΨ, e⟩ := hd (B3 + Mu) (fun t x => -(v1 t x)) c (fun s x => κ - k s x) u0
    (by positivity) V.c1.neg (fun t ht x hx => by rw [norm_neg]; linarith [b1' t ht x hx])
    (Dc.mono_const (by linarith)) (DF.mono_const (by linarith))
    ⟨bu.meas, fun y => (bu.le y).trans (by linarith)⟩
  have hCN : 0 ≤ C * (B3 + Mu) := by positivity
  have HΨ := o.holF_density (β := 1 / 128) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun t ht x hx => by rw [norm_neg]; exact b1' t ht x hx) hB1 H1.neg bc Hc HF bu DΨ hCN e
  obtain ⟨L, hL0, hL'⟩ := HΨ
  have U := o.cls_So (θ := 3 / 4) (γ := 3 / 4 + 1 / 8) (β := 1 / 128) cu hMu hCN DΨ (by norm_num)
    (by norm_num) hL' hL0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) e
  set u := o.So u0 Ψ with hu
  set u1 := o.So1 u0 Ψ with hu1
  set u2 := o.So2 u0 Ψ with hu2
  have cuu : ContinuousOn (fun p : ℝ × EE n => u p.1 p.2) (Ioc 0 T ×ˢ closure Ω) := U.c0.mono sub1
  refine ⟨u, v, o.So w0 Φw, u1, v1, o.So1 w0 Φw, u2, v2, o.So2 w0 Φw, ⟨?_, ?_, ?_, ck, hH,
    fun x _ => o.So_zero x, fun x _ => o.So_zero x, fun x _ => o.So_zero x⟩, U, V, W, bc⟩
  · exact
    { c0 := U.c0
      c1 := U.c1
      c2 := U.c2
      ch := (cuu.smul V.c1).neg
      ch1 := ((((ContinuousLinearMap.smulRightL ℝ (EE n)
        (EE n →L[ℝ] ℝ)).continuous.comp_continuousOn U.c1).clm_apply V.c1).add
        (cuu.smul V.c2)).neg
      cF := cF.sub cuu
      d1 := U.d1
      d2 := U.d2
      dh := fun t ht x hx => (((U.d1 t ht x hx).smul (V.d2 t ht x hx)).neg).congr_fderiv (by
        rw [add_comm])
      eq := fun t ht x hx => (U.dt t ht x (subset_closure hx)).congr_deriv (by
        have e1 : tr (-((u1 t x).smulRight (v1 t x) + u t x • v2 t x))
            = -(dot (v1 t x) (u1 t x) + u t x * tr (v2 t x)) := by
          rw [← tr_smul, dot_comm, ← tr_smulRight, ← tr_add', ← neg_one_smul ℝ, tr_smul]
          ring
        have e2 : dot (-(v1 t x)) (u1 t x) = -dot (v1 t x) (u1 t x) := by
          rw [dot_comm, dot_neg_right, dot_comm]
        rw [e1, e2, hcdef]
        ring)
      bU := U.bU
      bh := fun t ht x hx => by
        rw [_root_.neg_apply, _root_.smul_apply, V.bU t ht x hx, smul_zero, neg_zero] }
  · exact V.toSol o (ck.sub cvv) fun t _ x _ => rfl
  · exact W.toSol o (cvv.sub (W.c0.mono sub1)) fun t _ x _ => rfl

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma G_near {T τ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) {p ξ : EE n} (h : ‖ξ - p‖ ≤ τ) :
    G (2 * τ) ξ ≤ cG n * exp (T / 4) * G (4 * τ) p := by
  have e1 := pre_double (n := n) (show 0 < 2 * τ by positivity)
  rw [show 2 * (2 * τ) = 4 * τ by ring] at e1
  have hA : 0 ≤ cG n * (4 * π * (4 * τ)) ^ (-(n : ℝ) / 2) :=
    mul_nonneg cG_pos.le (Real.rpow_nonneg (by positivity) _)
  suffices key : exp (-‖ξ‖ ^ 2 / (4 * (2 * τ))) ≤ exp (T / 4) * exp (-‖p‖ ^ 2 / (4 * (4 * τ))) by
    rw [G_eq, G_eq, e1]
    calc _ ≤ _ := mul_le_mul_of_nonneg_left key hA
      _ = _ := by ring
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have h1 : ‖p‖ ≤ ‖ξ‖ + τ := by
    have := norm_sub_norm_le p ξ
    rw [norm_sub_rev] at this; linarith
  have h2 : ‖p‖ ^ 2 ≤ 2 * ‖ξ‖ ^ 2 + 2 * τ ^ 2 := by
    nlinarith [norm_nonneg p, norm_nonneg ξ, sq_nonneg (‖ξ‖ - τ)]
  have h3 : -‖ξ‖ ^ 2 / (4 * (2 * τ)) ≤ τ / 4 + -‖p‖ ^ 2 / (4 * (4 * τ)) := by
    rw [← sub_nonneg]
    have : τ / 4 + -‖p‖ ^ 2 / (4 * (4 * τ)) - -‖ξ‖ ^ 2 / (4 * (2 * τ))
      = (4 * τ ^ 2 - ‖p‖ ^ 2 + 2 * ‖ξ‖ ^ 2) / (16 * τ) := by field_simp; ring
    rw [this]
    exact div_nonneg (by nlinarith [sq_nonneg τ]) (by positivity)
  linarith

private lemma mvt_seg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EE n → F}
    {f' : EE n → EE n →L[ℝ] F} {p q : EE n} {D : ℝ} (h : ∀ ξ, HasFDerivAt f (f' ξ) ξ)
    (hb : ∀ ξ, ‖ξ - p‖ ≤ ‖p - q‖ → ‖f' ξ‖ ≤ D) : ‖f p - f q‖ ≤ D * ‖p - q‖ :=
  (convex_segment q p).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun ξ _ => (h ξ).hasFDerivWithinAt) (fun ξ hξ => hb ξ (by
      obtain ⟨a, b, ha, hb', hab, rfl⟩ := hξ
      have : a • q + b • p - p = a • (q - p) := by
        rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [this, norm_smul, norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)))
    (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)

private lemma JG_diff {T τ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) {p q : EE n} (h : ‖p - q‖ ≤ τ) :
    ‖JG τ p - JG τ q‖ ≤ 18 * cG n * (cG n * exp (T / 4)) * wC τ * G (4 * τ) p * ‖p - q‖ := by
  obtain ⟨-, w1, w2, w3, w4, w5⟩ := pows hτ
  have hc := cG_pos (n := n)
  have hs : 0 < √τ := sqrt_pos.2 hτ
  have G2 : ∀ ξ : EE n, 0 ≤ G (2 * τ) ξ := fun ξ => G_nonneg (by positivity) ξ
  have key : ∀ (c : ℝ), c ≤ 18 * cG n * wC τ → ∀ ξ : EE n, ‖ξ - p‖ ≤ ‖p - q‖ →
      c * G (2 * τ) ξ ≤ 18 * cG n * (cG n * exp (T / 4)) * wC τ * G (4 * τ) p :=
      fun c hc' ξ hξ => by
    have w0 : 0 ≤ wC τ := by linarith [one_div_pos.2 hs]
    calc _ ≤ 18 * cG n * wC τ * (cG n * exp (T / 4) * G (4 * τ) p) :=
          mul_le_mul hc' (G_near hτ hτT (hξ.trans h)) (G2 _) (by positivity)
      _ = _ := by ring
  have r0 : 0 ≤ ‖p - q‖ := norm_nonneg _
  have wC0 : 0 ≤ wC τ := by linarith [one_div_pos.2 hs]
  refine prod3_norm_le (J := JG τ p - JG τ q) ?_ ?_ ?_
  · refine mvt_seg (f := G τ) (hasFDerivAt_G hτ) fun ξ hξ => (norm_dG_le hτ ξ).trans
      (key _ ?_ ξ hξ)
    rw [div_eq_mul_one_div]
    nlinarith
  · refine mvt_seg (f := dG τ) (hasFDerivAt_dG hτ) fun ξ hξ => (norm_d2G_le hτ ξ).trans
      (key _ ?_ ξ hξ)
    rw [div_eq_mul_one_div]
    nlinarith
  · refine mvt_seg (f := d2G τ) (hasFDerivAt_d2G hτ) fun ξ hξ => (norm_d3G_le hτ ξ).trans
      (key _ ?_ ξ hξ)
    rw [div_eq_mul_one_div]
    nlinarith

namespace Geo

variable (o : Geo Ω)

private lemma exists_near_diff (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ closure Ω, ∀ x ∈ Ω, ∀ z ∈ Ω, ∀ τ,
    0 < τ → τ ≤ T → ‖x - z‖ ≤ τ →
    |o.k0 τ y x - o.k0 τ y z| ≤ C * wC τ * ‖x - z‖ * G (36 * τ) (y - x) ∧
    ‖o.k1 τ y x - o.k1 τ y z‖ ≤ C * wC τ * ‖x - z‖ * G (36 * τ) (y - x) ∧
    |o.kr τ y x - o.kr τ y z| ≤ C * wC τ * ‖x - z‖ * G (36 * τ) (y - x) := by
  obtain ⟨Cc, hCc, m1, -, -, -, -, -, -, -, mr⟩ := o.exists_coef_bound
  set A := 18 * cG n * (cG n * exp (T / 4)) with hA
  have hc := cG_pos (n := n)
  have hc9 := c9_pos (n := n)
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(1 + 2 * Cc) * (A * c9 n), by positivity, fun y hy x hx z hz τ hτ hτT h => ?_⟩
  obtain ⟨w0, w1, w2, -⟩ := pows hτ
  have wC0 : 0 ≤ wC τ := by linarith
  set r := ‖x - z‖ with hr
  have G36 : 0 ≤ G (36 * τ) (y - x) := G_nonneg (by positivity) _
  set D := A * c9 n * wC τ * r * G (36 * τ) (y - x) with hD
  have hD0 : 0 ≤ D := by positivity
  have sp : ∀ p : EE n, ‖y - x‖ ≤ 3 * ‖p‖ → G (4 * τ) p ≤ c9 n * G (36 * τ) (y - x) :=
    fun p hp => by
    have := G_spread (t := 2 * τ) (by positivity) hp
    rwa [show 2 * (2 * τ) = 4 * τ by ring, show 18 * (2 * τ) = 36 * τ by ring] at this
  have j : ∀ a : EE n, ‖y - x‖ ≤ 3 * ‖a - x‖ → ‖JG τ (a - x) - JG τ (a - z)‖ ≤ D := fun a ha => by
    have e : ‖(a - x) - (a - z)‖ = r := by rw [sub_sub_sub_cancel_left, norm_sub_rev]
    refine (JG_diff hτ hτT (e.le.trans h)).trans ?_
    rw [e]
    calc _ ≤ A * wC τ * (c9 n * G (36 * τ) (y - x)) * r := by gcongr; exact sp _ ha
      _ = D := by rw [hD]; ring
  have j1 := j y (by linarith [norm_nonneg (y - x)])
  have ja : |G τ (y - x) - G τ (y - z)| ≤ D := (norm_fst_le _).trans j1
  have jb : ‖dG τ (y - x) - dG τ (y - z)‖ ≤ D :=
    ((norm_fst_le _).trans (norm_snd_le (JG τ (y - x) - JG τ (y - z)))).trans j1
  have fin : ∀ X, X ≤ (1 + 2 * Cc) * D → X ≤ (1 + 2 * Cc) * (A * c9 n) * wC τ * r
      * G (36 * τ) (y - x) := fun X hX => hX.trans (le_of_eq (by rw [hD]; ring))
  by_cases hs : |signedDist Ω y| ≤ 2 * o.r
  · have j2 := j (o.rho y) (o.rho_dist hy hs hx).2
    have jc : |G τ (o.rho y - x) - G τ (o.rho y - z)| ≤ D := (norm_fst_le _).trans j2
    have jd : ‖dG τ (o.rho y - x) - dG τ (o.rho y - z)‖ ≤ D :=
      ((norm_fst_le _).trans (norm_snd_le (JG τ (o.rho y - x) - JG τ (o.rho y - z)))).trans j2
    refine ⟨fin _ ?_, fin _ ?_, fin _ ?_⟩
    · have : o.k0 τ y x - o.k0 τ y z = (G τ (y - x) - G τ (y - z))
        + o.chi y * (G τ (o.rho y - x) - G τ (o.rho y - z)) := by rw [k0, k0]; ring
      rw [this]
      have h1 : |o.chi y * (G τ (o.rho y - x) - G τ (o.rho y - z))| ≤ 1 * D := by
        rw [abs_mul, abs_of_nonneg (o.chi_nonneg y)]
        exact mul_le_mul (o.chi_le_one y) jc (abs_nonneg _) zero_le_one
      refine (abs_add_le _ _).trans ?_
      nlinarith
    · have : o.k1 τ y x - o.k1 τ y z = (dG τ (y - x) - dG τ (y - z))
        + o.M1 y (JG τ (o.rho y - x) - JG τ (o.rho y - z)) := by rw [k1, k1, map_sub]; abel
      rw [this]
      have h1 := m1 y (JG τ (o.rho y - x) - JG τ (o.rho y - z))
      have h2 : Cc * (|(JG τ (o.rho y - x) - JG τ (o.rho y - z)).1|
          + ‖(JG τ (o.rho y - x) - JG τ (o.rho y - z)).2.1‖) ≤ Cc * (D + D) := by
        gcongr
        · exact jc
        · exact jd
      refine (norm_add_le _ _).trans ?_
      nlinarith
    · rw [kr, kr, ← map_sub]
      have h1 := mr y (JG τ (o.rho y - x) - JG τ (o.rho y - z))
      nlinarith
  · obtain ⟨z0, z1, -, z3⟩ := o.coef_zero (x := y) (by linarith [not_le.1 hs, o.r_pos])
    refine ⟨fin _ ?_, fin _ ?_, fin _ ?_⟩
    · rw [k0, k0, z0, zero_mul, zero_mul, add_zero, add_zero]
      nlinarith
    · rw [k1, k1, z1]
      simp only [_root_.zero_apply, add_zero]
      nlinarith
    · rw [kr, kr, z3]
      simp only [_root_.zero_apply, sub_zero, abs_zero]
      positivity

/-- Hölder bound of the kernels in the target variable -/
private lemma exists_ker_hol (T : ℝ) (hT : 0 < T) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) : ∃ C : ℝ,
    0 ≤ C ∧
    ∀ y ∈ Ω, ∀ x ∈ Ω, ∀ z ∈ Ω, ∀ τ, 0 < τ → τ ≤ T →
    ∀ S, S = C * τ ^ (-(1 / 2 + β)) * ‖x - z‖ ^ β * (G (36 * τ) (y - x) + (G (18 * τ) (y - x)
      + G (18 * τ) (y - z))) →
    |o.k0 τ y x - o.k0 τ y z| ≤ S ∧ ‖o.k1 τ y x - o.k1 τ y z‖ ≤ S ∧
      |o.kr τ y x - o.kr τ y z| ≤ S := by
  obtain ⟨C1, hC1, h1⟩ := o.exists_near_diff T
  obtain ⟨C2, hC2, h2⟩ := o.exists_kernel_bound
  set a1 := 4 * (T ^ (3 / 2 : ℝ) + 1) with ha1
  set a2 := 1 + T ^ (1 / 2 : ℝ) with ha2
  have p1 : 0 ≤ a1 := by positivity
  have p2 : 0 ≤ a2 := by positivity
  refine ⟨C1 * a1 + C2 * a2, by positivity, fun y hy x hx z hz τ hτ hτT => ?_⟩
  set r := ‖x - z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have g1 : 0 ≤ G (36 * τ) (y - x) := G_nonneg (by positivity) _
  have g2 : 0 ≤ G (18 * τ) (y - x) := G_nonneg (by positivity) _
  have g3 : 0 ≤ G (18 * τ) (y - z) := G_nonneg (by positivity) _
  have eS : τ ^ (-(1 / 2 + β)) * r ^ β = τ ^ (-(1 / 2) : ℝ) * (r / τ) ^ β := by
    rw [Real.div_rpow hr0 hτ.le, neg_add, Real.rpow_add hτ, Real.rpow_neg hτ.le β]
    field_simp
  have w3 := wC_le hτ hτT
  have w1 := wA_le hτ hτT
  obtain ⟨v0, -⟩ := pows hτ
  have q0 : 0 < τ ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hτ _
  intro S hS'
  have hS : S = (C1 * a1 + C2 * a2) * (τ ^ (-(1 / 2) : ℝ) * (r / τ) ^ β)
      * (G (36 * τ) (y - x) + (G (18 * τ) (y - x) + G (18 * τ) (y - z))) := by
    rw [hS', ← eS]; ring
  by_cases h : r ≤ τ
  · have h3 : r / τ ≤ (r / τ) ^ β := by
      have := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hr0 hτ.le) ((div_le_one hτ).2 h) hβ hβ1
      rwa [Real.rpow_one] at this
    have h4 : τ ^ (-(3 / 2) : ℝ) * r = τ ^ (-(1 / 2) : ℝ) * (r / τ) := by
      rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add hτ, Real.rpow_neg_one]
      field_simp
    have fin : C1 * wC τ * r * G (36 * τ) (y - x) ≤ S := by
      rw [hS]
      calc _ ≤ C1 * (a1 * τ ^ (-(3 / 2) : ℝ)) * r * G (36 * τ) (y - x) := by gcongr
        _ = C1 * a1 * (τ ^ (-(3 / 2) : ℝ) * r) * G (36 * τ) (y - x) := by ring
        _ = C1 * a1 * (τ ^ (-(1 / 2) : ℝ) * (r / τ)) * G (36 * τ) (y - x) := by rw [h4]
        _ ≤ _ := by
            refine mul_le_mul ?_ (by linarith) g1 (by positivity)
            refine mul_le_mul (by linarith [show 0 ≤ C2 * a2 by positivity]) (by gcongr)
              (by positivity) (by positivity)
    obtain ⟨b0, b1, b3⟩ := h1 y (subset_closure hy) x hx z hz τ hτ hτT h
    exact ⟨b0.trans fin, b1.trans fin, b3.trans fin⟩
  · rw [not_le] at h
    have h3 : 1 ≤ (r / τ) ^ β := Real.one_le_rpow ((one_le_div hτ).2 h.le) hβ
    have hwA : 0 ≤ wA τ := by linarith
    have fin : C2 * wA τ * (G (18 * τ) (y - x) + G (18 * τ) (y - z)) ≤ S := by
      rw [hS]
      have h5 : wA τ ≤ a2 * (τ ^ (-(1 / 2) : ℝ) * (r / τ) ^ β) :=
        w1.trans (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) h3)
      refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
      have h6 : 0 ≤ C1 * a1 * (τ ^ (-(1 / 2) : ℝ) * (r / τ) ^ β) := by positivity
      have h7 : 0 ≤ C2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h5 h7]
    obtain ⟨b0, b1, -, b3⟩ := h2 y (subset_closure hy) x hx τ hτ
    obtain ⟨c0, c1, -, c3⟩ := h2 y (subset_closure hy) z hz τ hτ
    have h7 : 0 ≤ C2 := by linarith
    have u1 : C2 * G (18 * τ) (y - x) ≤ C2 * wA τ * G (18 * τ) (y - x) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left g2 v0) h7
    have u2 : C2 * G (18 * τ) (y - z) ≤ C2 * wA τ * G (18 * τ) (y - z) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left g3 v0) h7
    refine ⟨(abs_sub _ _).trans (le_trans ?_ fin), (norm_sub_le _ _).trans (le_trans ?_ fin),
      (abs_sub _ _).trans (le_trans ?_ fin)⟩ <;> rw [mul_add] <;> linarith

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set BoundedContinuousFunction
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

namespace Geo

variable (o : Geo Ω)

variable {T : ℝ} {U : ℝ → EE n → ℝ} {U1 : ℝ → EE n → EE n →L[ℝ] ℝ} {U2 : ℝ → EE n → Bil n}
  {h : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 : ℝ → EE n → Bil n} {F : ℝ → EE n → ℝ}

/-- integrability in time of the representation formula -/
private lemma intervalIntegrable_ker (H : o.Sol T U U1 U2 h h1 F) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B)
    (hF : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y| ≤ B)
    (hU : ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, |U s y| ≤ B) {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n}
    (hx : x ∈ Ω) : IntervalIntegrable (fun s => exp (-1 * (t - s))
      * ∫ y in Ω, o.ker U h F 1 t x s y) volume 0 t := by
  have ht0 := ht.1
  have hT : 0 < T := ht0.trans_le ht.2
  obtain ⟨Ck, hCk, hker⟩ := o.exists_ker_abs
  have h3 := (intervalIntegrable_time (a := 1 / 2) (b := 0) (by norm_num) (by norm_num) le_rfl
    one_pos ht0).const_mul (Ck * (B + B) * (T ^ (1 / 2 : ℝ) + (1 + T ^ (1 / 2 : ℝ))))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le] at h3 ⊢
  refine Integrable.mono' h3 ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_)
  · refine ((measurable_deriv (fun s => exp (-1 * (t - s))
      * ∫ y in Ω, U s y * o.k0 (t - s) y x)).aestronglyMeasurable).congr ?_
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      (o.hasDerivAt_pair H hs ht.2 1 x).deriv
  · have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hτ : 0 < t - s := sub_pos.2 hs.2
    have hτT : t - s ≤ T := by linarith [hs.1, ht.2]
    have k := hker U h F 1 t s x hs.2 hx (H.cU o hs') (H.ch' o hs') (H.cF' o hs') (B + B) (B + B)
      (by positivity) (fun y hy => by
        rw [one_mul]
        exact (abs_add_le _ _).trans (add_le_add (hF s hs' y (subset_closure hy))
          (hU s ⟨hs'.1.le, hs'.2⟩ y (subset_closure hy))))
      (fun y hy => add_le_add (hh s hs' y (subset_closure hy))
          (hU s ⟨hs'.1.le, hs'.2⟩ y (subset_closure hy)))
    have w := wA_le hτ hτT
    have w0 := rpow_le_of_le hτ hτT (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [neg_zero, Real.rpow_zero, sub_zero] at w0
    have e1 : exp (-1 * (t - s)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), neg_zero, Real.rpow_zero, mul_one]
    have hq : 0 ≤ Ck * (B + B) := by positivity
    calc _ ≤ 1 * (Ck * ((B + B) + wA (t - s) * (B + B))) :=
          mul_le_mul e1 k (abs_nonneg _) zero_le_one
      _ = Ck * (B + B) * (1 + wA (t - s)) := by ring
      _ ≤ Ck * (B + B) * (T ^ (1 / 2 : ℝ) * (t - s) ^ (-(1 / 2) : ℝ)
            + (1 + T ^ (1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = _ := by ring

/-- spatial Hölder bound of a solution in terms of sup bounds only -/
private theorem exists_sol_hol (T : ℝ) (hT : 0 < T) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1 / 2) : ∃ C :
    ℝ,
    0 ≤ C ∧ ∀ (U : ℝ → EE n → ℝ) (U1 : ℝ → EE n → EE n →L[ℝ] ℝ) (U2 : ℝ → EE n → Bil n)
    (h : ℝ → EE n → EE n →L[ℝ] ℝ) (h1 : ℝ → EE n → Bil n) (F : ℝ → EE n → ℝ) (B : ℝ),
    o.Sol T U U1 U2 h h1 F → (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B) →
    (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y| ≤ B) → (∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, |U s y| ≤ B) →
    ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ∀ z ∈ closure Ω,
      |U t x - U t z| ≤ C * B * t ^ (-(1 / 2 + β)) * ‖x - z‖ ^ β := by
  obtain ⟨C, hC, hk⟩ := o.exists_ker_hol T hT β hβ (by linarith)
  have I0 := Ib_nonneg (1 / 2 + β) 0
  refine ⟨3 * C + 12 * C * Ib (1 / 2 + β) 0 * T, by positivity,
    fun U U1 U2 h h1 F B H hh hF hU t ht x hx z hz => ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF t ht x hx)
  have ht0 := ht.1
  -- reduction to interior points
  suffices main : ∀ x ∈ Ω, ∀ z ∈ Ω, |U t x - U t z|
      ≤ (3 * C + 12 * C * Ib (1 / 2 + β) 0 * T) * B * t ^ (-(1 / 2 + β)) * ‖x - z‖ ^ β by
    have cU := H.cU o ht
    have cn : Continuous fun p : EE n × EE n => (3 * C + 12 * C * Ib (1 / 2 + β) 0 * T) * B
        * t ^ (-(1 / 2 + β)) * ‖p.1 - p.2‖ ^ β :=
      continuous_const.mul ((continuous_fst.sub continuous_snd).norm.rpow_const
        fun _ => Or.inr hβ)
    have cl : ContinuousOn (fun p : EE n × EE n => |U t p.1 - U t p.2|
        - (3 * C + 12 * C * Ib (1 / 2 + β) 0 * T) * B * t ^ (-(1 / 2 + β)) * ‖p.1 - p.2‖ ^ β)
        (closure (Ω ×ˢ Ω)) := by
      rw [closure_prod_eq]
      have c1 : ContinuousOn (fun p : EE n × EE n => U t p.1) (closure Ω ×ˢ closure Ω) :=
        cU.comp (f := fun p : EE n × EE n => p.1) continuous_fst.continuousOn fun p hp => hp.1
      have c2 : ContinuousOn (fun p : EE n × EE n => U t p.2) (closure Ω ×ˢ closure Ω) :=
        cU.comp (f := fun p : EE n × EE n => p.2) continuous_snd.continuousOn fun p hp => hp.2
      exact (c1.sub c2).abs.sub cn.continuousOn
    have hxz : (x, z) ∈ closure (Ω ×ˢ Ω) := by rw [closure_prod_eq]; exact ⟨hx, hz⟩
    have := closure_minimal (s := (fun p : EE n × EE n => |U t p.1 - U t p.2|
        - (3 * C + 12 * C * Ib (1 / 2 + β) 0 * T) * B * t ^ (-(1 / 2 + β)) * ‖p.1 - p.2‖ ^ β)
          '' (Ω ×ˢ Ω)) (t := Iic 0) (by
        rintro _ ⟨p, hp, rfl⟩; exact sub_nonpos.2 (main p.1 hp.1 p.2 hp.2)) isClosed_Iic
      (((cl _ hxz).mono subset_closure).mem_closure_image hxz)
    exact sub_nonpos.1 this
  intro x hx z hz
  set r := ‖x - z‖ with hr
  -- the Gaussian averages
  have avg : ∀ τ, 0 < τ → τ ≤ T → ∀ (f : EE n → ℝ) (Q : ℝ), 0 ≤ Q → (∀ y ∈ Ω, |f y| ≤ Q *
      (C * τ ^ (-(1 / 2 + β)) * r ^ β * (G (36 * τ) (y - x) + (G (18 * τ) (y - x)
      + G (18 * τ) (y - z))))) → |∫ y in Ω, f y| ≤ Q * (C * τ ^ (-(1 / 2 + β)) * r ^ β * 3) := by
    intro τ hτ _ f Q hQ hf
    have j1 := int_G_left (n := n) (show 0 < 36 * τ by positivity) x
    have j2 := int_G_left (n := n) (show 0 < 18 * τ by positivity) x
    have j3 := int_G_left (n := n) (show 0 < 18 * τ by positivity) z
    have i1 := setInt_G_le (Ω := Ω) (show 0 < 36 * τ by positivity) x
    have i2 := setInt_G_le (Ω := Ω) (show 0 < 18 * τ by positivity) x
    have i3 := setInt_G_le (Ω := Ω) (show 0 < 18 * τ by positivity) z
    have h2 := norm_integral_le_of_norm_le (μ := volume.restrict Ω) (f := f)
      (((j1.add (j2.add j3)).const_mul (C * τ ^ (-(1 / 2 + β)) * r ^ β)).const_mul Q).integrableOn
      ((ae_restrict_mem o.measurableSet).mono fun y hy => hf y hy)
    refine h2.trans ?_
    rw [integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hQ
    have e1 : ∫ y in Ω, (G (36 * τ) (y - x) + (G (18 * τ) (y - x) + G (18 * τ) (y - z)))
        = (∫ y in Ω, G (36 * τ) (y - x))
        + ((∫ y in Ω, G (18 * τ) (y - x)) + ∫ y in Ω, G (18 * τ) (y - z)) :=
      (integral_add j1.integrableOn (j2.add j3).integrableOn).trans
        (congrArg _ (integral_add j2.integrableOn j3.integrableOn))
    exact (le_of_eq e1).trans (by linarith)
  have cU0 := H.cU0 o (ht0.le.trans ht.2)
  have kint : ∀ {τ : ℝ}, 0 < τ → ∀ x, ContinuousOn (fun y => o.k0 τ y x) (closure Ω) ∧
      ContinuousOn (fun y => o.k1 τ y x) (closure Ω) ∧
      ContinuousOn (fun y => o.kr τ y x) (closure Ω) := fun hτ x =>
    ⟨(slice (k := fun τ y => o.k0 τ y x) (o.continuousOn_k0 x) (mem_Ioi.2 hτ)).mono (subset_univ _),
      (slice (k := fun τ y => o.k1 τ y x) (o.continuousOn_k1 x)
        (mem_Ioi.2 hτ)).mono (subset_univ _),
      (slice (k := fun τ y => o.kr τ y x) (o.continuousOn_kr x)
        (mem_Ioi.2 hτ)).mono (subset_univ _)⟩
  have b1 : |(∫ y in Ω, U 0 y * o.k0 t y x) - ∫ y in Ω, U 0 y * o.k0 t y z|
      ≤ B * (C * t ^ (-(1 / 2 + β)) * r ^ β * 3) := by
    have i1 : ∀ x, IntegrableOn (fun y => U 0 y * o.k0 t y x) Ω := fun x =>
      o.integrableOn_of_continuousOn (cU0.mul (kint ht0 x).1)
    rw [← integral_sub (i1 x) (i1 z)]
    refine avg t ht0 ht.2 _ B hB fun y hy => ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hU 0 ⟨le_rfl, ht0.le.trans ht.2⟩ y (subset_closure hy))
      (hk y hy x hx z hz t ht0 ht.2 _ rfl).1 (abs_nonneg _) hB
  have cker : ∀ s ∈ Ioo 0 t, ∀ x, ContinuousOn (o.ker U h F 1 t x s) (closure Ω) := fun s hs x => by
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    obtain ⟨c0, c1, cr⟩ := kint (sub_pos.2 hs.2) x
    exact ((((H.cF' o hs').add (continuousOn_const.mul (H.cU o hs'))).mul c0).sub
      (continuous_dot.comp_continuousOn (c1.prodMk (H.ch' o hs')))).sub ((H.cU o hs').mul cr)
  have b2 : ∀ s ∈ Ioo 0 t, |(∫ y in Ω, o.ker U h F 1 t x s y) - ∫ y in Ω, o.ker U h F 1 t z s y|
      ≤ 4 * B * (C * (t - s) ^ (-(1 / 2 + β)) * r ^ β * 3) := by
    intro s hs
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    rw [← integral_sub (o.integrableOn_of_continuousOn (cker s hs x))
      (o.integrableOn_of_continuousOn (cker s hs z))]
    refine avg (t - s) (sub_pos.2 hs.2) (by linarith [hs.1, ht.2]) _ _ (by positivity)
      fun y hy => ?_
    obtain ⟨a0, a1, ar⟩ := hk y hy x hx z hz (t - s) (sub_pos.2 hs.2)
      (by linarith [hs.1, ht.2]) _ rfl
    set S := C * (t - s) ^ (-(1 / 2 + β)) * r ^ β * (G (36 * (t - s)) (y - x)
      + (G (18 * (t - s)) (y - x) + G (18 * (t - s)) (y - z)))
    have hy' := subset_closure hy
    have u1 := hU s ⟨hs'.1.le, hs'.2⟩ y hy'
    have e : o.ker U h F 1 t x s y - o.ker U h F 1 t z s y
        = (F s y + U s y) * (o.k0 (t - s) y x - o.k0 (t - s) y z)
          - dot (o.k1 (t - s) y x - o.k1 (t - s) y z) (h s y)
          - U s y * (o.kr (t - s) y x - o.kr (t - s) y z) := by
      rw [ker, ker, dot_sub_left]; ring
    rw [e]
    have d1 : |(F s y + U s y) * (o.k0 (t - s) y x - o.k0 (t - s) y z)| ≤ (B + B) * S := by
      rw [abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (hF s hs' y hy') u1)) a0 (abs_nonneg _)
        (by positivity)
    have d2 : |dot (o.k1 (t - s) y x - o.k1 (t - s) y z) (h s y)| ≤ S * B :=
      (abs_dot_le _ _).trans (mul_le_mul a1 (hh s hs' y hy') (norm_nonneg _)
        ((norm_nonneg _).trans a1))
    have d3 : |U s y * (o.kr (t - s) y x - o.kr (t - s) y z)| ≤ B * S := by
      rw [abs_mul]; exact mul_le_mul u1 ar (abs_nonneg _) hB
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    linarith
  have ii := fun (x : EE n) (hx : x ∈ Ω) => o.intervalIntegrable_ker H hB hh hF hU ht hx
  have b3 : |(∫ s in (0 : ℝ)..t, exp (-1 * (t - s)) * ∫ y in Ω, o.ker U h F 1 t x s y)
      - ∫ s in (0 : ℝ)..t, exp (-1 * (t - s)) * ∫ y in Ω, o.ker U h F 1 t z s y|
      ≤ 12 * C * B * r ^ β * Ib (1 / 2 + β) 0 * t ^ (1 - (1 / 2 + β) - 0) := by
    rw [← intervalIntegral.integral_sub (ii x hx) (ii z hz)]
    refine norm_time_le (F := ℝ) (a := 1 / 2 + β) (b := 0) (by linarith) (by linarith) le_rfl
      one_pos ht0 fun s hs => ?_
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), neg_zero, Real.rpow_zero]
    have e1 : exp (-1 * (t - s)) ≤ 1 := exp_le_one_iff.2 (by linarith [hs.2])
    calc _ ≤ 1 * (4 * B * (C * (t - s) ^ (-(1 / 2 + β)) * r ^ β * 3)) :=
          mul_le_mul e1 (b2 s hs) (abs_nonneg _) zero_le_one
      _ = _ := by ring
  rw [o.rep1 H hh hF ht hx, o.rep1 H hh hF ht hz]
  have e2 : exp (-1 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have b4 : |exp (-1 * t) * (∫ y in Ω, U 0 y * o.k0 t y x)
      - exp (-1 * t) * ∫ y in Ω, U 0 y * o.k0 t y z|
        ≤ B * (C * t ^ (-(1 / 2 + β)) * r ^ β * 3) := by
    rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_mul e2 b1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have t1 : t ^ (1 - (1 / 2 + β) - 0) ≤ T * t ^ (-(1 / 2 + β)) := by
    rw [show (1 - (1 / 2 + β) - 0 : ℝ) = 1 + -(1 / 2 + β) by ring, Real.rpow_add ht0, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg ht0.le _)
  have b5 := b3.trans (mul_le_mul_of_nonneg_left t1 (show 0 ≤ 12 * C * B * r ^ β
    * Ib (1 / 2 + β) 0 by positivity))
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add b4 b5).trans (le_of_eq ?_))
  ring

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set BoundedContinuousFunction
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

namespace Geo

variable (o : Geo Ω)

/-- bounds for the system that only depend on the sup bound of the conversion rate -/
private theorem sys_bounds {κ T K Lg : ℝ} (hT : 0 < T) (hK : 0 ≤ K) {u0 v0 w0 : EE n → ℝ}
    (cu : ContinuousOn u0 (closure Ω)) (cv : ContinuousOn v0 (closure Ω))
    (cw : ContinuousOn w0 (closure Ω)) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖) :
    ∃ B A : ℝ, 0 ≤ B ∧ 0 ≤ A ∧ ∀ (k u v w : ℝ → EE n → ℝ) (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ)
      (u2 v2 w2 : ℝ → EE n → Bil n), o.Sys κ T u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 →
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |k t x| ≤ K) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |u t x| ≤ B ∧ |v t x| ≤ B ∧ |w t x| ≤ B) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖v1 t x‖ ≤ B) ∧
      ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ∀ z ∈ closure Ω,
        |u t x - u t z| ≤ A * t ^ (-(9 / 16) : ℝ) * ‖x - z‖ ^ (1 / 32 : ℝ) ∧
        |w t x - w t z| ≤ A * t ^ (-(9 / 16) : ℝ) * ‖x - z‖ ^ (1 / 32 : ℝ) := by
  have hc := o.dom.isCompact_closure
  obtain ⟨z0, hz0⟩ := o.dom.ne
  obtain ⟨Mu, hMu⟩ := hc.exists_bound_of_continuousOn cu
  obtain ⟨Mv, hMv⟩ := hc.exists_bound_of_continuousOn cv
  obtain ⟨Mw, hMw⟩ := hc.exists_bound_of_continuousOn cw
  have Mu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu z0 (subset_closure hz0))
  have Mv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv z0 (subset_closure hz0))
  have Mw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw z0 (subset_closure hz0))
  obtain ⟨C1, hC1, μ1, hμ1, W1⟩ := o.exists_weighted T hT 0 le_rfl
  obtain ⟨C3, hC3, G3⟩ := o.grad_global 0 le_rfl (by norm_num)
  obtain ⟨-, -, ⟨P, hP, hP'⟩, -⟩ := o.lip_data (T := 1) (β := 0) le_rfl zero_le_one
    (o.bdd_ind cv hMv) hMv hLg hL
  simp only [neg_zero, Real.rpow_zero, mul_one] at hP'
  have hem : ∀ μ : ℝ, 1 ≤ μ → ∀ s ∈ Ioc 0 T, 1 ≤ exp (μ * s) ∧ exp (μ * s) ≤ exp (μ * T) :=
    fun μ hμ s hs => ⟨one_le_exp (mul_nonneg (by linarith) hs.1.le),
      exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 (by linarith))⟩
  have hη : ∀ μ : ℝ, 1 ≤ μ → 0 ≤ μ ^ (-(1 / 8) : ℝ) ∧ μ ^ (-(1 / 8) : ℝ) ≤ 1 := fun μ hμ =>
    ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos hμ (by norm_num)⟩
  set Bv := (C1 * Mv + C1 * K) * exp (μ1 * T) + Mv with hBv
  have hBv0 : 0 ≤ Bv := by positivity
  set Bg := C3 * (Bv + K) + P with hBg
  have hBg0 : 0 ≤ Bg := by positivity
  obtain ⟨C2, hC2, μ2, hμ2, W2⟩ := o.exists_weighted T hT Bg hBg0
  set Bu := (C2 * Mu + C2 * (|κ| + K)) * exp (μ2 * T) + Mu with hBu
  have hBu0 : 0 ≤ Bu := by positivity
  set Bw := (C1 * Mw + C1 * Bv) * exp (μ1 * T) + Mw with hBw
  have hBw0 : 0 ≤ Bw := by positivity
  obtain ⟨C4, hC4, W4⟩ := o.exists_sol_hol T hT (1 / 32) (by norm_num) (by norm_num)
  set B := Bv + Bg + Bu + Bw with hB
  have hB0 : 0 ≤ B := by positivity
  set E := B * B + |κ| + K + 2 * B with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨B, C4 * E * T ^ (1 / 32 : ℝ), hB0, by positivity,
    fun k u v w u1 v1 w1 u2 v2 w2 S hk => ?_⟩
  -- infected cells
  obtain ⟨Qv, hQv, qv⟩ := S.sv.bound
  have bv' : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |v t x| ≤ (C1 * Mv + C1 * K) * exp (μ1 * T) := by
    intro t ht x hx
    have h1 := W1 _ _ _ _ _ _ S.sv (K + Qv) Mv K (fun s _ y _ => by
      rw [norm_zero]; positivity) (fun s hs y hy => (abs_sub _ _).trans
        (add_le_add (hk s hs y hy) (qv s ⟨hs.1.le, hs.2⟩ y hy)))
      (fun y hy => by rw [S.iv y hy]; exact hMv y hy) hK μ1 le_rfl (fun s hs y hy => by
        rw [sub_add_cancel]
        exact (hk s hs y hy).trans (le_mul_of_one_le_right hK (hem μ1 hμ1 s hs).1))
      (fun s _ y _ => by rw [norm_zero]; positivity) t ht x hx
    refine h1.trans (mul_le_mul ?_ (hem μ1 hμ1 t ht).2 (exp_pos _).le (by positivity))
    have := mul_le_mul_of_nonneg_left (hη μ1 hμ1).2 (mul_nonneg hC1 hK)
    linarith
  have bv : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |v t x| ≤ Bv := by
    intro t ht x hx
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, S.iv x hx]
      have := hMv x hx
      rw [Real.norm_eq_abs] at this
      linarith [show 0 ≤ (C1 * Mv + C1 * K) * exp (μ1 * T) by positivity]
    · linarith [bv' t ⟨h, ht.2⟩ x hx]
  -- gradient of the infected cells
  have bg : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖v1 t x‖ ≤ Bg := by
    intro t ht x hx
    have e0 : Ω.indicator (v 0) = Ω.indicator v0 := by
      ext y
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy, indicator_of_mem hy, S.iv y (subset_closure hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    refine G3 T v v1 v2 k K (Bv + K) P S.sv S.ck hk S.kH hP (fun s hs y hy => by
      rw [e0]; exact hP' s hs y hy) t ht (fun s hs y hy => by
        linarith [bv s ⟨hs.1, hs.2.trans ht.2⟩ y hy]) (fun s hs σ hσ _ y hy => ?_) x hx
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact (GA_le hσ (o.bdd_ind (slice_t (S := Ioc 0 T) S.ck hs') (hk s hs')) y).trans
      (by linarith)
  -- uninfected cells
  obtain ⟨Qu, hQu, qu⟩ := S.su.bound
  have bu' : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |u t x|
      ≤ (C2 * Mu + C2 * (|κ| + K)) * exp (μ2 * T) := by
    intro t ht x hx
    have hh : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖-(u s y • v1 s y)‖ ≤ Bg * |u s y| := by
      intro s hs y hy
      rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (bg s hs y hy) (abs_nonneg _)
    have h1 := W2 _ _ _ _ _ _ S.su (Bg * Qu + (|κ| + K + Qu)) Mu (|κ| + K)
      (fun s hs y hy => (hh s hs y hy).trans (by
        have := mul_le_mul_of_nonneg_left (qu s ⟨hs.1.le, hs.2⟩ y hy) hBg0
        linarith [abs_nonneg κ])) (fun s hs y hy => by
        have h2 := (abs_sub (κ - k s y) (u s y)).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add le_rfl (hk s hs y hy))) (qu s ⟨hs.1.le, hs.2⟩ y hy))
        linarith [mul_nonneg hBg0 hQu])
      (fun y hy => by rw [S.iu y hy]; exact hMu y hy) (by positivity) μ2 le_rfl
      (fun s hs y hy => by
        rw [sub_add_cancel]
        exact ((abs_sub _ _).trans (add_le_add le_rfl (hk s hs y hy))).trans
          (le_mul_of_one_le_right (by positivity) (hem μ2 hμ2 s hs).1))
      (fun s hs y hy => (hh s hs y hy).trans (by
        linarith [show 0 ≤ (|κ| + K) * exp (μ2 * s) by positivity])) t ht x hx
    refine h1.trans (mul_le_mul ?_ (hem μ2 hμ2 t ht).2 (exp_pos _).le (by positivity))
    have := mul_le_mul_of_nonneg_left (hη μ2 hμ2).2
      (mul_nonneg hC2 (show 0 ≤ |κ| + K by positivity))
    linarith
  have bu : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |u t x| ≤ Bu := by
    intro t ht x hx
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, S.iu x hx]
      have := hMu x hx
      rw [Real.norm_eq_abs] at this
      linarith [show 0 ≤ (C2 * Mu + C2 * (|κ| + K)) * exp (μ2 * T) by positivity]
    · linarith [bu' t ⟨h, ht.2⟩ x hx]
  -- virus particles
  obtain ⟨Qw, hQw, qw⟩ := S.sw.bound
  have bw' : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |w t x| ≤ (C1 * Mw + C1 * Bv) * exp (μ1 * T) := by
    intro t ht x hx
    have h1 := W1 _ _ _ _ _ _ S.sw (Bv + Qw) Mw Bv (fun s _ y _ => by
      rw [norm_zero]; positivity) (fun s hs y hy => (abs_sub _ _).trans
        (add_le_add (bv s ⟨hs.1.le, hs.2⟩ y hy) (qw s ⟨hs.1.le, hs.2⟩ y hy)))
      (fun y hy => by rw [S.iw y hy]; exact hMw y hy) hBv0 μ1 le_rfl (fun s hs y hy => by
        rw [sub_add_cancel]
        exact (bv s ⟨hs.1.le, hs.2⟩ y hy).trans
          (le_mul_of_one_le_right hBv0 (hem μ1 hμ1 s hs).1))
      (fun s _ y _ => by rw [norm_zero]; positivity) t ht x hx
    refine h1.trans (mul_le_mul ?_ (hem μ1 hμ1 t ht).2 (exp_pos _).le (by positivity))
    have := mul_le_mul_of_nonneg_left (hη μ1 hμ1).2 (mul_nonneg hC1 hBv0)
    linarith
  have bw : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |w t x| ≤ Bw := by
    intro t ht x hx
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, S.iw x hx]
      have := hMw x hx
      rw [Real.norm_eq_abs] at this
      linarith [show 0 ≤ (C1 * Mw + C1 * Bv) * exp (μ1 * T) by positivity]
    · linarith [bw' t ⟨h, ht.2⟩ x hx]
  have hκ := abs_nonneg κ
  have hBB : 0 ≤ B * B := mul_self_nonneg B
  have expo : ∀ t ∈ Ioc 0 T, t ^ (-(1 / 2 + 1 / 32) : ℝ) ≤ T ^ (1 / 32 : ℝ) * t ^ (-(9 / 16) : ℝ) :=
    fun t ht => by
      have := rpow_le_of_le ht.1 ht.2 (show (1 / 2 + 1 / 32 : ℝ) ≤ 9 / 16 by norm_num)
      rwa [show (9 / 16 - (1 / 2 + 1 / 32) : ℝ) = 1 / 32 by norm_num] at this
  have fin : ∀ t ∈ Ioc 0 T, ∀ r : ℝ, 0 ≤ r → C4 * E * t ^ (-(1 / 2 + 1 / 32) : ℝ) * r
      ≤ C4 * E * T ^ (1 / 32 : ℝ) * t ^ (-(9 / 16) : ℝ) * r := fun t ht r hr => by
    refine mul_le_mul_of_nonneg_right ?_ hr
    rw [mul_assoc (C4 * E)]
    exact mul_le_mul_of_nonneg_left (expo t ht) (by positivity)
  refine ⟨fun t ht x hx => ⟨by linarith [bu t ht x hx], by linarith [bv t ht x hx],
    by linarith [bw t ht x hx]⟩, fun t ht x hx => by linarith [bg t ht x hx],
    fun t ht x hx z hz => ⟨?_, ?_⟩⟩
  · refine (W4 _ _ _ _ _ _ E S.su (fun s hs y hy => ?_) (fun s hs y hy => ?_)
      (fun s hs y hy => ?_) t ht x hx z hz).trans (fin t ht _ (Real.rpow_nonneg (norm_nonneg _) _))
    · rw [norm_neg, norm_smul, Real.norm_eq_abs]
      have := mul_le_mul (show |u s y| ≤ B by linarith [bu s ⟨hs.1.le, hs.2⟩ y hy])
        (show ‖v1 s y‖ ≤ B by linarith [bg s hs y hy]) (norm_nonneg _) hB0
      linarith
    · have h2 := (abs_sub (κ - k s y) (u s y)).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add le_rfl (hk s hs y hy))) (bu s ⟨hs.1.le, hs.2⟩ y hy))
      linarith
    · linarith [bu s hs y hy]
  · refine (W4 _ _ _ _ _ _ E S.sw (fun s hs y hy => ?_) (fun s hs y hy => ?_)
      (fun s hs y hy => ?_) t ht x hx z hz).trans (fin t ht _ (Real.rpow_nonneg (norm_nonneg _) _))
    · rw [norm_zero]; exact hE0
    · have h2 := (abs_sub (v s y) (w s y)).trans
        (add_le_add (bv s ⟨hs.1.le, hs.2⟩ y hy) (bw s ⟨hs.1.le, hs.2⟩ y hy))
      linarith
    · linarith [bw s hs y hy]

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set BoundedContinuousFunction
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

namespace Geo

variable (o : Geo Ω)

/-- **existence** for a bounded Lipschitz conversion term on a bounded time interval -/
private theorem exists_nonlin {κ T K L Lg : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hL0 : 0 ≤ L)
    {u0 v0 w0 : EE n → ℝ}
    (cu : ContinuousOn u0 (closure Ω)) (cv : ContinuousOn v0 (closure Ω))
    (cw : ContinuousOn w0 (closure Ω)) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖) {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ a b, |φ a b| ≤ K) (hφL : ∀ a b a' b', |φ a b - φ a' b'| ≤ L * (|a - a'| + |b - b'|)) :
    ∃ (u v w : ℝ → EE n → ℝ) (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ) (u2 v2 w2 : ℝ → EE n → Bil n),
      o.Sys κ T u0 v0 w0 (fun s y => φ (u s y) (w s y)) u v w u1 v1 w1 u2 v2 w2 ∧
      o.Cls T u u1 u2 (fun t x => tr (u2 t x) + (dot (-(v1 t x)) (u1 t x)
        + (-tr (v2 t x) - 1) * u t x + (κ - φ (u t x) (w t x)))) ∧
      o.Cls T v v1 v2 (fun t x => tr (v2 t x) + (φ (u t x) (w t x) - v t x)) ∧
      o.Cls T w w1 w2 (fun t x => tr (w2 t x) + (v t x - w t x)) ∧
      BdF Ω T (3 / 4) (fun t x => -tr (v2 t x) - 1) := by
  classical
  obtain ⟨B, A, hB, hA, hb⟩ := o.sys_bounds (κ := κ) hT hK cu cv cw hLg hL
  obtain ⟨C, hC, μ0, hμ0, st⟩ := o.stab T hT B hB
  -- the weight
  set q := 4 * L * C + 1 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith [show 0 ≤ 4 * L * C by positivity]
  set μ := max μ0 (q ^ (8 : ℝ)) with hμ
  have hμ1 : 1 ≤ μ := hμ0.trans (le_max_left _ _)
  have hη : 2 * L * C * μ ^ (-(1 / 8) : ℝ) ≤ 1 / 2 := by
    have h1 : q ≤ μ ^ (1 / 8 : ℝ) := by
      have h2 := Real.rpow_le_rpow (show (0 : ℝ) ≤ q ^ (8 : ℝ) by positivity) (le_max_right μ0 _)
        (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      rw [← Real.rpow_mul (by linarith), show (8 * (1 / 8) : ℝ) = 1 by norm_num,
        Real.rpow_one] at h2
      exact h2
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have cφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p' => (Real.dist_eq _ _).trans_le (hφL p'.1 p'.2 p.1 p.2)) ?_)
    have : Continuous fun p' : ℝ × ℝ => L * (|p'.1 - p.1| + |p'.2 - p.2|) := by fun_prop
    have h9 := this.tendsto p
    simp only [sub_self, abs_zero, add_zero, mul_zero] at h9
    exact h9
  let Y : Set (ℝ × EE n) := Ioc 0 T ×ˢ closure Ω
  let e : (Y →ᵇ ℝ) → ℝ → EE n → ℝ := fun ψ s x =>
    if h : (s, x) ∈ Y then exp (μ * s) * ψ ⟨(s, x), h⟩ else 0
  have ev : ∀ ψ (s : ℝ) (x : EE n) (h : (s, x) ∈ Y), e ψ s x = exp (μ * s) * ψ ⟨(s, x), h⟩ :=
    fun ψ s x h => by simp only [e, dite_eq_left h]
  have ce : ∀ ψ, ContinuousOn (fun p : ℝ × EE n => e ψ p.1 p.2) Y := fun ψ => by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Y.domRestrict (fun p : ℝ × EE n => e ψ p.1 p.2)
        = fun y : Y => exp (μ * y.1.1) * ψ y := funext fun y => ev ψ y.1.1 y.1.2 y.2
    rw [h1]
    exact (by fun_prop : Continuous fun y : Y => exp (μ * y.1.1)).mul ψ.continuous
  let S : Set (Y →ᵇ ℝ) := {ψ | (∀ y : Y, |exp (μ * y.1.1) * ψ y| ≤ K) ∧ ∀ y z : Y, y.1.1 = z.1.1 →
    |exp (μ * y.1.1) * ψ y - exp (μ * z.1.1) * ψ z|
      ≤ L * (A + A) * y.1.1 ^ (-(9 / 16) : ℝ) * ‖y.1.2 - z.1.2‖ ^ (1 / 32 : ℝ)}
  have cev : ∀ y : Y, Continuous fun ψ : Y →ᵇ ℝ => ψ y := fun y =>
    (BoundedContinuousFunction.lipschitz_eval_const y).continuous
  have Scl : IsClosed S := by
    simp only [S, ofPred_and, ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun y => isClosed_le ((continuous_const.mul (cev y)).abs)
      continuous_const) (isClosed_iInter fun y => isClosed_iInter fun z => isClosed_iInter fun _ =>
        isClosed_le (((continuous_const.mul (cev y)).sub (continuous_const.mul (cev z))).abs)
          continuous_const)
  have ek : ∀ ψ ∈ S, ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |e ψ t x| ≤ K := fun ψ hψ t ht x hx => by
    rw [ev ψ t x ⟨ht, hx⟩]; exact hψ.1 ⟨(t, x), ⟨ht, hx⟩⟩
  have eH : ∀ ψ ∈ S, HolF Ω T (9 / 16) (1 / 32) (e ψ) := fun ψ hψ =>
    ⟨L * (A + A), by positivity, fun s hs x hx y hy => by
      rw [Real.norm_eq_abs, ev ψ s x ⟨hs, hx⟩, ev ψ s y ⟨hs, hy⟩]
      exact hψ.2 ⟨(s, x), ⟨hs, hx⟩⟩ ⟨(s, y), ⟨hs, hy⟩⟩ rfl⟩
  have sol := fun (ψ : S) => o.exists_sys (κ := κ) hT cu cv cw hLg hL (ce ψ.1) (ek ψ.1 ψ.2)
    (eH ψ.1 ψ.2)
  choose u v w u1 v1 w1 u2 v2 w2 hS hU hV hW hc using sol
  have bd := fun (ψ : S) => hb _ _ _ _ _ _ _ _ _ _ (hS ψ) (ek ψ.1 ψ.2)
  have cg : ∀ ψ : S, Continuous fun y : Y => exp (-(μ * y.1.1)) * φ (u ψ y.1.1 y.1.2)
      (w ψ y.1.1 y.1.2) := fun ψ => by
    have sub1 : Y ⊆ Icc 0 T ×ˢ closure Ω := prod_mono Ioc_subset_Icc_self le_rfl
    have c1 := continuousOn_iff_continuous_domRestrict.1 ((hS ψ).su.c0.mono sub1)
    have c2 := continuousOn_iff_continuous_domRestrict.1 ((hS ψ).sw.c0.mono sub1)
    exact (by fun_prop : Continuous fun y : Y => exp (-(μ * y.1.1))).mul (cφ.comp (c1.prodMk c2))
  have bg : ∀ (ψ : S) (y : Y), ‖exp (-(μ * y.1.1)) * φ (u ψ y.1.1 y.1.2) (w ψ y.1.1 y.1.2)‖ ≤ K :=
    fun ψ y => by
      have h1 : exp (-(μ * y.1.1)) ≤ 1 :=
        exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) y.2.1.1.le))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact (mul_le_mul h1 (hφ _ _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  let N0 : S → (Y →ᵇ ℝ) := fun ψ => BoundedContinuousFunction.ofNormedAddCommGroup _ (cg ψ) K (bg ψ)
  have eN : ∀ (ψ : S) (y : Y), exp (μ * y.1.1) * N0 ψ y = φ (u ψ y.1.1 y.1.2) (w ψ y.1.1 y.1.2) :=
    fun ψ y => by
      change exp (μ * y.1.1) * (exp (-(μ * y.1.1)) * φ (u ψ y.1.1 y.1.2) (w ψ y.1.1 y.1.2)) = _
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have NS : ∀ ψ, N0 ψ ∈ S := fun ψ => by
    refine ⟨fun y => by rw [eN]; exact hφ _ _, fun y z hyz => ?_⟩
    rw [eN, eN, ← hyz]
    obtain ⟨h1, h2⟩ := (bd ψ).2.2 y.1.1 y.2.1 y.1.2 y.2.2 z.1.2 z.2.2
    refine (hφL _ _ _ _).trans ?_
    calc _ ≤ L * (A * y.1.1 ^ (-(9 / 16) : ℝ) * ‖y.1.2 - z.1.2‖ ^ (1 / 32 : ℝ)
          + A * y.1.1 ^ (-(9 / 16) : ℝ) * ‖y.1.2 - z.1.2‖ ^ (1 / 32 : ℝ)) := by gcongr
      _ = _ := by ring
  let N : S → S := fun ψ => ⟨N0 ψ, NS ψ⟩
  have hN : ContractingWith (1 / 2) N := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun ψ ψ' => ?_⟩
    change dist (N0 ψ) (N0 ψ') ≤ _
    have hD : 0 ≤ dist ψ ψ' := dist_nonneg
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun y => ?_
    obtain ⟨h1, -, h3⟩ := st κ u0 v0 w0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hS ψ) (hS ψ')
      (fun s hs y hy => ((bd ψ').1 s ⟨hs.1.le, hs.2⟩ y hy).1) (bd ψ).2.1 (dist ψ ψ') μ hD
      (le_max_left _ _) (fun s hs y hy => by
        rw [ev _ s y ⟨hs, hy⟩, ev _ s y ⟨hs, hy⟩, ← mul_sub, abs_mul, abs_of_pos (exp_pos _),
          mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        have := BoundedContinuousFunction.dist_coe_le_dist (f := ψ.1) (g := ψ'.1)
          (⟨(s, y), ⟨hs, hy⟩⟩ : Y)
        rwa [Real.dist_eq] at this) y.1.1 y.2.1 y.1.2 y.2.2
    have h4 := hφL (u ψ y.1.1 y.1.2) (w ψ y.1.1 y.1.2) (u ψ' y.1.1 y.1.2) (w ψ' y.1.1 y.1.2)
    rw [Real.dist_eq]
    change |exp (-(μ * y.1.1)) * _ - exp (-(μ * y.1.1)) * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
    have h5 : exp (-(μ * y.1.1)) * exp (μ * y.1.1) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    set η := μ ^ (-(1 / 8) : ℝ)
    have hE := exp_pos (μ * y.1.1)
    calc _ ≤ exp (-(μ * y.1.1)) * (L * (C * η * dist ψ ψ' * exp (μ * y.1.1)
            + C * η * dist ψ ψ' * exp (μ * y.1.1))) := by
          refine mul_le_mul_of_nonneg_left (h4.trans ?_) (exp_pos _).le
          exact mul_le_mul_of_nonneg_left (add_le_add h1 h3) hL0
      _ = 2 * L * C * η * dist ψ ψ' * (exp (-(μ * y.1.1)) * exp (μ * y.1.1)) := by ring
      _ ≤ _ := by
          rw [h5, mul_one]
          refine (mul_le_mul_of_nonneg_right hη hD).trans (le_of_eq ?_)
          simp
  have instCompleteS : CompleteSpace S := Scl.completeSpace_coe
  have instNonemptyS : Nonempty S := ⟨⟨0, fun y => by simpa using hK, fun y z _ => by
    have h9 : 0 ≤ y.1.1 ^ (-(9 / 16) : ℝ) := Real.rpow_nonneg y.2.1.1.le _
    simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, sub_zero, abs_zero]
    positivity⟩⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, N ψ = ψ := ⟨_, hN.fixedPoint_isFixedPt⟩
  have hfix : ∀ s ∈ Ioc 0 T, ∀ x ∈ closure Ω, e ψ.1 s x = φ (u ψ s x) (w ψ s x) := by
    intro s hs x hx
    have h1 := eN ψ ⟨(s, x), ⟨hs, hx⟩⟩
    have h2 : N0 ψ = ψ.1 := congrArg Subtype.val hψ
    rw [h2] at h1
    rw [ev _ s x ⟨hs, hx⟩]; exact h1
  have hs := hS ψ
  have hT' : ∀ t ∈ Ioo 0 T, t ∈ Ioc 0 T := fun t ht => ⟨ht.1, ht.2.le⟩
  refine ⟨u ψ, v ψ, w ψ, u1 ψ, v1 ψ, w1 ψ, u2 ψ, v2 ψ, w2 ψ, ⟨?_, ?_, hs.sw, ?_, ?_, hs.iu, hs.iv,
    hs.iw⟩, ?_, ?_, hW ψ, hc ψ⟩
  · exact { hs.su with
      cF := hs.su.cF.congr fun p hp => by beta_reduce; rw [hfix p.1 hp.1 p.2 hp.2]
      eq := fun t ht x hx => by
        rw [← hfix t (hT' t ht) x (subset_closure hx)]; exact hs.su.eq t ht x hx }
  · exact { hs.sv with
      cF := hs.sv.cF.congr fun p hp => by beta_reduce; rw [hfix p.1 hp.1 p.2 hp.2]
      eq := fun t ht x hx => by
        rw [← hfix t (hT' t ht) x (subset_closure hx)]; exact hs.sv.eq t ht x hx }
  · exact hs.ck.congr fun p hp => (hfix p.1 hp.1 p.2 hp.2).symm
  · exact hs.kH.congr fun s hs x hx => (hfix s hs x hx).symm
  · exact { hU ψ with
      cR := (hU ψ).cR.congr fun p hp => by beta_reduce; rw [hfix p.1 hp.1 p.2 hp.2]
      dt := fun t ht x hx => by rw [← hfix t (hT' t ht) x hx]; exact (hU ψ).dt t ht x hx }
  · exact { hV ψ with
      cR := (hV ψ).cR.congr fun p hp => by beta_reduce; rw [hfix p.1 hp.1 p.2 hp.2]
      dt := fun t ht x hx => by rw [← hfix t (hT' t ht) x hx]; exact (hV ψ).dt t ht x hx }

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

namespace Geo

variable (o : Geo Ω)

/-- **uniqueness** for the system with a Lipschitz conversion term -/
private theorem sys_unique {κ T K L B : ℝ} (hL0 : 0 ≤ L) (hB : 0 ≤ B) {φ : ℝ → ℝ → ℝ}
    (hφL : ∀ a b a' b', |φ a b - φ a' b'| ≤ L * (|a - a'| + |b - b'|)) {u0 v0 w0 : EE n → ℝ}
    {k u v w k' u' v' w' : ℝ → EE n → ℝ} {u1 v1 w1 u1' v1' w1' : ℝ → EE n → EE n →L[ℝ] ℝ}
    {u2 v2 w2 u2' v2' w2' : ℝ → EE n → Bil n}
    (S : o.Sys κ T u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2)
    (S' : o.Sys κ T u0 v0 w0 k' u' v' w' u1' v1' w1' u2' v2' w2')
    (ek : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, k s y = φ (u s y) (w s y))
    (ek' : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, k' s y = φ (u' s y) (w' s y))
    (bk : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |k s y - k' s y| ≤ K)
    (hu' : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |u' s y| ≤ B)
    (hv1 : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖v1 s y‖ ≤ B) {t : ℝ} (ht : t ∈ Ioc 0 T) {x : EE n}
    (hx : x ∈ closure Ω) : u t x = u' t x ∧ v t x = v' t x ∧ w t x = w' t x := by
  have hT : 0 < T := ht.1.trans_le ht.2
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (bk t ht x hx)
  obtain ⟨C, hC, μ0, hμ0, st⟩ := o.stab T hT B hB
  set q := 4 * L * C + 1 with hq
  have hq1 : 1 ≤ q := by rw [hq]; linarith [show 0 ≤ 4 * L * C by positivity]
  set μ := max μ0 (q ^ (8 : ℝ)) with hμ
  have hμ1 : 1 ≤ μ := hμ0.trans (le_max_left _ _)
  have hη : 2 * L * C * μ ^ (-(1 / 8) : ℝ) ≤ 1 / 2 := by
    have h1 : q ≤ μ ^ (1 / 8 : ℝ) := by
      have h2 := Real.rpow_le_rpow (show (0 : ℝ) ≤ q ^ (8 : ℝ) by positivity) (le_max_right μ0 _)
        (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      rw [← Real.rpow_mul (by linarith), show (8 * (1 / 8) : ℝ) = 1 by norm_num,
        Real.rpow_one] at h2
      exact h2
    rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have key := absorb (S := Ioc 0 T ×ˢ closure Ω) (f := fun p => |k p.1 p.2 - k' p.1 p.2|)
    (wt := fun p => exp (μ * p.1)) (P0 := K) (A := 0) (fun p hp =>
      (bk p.1 hp.1 p.2 hp.2).trans (le_mul_of_one_le_right hK0
        (one_le_exp (mul_nonneg (by linarith) hp.1.1.le)))) hK0 le_rfl
    (fun p _ => (exp_pos _).le) (fun P hP hb p hp => by
      obtain ⟨h1, -, h3⟩ := st κ u0 v0 w0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S S' hu' hv1 P
        μ hP
        (le_max_left _ _) (fun s hs y hy => hb (s, y) ⟨hs, hy⟩) p.1 hp.1 p.2 hp.2
      have h4 := hφL (u p.1 p.2) (w p.1 p.2) (u' p.1 p.2) (w' p.1 p.2)
      rw [← ek p.1 hp.1 p.2 hp.2, ← ek' p.1 hp.1 p.2 hp.2] at h4
      refine h4.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h3) hL0).trans ?_)
      have h5 := mul_le_mul_of_nonneg_right hη (mul_nonneg hP (exp_pos (μ * p.1)).le)
      linarith)
  have h0 : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |k s y - k' s y| ≤ 0 * exp (μ * s) :=
    fun s hs y hy => by
      have := key (s, y) ⟨hs, hy⟩
      rwa [mul_zero] at this
  obtain ⟨h1, h2, h3⟩ := st κ u0 v0 w0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S S' hu' hv1 0 μ
    le_rfl (le_max_left _ _) h0 t ht x hx
  rw [mul_zero, zero_mul] at h1 h2 h3
  exact ⟨sub_eq_zero.1 (abs_nonpos_iff.1 h1), sub_eq_zero.1 (abs_nonpos_iff.1 h2),
    sub_eq_zero.1 (abs_nonpos_iff.1 h3)⟩

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- sublinear inequalities give bounds -/
private lemma le_of_sublinear {x a b s : ℝ} (_hx : 0 ≤ x) (hb : 0 ≤ b) (hs1 : s < 1)
    (h : x ≤ a + b * x ^ s) : x ≤ max (2 * a) ((2 * b) ^ (1 / (1 - s))) := by
  by_contra hc
  rw [not_le, max_lt_iff] at hc
  have h2b : 0 ≤ 2 * b := by linarith
  have hx0 : 0 < x := lt_of_le_of_lt (Real.rpow_nonneg h2b _) hc.2
  have h1 : 2 * b < x ^ (1 - s) := by
    have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg h2b _) hc.2 (show 0 < 1 - s by linarith)
    rwa [← Real.rpow_mul h2b, one_div_mul_cancel (by linarith), Real.rpow_one] at h3
  have h4 : x ^ (1 - s) * x ^ s = x := by
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have h5 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hx0 s)
  linarith [hc.1]

/-- a time integral that is bounded uniformly in the length of the interval -/
private lemma time_exp_uniform {b : ℝ} (hb1 : b < 1) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => exp (-1 * (t - s)) * (t - s) ^ (-b)) volume 0 t ∧
    ∫ s in (0 : ℝ)..t, exp (-1 * (t - s)) * (t - s) ^ (-b) ≤ Gamma (1 - b) := by
  have h0 := Real.GammaIntegral_convergent (show 0 < 1 - b by linarith)
  have h1 : IntervalIntegrable (fun r => exp (-r) * r ^ (1 - b - 1)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact h0.mono_set Ioc_subset_Ioi_self
  have e : (fun s => exp (-1 * (t - s)) * (t - s) ^ (-b))
      = fun s => (fun r => exp (-r) * r ^ (1 - b - 1)) (t - s) := by
    ext s; simp only [neg_one_mul]; congr 2; ring
  constructor
  · rw [e]
    have := (h1.comp_sub_left t).symm
    simpa using this
  · rw [e, intervalIntegral.integral_comp_sub_left (fun r => exp (-r) * r ^ (1 - b - 1)) t,
      sub_self, sub_zero, intervalIntegral.integral_of_le ht,
      Real.Gamma_eq_integral (by linarith)]
    exact setIntegral_mono_set h0 ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      mul_nonneg (exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _))
      (ae_of_all _ fun x (hx : x ∈ Ioc 0 t) => (hx.1 : x ∈ Ioi 0))

private lemma tangent {s l θ : ℝ} (hs : 0 ≤ s) (hl : 0 < l) (h0 : 0 < θ) (h1 : θ ≤ 1) :
    s ^ θ ≤ l ^ (θ - 1) * s + l ^ θ := by
  rcases le_or_gt s l with h | h
  · have := Real.rpow_le_rpow hs h h0.le
    linarith [mul_nonneg (Real.rpow_nonneg hl.le (θ - 1)) hs]
  · have hs0 : 0 < s := hl.trans h
    have h2 : s ^ θ = s ^ (θ - 1) * s := by
      rw [Real.rpow_sub_one hs0.ne', div_mul_cancel₀ _ hs0.ne']
    have h3 := Real.rpow_le_rpow_of_nonpos hl h.le (show θ - 1 ≤ 0 by linarith)
    rw [h2]
    linarith [mul_le_mul_of_nonneg_right h3 hs, Real.rpow_nonneg hl.le θ]

private lemma G_le_pow {τ : ℝ} (hτ : 0 < τ) (z : EE n) : G (18 * τ) z ≤ τ ^ (-((n : ℝ) / 2)) := by
  rw [G_eq, neg_div]
  have h1 : exp (-‖z‖ ^ 2 / (4 * (18 * τ))) ≤ 1 :=
    exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg ‖z‖]) (by positivity))
  have h2 : (4 * π * (18 * τ)) ^ (-((n : ℝ) / 2)) ≤ τ ^ (-((n : ℝ) / 2)) := by
    refine Real.rpow_le_rpow_of_nonpos hτ ?_ (by linarith [show 0 ≤ (n : ℝ) / 2 by positivity])
    nlinarith [Real.two_le_pi]
  calc _ ≤ (4 * π * (18 * τ)) ^ (-((n : ℝ) / 2)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := by rw [mul_one]; exact h2

namespace Geo

variable (o : Geo Ω)

include o in
/-- Gaussian averages of powers in terms of the mass -/
private lemma avg_pow {p : EE n → ℝ} {m θ τ : ℝ} (cp : ContinuousOn p (closure Ω))
    (hp : ∀ y ∈ Ω, 0 ≤ p y) (hm : ∫ y in Ω, p y ≤ m) (h0 : 0 < θ) (h1 : θ ≤ 1) (hτ : 0 < τ)
    (x : EE n) : ∫ y in Ω, p y ^ θ * G (18 * τ) (y - x) ≤ (m + 1) * τ ^ (-((n : ℝ) * θ / 2)) := by
  have hτ' : 0 < 18 * τ := by positivity
  set l := τ ^ (-((n : ℝ) / 2)) with hl
  have hl0 : 0 < l := Real.rpow_pos_of_pos hτ _
  have ip : IntegrableOn p Ω := o.integrableOn_of_continuousOn cp
  have iG : IntegrableOn (fun y => G (18 * τ) (y - x)) Ω := (int_G_left hτ' x).integrableOn
  have ipG : IntegrableOn (fun y => p y ^ θ * G (18 * τ) (y - x)) Ω :=
    o.integrableOn_of_continuousOn ((cp.rpow_const fun _ _ => Or.inr h0.le).mul (contOn_G hτ' x _))
  have h2 : ∫ y in Ω, p y ^ θ * G (18 * τ) (y - x)
      ≤ ∫ y in Ω, (l ^ θ * p y + l ^ θ * G (18 * τ) (y - x)) := by
    refine setIntegral_mono_on ipG ((ip.const_mul _).add (iG.const_mul _)) o.measurableSet
      fun y hy => ?_
    have g0 := G_nonneg hτ' (y - x)
    have g1 := G_le_pow hτ (y - x)
    have h3 := mul_le_mul_of_nonneg_right (tangent (hp y hy) hl0 h0 h1) g0
    have h4 : l ^ (θ - 1) * p y * G (18 * τ) (y - x) ≤ l ^ (θ - 1) * p y * l :=
      mul_le_mul_of_nonneg_left g1 (mul_nonneg (Real.rpow_nonneg hl0.le _) (hp y hy))
    have h5 : l ^ (θ - 1) * l = l ^ θ := by
      rw [Real.rpow_sub_one hl0.ne', div_mul_cancel₀ _ hl0.ne']
    calc _ ≤ _ := h3
      _ = l ^ (θ - 1) * p y * G (18 * τ) (y - x) + l ^ θ * G (18 * τ) (y - x) := by ring
      _ ≤ l ^ (θ - 1) * p y * l + l ^ θ * G (18 * τ) (y - x) := by linarith
      _ = _ := by rw [mul_right_comm, h5]
  have e : l ^ θ = τ ^ (-((n : ℝ) * θ / 2)) := by
    rw [hl, ← Real.rpow_mul hτ.le]; congr 1; ring
  rw [integral_add (ip.const_mul _) (iG.const_mul _), integral_const_mul, integral_const_mul] at h2
  have h6 := setInt_G_le (Ω := Ω) hτ' x
  have h7 : 0 ≤ l ^ θ := Real.rpow_nonneg hl0.le _
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_left hm h7, mul_le_mul_of_nonneg_left h6 h7]

include o in
/-- interpolation between the sup bound and the mass -/
private lemma avg_interp {p : EE n → ℝ} {m θ β X τ : ℝ} (cp : ContinuousOn p (closure Ω))
    (hp : ∀ y ∈ Ω, 0 ≤ p y) (hX : ∀ y ∈ Ω, p y ≤ X) (hX0 : 0 < X) (hm : ∫ y in Ω, p y ≤ m)
    (h0 : 0 < θ) (h1 : θ ≤ 1) (hθβ : θ ≤ β) (hτ : 0 < τ) (x : EE n) :
    ∫ y in Ω, p y ^ β * G (18 * τ) (y - x)
      ≤ X ^ (β - θ) * (m + 1) * τ ^ (-((n : ℝ) * θ / 2)) := by
  have hτ' : 0 < 18 * τ := by positivity
  have hc : ∀ γ : ℝ, 0 ≤ γ → IntegrableOn (fun y => p y ^ γ * G (18 * τ) (y - x)) Ω := fun γ hγ =>
    o.integrableOn_of_continuousOn ((cp.rpow_const fun _ _ => Or.inr hγ).mul (contOn_G hτ' x _))
  have h2 : ∫ y in Ω, p y ^ β * G (18 * τ) (y - x)
      ≤ ∫ y in Ω, X ^ (β - θ) * (p y ^ θ * G (18 * τ) (y - x)) := by
    refine setIntegral_mono_on (hc β (by linarith)) ((hc θ h0.le).const_mul _) o.measurableSet
      fun y hy => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (G_nonneg hτ' _)
    have h3 := Real.rpow_le_rpow (hp y hy) (hX y hy) (show 0 ≤ β - θ by linarith)
    calc p y ^ β = p y ^ (β - θ) * p y ^ θ := by
          rcases (hp y hy).eq_or_lt with h | h
          · rw [← h, Real.zero_rpow h0.ne', Real.zero_rpow (by linarith), mul_zero]
          · rw [← Real.rpow_add h, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (hp y hy) _)
  rw [integral_const_mul] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (o.avg_pow cp hp hm h0 h1 hτ x) (Real.rpow_nonneg hX0.le _)

variable {T : ℝ} {U U' : ℝ → EE n → ℝ} {U1 U1' : ℝ → EE n → EE n →L[ℝ] ℝ}
  {U2 U2' : ℝ → EE n → Bil n}
  {h h' : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 h1' : ℝ → EE n → Bil n} {F F' : ℝ → EE n → ℝ}

private lemma Sol.add (H : o.Sol T U U1 U2 h h1 F) (H' : o.Sol T U' U1' U2' h' h1' F') :
    o.Sol T (fun s y => U s y + U' s y) (fun s y => U1 s y + U1' s y)
      (fun s y => U2 s y + U2' s y) (fun s y => h s y + h' s y) (fun s y => h1 s y + h1' s y)
      (fun s y => F s y + F' s y) where
  c0 := H.c0.add H'.c0
  c1 := H.c1.add H'.c1
  c2 := H.c2.add H'.c2
  ch := H.ch.add H'.ch
  ch1 := H.ch1.add H'.ch1
  cF := H.cF.add H'.cF
  d1 := fun t ht x hx => (H.d1 t ht x hx).add (H'.d1 t ht x hx)
  d2 := fun t ht x hx => (H.d2 t ht x hx).add (H'.d2 t ht x hx)
  dh := fun t ht x hx => (H.dh t ht x hx).add (H'.dh t ht x hx)
  eq := fun t ht x hx => ((H.eq t ht x hx).add (H'.eq t ht x hx)).congr_deriv (by
    rw [tr_add', tr_add']; ring)
  bU := fun t ht x hx => by
    rw [_root_.add_apply, H.bU t ht x hx, H'.bU t ht x hx, add_zero]
  bh := fun t ht x hx => by
    rw [_root_.add_apply, H.bh t ht x hx, H'.bh t ht x hx, add_zero]

/-- evolution of the mass -/
private lemma Sol.hasDerivAt_mass (H : o.Sol T U U1 U2 h h1 F) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ y in Ω, U s y) (∫ y in Ω, F t y) t := by
  have ht' : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  obtain ⟨a, ha0, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hbT⟩ := exists_between ht.2
  have sub1 : Icc a b ×ˢ closure Ω ⊆ Ioc 0 T ×ˢ closure Ω :=
    prod_mono (fun s hs => ⟨ha0.trans_le hs.1, hs.2.trans hbT.le⟩) le_rfl
  have ctr : Continuous (tr : Bil n → ℝ) := by
    have : (tr : Bil n → ℝ) = trL n := funext fun B => (trL_apply B).symm
    rw [this]; exact (trL n).continuous
  have cR : ContinuousOn (fun p : ℝ × EE n => tr (U2 p.1 p.2) + tr (h1 p.1 p.2) + F p.1 p.2)
      (Ioc 0 T ×ˢ closure Ω) :=
    ((ctr.comp_continuousOn H.c2).add (ctr.comp_continuousOn H.ch1)).add H.cF
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod o.dom.isCompact_closure).exists_bound_of_continuousOn
    (cR.mono sub1)
  have hs : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds hat htb
  have hin : ∀ s ∈ Ioo a b, s ∈ Ioo 0 T := fun s hs => ⟨ha0.trans hs.1, hs.2.trans hbT⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s y => U s y) (F' := fun s y => tr (U2 s y) + tr (h1 s y) + F s y) (x₀ := t)
    (bound := fun _ => M) hs
    (by
      filter_upwards [hs] with s hs
      exact (o.integrableOn_of_continuousOn (H.cU o
        ⟨(hin s hs).1, (hin s hs).2.le⟩)).aestronglyMeasurable)
    (o.integrableOn_of_continuousOn (H.cU o ht'))
    ((o.integrableOn_of_continuousOn (slice_t (S := Ioc 0 T)
      (ψ := fun s y => tr (U2 s y) + tr (h1 s y) + F s y) cR ht')).aestronglyMeasurable)
    ((ae_restrict_mem o.measurableSet).mono fun y hy s hs =>
      hM (s, y) ⟨⟨hs.1.le, hs.2.le⟩, subset_closure hy⟩)
    (o.integrableOn_of_continuousOn continuousOn_const)
    ((ae_restrict_mem o.measurableSet).mono fun y hy s hs => H.eq s (hin s hs) y hy)
  refine key.2.congr_deriv ?_
  have c2 := H.c2.comp (f := fun y => (t, y)) (by fun_prop) fun _ hy => ⟨ht', hy⟩
  have c3 := H.ch1.comp (f := fun y => (t, y)) (by fun_prop) fun _ hy => ⟨ht', hy⟩
  have i2 : IntegrableOn (fun y => tr (U2 t y)) Ω :=
    o.integrableOn_of_continuousOn (ctr.comp_continuousOn c2)
  have i3 : IntegrableOn (fun y => tr (h1 t y)) Ω :=
    o.integrableOn_of_continuousOn (ctr.comp_continuousOn c3)
  have i4 := o.integrableOn_of_continuousOn (H.cF' o ht')
  have f2 := o.flux (H.d2 t ht') c2 (H.bU t ht')
  have f3 := o.flux (H.dh t ht') c3 (H.bh t ht')
  have e1 : ∫ y in Ω, (tr (U2 t y) + tr (h1 t y) + F t y)
      = ((∫ y in Ω, tr (U2 t y)) + ∫ y in Ω, tr (h1 t y)) + ∫ y in Ω, F t y :=
    (integral_add (i2.add i3) i4).trans (congrArg (· + _) (integral_add i2 i3))
  rw [e1, f2, f3, zero_add, zero_add]

/-- mass bound, uniform in time -/
private lemma Sol.mass_le (H : o.Sol T U U1 U2 h h1 F) {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ s ∈ Ioo 0 T, ∫ y in Ω, F s y ≤ a - ∫ y in Ω, U s y) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ y in Ω, U t y ≤ |∫ y in Ω, U 0 y| + a := by
  have hd : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => ((∫ y in Ω, U s y) - a) * exp s)
      ((∫ y in Ω, F s y) * exp s + ((∫ y in Ω, U s y) - a) * exp s) s := fun s hs =>
    ((H.hasDerivAt_mass o hs).sub_const a).mul (Real.hasDerivAt_exp s)
  have hT0 : 0 ≤ T := ht.1.trans ht.2
  have cm : ContinuousOn (fun s => ∫ y in Ω, U s y) (Icc 0 T) := by
    obtain ⟨M, hM, hb⟩ := H.bound
    refine continuousOn_of_dominated (bound := fun _ => M) (fun s hs => ?_) (fun s hs =>
      (ae_restrict_mem o.measurableSet).mono fun y hy => hb s hs y (subset_closure hy))
      (o.integrableOn_of_continuousOn continuousOn_const)
      ((ae_restrict_mem o.measurableSet).mono fun y hy => H.c0.comp (f := fun s => (s, y))
        (by fun_prop) fun s hs => ⟨hs, subset_closure hy⟩)
    exact (o.integrableOn_of_continuousOn (H.c0.comp (f := fun y => (s, y)) (by fun_prop)
      fun _ hy => ⟨hs, hy⟩)).aestronglyMeasurable
  have hanti : AntitoneOn (fun s => ((∫ y in Ω, U s y) - a) * exp s) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((cm.sub continuousOn_const).mul Real.continuous_exp.continuousOn)
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs ⊢
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hd s hs).deriv]
      have := hF s hs
      nlinarith [exp_pos s]
  have h2 := hanti ⟨le_rfl, hT0⟩ ht ht.1
  simp only [exp_zero, mul_one] at h2
  have h3 : 1 ≤ exp t := one_le_exp ht.1
  have h4 := le_abs_self (∫ y in Ω, U 0 y)
  have h5 := abs_nonneg (∫ y in Ω, U 0 y)
  by_contra hc
  rw [not_le] at hc
  nlinarith

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

namespace Geo

variable (o : Geo Ω)

private lemma neg_of {a b : ℝ} (ha : 0 < a) (h : a * b < 0) : b < 0 := by
  by_contra hb
  exact absurd h (not_lt.2 (mul_nonneg ha.le (not_lt.1 hb)))

/-- directions pointing inward from a boundary point -/
private lemma ray_frontier {x v : EE n} (hx : x ∈ frontier Ω) (hv : 0 < ⟪o.nu x, v⟫) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ closure Ω := by
  have h0 : signedDist Ω x = 0 := o.dom.mem_frontier_iff.1 hx
  have hd : HasFDerivAt (signedDist Ω) (ip n (gradient (signedDist Ω) x)) x :=
    o.col.hasFDerivAt_sd (by rw [h0, abs_zero]; linarith [o.r_pos])
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd' : HasFDerivAt (signedDist Ω) (ip n (gradient (signedDist Ω) x)) (x + (0 : ℝ) • v) := by
    rwa [zero_smul, add_zero]
  have h2 : HasDerivAt (fun s : ℝ => signedDist Ω (x + s • v)) ⟪o.nu x, v⟫ 0 := by
    have := hd'.comp_hasDerivAt (0 : ℝ) hl
    rwa [ip_apply, ← o.nu_frontier hx] at this
  have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (lt_mem_nhds hv)
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < slope (fun s : ℝ => signedDist Ω (x + s • v)) 0 s :=
    Eventually.filter_mono (nhdsWithin_mono (s := Ioi (0 : ℝ)) (t := {0}ᶜ) 0
      fun s hs => (mem_Ioi.1 hs).ne') h3
  filter_upwards [h4, self_mem_nhdsWithin] with s hs hs0
  have hs0' : 0 < s := hs0
  rw [slope_def_field, zero_smul, add_zero, h0, sub_zero, sub_zero] at hs
  exact o.dom.mem_closure_iff.2 (by
    have := (div_pos_iff_of_pos_right hs0').1 hs
    exact this.le)

include o in
private lemma ray_interior {x : EE n} (hx : x ∈ Ω) (v : EE n) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ closure Ω := by
  have hc : Continuous fun s : ℝ => x + s • v := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), x + s • v ∈ Ω :=
    hc.continuousAt.eventually_mem (o.dom.isOpen.mem_nhds (by simpa using hx))
  exact (h1.filter_mono nhdsWithin_le_nhds).mono fun s hs => subset_closure hs

variable {f : EE n → ℝ} {f1 : EE n → EE n →L[ℝ] ℝ} {f2 : EE n → Bil n} {x : EE n}

private lemma tendsto_sv (v : EE n) : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous fun s : ℝ => s • v := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma ray_first (d1 : HasFDerivWithinAt f (f1 x) (closure Ω) x)
    (hm : ∀ y ∈ closure Ω, f x ≤ f y) {v : EE n}
    (hv : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ closure Ω) : 0 ≤ f1 x v := by
  have h1 : Tendsto (fun s : ℝ => s⁻¹ • (f (x + s • v) - f x)) (𝓝[>] 0) (𝓝 (f1 x v)) := by
    refine d1.lim (α := ℝ) (l := 𝓝[>] (0 : ℝ)) (c := fun s => s⁻¹) (d := fun s => s • v) (v := v)
      (tendsto_sv v) hv ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : s ≠ 0 := (mem_Ioi.1 hs).ne'
    rw [smul_smul, inv_mul_cancel₀ this, one_smul]
  refine ge_of_tendsto h1 ?_
  filter_upwards [hv, self_mem_nhdsWithin] with s hs hs0
  have hs0' : 0 < s := hs0
  exact mul_nonneg (inv_nonneg.2 hs0'.le) (sub_nonneg.2 (hm _ hs))

private lemma ray_second (d1 : ∀ y ∈ closure Ω, HasFDerivWithinAt f (f1 y) (closure Ω) y)
    (d2 : HasFDerivWithinAt f1 (f2 x) (closure Ω) x) (hx : x ∈ closure Ω)
    (hm : ∀ y ∈ closure Ω, f x ≤ f y) (h0 : f1 x = 0) {v : EE n}
    (hv : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ closure Ω) : 0 ≤ f2 x v v := by
  by_contra hneg
  rw [not_le] at hneg
  have h1 : Tendsto (fun s : ℝ => s⁻¹ • (f1 (x + s • v) - f1 x)) (𝓝[>] 0) (𝓝 (f2 x v)) := by
    refine d2.lim (α := ℝ) (l := 𝓝[>] (0 : ℝ)) (c := fun s => s⁻¹) (d := fun s => s • v) (v := v)
      (tendsto_sv v) hv ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : s ≠ 0 := (mem_Ioi.1 hs).ne'
    rw [smul_smul, inv_mul_cancel₀ this, one_smul]
  have h2 : Tendsto (fun s : ℝ => (s⁻¹ • (f1 (x + s • v) - f1 x)) v) (𝓝[>] 0) (𝓝 (f2 x v v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp h1
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hv.and (h2.eventually (gt_mem_nhds hneg)))
  have hδ0 : 0 < δ := hδ
  have hin : ∀ s ∈ Ico 0 δ, x + s • v ∈ closure Ω := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, zero_smul, add_zero]; exact hx
    · exact (hδ' ⟨h, hs.2⟩).1
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hφ : ∀ s ∈ Ico 0 δ, HasDerivWithinAt (fun s : ℝ => f (x + s • v)) (f1 (x + s • v) v)
      (Ico 0 δ) s := fun s hs =>
    (d1 _ (hin s hs)).comp_hasDerivWithinAt s (hl s).hasDerivWithinAt hin
  have hanti : StrictAntiOn (fun s : ℝ => f (x + s • v)) (Ico 0 δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun s hs => (hφ s hs).continuousWithinAt)
      fun s hs => ?_
    rw [interior_Ico] at hs
    rw [((hφ s ⟨hs.1.le, hs.2⟩).hasDerivAt (Ico_mem_nhds hs.1 hs.2)).deriv]
    have h3 := (hδ' hs).2
    rw [h0, sub_zero, _root_.smul_apply, smul_eq_mul] at h3
    exact neg_of (inv_pos.2 hs.1) h3
  have h4 := hanti (left_mem_Ico.2 hδ0) (show δ / 2 ∈ Ico 0 δ from ⟨by linarith, by linarith⟩)
    (by linarith)
  have h5 := hm _ (hin (δ / 2) ⟨by linarith, by linarith⟩)
  simp only [zero_smul, add_zero] at h4
  linarith

/-- first and second order conditions at a minimum over the closed domain -/
private lemma min_conditions (d1 : ∀ y ∈ closure Ω, HasFDerivWithinAt f (f1 y) (closure Ω) y)
    (d2 : HasFDerivWithinAt f1 (f2 x) (closure Ω) x) (hx : x ∈ closure Ω)
    (hm : ∀ y ∈ closure Ω, f x ≤ f y) (hb : x ∈ frontier Ω → f1 x (o.nu x) = 0) :
    f1 x = 0 ∧ 0 ≤ tr (f2 x) := by
  by_cases hxf : x ∈ frontier Ω
  · have hν : ⟪o.nu x, o.nu x⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, o.norm_nu_frontier hxf, one_pow]
    have h0 : ∀ v, 0 ≤ f1 x v := fun v => by
      have h1 := ray_first (d1 x hx) hm (o.ray_frontier hxf
        (v := v + (1 - ⟪o.nu x, v⟫) • o.nu x) (by
          rw [inner_add_right, inner_smul_right, hν]; linarith))
      rwa [map_add, map_smul, hb hxf, smul_zero, add_zero] at h1
    have h1 : f1 x = 0 := by
      ext v
      have := h0 (-v)
      rw [map_neg] at this
      change f1 x v = 0
      exact le_antisymm (by linarith) (h0 v)
    refine ⟨h1, Finset.sum_nonneg fun i _ => ?_⟩
    have h2 : ∀ v, ⟪o.nu x, v⟫ ≠ 0 → 0 ≤ f2 x v v := fun v hv => by
      rcases lt_or_gt_of_ne hv with h | h
      · have := ray_second d1 d2 hx hm h1 (o.ray_frontier hxf (v := -v) (by
          rw [inner_neg_right]; linarith))
        simpa using this
      · exact ray_second d1 d2 hx hm h1 (o.ray_frontier hxf h)
    set e : EE n := EuclideanSpace.single i 1 with he
    by_cases h3 : ⟪o.nu x, e⟫ = 0
    · have hc : Continuous fun s : ℝ => f2 x (e + s • o.nu x) (e + s • o.nu x) := by fun_prop
      have h4 : Tendsto (fun s : ℝ => f2 x (e + s • o.nu x) (e + s • o.nu x)) (𝓝[>] 0)
          (𝓝 (f2 x e e)) := by
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      refine ge_of_tendsto h4 ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine h2 _ ?_
      rw [inner_add_right, inner_smul_right, hν, h3]
      have : s ≠ 0 := ne_of_gt hs
      simpa using this
    · exact h2 _ h3
  · have hxi : x ∈ Ω := by
      by_contra h
      exact hxf ⟨hx, fun h' => h (interior_subset h')⟩
    have h0 : ∀ v, 0 ≤ f1 x v := fun v => ray_first (d1 x hx) hm (o.ray_interior hxi v)
    have h1 : f1 x = 0 := by
      ext v
      have := h0 (-v)
      rw [map_neg] at this
      change f1 x v = 0
      exact le_antisymm (by linarith) (h0 v)
    exact ⟨h1, Finset.sum_nonneg fun i _ => ray_second d1 d2 hx hm h1 (o.ray_interior hxi _)⟩

/-- minimum principle with a coefficient that is singular at the initial time -/
private theorem min_principle {T B θ : ℝ} {U : ℝ → EE n → ℝ} {U1 : ℝ → EE n → EE n →L[ℝ] ℝ}
    {U2 : ℝ → EE n → Bil n} {b : ℝ → EE n → EE n →L[ℝ] ℝ} {c F : ℝ → EE n → ℝ}
    (_hB : 0 ≤ B) (_hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (H : o.Cls T U U1 U2 fun t x => tr (U2 t x) + (dot (b t x) (U1 t x) + c t x * U t x + F t x))
    (hc : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |c t x| ≤ B * t ^ (-θ))
    (hF : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, U t x < 0 → 0 ≤ F t x)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ U 0 x) {t : ℝ} (ht : t ∈ Ico 0 T) {x : EE n}
    (hx : x ∈ closure Ω) : 0 ≤ U t x := by
  by_contra hneg
  rw [not_le] at hneg
  set E : ℝ → ℝ := fun s => exp (-(B / (1 - θ) * s ^ (1 - θ) + s)) with hE
  have cE : Continuous E := by
    have : Continuous fun s : ℝ => s ^ (1 - θ) := Real.continuous_rpow_const (by linarith)
    fun_prop
  have hK : IsCompact (Icc 0 t ×ˢ closure Ω) := isCompact_Icc.prod o.dom.isCompact_closure
  have ht0 : 0 ≤ t := ht.1
  have cU : ContinuousOn (fun p : ℝ × EE n => E p.1 * U p.1 p.2) (Icc 0 t ×ˢ closure Ω) :=
    (cE.comp continuous_fst).continuousOn.mul
      (H.c0.mono (prod_mono (Icc_subset_Icc le_rfl ht.2.le) le_rfl))
  obtain ⟨⟨t0, x0⟩, ⟨ht0', hx0⟩, hmin⟩ := hK.exists_isMinOn ⟨(t, x), ⟨⟨ht0, le_rfl⟩, hx⟩⟩ cU
  have hmin' : ∀ s ∈ Icc 0 t, ∀ y ∈ closure Ω, E t0 * U t0 x0 ≤ E s * U s y := fun s hs y hy =>
    hmin (show (s, y) ∈ _ from ⟨hs, hy⟩)
  replace hx0 : x0 ∈ closure Ω := hx0
  replace ht0' : t0 ∈ Icc 0 t := ht0'
  have Ep : ∀ s, 0 < E s := fun s => exp_pos _
  have hU0 : U t0 x0 < 0 := by
    have h1 := hmin' t ⟨ht0, le_rfl⟩ x hx
    have h2 := mul_neg_of_pos_of_neg (Ep t) hneg
    exact neg_of (Ep t0) (by linarith)
  have ht0p : 0 < t0 := by
    rcases ht0'.1.eq_or_lt with h | h
    · rw [← h] at hU0; exact absurd (h0 x0 hx0) (not_le.2 hU0)
    · exact h
  have hIoo : t0 ∈ Ioo 0 T := ⟨ht0p, ht0'.2.trans_lt ht.2⟩
  have hIoc : t0 ∈ Ioc 0 T := ⟨ht0p, hIoo.2.le⟩
  obtain ⟨g1, g2⟩ := o.min_conditions (f := U t0) (f1 := U1 t0) (f2 := U2 t0) (H.d1 t0 hIoc)
    (H.d2 t0 hIoc x0 hx0) hx0 (fun y hy => le_of_mul_le_mul_left (hmin' t0 ht0' y hy) (Ep t0))
    (H.bU t0 hIoc x0)
  have dE : HasDerivAt E (E t0 * -(B * t0 ^ (-θ) + 1)) t0 := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ (1 - θ)) ((1 - θ) * t0 ^ (1 - θ - 1)) t0 :=
      Real.hasDerivAt_rpow_const (Or.inl ht0p.ne')
    have h2 := (((h1.const_mul (B / (1 - θ))).add (hasDerivAt_id t0)).neg).exp
    refine h2.congr_deriv ?_
    have h3 : (1 - θ) ≠ 0 := by linarith
    rw [show (1 - θ - 1 : ℝ) = -θ by ring]
    have h4 : B / (1 - θ) * ((1 - θ) * t0 ^ (-θ)) = B * t0 ^ (-θ) := by field_simp
    rw [h4]
    rfl
  have dZ := dE.mul (H.dt t0 hIoo x0 hx0)
  have hle : E t0 * -(B * t0 ^ (-θ) + 1) * U t0 x0
      + E t0 * (tr (U2 t0 x0) + (dot (b t0 x0) (U1 t0 x0) + c t0 x0 * U t0 x0 + F t0 x0)) ≤ 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 dZ).mono_left
      (nhdsWithin_mono t0 (fun s hs => ne_of_lt hs : Iio t0 ⊆ {t0}ᶜ))
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT ht0p] with s hs
    rw [slope_def_field]
    refine div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ?_) (by linarith [hs.2])
    exact hmin' s ⟨hs.1.le, hs.2.le.trans ht0'.2⟩ x0 hx0
  have e0 : dot (b t0 x0) (U1 t0 x0) = 0 := by
    rw [g1]; simp [dot]
  have hF0 := hF t0 hIoc x0 hx0 hU0
  have hc0 := (abs_le.1 (hc t0 hIoc x0 hx0)).2
  rw [e0, zero_add] at hle
  have h5 : 0 < (c t0 x0 - B * t0 ^ (-θ) - 1) * U t0 x0 :=
    mul_pos_of_neg_of_neg (by linarith) hU0
  have h6 := mul_pos (Ep t0) (show 0 < tr (U2 t0 x0) + ((c t0 x0 - B * t0 ^ (-θ) - 1) * U t0 x0
    + F t0 x0) by linarith)
  linarith

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

namespace Geo

variable (o : Geo Ω)

/-- **upper bound of a solution, uniform in time**, from Gaussian averages of its data -/
private theorem sup_ineq (b1 b2 : ℝ) (hb1 : b1 < 1) (hb2 : b2 < 1 / 2) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (T : ℝ) (U : ℝ → EE n → ℝ) (U1 : ℝ → EE n → EE n →L[ℝ] ℝ) (U2 : ℝ → EE n → Bil n)
    (h : ℝ → EE n → EE n →L[ℝ] ℝ) (h1 : ℝ → EE n → Bil n) (F : ℝ → EE n → ℝ) (B M0 : ℝ),
    o.Sol T U U1 U2 h h1 F → (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B) →
    (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y| ≤ B) → (∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, |U s y| ≤ B) →
    (∀ y ∈ closure Ω, |U 0 y| ≤ M0) → ∀ t ∈ Ioc 0 T, ∀ (p q : ℝ → EE n → ℝ) (P1 P2 : ℝ),
    0 ≤ P1 → 0 ≤ P2 →
    (∀ s ∈ Ioo 0 t, ContinuousOn (p s) (closure Ω) ∧ ContinuousOn (q s) (closure Ω)) →
    (∀ s ∈ Ioo 0 t, ∀ y ∈ Ω, F s y + U s y ≤ p s y ∧ 0 ≤ p s y ∧ ‖h s y‖ + |U s y| ≤ q s y) →
    (∀ s ∈ Ioo 0 t, ∀ x ∈ Ω, ∫ y in Ω, p s y * G (18 * (t - s)) (y - x) ≤ P1 * (t - s) ^ (-b1) ∧
      ∫ y in Ω, q s y * G (18 * (t - s)) (y - x) ≤ P2 * (t - s) ^ (-b2)) →
    ∀ x ∈ closure Ω, U t x ≤ C * (M0 + P1 + P2) := by
  obtain ⟨C1, hC1, hk⟩ := o.exists_ker_bound
  obtain ⟨C2, hC2, hi⟩ := o.exists_init_bound
  have g1 := (Real.Gamma_pos_of_pos (show 0 < 1 - b1 by linarith)).le
  have g2 := (Real.Gamma_pos_of_pos (show 0 < 1 - b2 by linarith)).le
  have g3 := (Real.Gamma_pos_of_pos (show 0 < 1 - (1 / 2 + b2) by linarith)).le
  set S := Gamma (1 - b1) + Gamma (1 - b2) + Gamma (1 - (1 / 2 + b2)) with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨C2 + C1 * S, by positivity, fun T U U1 U2 h h1 F B M0 H hh hF hU h0 t ht p q P1 P2 hP1
    hP2 hc hpq hav x hx => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hh t ht x hx)
  refine le_closure (f := U t) (H.cU o ht) (fun x hx => ?_) hx
  have ht0 := ht.1
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (h0 x (subset_closure hx))
  obtain ⟨i1, e1⟩ := time_exp_uniform hb1 ht0.le
  obtain ⟨i2, e2⟩ := time_exp_uniform (show b2 < 1 by linarith) ht0.le
  obtain ⟨i3, e3⟩ := time_exp_uniform (show 1 / 2 + b2 < 1 by linarith) ht0.le
  have im := ((i1.const_mul (C1 * P1)).add (i2.const_mul (C1 * P2))).add (i3.const_mul (C1 * P2))
  have hle : ∫ s in (0 : ℝ)..t, exp (-1 * (t - s)) * ∫ y in Ω, o.ker U h F 1 t x s y
      ≤ ∫ s in (0 : ℝ)..t, (C1 * P1 * (exp (-1 * (t - s)) * (t - s) ^ (-b1))
        + C1 * P2 * (exp (-1 * (t - s)) * (t - s) ^ (-b2))
        + C1 * P2 * (exp (-1 * (t - s)) * (t - s) ^ (-(1 / 2 + b2)))) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht0.le
      (o.intervalIntegrable_ker H hB hh hF hU ht hx) im fun s hs => ?_
    have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hτ : 0 < t - s := sub_pos.2 hs.2
    have k := hk U h F 1 t s x hs.2 hx (H.cU o hs') (H.ch' o hs') (H.cF' o hs') (p s) (q s)
      (hc s hs).1 (hc s hs).2 (fun y hy => by rw [one_mul]; exact (hpq s hs y hy).1)
      (fun y hy => (hpq s hs y hy).2.1) (fun y hy => (hpq s hs y hy).2.2)
    obtain ⟨a1, a2⟩ := hav s hs x hx
    have hw := wA_nonneg (t - s)
    have ew : wA (t - s) = 1 + (t - s) ^ (-(1 / 2) : ℝ) := by rw [wA, one_div_sqrt hτ]
    have e4 : (t - s) ^ (-(1 / 2 + b2)) = (t - s) ^ (-(1 / 2) : ℝ) * (t - s) ^ (-b2) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    have h5 : ∫ y in Ω, o.ker U h F 1 t x s y ≤ C1 * (P1 * (t - s) ^ (-b1)
        + (1 + (t - s) ^ (-(1 / 2) : ℝ)) * (P2 * (t - s) ^ (-b2))) := by
      refine k.trans (mul_le_mul_of_nonneg_left (add_le_add a1 ?_) (by linarith))
      rw [← ew]; exact mul_le_mul_of_nonneg_left a2 hw
    refine (mul_le_mul_of_nonneg_left h5 (exp_pos _).le).trans (le_of_eq ?_)
    rw [e4]; ring
  rw [intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
    intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hle
  have hin : exp (-1 * t) * (∫ y in Ω, U 0 y * o.k0 t y x) ≤ C2 * M0 := by
    have h2 := (le_abs_self _).trans (hi (U 0) M0 (H.cU0 o (ht0.le.trans ht.2)) h0 x hx t ht0)
    have h3 : exp (-1 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h4 : 0 ≤ C2 * M0 := by positivity
    nlinarith [exp_pos (-1 * t)]
  rw [o.rep1 H hh hF ht hx]
  have q1 : 0 ≤ C1 * P1 := by positivity
  have q2 : 0 ≤ C1 * P2 := by positivity
  have r1 := mul_le_mul_of_nonneg_left e1 q1
  have r2 := mul_le_mul_of_nonneg_left e2 q2
  have r3 := mul_le_mul_of_nonneg_left e3 q2
  have r4 : 0 ≤ C1 * S * M0 := by positivity
  have r5 : 0 ≤ C2 * (P1 + P2) := by positivity
  have r6 : 0 ≤ C1 * P1 * (Gamma (1 - b2) + Gamma (1 - (1 / 2 + b2))) := by positivity
  have r7 : 0 ≤ C1 * P2 * Gamma (1 - b1) := by positivity
  have e9 : (C2 + C1 * S) * (M0 + P1 + P2) = C2 * M0 + C1 * S * M0 + C2 * (P1 + P2)
      + (C1 * P1 * Gamma (1 - b1) + C1 * P1 * (Gamma (1 - b2) + Gamma (1 - (1 / 2 + b2))))
      + (C1 * P2 * Gamma (1 - b1) + C1 * P2 * Gamma (1 - b2)
        + C1 * P2 * Gamma (1 - (1 / 2 + b2))) := by rw [hS]; ring
  rw [e9]
  linarith

/-- nonnegativity of the solutions of the system -/
private theorem sys_nonneg {κ T : ℝ} (hκ : 0 ≤ κ) {φ : ℝ → ℝ → ℝ} (hφ : ∀ a b, 0 ≤ φ a b)
    (hφ0 : ∀ a b, a < 0 → φ a b = 0) {u v w : ℝ → EE n → ℝ}
    {u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ} {u2 v2 w2 : ℝ → EE n → Bil n}
    (HU : o.Cls T u u1 u2 (fun t x => tr (u2 t x) + (dot (-(v1 t x)) (u1 t x)
        + (-tr (v2 t x) - 1) * u t x + (κ - φ (u t x) (w t x)))))
    (HV : o.Cls T v v1 v2 (fun t x => tr (v2 t x) + (φ (u t x) (w t x) - v t x)))
    (HW : o.Cls T w w1 w2 (fun t x => tr (w2 t x) + (v t x - w t x)))
    (hc : BdF Ω T (3 / 4) (fun t x => -tr (v2 t x) - 1)) (iu : ∀ x ∈ closure Ω, 0 ≤ u 0 x)
    (iv : ∀ x ∈ closure Ω, 0 ≤ v 0 x) (iw : ∀ x ∈ closure Ω, 0 ≤ w 0 x) {t : ℝ}
    (ht : t ∈ Ico 0 T) {x : EE n} (hx : x ∈ closure Ω) : 0 ≤ u t x ∧ 0 ≤ v t x ∧ 0 ≤ w t x := by
  obtain ⟨B, hB, hc⟩ := hc
  have d0 : ∀ p : EE n →L[ℝ] ℝ, dot (0 : EE n →L[ℝ] ℝ) p = 0 := fun p => by simp [dot]
  have pv : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 ≤ v t x := fun t ht x hx => by
    have H : o.Cls T v v1 v2 (fun t x => tr (v2 t x) + (dot ((fun _ _ => 0 : ℝ → EE n →
        EE n →L[ℝ] ℝ) t x) (v1 t x) + (fun _ _ => -1 : ℝ → EE n → ℝ) t x * v t x
        + φ (u t x) (w t x))) := by
      convert HV using 3
      rw [d0]; ring
    exact o.min_principle (B := 1) (θ := 0) zero_le_one le_rfl one_pos H (fun s hs y _ => by
      rw [neg_zero, Real.rpow_zero]; norm_num) (fun s _ y _ _ => hφ _ _) iv ht hx
  have pw : 0 ≤ w t x := by
    have H : o.Cls T w w1 w2 (fun t x => tr (w2 t x) + (dot ((fun _ _ => 0 : ℝ → EE n →
        EE n →L[ℝ] ℝ) t x) (w1 t x) + (fun _ _ => -1 : ℝ → EE n → ℝ) t x * w t x + v t x)) := by
      convert HW using 3
      rw [d0]; ring
    have cv : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, 0 ≤ v s y := fun s hs y hy => by
      rcases hs.2.lt_or_eq with h | h
      · exact pv s ⟨hs.1.le, h⟩ y hy
      · have c1 : ContinuousWithinAt (fun r => v r y) (Icc 0 T) s :=
          (HV.c0.comp (f := fun r => (r, y)) (by fun_prop) fun r hr => ⟨hr, hy⟩) s ⟨hs.1.le, hs.2⟩
        have c2 : Tendsto (fun r => v r y) (𝓝[<] s) (𝓝 (v s y)) :=
          c1.mono_left (nhdsWithin_le_of_mem (by
            filter_upwards [Ioo_mem_nhdsLT hs.1] with r hr using ⟨hr.1.le, hr.2.le.trans hs.2⟩))
        refine ge_of_tendsto c2 ?_
        filter_upwards [Ioo_mem_nhdsLT hs.1] with r hr
        exact pv r ⟨hr.1.le, hr.2.trans_le hs.2⟩ y hy
    exact o.min_principle (B := 1) (θ := 0) zero_le_one le_rfl one_pos H (fun s hs y _ => by
      rw [neg_zero, Real.rpow_zero]; norm_num) (fun s hs y hy _ => cv s hs y hy) iw ht hx
  refine ⟨?_, pv t ht x hx, pw⟩
  exact o.min_principle (b := fun t x => -(v1 t x)) (c := fun t x => -tr (v2 t x) - 1)
    (F := fun t x => κ - φ (u t x) (w t x)) hB (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1) HU
    (fun s hs y hy => hc s hs y hy) (fun s _ y _ hn => by rw [hφ0 _ _ hn, sub_zero]; exact hκ)
    iu ht hx

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

namespace Geo

variable (o : Geo Ω)

include o in
/-- a continuous function on the cylinder has a maximum -/
private lemma exists_max {T : ℝ} (hT : 0 < T) {f : ℝ → EE n → ℝ}
    (hf : ContinuousOn (fun p : ℝ × EE n => f p.1 p.2) (Icc 0 T ×ˢ closure Ω)) :
    ∃ t ∈ Icc 0 T, ∃ x ∈ closure Ω, ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, f s y ≤ f t x := by
  obtain ⟨z, hz⟩ := o.dom.ne
  obtain ⟨⟨t, x⟩, h1, h2⟩ := (isCompact_Icc.prod o.dom.isCompact_closure).exists_isMaxOn
    ⟨(0, z), ⟨⟨le_rfl, hT.le⟩, subset_closure hz⟩⟩ hf
  exact ⟨t, h1.1, x, h1.2, fun s hs y hy => h2 (show (s, y) ∈ _ from ⟨hs, hy⟩)⟩

/-- data of a nonnegative solution with controlled conversion rate -/
private structure Ctl (κ T Cf α : ℝ) (u0 v0 w0 : EE n → ℝ) (k u v w : ℝ → EE n → ℝ)
    (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ) (u2 v2 w2 : ℝ → EE n → Bil n) : Prop where
  S : o.Sys κ T u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2
  nn : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 ≤ u t x ∧ 0 ≤ v t x ∧ 0 ≤ w t x
  kb : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, 0 ≤ k t x ∧ k t x ≤ Cf * (1 + u t x) ^ α * w t x

/-- mass bounds -/
private lemma Ctl.mass {κ Cf α : ℝ} (hκ : 0 ≤ κ) {u0 v0 w0 : EE n → ℝ} : ∃ m : ℝ, 0 ≤ m ∧
    ∀ (T : ℝ) (k u v w : ℝ → EE n → ℝ) (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ)
      (u2 v2 w2 : ℝ → EE n → Bil n), o.Ctl κ T Cf α u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 →
      ∀ t ∈ Icc 0 T, ∫ y in Ω, (1 + u t y) ≤ m ∧ ∫ y in Ω, v t y ≤ m ∧ ∫ y in Ω, w t y ≤ m := by
  set V := ∫ _ in Ω, (1 : ℝ) with hV
  have hV0 : 0 ≤ V := integral_nonneg fun _ => zero_le_one
  set m1 := |∫ y in Ω, (u0 y + v0 y)| + κ * V with hm1
  have h1 : 0 ≤ m1 := by positivity
  set m2 := |∫ y in Ω, w0 y| + m1 with hm2
  have h2 : 0 ≤ m2 := by positivity
  refine ⟨V + m1 + m2, by positivity, fun T k u v w u1 v1 w1 u2 v2 w2 H t ht => ?_⟩
  have S := H.S
  have int : ∀ {f : ℝ → EE n → ℝ}, ContinuousOn (fun p : ℝ × EE n => f p.1 p.2)
      (Icc 0 T ×ˢ closure Ω) → ∀ s ∈ Icc 0 T, IntegrableOn (f s) Ω := fun hf s hs =>
    o.integrableOn_of_continuousOn (hf.comp (f := fun y => (s, y)) (by fun_prop)
      fun _ hy => ⟨hs, hy⟩)
  have iu := int S.su.c0
  have iv := int S.sv.c0
  have iw := int S.sw.c0
  have i1 : IntegrableOn (fun _ : EE n => (1 : ℝ)) Ω :=
    o.integrableOn_of_continuousOn continuousOn_const
  have hUV := S.su.add o S.sv
  have uv : ∀ t ∈ Icc 0 T, ∫ y in Ω, (u t y + v t y) ≤ m1 := fun t ht => by
    have h3 := hUV.mass_le o (a := κ * V) (by positivity) (fun s hs => by
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      have e : ∫ y in Ω, (κ - k s y - u s y + (k s y - v s y))
          = ∫ y in Ω, (κ * 1 - (u s y + v s y)) := by
        congr 1; ext y; ring
      have i3 : IntegrableOn (fun y => u s y + v s y) Ω := (iu s hs').add (iv s hs')
      rw [e, integral_sub (i1.const_mul κ) i3, integral_const_mul]) ht
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    have e0 : ∫ y in Ω, (u 0 y + v 0 y) = ∫ y in Ω, (u0 y + v0 y) :=
      setIntegral_congr_fun o.measurableSet fun y hy => by
        rw [S.iu y (subset_closure hy), S.iv y (subset_closure hy)]
    rw [e0] at h3
    exact h3
  have posi : ∀ {f : ℝ → EE n → ℝ} (s : ℝ), (∀ x ∈ closure Ω, 0 ≤ f s x) → 0 ≤ ∫ y in Ω, f s y :=
    fun s hf => setIntegral_nonneg o.measurableSet fun y hy => hf y (subset_closure hy)
  have uv' : ∀ t ∈ Icc 0 T, ∫ y in Ω, u t y ≤ m1 ∧ ∫ y in Ω, v t y ≤ m1 := fun t ht => by
    have ht' : t ∈ Icc 0 T := ht
    have h3 := uv t ht
    rw [integral_add (iu t ht') (iv t ht')] at h3
    have h4 := posi (f := u) t fun x hx => (H.nn t ht' x hx).1
    have h5 := posi (f := v) t fun x hx => (H.nn t ht' x hx).2.1
    exact ⟨by linarith, by linarith⟩
  have hw := S.sw.mass_le o h1 (fun s hs => by
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    rw [integral_sub (iv s hs') (iw s hs')]
    linarith [(uv' s ⟨hs.1.le, hs.2.le⟩).2]) ht
  have e0 : ∫ y in Ω, w 0 y = ∫ y in Ω, w0 y :=
    setIntegral_congr_fun o.measurableSet fun y hy => S.iw y (subset_closure hy)
  rw [e0] at hw
  have ht' : t ∈ Icc 0 T := ht
  obtain ⟨a1, a2⟩ := uv' t ht
  refine ⟨?_, by linarith, by linarith⟩
  rw [integral_add i1 (iu t ht')]; linarith

/-- the sup inequality on the closed time interval -/
private theorem sup_ineq0 (b1 b2 : ℝ) (hb1 : b1 < 1) (hb2 : b2 < 1 / 2) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (T : ℝ) (U : ℝ → EE n → ℝ) (U1 : ℝ → EE n → EE n →L[ℝ] ℝ) (U2 : ℝ → EE n → Bil n)
    (h : ℝ → EE n → EE n →L[ℝ] ℝ) (h1 : ℝ → EE n → Bil n) (F : ℝ → EE n → ℝ) (B M0 : ℝ),
    o.Sol T U U1 U2 h h1 F → (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B) →
    (∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y| ≤ B) → (∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, |U s y| ≤ B) →
    (∀ y ∈ closure Ω, |U 0 y| ≤ M0) → ∀ (p q : ℝ → EE n → ℝ) (P1 P2 : ℝ),
    0 ≤ P1 → 0 ≤ P2 →
    (∀ s ∈ Ioo 0 T, ContinuousOn (p s) (closure Ω) ∧ ContinuousOn (q s) (closure Ω)) →
    (∀ s ∈ Ioo 0 T, ∀ y ∈ Ω, F s y + U s y ≤ p s y ∧ 0 ≤ p s y ∧ ‖h s y‖ + |U s y| ≤ q s y) →
    (∀ s ∈ Ioo 0 T, ∀ τ, 0 < τ → ∀ x ∈ Ω, ∫ y in Ω, p s y * G (18 * τ) (y - x) ≤ P1 * τ ^ (-b1) ∧
      ∫ y in Ω, q s y * G (18 * τ) (y - x) ≤ P2 * τ ^ (-b2)) →
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, U t x ≤ C * (M0 + P1 + P2) := by
  obtain ⟨C, hC, k⟩ := o.sup_ineq b1 b2 hb1 hb2
  refine ⟨C + 1, by linarith, fun T U U1 U2 h h1 F B M0 H hh hF hU h0 p q P1 P2 hP1 hP2 hc hpq hav
    t ht x hx => ?_⟩
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans (h0 x hx)
  have hS : 0 ≤ M0 + P1 + P2 := by positivity
  rcases ht.1.eq_or_lt with h2 | h2
  · rw [← h2]
    have := (le_abs_self _).trans (h0 x hx)
    linarith [mul_nonneg hC hS]
  · have sub : ∀ s ∈ Ioo 0 t, s ∈ Ioo 0 T := fun s hs => ⟨hs.1, hs.2.trans_le ht.2⟩
    have := k T U U1 U2 h h1 F B M0 H hh hF hU h0 t ⟨h2, ht.2⟩ p q P1 P2 hP1 hP2
      (fun s hs => hc s (sub s hs)) (fun s hs => hpq s (sub s hs))
      (fun s hs x hx => hav s (sub s hs) _ (sub_pos.2 hs.2) x hx) x hx
    linarith

/-- gradient of the infected cells, uniform in time -/
private lemma grad_v (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1 / 2) {κ Cf α Lg : ℝ} {u0 v0 w0 : EE n → ℝ}
    (cv : ContinuousOn v0 (closure Ω)) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖) :
    ∃ C P : ℝ, 0 ≤ C ∧ 0 ≤ P ∧ ∀ (T : ℝ) (k u v w : ℝ → EE n → ℝ)
      (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ) (u2 v2 w2 : ℝ → EE n → Bil n) (K Q : ℝ),
      o.Ctl κ T Cf α u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 →
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |k t x| ≤ K) →
      (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |v t x| ≤ Q) →
      (∀ s ∈ Ioc 0 T, ∀ σ, 0 < σ → σ ≤ 18 → ∀ x ∈ closure Ω, GA σ (ex Ω k s) x ≤ Q * σ ^ (-a)) →
      ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖v1 t x‖ ≤ C * Q + P := by
  obtain ⟨M, hM⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn cv
  obtain ⟨-, -, ⟨P, hP, hP'⟩, -⟩ := o.lip_data (T := 1) (β := 0) le_rfl zero_le_one
    (o.bdd_ind cv hM) hM hLg hL
  simp only [neg_zero, Real.rpow_zero, mul_one] at hP'
  obtain ⟨C, hC, g⟩ := o.grad_global a ha ha1
  refine ⟨C, P, hC, hP, fun T k u v w u1 v1 w1 u2 v2 w2 K Q H hk hv hG t ht x hx => ?_⟩
  have e0 : Ω.indicator (v 0) = Ω.indicator v0 := by
    ext y
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, indicator_of_mem hy, H.S.iv y (subset_closure hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
  exact g T v v1 v2 k K Q P H.S.sv H.S.ck hk H.S.kH hP (fun s hs y hy => by
    rw [e0]; exact hP' s hs y hy) t ht (fun s hs => hv s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => hG s ⟨hs.1, hs.2.trans ht.2⟩) x hx

/-- some bound, which may depend on the solution -/
private lemma Ctl.some_bound {κ T Cf α Lg : ℝ} (hCf : 0 ≤ Cf) (hα : 0 ≤ α) (_hT : 0 < T)
    {u0 v0 w0 : EE n → ℝ} (cv : ContinuousOn v0 (closure Ω)) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖)
    {k u v w : ℝ → EE n → ℝ} {u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ} {u2 v2 w2 : ℝ → EE n → Bil n}
    (H : o.Ctl κ T Cf α u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2) : ∃ B : ℝ, 0 ≤ B ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, |u t x| ≤ B ∧ |v t x| ≤ B ∧ |w t x| ≤ B) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |k t x| ≤ B) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖-(u t x • v1 t x)‖ ≤ B) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |κ - k t x - u t x| ≤ B) ∧
      (∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |k t x - v t x| ≤ B) ∧
      ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |v t x - w t x| ≤ B := by
  obtain ⟨Bu, hBu, bu⟩ := H.S.su.bound
  obtain ⟨Bv, hBv, bv⟩ := H.S.sv.bound
  obtain ⟨Bw, hBw, bw⟩ := H.S.sw.bound
  set K := Cf * (1 + Bu) ^ α * Bw with hK
  have hK0 : 0 ≤ K := by positivity
  have I : ∀ {t}, t ∈ Ioc 0 T → t ∈ Icc 0 T := fun ht => ⟨ht.1.le, ht.2⟩
  have bk : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, |k t x| ≤ K := fun t ht x hx => by
    obtain ⟨h1, h2⟩ := H.kb t ht x hx
    obtain ⟨n1, -, n3⟩ := H.nn t (I ht) x hx
    rw [abs_of_nonneg h1]
    refine h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
      (by linarith [(abs_le.1 (bu t (I ht) x hx)).2]) hα) hCf) ((abs_le.1 (bw t (I ht) x hx)).2)
      n3 (by positivity))
  obtain ⟨C, P, hC, hP, g⟩ := o.grad_v 0 le_rfl (by norm_num) (κ := κ) (Cf := Cf) (α := α)
    (u0 := u0) (w0 := w0) cv hLg hL
  have b1 := g T k u v w u1 v1 w1 u2 v2 w2 K (K + Bv) H bk (fun t ht x hx => by
    linarith [bv t ht x hx]) (fun s hs σ hσ _ x _ => by
      rw [neg_zero, Real.rpow_zero, mul_one]
      exact (GA_le hσ (o.bdd_ind (slice_t (S := Ioc 0 T) H.S.ck hs) (bk s hs)) x).trans
        (by linarith))
  set D := C * (K + Bv) + P with hD
  have hD0 : 0 ≤ D := by positivity
  have hBD : 0 ≤ Bu * D := by positivity
  have hκ := abs_nonneg κ
  refine ⟨Bu + Bv + Bw + K + Bu * D + |κ|, by positivity, fun t ht x hx => ⟨?_, ?_, ?_⟩,
    fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht x hx => ?_,
    fun t ht x hx => ?_⟩
  · linarith [bu t ht x hx]
  · linarith [bv t ht x hx]
  · linarith [bw t ht x hx]
  · linarith [bk t ht x hx]
  · rw [norm_neg, norm_smul, Real.norm_eq_abs]
    have := mul_le_mul (bu t (I ht) x hx) (b1 t ht x hx) (norm_nonneg _) hBu
    linarith
  · have h1 := abs_sub (κ - k t x) (u t x)
    have h2 := abs_sub κ (k t x)
    linarith [bu t (I ht) x hx, bk t ht x hx]
  · linarith [abs_sub (k t x) (v t x), bv t (I ht) x hx, bk t ht x hx]
  · linarith [abs_sub (v t x) (w t x), bv t (I ht) x hx, bw t (I ht) x hx]

/-- first stage: a uniform bound of the virus particles -/
private theorem bound_w (hn : 1 ≤ n) {κ Cf α Lg : ℝ} (hκ : 0 ≤ κ) (hCf : 0 ≤ Cf) (hα0 : 0 < α)
    (hα : α < 2 / (n : ℝ)) {u0 v0 w0 : EE n → ℝ} (cv : ContinuousOn v0 (closure Ω))
    (cw : ContinuousOn w0 (closure Ω)) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (T : ℝ) (k u v w : ℝ → EE n → ℝ) (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ)
      (u2 v2 w2 : ℝ → EE n → Bil n), 0 < T →
      o.Ctl κ T Cf α u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 →
      ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, w t x ≤ R := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hnα : (n : ℝ) * α < 2 := by rwa [lt_div_iff₀ hN0, mul_comm] at hα
  obtain ⟨z, hz⟩ := o.dom.ne
  obtain ⟨Mv, hMv⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn cv
  obtain ⟨Mw, hMw⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn cw
  have Mv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv z (subset_closure hz))
  have Mw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw z (subset_closure hz))
  obtain ⟨m, hm, mass⟩ := Ctl.mass o (Cf := Cf) (α := α) hκ (u0 := u0) (v0 := v0) (w0 := w0)
  set θ := 1 / (2 * (n : ℝ)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have hθ4 : (n : ℝ) * θ / 2 = 1 / 4 := by rw [hθ]; field_simp; norm_num
  have m1 : 0 ≤ m + 1 := by linarith
  -- averages of a function with bounded mass
  have av : ∀ (p : EE n → ℝ) (X : ℝ), ContinuousOn p (closure Ω) → (∀ y ∈ Ω, 0 ≤ p y) →
      (∀ y ∈ Ω, p y ≤ X) → 0 ≤ X → ∫ y in Ω, p y ≤ m → ∀ τ, 0 < τ → ∀ x : EE n,
      ∫ y in Ω, p y * G (18 * τ) (y - x) ≤ (X + 1) ^ (1 - θ) * (m + 1) * τ ^ (-(1 / 4) : ℝ) := by
    intro p X cp hp hX hX0 hmp τ hτ x
    have := o.avg_interp (β := 1) (X := X + 1) cp hp (fun y hy => (hX y hy).trans (by linarith))
      (by linarith) hmp hθ0 hθ1 hθ1 hτ x
    rw [hθ4] at this
    simpa only [Real.rpow_one] using this
  obtain ⟨C2, hC2, k2⟩ := o.sup_ineq0 (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  have hC20 : 0 ≤ C2 := by linarith
  have iv0 : ∀ {T : ℝ} {k u v w : ℝ → EE n → ℝ} {u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ}
      {u2 v2 w2 : ℝ → EE n → Bil n}, o.Ctl κ T Cf α u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 →
      (∀ y ∈ closure Ω, |v 0 y| ≤ Mv) ∧ ∀ y ∈ closure Ω, |w 0 y| ≤ Mw := fun H =>
    ⟨fun y hy => by rw [H.S.iv y hy]; exact hMv y hy, fun y hy => by
      rw [H.S.iw y hy]; exact hMw y hy⟩
  rcases le_or_gt α 1 with hα1 | hα1
  · -- saturated case
    obtain ⟨C1, hC1, k1⟩ := o.sup_ineq0 ((n : ℝ) * α / 2) (1 / 4) (by linarith) (by norm_num)
    have hC10 : 0 ≤ C1 := by linarith
    set a := C1 * Mv + C2 * Mw + C1 * (Cf * (m + 1)) * (C2 * Mw) + 1 with ha
    set b := (C1 + C2 + C1 * (Cf * (m + 1)) * C2) * (2 * (m + 1)) with hb
    have hb0 : 0 ≤ b := by positivity
    have ha0 : 0 ≤ a := by positivity
    refine ⟨max (2 * a) ((2 * b) ^ (1 / (1 - (1 - θ)))), by positivity,
      fun T k u v w u1 v1 w1 u2 v2 w2 hT H t ht x hx => ?_⟩
    obtain ⟨B, hB, bb, bk, bh, bFu, bFv, bFw⟩ := H.some_bound o hCf hα0.le hT cv hLg hL
    obtain ⟨sv, hsv, yv, hyv, maxv⟩ := o.exists_max hT H.S.sv.c0
    obtain ⟨sw, hsw, yw, hyw, maxw⟩ := o.exists_max hT H.S.sw.c0
    set V := v sv yv with hV
    set W := w sw yw with hW
    have hV0 : 0 ≤ V := (H.nn sv hsv yv hyv).2.1
    have hW0 : 0 ≤ W := (H.nn sw hsw yw hyw).2.2
    have I : ∀ {s}, s ∈ Ioo 0 T → s ∈ Icc 0 T := fun hs => ⟨hs.1.le, hs.2.le⟩
    have I' : ∀ {s}, s ∈ Ioo 0 T → s ∈ Ioc 0 T := fun hs => ⟨hs.1, hs.2.le⟩
    have I2 : ∀ {s}, s ∈ Ioo 0 T → s ∈ Icc 0 T := fun hs => ⟨hs.1.le, hs.2.le⟩
    have cs : ∀ {f : ℝ → EE n → ℝ}, ContinuousOn (fun p : ℝ × EE n => f p.1 p.2)
        (Icc 0 T ×ˢ closure Ω) → ∀ s ∈ Ioo 0 T, ContinuousOn (f s) (closure Ω) := fun hf s hs =>
      slice_t (S := Icc 0 T) hf (I hs)
    have avv := fun s (hs : s ∈ Ioo 0 T) => av (v s) V (cs H.S.sv.c0 s hs)
      (fun y hy => (H.nn s (I hs) y (subset_closure hy)).2.1)
      (fun y hy => maxv s (I hs) y (subset_closure hy)) hV0
      (mass T _ _ _ _ _ _ _ _ _ _ H s (I2 hs)).2.1
    have avw := fun s (hs : s ∈ Ioo 0 T) => av (w s) W (cs H.S.sw.c0 s hs)
      (fun y hy => (H.nn s (I hs) y (subset_closure hy)).2.2)
      (fun y hy => maxw s (I hs) y (subset_closure hy)) hW0
      (mass T _ _ _ _ _ _ _ _ _ _ H s (I2 hs)).2.2
    set Z := max V W + 1 with hZ
    have hZ1 : 1 ≤ Z := by linarith [hV0.trans (le_max_left V W)]
    have hs0 : 0 ≤ 1 - θ := by linarith
    have zV : (V + 1) ^ (1 - θ) ≤ Z ^ (1 - θ) :=
      Real.rpow_le_rpow (by linarith) (by linarith [le_max_left V W]) hs0
    have zW : (W + 1) ^ (1 - θ) ≤ Z ^ (1 - θ) :=
      Real.rpow_le_rpow (by linarith) (by linarith [le_max_right V W]) hs0
    have hZs : 0 ≤ Z ^ (1 - θ) := Real.rpow_nonneg (by linarith) _
    have hW1 : W ≤ C2 * (Mw + (V + 1) ^ (1 - θ) * (m + 1) + (W + 1) ^ (1 - θ) * (m + 1)) := by
      refine k2 T w w1 w2 _ _ _ B Mw H.S.sw (fun s _ y _ => by rw [norm_zero]; exact hB) bFw
        (fun s hs y hy => (bb s hs y hy).2.2) (iv0 H).2 v w _ _ (by positivity) (by positivity)
        (fun s hs => ⟨cs H.S.sv.c0 s hs, cs H.S.sw.c0 s hs⟩) (fun s hs y hy => ⟨by linarith,
          (H.nn s (I hs) y (subset_closure hy)).2.1, by
          rw [norm_zero, zero_add, abs_of_nonneg (H.nn s (I hs) y (subset_closure hy)).2.2]⟩)
        (fun s hs τ hτ x _ => ⟨avv s hs τ hτ x, avw s hs τ hτ x⟩) sw hsw yw hyw
    have hV1 : V ≤ C1 * (Mv + Cf * W * (m + 1) + (V + 1) ^ (1 - θ) * (m + 1)) := by
      refine k1 T v v1 v2 _ _ _ B Mv H.S.sv (fun s _ y _ => by rw [norm_zero]; exact hB) bFv
        (fun s hs y hy => (bb s hs y hy).2.1) (iv0 H).1 (fun s y => Cf * W * (1 + u s y) ^ α) v _ _
        (by positivity) (by positivity)
        (fun s hs => ⟨continuousOn_const.mul
          ((continuousOn_const.add (cs H.S.su.c0 s hs)).rpow_const
          fun _ _ => Or.inr hα0.le), cs H.S.sv.c0 s hs⟩) (fun s hs y hy => ?_)
        (fun s hs τ hτ x _ => ⟨?_, avv s hs τ hτ x⟩) sv hsv yv hyv
      · have hy' := subset_closure hy
        obtain ⟨n1, n2, n3⟩ := H.nn s (I hs) y hy'
        have h1 := (H.kb s (I' hs) y hy').2
        have h2 := maxw s (I hs) y hy'
        have h3 : 0 ≤ Cf * (1 + u s y) ^ α := by positivity
        refine ⟨?_, by positivity, by rw [norm_zero, zero_add, abs_of_nonneg n2]⟩
        rw [sub_add_cancel]
        refine h1.trans ((mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq ?_))
        ring
      · have h1 := o.avg_pow (p := fun y => 1 + u s y) (m := m) (θ := α)
          (continuousOn_const.add (cs H.S.su.c0 s hs))
          (fun y hy => by linarith [(H.nn s (I hs) y (subset_closure hy)).1])
          (mass T _ _ _ _ _ _ _ _ _ _ H s (I2 hs)).1 hα0 hα1 hτ x
        have h2 : ∫ y in Ω, Cf * W * (1 + u s y) ^ α * G (18 * τ) (y - x)
            = Cf * W * ∫ y in Ω, (1 + u s y) ^ α * G (18 * τ) (y - x) := by
          rw [← integral_const_mul]; congr 1; ext y; ring
        rw [h2, mul_assoc (Cf * W)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hW2 : W ≤ C2 * Mw + C2 * (2 * (m + 1)) * Z ^ (1 - θ) := by
      refine hW1.trans ?_
      have q1 := mul_le_mul_of_nonneg_right zV m1
      have q2 := mul_le_mul_of_nonneg_right zW m1
      calc _ ≤ C2 * (Mw + Z ^ (1 - θ) * (m + 1) + Z ^ (1 - θ) * (m + 1)) := by gcongr
        _ = _ := by ring
    have hc : 0 ≤ C1 * (Cf * (m + 1)) := by positivity
    have hV2 : V ≤ C1 * Mv + C1 * (Cf * (m + 1)) * (C2 * Mw + C2 * (2 * (m + 1)) * Z ^ (1 - θ))
        + C1 * (2 * (m + 1)) * Z ^ (1 - θ) := by
      have q1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right zV m1) hC10
      have q2 := mul_le_mul_of_nonneg_left hW2 hc
      have q3 : 0 ≤ C1 * (m + 1) * Z ^ (1 - θ) := by positivity
      linarith
    have hZ2 : Z ≤ a + b * Z ^ (1 - θ) := by
      have p1 : 0 ≤ C1 * (Cf * (m + 1)) * (C2 * Mw) := by positivity
      have p2 : 0 ≤ C1 * (Cf * (m + 1)) * C2 * (2 * (m + 1)) * Z ^ (1 - θ) := by positivity
      have p3 : 0 ≤ C1 * (2 * (m + 1)) * Z ^ (1 - θ) := by positivity
      have p4 : 0 ≤ C2 * (2 * (m + 1)) * Z ^ (1 - θ) := by positivity
      have p5 : 0 ≤ C1 * Mv := by positivity
      have p6 : 0 ≤ C2 * Mw := by positivity
      have e : a + b * Z ^ (1 - θ) = C1 * Mv + C2 * Mw + C1 * (Cf * (m + 1)) * (C2 * Mw) + 1
          + (C1 * (2 * (m + 1)) * Z ^ (1 - θ) + C2 * (2 * (m + 1)) * Z ^ (1 - θ)
          + C1 * (Cf * (m + 1)) * C2 * (2 * (m + 1)) * Z ^ (1 - θ)) := by rw [ha, hb]; ring
      rw [e, hZ]
      have : max V W ≤ C1 * Mv + C2 * Mw + C1 * (Cf * (m + 1)) * (C2 * Mw)
          + (C1 * (2 * (m + 1)) * Z ^ (1 - θ) + C2 * (2 * (m + 1)) * Z ^ (1 - θ)
          + C1 * (Cf * (m + 1)) * C2 * (2 * (m + 1)) * Z ^ (1 - θ)) :=
        max_le (by linarith) (by linarith)
      linarith
    have := le_of_sublinear (by linarith) hb0 (by linarith) hZ2
    exact (maxw t ht x hx).trans (by linarith [le_max_right V W])
  · -- one dimension
    have hn1 : (n : ℝ) = 1 := by
      have h1 : (n : ℝ) < 2 := by nlinarith
      have h2 : n < 2 := by exact_mod_cast h1
      have h3 : n = 1 := by omega
      rw [h3, Nat.cast_one]
    obtain ⟨C1, hC1, k1⟩ := o.sup_ineq0 (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    have hC10 : 0 ≤ C1 := by linarith
    refine ⟨max (2 * (C1 * (Mw + (m + 1)) + 1)) ((2 * (C1 * (m + 1))) ^ (1 / (1 - (1 - θ)))),
      by positivity, fun T k u v w u1 v1 w1 u2 v2 w2 hT H t ht x hx => ?_⟩
    obtain ⟨B, hB, bb, bk, bh, bFu, bFv, bFw⟩ := H.some_bound o hCf hα0.le hT cv hLg hL
    obtain ⟨sw, hsw, yw, hyw, maxw⟩ := o.exists_max hT H.S.sw.c0
    set W := w sw yw with hW
    have hW0 : 0 ≤ W := (H.nn sw hsw yw hyw).2.2
    have I : ∀ {s}, s ∈ Ioo 0 T → s ∈ Icc 0 T := fun hs => ⟨hs.1.le, hs.2.le⟩
    have I2 : ∀ {s}, s ∈ Ioo 0 T → s ∈ Icc 0 T := fun hs => ⟨hs.1.le, hs.2.le⟩
    have cs : ∀ {f : ℝ → EE n → ℝ}, ContinuousOn (fun p : ℝ × EE n => f p.1 p.2)
        (Icc 0 T ×ˢ closure Ω) → ∀ s ∈ Ioo 0 T, ContinuousOn (f s) (closure Ω) := fun hf s hs =>
      slice_t (S := Icc 0 T) hf (I hs)
    have hW1 : W ≤ C1 * (Mw + (m + 1) + (W + 1) ^ (1 - θ) * (m + 1)) := by
      refine k1 T w w1 w2 _ _ _ B Mw H.S.sw (fun s _ y _ => by rw [norm_zero]; exact hB) bFw
        (fun s hs y hy => (bb s hs y hy).2.2) (iv0 H).2 v w _ _ m1 (by positivity)
        (fun s hs => ⟨cs H.S.sv.c0 s hs, cs H.S.sw.c0 s hs⟩) (fun s hs y hy => ⟨by linarith,
          (H.nn s (I hs) y (subset_closure hy)).2.1, by
          rw [norm_zero, zero_add, abs_of_nonneg (H.nn s (I hs) y (subset_closure hy)).2.2]⟩)
        (fun s hs τ hτ x _ => ⟨?_, ?_⟩) sw hsw yw hyw
      · have h1 := o.avg_pow (p := v s) (m := m) (θ := 1) (cs H.S.sv.c0 s hs)
          (fun y hy => (H.nn s (I hs) y (subset_closure hy)).2.1)
          (mass T _ _ _ _ _ _ _ _ _ _ H s (I2 hs)).2.1 one_pos le_rfl hτ x
        rw [hn1, mul_one] at h1
        simpa only [Real.rpow_one] using h1
      · exact av (w s) W (cs H.S.sw.c0 s hs)
          (fun y hy => (H.nn s (I hs) y (subset_closure hy)).2.2)
          (fun y hy => maxw s (I hs) y (subset_closure hy)) hW0
          (mass T _ _ _ _ _ _ _ _ _ _ H s (I2 hs)).2.2 τ hτ x
    have hZ2 : W + 1 ≤ (C1 * (Mw + (m + 1)) + 1) + C1 * (m + 1) * (W + 1) ^ (1 - θ) := by linarith
    have := le_of_sublinear (by linarith) (by positivity) (by linarith) hZ2
    exact (maxw t ht x hx).trans (by linarith)

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

namespace Geo

variable (o : Geo Ω)

include o in
private lemma GA_ex_le {k : EE n → ℝ} {p : EE n → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (ck : ContinuousOn k (closure Ω))
    (cp : ContinuousOn p (closure Ω)) (hk : ∀ y ∈ Ω, 0 ≤ k y ∧ k y ≤ p y) (x : EE n) :
    GA τ (Ω.indicator k) x ≤ ∫ y in Ω, p y * G τ (y - x) := by
  have e : (fun y => |Ω.indicator k y| * G τ (x - y)) = Ω.indicator fun y => k y * G τ (y - x) := by
    ext y
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy, indicator_of_mem hy, abs_of_nonneg (hk y hy).1, G_sub_comm]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, abs_zero, zero_mul]
  rw [GA, e, integral_indicator o.measurableSet]
  exact setIntegral_mono_on (o.integrableOn_of_continuousOn (ck.mul (contOn_G hτ x _)))
    (o.integrableOn_of_continuousOn (cp.mul (contOn_G hτ x _))) o.measurableSet fun y hy =>
      mul_le_mul_of_nonneg_right (hk y hy).2 (G_nonneg hτ _)

/-- **a priori bound**, independent of the length of the time interval -/
private theorem apriori (hn : 1 ≤ n) {κ Cf α Lg : ℝ} (hκ : 0 ≤ κ) (hCf : 0 ≤ Cf)
    (hα1 : 1 / (n : ℝ) < α)
    (hα : α < 2 / (n : ℝ)) {u0 v0 w0 : EE n → ℝ}
    (cu : ContinuousOn u0 (closure Ω)) (cv : ContinuousOn v0 (closure Ω))
    (cw : ContinuousOn w0 (closure Ω)) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (T : ℝ) (k u v w : ℝ → EE n → ℝ) (u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ)
      (u2 v2 w2 : ℝ → EE n → Bil n), 0 < T →
      o.Ctl κ T Cf α u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 →
      (∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x ≤ R ∧ v t x ≤ R ∧ w t x ≤ R) ∧
      ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖v1 t x‖ ≤ R := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  have hα0 : 0 < α := lt_trans (by positivity) hα1
  have hnα : (n : ℝ) * α < 2 := by rwa [lt_div_iff₀ hN0, mul_comm] at hα
  have hnα1 : 1 < (n : ℝ) * α := by rwa [div_lt_iff₀ hN0, mul_comm] at hα1
  have h1n : (n : ℝ) * (1 / n) = 1 := by field_simp
  obtain ⟨z, hz⟩ := o.dom.ne
  obtain ⟨Mu, hMu⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn cu
  obtain ⟨Mv, hMv⟩ := o.dom.isCompact_closure.exists_bound_of_continuousOn cv
  have Mu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu z (subset_closure hz))
  have Mv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv z (subset_closure hz))
  obtain ⟨m, hm, mass⟩ := Ctl.mass o (Cf := Cf) (α := α) hκ (u0 := u0) (v0 := v0) (w0 := w0)
  obtain ⟨W, hW, bw⟩ := o.bound_w hn hκ hCf hα0 hα (u0 := u0) cv cw hLg hL
  have hhalf : α / 2 < 1 / (n : ℝ) := by rw [lt_div_iff₀ hN0]; linarith
  -- the interpolation exponent
  set θ := (α / 2 + 1 / n) / 2 with hθ
  have hθ2 : α / 2 < θ := by rw [hθ]; linarith
  have hθn : (n : ℝ) * θ < 1 := by rw [hθ]; nlinarith
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ ≤ 1 := by nlinarith
  have hθα : θ ≤ α := by
    have : 1 / (n : ℝ) < α := hα1
    rw [hθ]; linarith
  set a := (n : ℝ) * θ / 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 / 2 := by rw [ha]; linarith
  set σ := α - θ with hσ
  have hσ0 : 0 < σ := by
    rw [hσ, hθ]; linarith
  obtain ⟨Cv, hCv, kv⟩ := o.sup_ineq0 a a (by linarith) ha1
  obtain ⟨Cu, hCu, ku⟩ := o.sup_ineq0 0 a (by norm_num) ha1
  obtain ⟨Cg, P, hCg, hP, kg⟩ := o.grad_v a ha0 ha1 (κ := κ) (Cf := Cf) (α := α)
    (u0 := u0) (w0 := w0) cv hLg hL
  have hCv0 : 0 ≤ Cv := by linarith
  have hCu0 : 0 ≤ Cu := by linarith
  have m1 : 0 ≤ m + 1 := by linarith
  -- constants
  set D1 := Cf * W * (m + 1) with hD1
  have hD10 : 0 ≤ D1 := by positivity
  set c1 := (2 * (Cv * (m + 1))) ^ (1 / (1 - (1 - θ))) with hc1
  have hc10 : 0 ≤ c1 := by positivity
  set A1 := 2 * (Cv * (Mv + D1) + 1) + c1 with hA1
  have hA10 : 0 ≤ A1 := by positivity
  set A2 := A1 + D1 * 18 ^ a with hA2
  have hA20 : 0 ≤ A2 := by positivity
  set A3 := Cg * A2 + P with hA3
  have hA30 : 0 ≤ A3 := by positivity
  set b := Cu * ((A3 + 1) * (m + 1)) with hb
  have hb0 : 0 ≤ b := by positivity
  set X0 := max (2 * (1 + Cu * (Mu + κ))) ((2 * b) ^ (1 / (1 - (σ + (1 - θ))))) with hX0
  have hX00 : 0 ≤ X0 := by positivity
  have hX0s : 0 ≤ X0 ^ σ := by positivity
  refine ⟨X0 + W + A1 * X0 ^ σ + A3 * X0 ^ σ, by positivity,
    fun T k u v w u1 v1 w1 u2 v2 w2 hT H => ?_⟩
  obtain ⟨B, hB, bb, bk, bh, bFu, bFv, bFw⟩ := H.some_bound o hCf hα0.le hT cv hLg hL
  obtain ⟨sv, hsv, yv, hyv, maxv⟩ := o.exists_max hT H.S.sv.c0
  obtain ⟨su, hsu, yu, hyu, maxu⟩ := o.exists_max hT H.S.su.c0
  set V := v sv yv with hV
  set X := 1 + u su yu with hX
  have hV0 : 0 ≤ V := (H.nn sv hsv yv hyv).2.1
  have hX1 : 1 ≤ X := by linarith [(H.nn su hsu yu hyu).1]
  have hXp : 0 < X := by linarith
  have hXσ : 1 ≤ X ^ σ := Real.one_le_rpow hX1 hσ0.le
  have I : ∀ {s}, s ∈ Ioo 0 T → s ∈ Icc 0 T := fun hs => ⟨hs.1.le, hs.2.le⟩
  have I' : ∀ {s}, s ∈ Ioo 0 T → s ∈ Ioc 0 T := fun hs => ⟨hs.1, hs.2.le⟩
  have J : ∀ {s}, s ∈ Ioc 0 T → s ∈ Icc 0 T := fun hs => ⟨hs.1.le, hs.2⟩
  have cs : ∀ {f : ℝ → EE n → ℝ}, ContinuousOn (fun p : ℝ × EE n => f p.1 p.2)
      (Icc 0 T ×ˢ closure Ω) → ∀ s ∈ Icc 0 T, ContinuousOn (f s) (closure Ω) := fun hf s hs =>
    slice_t (S := Icc 0 T) hf hs
  have cu1 : ∀ s ∈ Icc 0 T, ContinuousOn (fun y => 1 + u s y) (closure Ω) := fun s hs =>
    continuousOn_const.add (cs H.S.su.c0 s hs)
  have nu1 : ∀ s ∈ Icc 0 T, ∀ y ∈ Ω, 0 ≤ 1 + u s y ∧ 1 + u s y ≤ X := fun s hs y hy =>
    ⟨by linarith [(H.nn s hs y (subset_closure hy)).1], by
      linarith [maxu s hs y (subset_closure hy)]⟩
  have avk : ∀ s ∈ Ioc 0 T, ∀ τ, 0 < τ → ∀ x : EE n,
      ∫ y in Ω, Cf * W * (1 + u s y) ^ α * G (18 * τ) (y - x) ≤ D1 * X ^ σ * τ ^ (-a) := by
    intro s hs τ hτ x
    have h1 := o.avg_interp (β := α) (X := X) (cu1 s (J hs)) (fun y hy => (nu1 s (J hs) y hy).1)
      (fun y hy => (nu1 s (J hs) y hy).2) hXp (mass T _ _ _ _ _ _ _ _ _ _ H s (J hs)).1 hθ0 hθ1
      hθα hτ x
    have h2 : ∫ y in Ω, Cf * W * (1 + u s y) ^ α * G (18 * τ) (y - x)
        = Cf * W * ∫ y in Ω, (1 + u s y) ^ α * G (18 * τ) (y - x) := by
      rw [← integral_const_mul]; congr 1; ext y; ring
    rw [h2]
    calc _ ≤ Cf * W * (X ^ σ * (m + 1) * τ ^ (-a)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [hD1]; ring
  have kle : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, 0 ≤ k s y ∧ k s y ≤ Cf * W * (1 + u s y) ^ α := by
    intro s hs y hy
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    obtain ⟨n1, n2, n3⟩ := H.nn s hs' y hy
    obtain ⟨h1, h2⟩ := H.kb s hs y hy
    have h3 : 0 ≤ Cf * (1 + u s y) ^ α := by positivity
    exact ⟨h1, h2.trans ((mul_le_mul_of_nonneg_left (bw T _ _ _ _ _ _ _ _ _ _ hT H s hs' y hy)
      h3).trans (le_of_eq (by ring)))⟩
  -- infected cells
  have hV1 : V ≤ Cv * (Mv + D1 * X ^ σ + (V + 1) ^ (1 - θ) * (m + 1)) := by
    refine kv T v v1 v2 _ _ _ B Mv H.S.sv (fun s _ y _ => by rw [norm_zero]; exact hB) bFv
      (fun s hs y hy => (bb s hs y hy).2.1) (fun y hy => by rw [H.S.iv y hy]; exact hMv y hy)
      (fun s y => Cf * W * (1 + u s y) ^ α) v _ _ (by positivity) (by positivity)
      (fun s hs => ⟨continuousOn_const.mul ((cu1 s (I hs)).rpow_const fun _ _ => Or.inr hα0.le),
        cs H.S.sv.c0 s (I hs)⟩) (fun s hs y hy => ?_)
      (fun s hs τ hτ x _ => ⟨avk s (I' hs) τ hτ x, ?_⟩) sv hsv yv hyv
    · have hy' := subset_closure hy
      obtain ⟨h1, h2⟩ := kle s (I' hs) y hy'
      exact ⟨by rw [sub_add_cancel]; exact h2, h1.trans h2, by
        rw [norm_zero, zero_add, abs_of_nonneg (H.nn s (I hs) y hy').2.1]⟩
    · have h1 := o.avg_interp (β := 1) (X := V + 1) (cs H.S.sv.c0 s (I hs))
        (fun y hy => (H.nn s (I hs) y (subset_closure hy)).2.1)
        (fun y hy => (maxv s (I hs) y (subset_closure hy)).trans (by linarith)) (by linarith)
        (mass T _ _ _ _ _ _ _ _ _ _ H s (I hs)).2.1 hθ0 hθ1 hθ1 hτ x
      simpa only [Real.rpow_one] using h1
  have hV2 : V ≤ A1 * X ^ σ := by
    have h1 : V + 1 ≤ (Cv * (Mv + D1 * X ^ σ) + 1) + Cv * (m + 1) * (V + 1) ^ (1 - θ) := by linarith
    have h2 := le_of_sublinear (by linarith) (by positivity) (by linarith) h1
    have h3 : 0 ≤ 2 * (Cv * (Mv + D1 * X ^ σ) + 1) := by positivity
    have h4 : V ≤ 2 * (Cv * (Mv + D1 * X ^ σ) + 1) + c1 := by
      have := h2.trans (max_le_add_of_nonneg h3 hc10)
      linarith
    have h5 : 0 ≤ Cv * Mv := by positivity
    have h6 := le_mul_of_one_le_right h5 hXσ
    have h7 := le_mul_of_one_le_right hc10 hXσ
    rw [hA1]; linarith
  -- gradient of the infected cells
  have hD : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, ‖v1 t x‖ ≤ A3 * X ^ σ := by
    intro t ht x hx
    have h1 := kg T k u v w u1 v1 w1 u2 v2 w2 B (A2 * X ^ σ) H bk (fun s hs y hy => by
      rw [abs_of_nonneg (H.nn s hs y hy).2.1]
      have h2 := maxv s hs y hy
      have h3 : 0 ≤ D1 * 18 ^ a * X ^ σ := by positivity
      rw [hA2]; linarith) (fun s hs τ hτ _ y hy => ?_) t ht x hx
    · have h2 := le_mul_of_one_le_right hP hXσ
      rw [hA3]; linarith
    · have hs' := J hs
      have hτ' : 0 < τ / 18 := by positivity
      have h1 := o.GA_ex_le (k := k s) (p := fun y => Cf * W * (1 + u s y) ^ α) hτ
        (slice_t (S := Ioc 0 T) H.S.ck hs)
        (continuousOn_const.mul ((cu1 s hs').rpow_const fun _ _ => Or.inr hα0.le))
        (fun y hy => kle s hs y (subset_closure hy)) y
      have h2 := avk s hs (τ / 18) hτ' y
      rw [mul_div_cancel₀ τ (by norm_num : (18 : ℝ) ≠ 0)] at h2
      have h3 : (τ / 18) ^ (-a) = 18 ^ a * τ ^ (-a) := by
        rw [Real.div_rpow hτ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 18) a]
        field_simp
      rw [h3] at h2
      refine (h1.trans h2).trans ?_
      have h4 : 0 ≤ τ ^ (-a) := Real.rpow_nonneg hτ.le _
      have h5 : 0 ≤ A1 * X ^ σ * τ ^ (-a) := by positivity
      rw [hA2]; linarith
  -- uninfected cells
  have hU1 : u su yu ≤ Cu * (Mu + κ + (A3 + 1) * X ^ σ * (X ^ (1 - θ) * (m + 1))) := by
    refine ku T u u1 u2 _ _ _ B Mu H.S.su bh bFu
      (fun s hs y hy => (bb s hs y hy).1) (fun y hy => by rw [H.S.iu y hy]; exact hMu y hy)
      (fun _ _ => κ) (fun s y => (A3 + 1) * X ^ σ * (1 + u s y)) _ _ hκ (by positivity)
      (fun s hs => ⟨continuousOn_const, continuousOn_const.mul (cu1 s (I hs))⟩)
      (fun s hs y hy => ?_) (fun s hs τ hτ x _ => ⟨?_, ?_⟩) su hsu yu hyu
    · have hy' := subset_closure hy
      have n1 := (H.nn s (I hs) y hy').1
      refine ⟨by linarith [(kle s (I' hs) y hy').1], hκ, ?_⟩
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg n1]
      have h1 := mul_le_mul_of_nonneg_left (hD s (I' hs) y hy') n1
      have h2 : 0 ≤ A3 * X ^ σ := by positivity
      have h3 := mul_le_mul_of_nonneg_right hXσ (show 0 ≤ 1 + u s y by linarith)
      linarith
    · rw [integral_const_mul, neg_zero, Real.rpow_zero]
      exact mul_le_mul_of_nonneg_left (setInt_G_le (by positivity) x) hκ
    · have h1 := o.avg_interp (β := 1) (X := X) (cu1 s (I hs)) (fun y hy => (nu1 s (I hs) y hy).1)
        (fun y hy => (nu1 s (I hs) y hy).2) hXp (mass T _ _ _ _ _ _ _ _ _ _ H s (I hs)).1 hθ0 hθ1
        hθ1 hτ x
      simp only [Real.rpow_one] at h1
      have h2 : ∫ y in Ω, (A3 + 1) * X ^ σ * (1 + u s y) * G (18 * τ) (y - x)
          = (A3 + 1) * X ^ σ * ∫ y in Ω, (1 + u s y) * G (18 * τ) (y - x) := by
        rw [← integral_const_mul]; congr 1; ext y; ring
      rw [h2, mul_assoc _ (X ^ (1 - θ) * (m + 1))]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hXX : X ≤ X0 := by
    refine le_of_sublinear hXp.le hb0 (by rw [hσ]; linarith) ?_
    rw [Real.rpow_add hXp, hb]
    linarith
  have hXσ0 : X ^ σ ≤ X0 ^ σ := Real.rpow_le_rpow hXp.le hXX hσ0.le
  have e1 := mul_le_mul_of_nonneg_left hXσ0 hA10
  have e3 := mul_le_mul_of_nonneg_left hXσ0 hA30
  have p1 : 0 ≤ A1 * X0 ^ σ := by positivity
  have p3 : 0 ≤ A3 * X0 ^ σ := by positivity
  refine ⟨fun t ht x hx => ⟨?_, ?_, ?_⟩, fun t ht x hx => ?_⟩
  · linarith [maxu t ht x hx]
  · linarith [maxv t ht x hx]
  · linarith [bw T _ _ _ _ _ _ _ _ _ _ hT H t ht x hx]
  · linarith [hD t ht x hx]

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- clamping to `[0, M]` -/
private noncomputable def cl (M x : ℝ) : ℝ := max 0 (min x M)

private lemma cl_nonneg (M x : ℝ) : 0 ≤ cl M x := le_max_left _ _

private lemma cl_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : cl M x ≤ M := max_le hM (min_le_right _ _)

private lemma cl_eq {M x : ℝ} (h0 : 0 ≤ x) (h : x ≤ M) : cl M x = x := by
  rw [cl, min_eq_left h, max_eq_right h0]

private lemma cl_le_self {M x : ℝ} (h0 : 0 ≤ x) : cl M x ≤ x := max_le h0 (min_le_left _ _)

private lemma cl_neg {M x : ℝ} (h : x < 0) : cl M x = 0 :=
  max_eq_left ((min_le_left _ _).trans h.le)

private lemma cl_lip (M x y : ℝ) : |cl M x - cl M y| ≤ |x - y| :=
  (abs_max_sub_max_le_abs _ _ _).trans' (by rw [cl, cl, max_comm 0, max_comm 0]) |>.trans
    (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp))

/-- a `C¹` function on `[0, ∞)` is bounded and Lipschitz on `[0, M]` -/
private lemma exists_lip_f {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) (M : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    (∀ x ∈ Icc 0 M, |f x| ≤ L) ∧ ∀ x ∈ Icc 0 M, ∀ y ∈ Icc 0 M, |f x - f y| ≤ L * |x - y| := by
  have hd : ContinuousOn (derivWithin f (Ici 0)) (Ici 0) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have sub : Icc 0 M ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨L1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hd.mono sub)
  obtain ⟨L2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn.mono sub)
  refine ⟨max (max L1 L2) 0, le_max_right _ _, fun x hx => (h2 x hx).trans
    ((le_max_right _ _).trans (le_max_left _ _)), fun x hx y hy => ?_⟩
  have h3 := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := derivWithin f (Ici 0)) (C := max (max L1 L2) 0) (fun z hz =>
      ((hf.differentiableOn one_ne_zero z (sub hz)).hasDerivWithinAt).mono sub)
    (fun z hz => (h1 z hz).trans ((le_max_left _ _).trans (le_max_left _ _))) hy hx
  simpa only [Real.norm_eq_abs] using h3

/-- the truncated conversion rate -/
private noncomputable def phi (f : ℝ → ℝ) (M a b : ℝ) : ℝ := f (cl M a) * cl M b

private lemma exists_phi {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) {M : ℝ} (hM : 0 ≤ M) : ∃ K L :
    ℝ,
    0 ≤ K ∧ 0 ≤ L ∧ (∀ a b, |phi f M a b| ≤ K) ∧
    ∀ a b a' b', |phi f M a b - phi f M a' b'| ≤ L * (|a - a'| + |b - b'|) := by
  obtain ⟨L, hL, h1, h2⟩ := exists_lip_f hf M
  have I : ∀ x, cl M x ∈ Icc 0 M := fun x => ⟨cl_nonneg M x, cl_le hM x⟩
  refine ⟨L * M, L * M + L, by positivity, by positivity, fun a b => ?_, fun a b a' b' => ?_⟩
  · rw [phi, abs_mul, abs_of_nonneg (cl_nonneg M b)]
    exact mul_le_mul (h1 _ (I a)) (cl_le hM b) (cl_nonneg M b) hL
  · have e : phi f M a b - phi f M a' b' = (f (cl M a) - f (cl M a')) * cl M b
        + f (cl M a') * (cl M b - cl M b') := by rw [phi, phi]; ring
    rw [e]
    have q1 : |(f (cl M a) - f (cl M a')) * cl M b| ≤ L * |a - a'| * M := by
      rw [abs_mul, abs_of_nonneg (cl_nonneg M b)]
      exact mul_le_mul ((h2 _ (I a) _ (I a')).trans (mul_le_mul_of_nonneg_left (cl_lip M a a') hL))
        (cl_le hM b) (cl_nonneg M b) (by positivity)
    have q2 : |f (cl M a') * (cl M b - cl M b')| ≤ L * |b - b'| := by
      rw [abs_mul]
      exact mul_le_mul (h1 _ (I a')) (cl_lip M b b') (abs_nonneg _) hL
    refine (abs_add_le _ _).trans ((add_le_add q1 q2).trans ?_)
    have q3 : 0 ≤ L * M * |b - b'| := by positivity
    have q4 : 0 ≤ L * |a - a'| := by positivity
    linarith

/-- growth bound of the truncated conversion rate -/
private lemma phi_growth {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf0 : ∀ s ∈ Ici (0 : ℝ), 0 ≤ f s)
    {Kf α β : ℝ} (hKf : 0 < Kf) (hg : ∀ s : ℝ, 1 ≤ s → f s ≤ Kf * s ^ α) (hβ : 0 ≤ β)
    (hαβ : α ≤ β) : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ M a b : ℝ, 0 ≤ a → 0 ≤ b →
      0 ≤ phi f M a b ∧ phi f M a b ≤ Cf * (1 + a) ^ β * b := by
  obtain ⟨L, hL, h1, -⟩ := exists_lip_f hf 1
  refine ⟨L + Kf, by positivity, fun M a b ha hb => ?_⟩
  have c0 := cl_nonneg M a
  have f0 := hf0 _ c0
  refine ⟨mul_nonneg f0 (cl_nonneg M b), ?_⟩
  have p1 : 1 ≤ (1 + a) ^ β := Real.one_le_rpow (by linarith) hβ
  have h2 : f (cl M a) ≤ (L + Kf) * (1 + a) ^ β := by
    rcases le_total (cl M a) 1 with h | h
    · have h3 := (le_abs_self _).trans (h1 _ ⟨c0, h⟩)
      nlinarith
    · have h3 : (cl M a) ^ α ≤ (1 + a) ^ β :=
        (Real.rpow_le_rpow_of_exponent_le h hαβ).trans
          (Real.rpow_le_rpow c0 (by linarith [cl_le_self (M := M) ha]) hβ)
      have h4 := (hg _ h).trans (mul_le_mul_of_nonneg_left h3 hKf.le)
      nlinarith
  exact mul_le_mul h2 (cl_le_self hb) (cl_nonneg M b) (by positivity)

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

/-- spatial derivative within the closed domain -/
private noncomputable def dw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set (EE n))
    (U : ℝ → EE n → F) (t : ℝ) (x : EE n) : EE n →L[ℝ] F := fderivWithin ℝ (U t) (closure Ω) x

private lemma HolF.monoT {F : Type*} [NormedAddCommGroup F] {T T' γ β : ℝ} {ψ : ℝ → EE n → F}
    (hT : T' ≤ T) (h : HolF Ω T γ β ψ) : HolF Ω T' γ β ψ := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, fun s hs => h s (Ioc_subset_Ioc_right hT hs)⟩

namespace Geo

variable (o : Geo Ω)

include o in
private lemma dw_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : ℝ → EE n → F}
    {U1 : ℝ → EE n → EE n →L[ℝ] F} {t : ℝ} {x : EE n} (hx : x ∈ closure Ω)
    (e : ∀ y ∈ closure Ω, V t y = U t y)
    (d : HasFDerivWithinAt (U t) (U1 t x) (closure Ω) x) : dw Ω V t x = U1 t x :=
  (d.congr e (e x hx)).fderivWithin (o.uniqueDiffOn x hx)

section congr

variable {T T' : ℝ} {U V : ℝ → EE n → ℝ} {U1 V1 : ℝ → EE n → EE n →L[ℝ] ℝ}
  {U2 V2 : ℝ → EE n → Bil n} {h h' : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 h1' : ℝ → EE n → Bil n}
  {F F' R R' : ℝ → EE n → ℝ}

private lemma Cls.monoT (hT : T' ≤ T) (H : o.Cls T U U1 U2 R) : o.Cls T' U U1 U2 R where
  c0 := H.c0.mono (prod_mono (Icc_subset_Icc_right hT) subset_rfl)
  c1 := H.c1.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  c2 := H.c2.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  cR := H.cR.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  d1 := fun t ht => H.d1 t (Ioc_subset_Ioc_right hT ht)
  d2 := fun t ht => H.d2 t (Ioc_subset_Ioc_right hT ht)
  dt := fun t ht => H.dt t (Ioo_subset_Ioo_right hT ht)
  bU := fun t ht => H.bU t (Ioc_subset_Ioc_right hT ht)

private lemma Sol.monoT (hT : T' ≤ T) (H : o.Sol T U U1 U2 h h1 F) : o.Sol T' U U1 U2 h h1 F where
  c0 := H.c0.mono (prod_mono (Icc_subset_Icc_right hT) subset_rfl)
  c1 := H.c1.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  c2 := H.c2.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  ch := H.ch.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  ch1 := H.ch1.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  cF := H.cF.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  d1 := fun t ht => H.d1 t (Ioc_subset_Ioc_right hT ht)
  d2 := fun t ht => H.d2 t (Ioc_subset_Ioc_right hT ht)
  dh := fun t ht => H.dh t (Ioc_subset_Ioc_right hT ht)
  eq := fun t ht => H.eq t (Ioo_subset_Ioo_right hT ht)
  bU := fun t ht => H.bU t (Ioc_subset_Ioc_right hT ht)
  bh := fun t ht => H.bh t (Ioc_subset_Ioc_right hT ht)

private lemma cont_congr {F : Type*} [TopologicalSpace F] {S : Set ℝ} {ψ φ : ℝ → EE n → F}
    (h : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (S ×ˢ closure Ω))
    (e : ∀ t ∈ S, ∀ x ∈ closure Ω, φ t x = ψ t x) :
    ContinuousOn (fun p : ℝ × EE n => φ p.1 p.2) (S ×ˢ closure Ω) :=
  h.congr fun p hp => e p.1 hp.1 p.2 hp.2

private lemma deriv_congr {d : ℝ} (e0 : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, V t x = U t x) {t : ℝ}
    (ht : t ∈ Ioo 0 T) {x : EE n} (hx : x ∈ closure Ω) (D : HasDerivAt (fun s => U s x) d t) :
    HasDerivAt (fun s => V s x) d t :=
  D.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using e0 s ⟨hs.1.le, hs.2.le⟩ x hx)

private lemma Cls.congr (H : o.Cls T U U1 U2 R) (e0 : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, V t x = U t x)
    (e1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, V1 t x = U1 t x)
    (e2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, V2 t x = U2 t x)
    (eR : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, R' t x = R t x) : o.Cls T V V1 V2 R' where
  c0 := cont_congr H.c0 e0
  c1 := cont_congr H.c1 e1
  c2 := cont_congr H.c2 e2
  cR := cont_congr H.cR eR
  d1 := fun t ht x hx => by
    rw [e1 t ht x hx]
    exact (H.d1 t ht x hx).congr (e0 t ⟨ht.1.le, ht.2⟩) (e0 t ⟨ht.1.le, ht.2⟩ x hx)
  d2 := fun t ht x hx => by
    rw [e2 t ht x hx]
    exact (H.d2 t ht x hx).congr (e1 t ht) (e1 t ht x hx)
  dt := fun t ht x hx => by
    rw [eR t ⟨ht.1, ht.2.le⟩ x hx]
    exact deriv_congr e0 ht hx (H.dt t ht x hx)
  bU := fun t ht x hx => by
    rw [e1 t ht x (frontier_subset_closure hx)]
    exact H.bU t ht x hx

private lemma Sol.congr (H : o.Sol T U U1 U2 h h1 F)
    (e0 : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, V t x = U t x)
    (e1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, V1 t x = U1 t x)
    (e2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, V2 t x = U2 t x)
    (eh : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, h' t x = h t x)
    (eh1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, h1' t x = h1 t x)
    (eF : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, F' t x = F t x) : o.Sol T V V1 V2 h' h1' F' where
  c0 := cont_congr H.c0 e0
  c1 := cont_congr H.c1 e1
  c2 := cont_congr H.c2 e2
  ch := cont_congr H.ch eh
  ch1 := cont_congr H.ch1 eh1
  cF := cont_congr H.cF eF
  d1 := fun t ht x hx => by
    rw [e1 t ht x hx]
    exact (H.d1 t ht x hx).congr (e0 t ⟨ht.1.le, ht.2⟩) (e0 t ⟨ht.1.le, ht.2⟩ x hx)
  d2 := fun t ht x hx => by
    rw [e2 t ht x hx]
    exact (H.d2 t ht x hx).congr (e1 t ht) (e1 t ht x hx)
  dh := fun t ht x hx => by
    rw [eh1 t ht x hx]
    exact (H.dh t ht x hx).congr (eh t ht) (eh t ht x hx)
  eq := fun t ht x hx => by
    have h1 : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
    have h2 := subset_closure hx
    rw [e2 t h1 x h2, eh1 t h1 x h2, eF t h1 x h2]
    exact deriv_congr e0 ht h2 (H.eq t ht x hx)
  bU := fun t ht x hx => by
    rw [e1 t ht x (frontier_subset_closure hx)]
    exact H.bU t ht x hx
  bh := fun t ht x hx => by
    rw [eh t ht x (frontier_subset_closure hx)]
    exact H.bh t ht x hx

end congr

section sys

variable {κ T T' : ℝ} {u0 v0 w0 : EE n → ℝ} {k u v w k' u' v' w' : ℝ → EE n → ℝ}
  {u1 v1 w1 u1' v1' w1' : ℝ → EE n → EE n →L[ℝ] ℝ} {u2 v2 w2 u2' v2' w2' : ℝ → EE n → Bil n}

private lemma Sys.monoT (hT : T' ≤ T) (S : o.Sys κ T u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2) :
    o.Sys κ T' u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2 where
  su := Sol.monoT o hT S.su
  sv := Sol.monoT o hT S.sv
  sw := Sol.monoT o hT S.sw
  ck := S.ck.mono (prod_mono (Ioc_subset_Ioc_right hT) subset_rfl)
  kH := S.kH.monoT hT
  iu := S.iu
  iv := S.iv
  iw := S.iw

private lemma Sys.congr (hT : 0 ≤ T) (S : o.Sys κ T u0 v0 w0 k u v w u1 v1 w1 u2 v2 w2)
    (e0 : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u' t x = u t x ∧ v' t x = v t x ∧ w' t x = w t x)
    (e1 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, u1' t x = u1 t x ∧ v1' t x = v1 t x ∧ w1' t x = w1 t x)
    (e2 : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, u2' t x = u2 t x ∧ v2' t x = v2 t x ∧ w2' t x = w2 t x)
    (ek : ∀ t ∈ Ioc 0 T, ∀ x ∈ closure Ω, k' t x = k t x) :
    o.Sys κ T u0 v0 w0 k' u' v' w' u1' v1' w1' u2' v2' w2' := by
  have i : ∀ t ∈ Ioc 0 T, t ∈ Icc 0 T := fun t ht => ⟨ht.1.le, ht.2⟩
  have z : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨Sol.congr o S.su (fun t ht x hx => (e0 t ht x hx).1) (fun t ht x hx => (e1 t ht x hx).1)
    (fun t ht x hx => (e2 t ht x hx).1) (fun t ht x hx => ?_) (fun t ht x hx => ?_)
    (fun t ht x hx => ?_), Sol.congr o S.sv (fun t ht x hx => (e0 t ht x hx).2.1)
    (fun t ht x hx => (e1 t ht x hx).2.1) (fun t ht x hx => (e2 t ht x hx).2.1)
    (fun t ht x hx => rfl) (fun t ht x hx => rfl) (fun t ht x hx => ?_),
    Sol.congr o S.sw (fun t ht x hx => (e0 t ht x hx).2.2)
    (fun t ht x hx => (e1 t ht x hx).2.2) (fun t ht x hx => (e2 t ht x hx).2.2)
    (fun t ht x hx => rfl) (fun t ht x hx => rfl) (fun t ht x hx => ?_),
    cont_congr S.ck ek, S.kH.congr ek, fun x hx => ((e0 0 z x hx).1).trans (S.iu x hx),
    fun x hx => ((e0 0 z x hx).2.1).trans (S.iv x hx),
    fun x hx => ((e0 0 z x hx).2.2).trans (S.iw x hx)⟩
  · rw [(e0 t (i t ht) x hx).1, (e1 t ht x hx).2.1]
  · rw [(e0 t (i t ht) x hx).1, (e1 t ht x hx).2.1, (e1 t ht x hx).1, (e2 t ht x hx).2.1]
  · rw [(e0 t (i t ht) x hx).1, ek t ht x hx]
  · rw [(e0 t (i t ht) x hx).2.1, ek t ht x hx]
  · rw [(e0 t (i t ht) x hx).2.1, (e0 t (i t ht) x hx).2.2]

end sys

/-- a bounded global solution, with all spatial derivatives taken within the closed domain -/
private structure Glob (f : ℝ → ℝ) (κ R : ℝ) (u0 v0 w0 : EE n → ℝ) (u v w : ℝ → EE n → ℝ) :
    Prop where
  S : ∀ T, 0 < T → o.Sys κ T u0 v0 w0 (fun s y => f (u s y) * w s y) u v w (dw Ω u) (dw Ω v)
    (dw Ω w) (dw Ω (dw Ω u)) (dw Ω (dw Ω v)) (dw Ω (dw Ω w))
  cu : ∀ T, 0 < T → o.Cls T u (dw Ω u) (dw Ω (dw Ω u)) (fun t x => tr (dw Ω (dw Ω u) t x)
    + (dot (-(dw Ω v t x)) (dw Ω u t x) + (-tr (dw Ω (dw Ω v) t x) - 1) * u t x
      + (κ - f (u t x) * w t x)))
  cv : ∀ T, 0 < T → o.Cls T v (dw Ω v) (dw Ω (dw Ω v)) (fun t x => tr (dw Ω (dw Ω v) t x)
    + (f (u t x) * w t x - v t x))
  cw : ∀ T, 0 < T → o.Cls T w (dw Ω w) (dw Ω (dw Ω w)) (fun t x => tr (dw Ω (dw Ω w) t x)
    + (v t x - w t x))
  bd : ∀ t, 0 ≤ t → ∀ x ∈ closure Ω, (0 ≤ u t x ∧ u t x ≤ R) ∧ (0 ≤ v t x ∧ v t x ≤ R) ∧
    (0 ≤ w t x ∧ w t x ≤ R)
  bg : ∀ t, 0 < t → ∀ x ∈ closure Ω, ‖dw Ω v t x‖ ≤ R

/-- **global existence and boundedness** -/
private theorem exists_glob (hn : 1 ≤ n) {f : ℝ → ℝ} {κ α Kf Lg : ℝ} (hκ : 0 ≤ κ)
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : ∀ s ∈ Ici (0 : ℝ), 0 ≤ f s) (hfz : f 0 = 0)
    (hKf : 0 < Kf) (hg : ∀ s : ℝ, 1 ≤ s → f s ≤ Kf * s ^ α) (hα : α < 2 / (n : ℝ))
    {u0 v0 w0 : EE n → ℝ} (cu : ContinuousOn u0 (closure Ω)) (cv : ContinuousOn v0 (closure Ω))
    (cw : ContinuousOn w0 (closure Ω)) (pu : ∀ x ∈ closure Ω, 0 ≤ u0 x)
    (pv : ∀ x ∈ closure Ω, 0 ≤ v0 x) (pw : ∀ x ∈ closure Ω, 0 ≤ w0 x) (hLg : 0 ≤ Lg)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖) :
    ∃ (R : ℝ) (u v w : ℝ → EE n → ℝ), 0 ≤ R ∧ o.Glob f κ R u0 v0 w0 u v w := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have a1 : 1 / (n : ℝ) < max α (3 / 2 / n) :=
    lt_max_of_lt_right (div_lt_div_of_pos_right (by norm_num) hn')
  have a2 : max α (3 / 2 / n) < 2 / (n : ℝ) :=
    max_lt hα (div_lt_div_of_pos_right (by norm_num) hn')
  have a0 : 0 ≤ max α (3 / 2 / n) := le_max_of_le_right (by positivity)
  obtain ⟨Cf, hCf, hφ⟩ := phi_growth hf hf0 hKf hg a0 (le_max_left _ _)
  obtain ⟨R, hR, ap⟩ := o.apriori hn hκ hCf a1 a2 cu cv cw hLg hL
  obtain ⟨K, L, hK, hL0, pK, pL⟩ := exists_phi hf hR
  have ex := fun N : ℕ => o.exists_nonlin (κ := κ) (T := (N : ℝ) + 2) (by positivity) hK hL0
    cu cv cw hLg hL pK pL
  choose u v w u1 v1 w1 u2 v2 w2 S Cu Cv Cw Bc using ex
  have φ0 : ∀ a b, 0 ≤ phi f R a b := fun a b =>
    mul_nonneg (hf0 _ (cl_nonneg R a)) (cl_nonneg R b)
  have le1 : ∀ N : ℕ, (N : ℝ) + 1 ≤ N + 2 := fun N => by linarith
  have nn : ∀ N : ℕ, ∀ t ∈ Icc 0 ((N : ℝ) + 1), ∀ x ∈ closure Ω,
      0 ≤ u N t x ∧ 0 ≤ v N t x ∧ 0 ≤ w N t x := fun N t ht x hx =>
    o.sys_nonneg hκ φ0 (fun a b ha => by rw [phi, cl_neg ha, hfz, zero_mul]) (Cu N) (Cv N) (Cw N)
      (Bc N) (fun x hx => by rw [(S N).iu x hx]; exact pu x hx)
      (fun x hx => by rw [(S N).iv x hx]; exact pv x hx)
      (fun x hx => by rw [(S N).iw x hx]; exact pw x hx) ⟨ht.1, by linarith [ht.2]⟩ hx
  have bnd := fun N : ℕ => ap ((N : ℝ) + 1) _ _ _ _ _ _ _ _ _ _ (by positivity)
    ⟨Sys.monoT o (le1 N) (S N), nn N, fun t ht x hx => by
      obtain ⟨h1, -, h3⟩ := nn N t ⟨ht.1.le, ht.2⟩ x hx
      exact hφ R _ _ h1 h3⟩
  have uni : ∀ N N' : ℕ, N ≤ N' → ∀ t ∈ Icc 0 ((N : ℝ) + 1), ∀ x ∈ closure Ω,
      u N t x = u N' t x ∧ v N t x = v N' t x ∧ w N t x = w N' t x := by
    intro N N' hN t ht x hx
    have hN' : (N : ℝ) ≤ N' := by exact_mod_cast hN
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      exact ⟨((S N).iu x hx).trans ((S N').iu x hx).symm,
        ((S N).iv x hx).trans ((S N').iv x hx).symm,
        ((S N).iw x hx).trans ((S N').iw x hx).symm⟩
    · refine o.sys_unique (K := K + K) (B := R) hL0 hR pL (Sys.monoT o (le1 N) (S N))
        (Sys.monoT o (T := (N' : ℝ) + 2) (by linarith) (S N')) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => rfl) (fun s hs y hy => (abs_sub _ _).trans (add_le_add (pK _ _) (pK _ _)))
        (fun s hs y hy => ?_) (fun s hs y hy => (bnd N).2 s hs y hy) ⟨h0, ht.2⟩ hx
      have hs' : s ∈ Icc 0 ((N' : ℝ) + 1) := ⟨hs.1.le, by linarith [hs.2]⟩
      rw [abs_of_nonneg (nn N' s hs' y hy).1]
      exact ((bnd N').1 s hs' y hy).1
  have uni' : ∀ N N' : ℕ, ∀ t, 0 ≤ t → t ≤ (N : ℝ) + 1 → t ≤ (N' : ℝ) + 1 → ∀ x ∈ closure Ω,
      u N t x = u N' t x ∧ v N t x = v N' t x ∧ w N t x = w N' t x := by
    intro N N' t h0 h1 h2 x hx
    rcases le_total N N' with h | h
    · exact uni N N' h t ⟨h0, h1⟩ x hx
    · obtain ⟨p1, p2, p3⟩ := uni N' N h t ⟨h0, h2⟩ x hx
      exact ⟨p1.symm, p2.symm, p3.symm⟩
  have ce : ∀ t : ℝ, t ≤ (⌈t⌉₊ : ℝ) + 1 := fun t => (Nat.le_ceil t).trans (by linarith)
  have pe : ∀ N : ℕ, ∀ t ∈ Icc 0 ((N : ℝ) + 1), ∀ x ∈ closure Ω,
      phi f R (u N t x) (w N t x) = f (u N t x) * w N t x := fun N t ht x hx => by
    obtain ⟨h1, -, h3⟩ := nn N t ht x hx
    obtain ⟨h4, -, h6⟩ := (bnd N).1 t ht x hx
    rw [phi, cl_eq h1 h4, cl_eq h3 h6]
  have e0 : ∀ N : ℕ, ∀ t ∈ Icc 0 ((N : ℝ) + 1), ∀ x ∈ closure Ω,
      (fun t x => u ⌈t⌉₊ t x) t x = u N t x ∧ (fun t x => v ⌈t⌉₊ t x) t x = v N t x ∧
      (fun t x => w ⌈t⌉₊ t x) t x = w N t x := fun N t ht x hx =>
    uni' _ _ t ht.1 (ce t) ht.2 x hx
  generalize (fun (t : ℝ) (x : EE n) => u ⌈t⌉₊ t x) = U at e0
  generalize (fun (t : ℝ) (x : EE n) => v ⌈t⌉₊ t x) = V at e0
  generalize (fun (t : ℝ) (x : EE n) => w ⌈t⌉₊ t x) = W at e0
  have i1 : ∀ N : ℕ, ∀ t ∈ Ioc 0 ((N : ℝ) + 1), t ∈ Ioc 0 ((N : ℝ) + 2) := fun N t ht =>
    ⟨ht.1, ht.2.trans (le1 N)⟩
  have i2 : ∀ N : ℕ, ∀ t ∈ Ioc 0 ((N : ℝ) + 1), t ∈ Icc 0 ((N : ℝ) + 1) := fun N t ht =>
    ⟨ht.1.le, ht.2⟩
  have e1 : ∀ N : ℕ, ∀ t ∈ Ioc 0 ((N : ℝ) + 1), ∀ x ∈ closure Ω,
      dw Ω U t x = u1 N t x ∧ dw Ω V t x = v1 N t x ∧ dw Ω W t x = w1 N t x :=
    fun N t ht x hx => ⟨o.dw_eq hx (fun y hy => (e0 N t (i2 N t ht) y hy).1)
      ((Cu N).d1 t (i1 N t ht) x hx), o.dw_eq hx (fun y hy => (e0 N t (i2 N t ht) y hy).2.1)
      ((Cv N).d1 t (i1 N t ht) x hx), o.dw_eq hx (fun y hy => (e0 N t (i2 N t ht) y hy).2.2)
      ((Cw N).d1 t (i1 N t ht) x hx)⟩
  have e2 : ∀ N : ℕ, ∀ t ∈ Ioc 0 ((N : ℝ) + 1), ∀ x ∈ closure Ω,
      dw Ω (dw Ω U) t x = u2 N t x ∧ dw Ω (dw Ω V) t x = v2 N t x ∧
      dw Ω (dw Ω W) t x = w2 N t x :=
    fun N t ht x hx => ⟨o.dw_eq hx (fun y hy => (e1 N t ht y hy).1)
      ((Cu N).d2 t (i1 N t ht) x hx), o.dw_eq hx (fun y hy => (e1 N t ht y hy).2.1)
      ((Cv N).d2 t (i1 N t ht) x hx), o.dw_eq hx (fun y hy => (e1 N t ht y hy).2.2)
      ((Cw N).d2 t (i1 N t ht) x hx)⟩
  have ek : ∀ N : ℕ, ∀ t ∈ Ioc 0 ((N : ℝ) + 1), ∀ x ∈ closure Ω,
      f (U t x) * W t x = phi f R (u N t x) (w N t x) := fun N t ht x hx => by
    rw [(e0 N t (i2 N t ht) x hx).1, (e0 N t (i2 N t ht) x hx).2.2, pe N t (i2 N t ht) x hx]
  refine ⟨R, U, V, W, hR, fun T hT => ?_, fun T hT => ?_, fun T hT => ?_, fun T hT => ?_,
    fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · exact Sys.monoT o (ce T) (Sys.congr o (by positivity) (Sys.monoT o (le1 _) (S ⌈T⌉₊)) (e0 _)
      (e1 _) (e2 _) (ek _))
  · refine Cls.monoT o (ce T) (Cls.congr o (Cls.monoT o (le1 _) (Cu ⌈T⌉₊))
      (fun t ht x hx => (e0 _ t ht x hx).1) (fun t ht x hx => (e1 _ t ht x hx).1)
      (fun t ht x hx => (e2 _ t ht x hx).1) (fun t ht x hx => ?_))
    rw [ek _ t ht x hx, (e2 _ t ht x hx).1, (e1 _ t ht x hx).1, (e1 _ t ht x hx).2.1,
      (e2 _ t ht x hx).2.1, (e0 _ t (i2 _ t ht) x hx).1]
  · refine Cls.monoT o (ce T) (Cls.congr o (Cls.monoT o (le1 _) (Cv ⌈T⌉₊))
      (fun t ht x hx => (e0 _ t ht x hx).2.1) (fun t ht x hx => (e1 _ t ht x hx).2.1)
      (fun t ht x hx => (e2 _ t ht x hx).2.1) (fun t ht x hx => ?_))
    rw [ek _ t ht x hx, (e2 _ t ht x hx).2.1, (e0 _ t (i2 _ t ht) x hx).2.1]
  · refine Cls.monoT o (ce T) (Cls.congr o (Cls.monoT o (le1 _) (Cw ⌈T⌉₊))
      (fun t ht x hx => (e0 _ t ht x hx).2.2) (fun t ht x hx => (e1 _ t ht x hx).2.2)
      (fun t ht x hx => (e2 _ t ht x hx).2.2) (fun t ht x hx => ?_))
    rw [(e2 _ t ht x hx).2.2, (e0 _ t (i2 _ t ht) x hx).2.1, (e0 _ t (i2 _ t ht) x hx).2.2]
  · have ht' : t ∈ Icc 0 ((⌈t⌉₊ : ℝ) + 1) := ⟨ht, ce t⟩
    obtain ⟨h1, h2, h3⟩ := e0 _ t ht' x hx
    obtain ⟨p1, p2, p3⟩ := nn _ t ht' x hx
    obtain ⟨q1, q2, q3⟩ := (bnd _).1 t ht' x hx
    rw [h1, h2, h3]
    exact ⟨⟨p1, q1⟩, ⟨p2, q2⟩, p3, q3⟩
  · have ht' : t ∈ Ioc 0 ((⌈t⌉₊ : ℝ) + 1) := ⟨ht, ce t⟩
    rw [(e1 _ t ht' x hx).2.1]
    exact (bnd _).2 t ht' x hx

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {Ω : Set (EE n)}

private lemma HolF.lip2 {T γ β L : ℝ} {φ : ℝ → ℝ → ℝ} (hL : 0 ≤ L)
    (hφ : ∀ a b a' b', |φ a b - φ a' b'| ≤ L * (|a - a'| + |b - b'|)) {p q : ℝ → EE n → ℝ}
    (hp : HolF Ω T γ β p) (hq : HolF Ω T γ β q) : HolF Ω T γ β fun s y => φ (p s y) (q s y) := by
  obtain ⟨A, hA, a⟩ := hp
  obtain ⟨B, hB, b⟩ := hq
  refine ⟨L * (A + B), by positivity, fun s hs x hx y hy => ?_⟩
  have h1 := a s hs x hx y hy
  have h2 := b s hs x hx y hy
  rw [Real.norm_eq_abs] at h1 h2
  refine (hφ _ _ _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) hL).trans (le_of_eq ?_))
  ring

namespace Geo

variable (o : Geo Ω)

include o in
private lemma win_bd {F : Type*} [NormedAddCommGroup F] {T ε : ℝ} (hε : 0 < ε) {ψ : ℝ → EE n → F}
    (c : ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (Ioc 0 T ×ˢ closure Ω)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc ε T, ∀ y ∈ closure Ω, ‖ψ s y‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod o.dom.isCompact_closure).exists_bound_of_continuousOn
    (c.mono (prod_mono (show Icc ε T ⊆ Ioc 0 T from fun s hs => ⟨hε.trans_le hs.1, hs.2⟩)
      subset_rfl))
  exact ⟨|B|, abs_nonneg _, fun s hs y hy => (hB (s, y) ⟨hs, hy⟩).trans (le_abs_self B)⟩

private lemma hol_of_bd {T : ℝ} (hT : 0 < T) {U : ℝ → EE n → ℝ} {U1 : ℝ → EE n → EE n →L[ℝ] ℝ}
    {U2 : ℝ → EE n → Bil n} {h : ℝ → EE n → EE n →L[ℝ] ℝ} {h1 : ℝ → EE n → Bil n}
    {F : ℝ → EE n → ℝ} (H : o.Sol T U U1 U2 h h1 F) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖h s y‖ ≤ B)
    (hF : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, |F s y| ≤ B)
    (hU : ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, |U s y| ≤ B) : HolF Ω T (9 / 16) (1 / 32) U := by
  obtain ⟨C, hC, W⟩ := o.exists_sol_hol T hT (1 / 32) (by norm_num) (by norm_num)
  refine HolF.mono (γ := 1 / 2 + 1 / 32) ⟨C * B, by positivity, fun s hs x hx y hy => ?_⟩
    (by norm_num)
  exact W U U1 U2 h h1 F B H hh hF hU s hs x hx y hy

/-- **uniqueness**: a nonnegative classical solution with the same data is the global one -/
private theorem glob_unique {f : ℝ → ℝ} {κ R : ℝ} (hR : 0 ≤ R) (hf : ContDiffOn ℝ 1 f (Ici 0))
    {u0 v0 w0 : EE n → ℝ} {u v w : ℝ → EE n → ℝ} (g : o.Glob f κ R u0 v0 w0 u v w) {T : ℝ}
    (hT : 0 < T) {u' v' w' : ℝ → EE n → ℝ} {u1 v1 w1 : ℝ → EE n → EE n →L[ℝ] ℝ}
    {u2 v2 w2 : ℝ → EE n → Bil n}
    (Su : o.Sol T u' u1 u2 (fun s y => -(u' s y • v1 s y))
      (fun s y => -((u1 s y).smulRight (v1 s y) + u' s y • v2 s y))
      (fun s y => κ - f (u' s y) * w' s y - u' s y))
    (Sv : o.Sol T v' v1 v2 (fun _ _ => 0) (fun _ _ => 0)
      (fun s y => f (u' s y) * w' s y - v' s y))
    (Sw : o.Sol T w' w1 w2 (fun _ _ => 0) (fun _ _ => 0) (fun s y => v' s y - w' s y))
    (iu : ∀ x ∈ closure Ω, u' 0 x = u0 x) (iv : ∀ x ∈ closure Ω, v' 0 x = v0 x)
    (iw : ∀ x ∈ closure Ω, w' 0 x = w0 x)
    (nn : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 ≤ u' t x ∧ 0 ≤ w' t x) {t : ℝ} (ht : t ∈ Ioc 0 T)
    {x : EE n} (hx : x ∈ closure Ω) : u t x = u' t x ∧ v t x = v' t x ∧ w t x = w' t x := by
  obtain ⟨Mu, hMu, bu⟩ := Su.bound
  obtain ⟨Mv, hMv, bv⟩ := Sv.bound
  obtain ⟨Mw, hMw, bw⟩ := Sw.bound
  set M := R + Mu + Mw with hMd
  have hM : 0 ≤ M := by positivity
  obtain ⟨K, L, hK, hL, pK, pL⟩ := exists_phi hf hM
  have G := g.S T hT
  have ii : ∀ s ∈ Ioc 0 T, s ∈ Icc 0 T := fun s hs => ⟨hs.1.le, hs.2⟩
  have ek' : ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, f (u' s y) * w' s y = phi f M (u' s y) (w' s y) :=
    fun s hs y hy => by
      obtain ⟨h1, h2⟩ := nn s hs y hy
      have h3 := (le_abs_self _).trans (bu s hs y hy)
      have h4 := (le_abs_self _).trans (bw s hs y hy)
      rw [phi, cl_eq h1 (by linarith), cl_eq h2 (by linarith)]
  have ek : ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, f (u s y) * w s y = phi f M (u s y) (w s y) :=
    fun s hs y hy => by
      obtain ⟨h1, -, h2⟩ := g.bd s hs.1 y hy
      rw [phi, cl_eq h1.1 (by linarith), cl_eq h2.1 (by linarith)]
  have bk' : ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, |f (u' s y) * w' s y| ≤ K := fun s hs y hy => by
    rw [ek' s hs y hy]; exact pK _ _
  have bk : ∀ s ∈ Icc 0 T, ∀ y ∈ closure Ω, |f (u s y) * w s y| ≤ K := fun s hs y hy => by
    rw [ek s hs y hy]; exact pK _ _
  have ck' : ContinuousOn (fun p : ℝ × EE n => f (u' p.1 p.2) * w' p.1 p.2)
      (Ioc 0 T ×ˢ closure Ω) :=
    (Sv.cF.add (Sv.c0.mono (prod_mono Ioc_subset_Icc_self subset_rfl))).congr
      fun p _ => by simp
  -- bound of the gradient of the competitor
  obtain ⟨Bg, hBg, bg⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖v1 s y‖ ≤ B := by
    obtain ⟨δ0, hδ, hδ1, C, hC, hg⟩ := o.grad_local 0 le_rfl (by norm_num)
    obtain ⟨C1, hC1, hker⟩ := o.exists_simple_bound 1 one_pos
    have hC1' : 0 ≤ C1 := by linarith
    obtain ⟨B1, hB1, b1⟩ := o.win_bd (T := T) hδ Sv.c1
    set Q := Mv + R + (K + K) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    refine ⟨B1 + (C * Q + C1 * 2 + R), by positivity, fun s hs y hy => ?_⟩
    rcases le_total δ0 s with h | h
    · exact (b1 s ⟨h, hs.2⟩ y hy).trans (by linarith [show 0 ≤ C * Q + C1 * 2 + R by positivity])
    have Z : o.Sol T (fun s y => v' s y - v s y) (fun s y => v1 s y - dw Ω v s y)
        (fun s y => v2 s y - dw Ω (dw Ω v) s y) (fun _ _ => 0) (fun _ _ => 0)
        (fun s y => (f (u' s y) * w' s y - f (u s y) * w s y) - (v' s y - v s y)) :=
      Sol.congr o (Sv.sub o G.sv) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by ring)
    have ckk : ContinuousOn (fun p : ℝ × EE n => (fun s y => f (u' s y) * w' s y
        - f (u s y) * w s y) p.1 p.2) (Ioc 0 T ×ˢ closure Ω) := ck'.sub G.ck
    -- smallness near the initial time
    obtain ⟨ε, hε, hεs, hz⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ s / 2 ∧
        ∀ y ∈ closure Ω, |v' ε y - v ε y| ≤ s ^ (1 / 2 : ℝ) := by
      have uc := (isCompact_Icc.prod o.dom.isCompact_closure).uniformContinuousOn_of_continuous Z.c0
      have p : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs.1 _
      obtain ⟨d, hd, H⟩ := Metric.uniformContinuousOn_iff.1 uc _ p
      have hm : 0 < min (d / 2) (s / 2) := lt_min (by positivity) (by linarith [hs.1])
      refine ⟨min (d / 2) (s / 2), hm, min_le_right _ _, fun y hy => ?_⟩
      have mT : min (d / 2) (s / 2) ≤ T := (min_le_right _ _).trans (by linarith [hs.1, hs.2])
      have h1 := H (min (d / 2) (s / 2), y) ⟨⟨hm.le, mT⟩, hy⟩ (0, y) ⟨⟨le_rfl, hT.le⟩, hy⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_pos hm]
        exact (min_le_left _ _).trans_lt (by linarith))
      rw [Real.dist_eq] at h1
      simp only [iv y hy, G.iv y hy, sub_self, sub_zero] at h1
      exact h1.le
    have hr' : ε + (s - ε) ≤ T := by linarith [hs.2]
    have hs1 := hs.1
    have se : 0 < s - ε := by linarith
    -- the conversion rate is Hölder on the window
    have win : ∀ r ∈ Ioc 0 (s - ε), ε + r ∈ Icc ε T := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have win0 : ∀ r ∈ Icc 0 (s - ε), ε + r ∈ Icc 0 T := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hol' : HolF Ω (s - ε) (9 / 16) (1 / 32) fun r y => f (u' (ε + r) y) * w' (ε + r) y := by
      obtain ⟨a1, ha1, c1⟩ := o.win_bd (T := T) (ψ := fun s y => -(u' s y • v1 s y)) hε Su.ch
      obtain ⟨a2, ha2, c2⟩ := o.win_bd (T := T)
        (ψ := fun s y => κ - f (u' s y) * w' s y - u' s y) hε Su.cF
      obtain ⟨a3, ha3, c3⟩ := o.win_bd (T := T) (ψ := fun s y => v' s y - w' s y) hε Sw.cF
      have hu := o.hol_of_bd se (Su.win o hε.le hr') (B := a1 + a2 + a3 + Mu)
        (by positivity) (fun r hr y hy => (c1 _ (win r hr) y hy).trans (by linarith))
        (fun r hr y hy => (c2 _ (win r hr) y hy).trans (by linarith))
        (fun r hr y hy => (bu _ (win0 r hr) y hy).trans (by linarith))
      have hw := o.hol_of_bd se (Sw.win o hε.le hr') (B := a1 + a2 + a3 + Mw)
        (by positivity) (fun r hr y hy => by rw [norm_zero]; positivity)
        (fun r hr y hy => (c3 _ (win r hr) y hy).trans (by linarith))
        (fun r hr y hy => (bw _ (win0 r hr) y hy).trans (by linarith))
      exact (HolF.lip2 hL pL hu hw).congr fun r hr y hy =>
        ek' _ (win0 r ⟨hr.1.le, hr.2⟩) y hy
    have holz : HolF Ω (s - ε) (9 / 16) (1 / 32) fun r y =>
        f (u' (ε + r) y) * w' (ε + r) y - f (u (ε + r) y) * w (ε + r) y :=
      (hol'.add (G.kH.win (by norm_num) hε.le hr').neg).congr fun r _ y _ => by ring
    have bkk : ∀ r ∈ Icc 0 T, ∀ y ∈ closure Ω,
        |f (u' r y) * w' r y - f (u r y) * w r y| ≤ K + K := fun r hr y hy =>
      (abs_sub _ _).trans (add_le_add (bk' r hr y hy) (bk r hr y hy))
    have bz : ∀ r ∈ Icc 0 T, ∀ y ∈ closure Ω, |v' r y - v r y| ≤ Mv + R := fun r hr y hy => by
      refine (abs_sub _ _).trans (add_le_add (bv r hr y hy) ?_)
      obtain ⟨-, h2, -⟩ := g.bd r hr.1 y hy
      rw [abs_of_nonneg h2.1]
      exact h2.2
    have ckw := contOn_win (ψ := fun s y => f (u' s y) * w' s y - f (u s y) * w s y) ckk hε.le hr'
    have h1 := hg (s - ε) _ _ _
      (fun r y => f (u' (ε + r) y) * w' (ε + r) y - f (u (ε + r) y) * w (ε + r) y) (K + K) Q
      (by linarith) (Z.win o hε.le hr') ckw
      (fun r hr y hy => bkk _ (win0 r ⟨hr.1.le, hr.2⟩) y hy) holz
      (fun r hr y hy => (bz _ (win0 r hr) y hy).trans (by linarith)) (fun r hr σ hσ _ y hy => by
        rw [neg_zero, Real.rpow_zero, mul_one]
        exact (GA_le hσ (o.bdd_ind (slice_t (S := Ioc 0 (s - ε)) (ψ := fun r y =>
          f (u' (ε + r) y) * w' (ε + r) y - f (u (ε + r) y) * w (ε + r) y) ckw hr) (fun z hz =>
          bkk _ (win0 r ⟨hr.1.le, hr.2⟩) z hz)) y).trans (by linarith))
      (s - ε) ⟨se, le_rfl⟩ y hy
    have cz : ContinuousOn (fun y => v' ε y - v ε y) (closure Ω) :=
      Z.cU o ⟨hε, by linarith [hs.2]⟩
    have h2 := (hker _ _ (o.bdd_ind cz hz) (fun y hy => indicator_of_notMem hy _) y hy (s - ε)
      ⟨se, by linarith⟩).2.1
    simp only [add_sub_cancel, add_zero] at h1
    have h3 : C1 * s ^ (1 / 2 : ℝ) * (s - ε) ^ (-(1 / 2) : ℝ) ≤ C1 * 2 := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC1'
      have q1 : (s - ε) ^ (-(1 / 2) : ℝ) ≤ (s / 2) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      have q2 : s ^ (1 / 2 : ℝ) * (s / 2) ^ (-(1 / 2) : ℝ) = 2 ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_neg (by linarith), Real.div_rpow hs1.le (by norm_num)]
        have := Real.rpow_pos_of_pos hs1 (1 / 2 : ℝ)
        field_simp
      have q3 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at q3
      have q4 := mul_le_mul_of_nonneg_left q1 (Real.rpow_nonneg hs1.le (1 / 2 : ℝ))
      linarith
    have h4 := g.bg s hs1 y hy
    have h5 : ‖v1 s y‖ ≤ ‖v1 s y - dw Ω v s y
        - o.P1 (s - ε) (Ω.indicator fun y => v' ε y - v ε y) y‖
        + ‖o.P1 (s - ε) (Ω.indicator fun y => v' ε y - v ε y) y‖ + ‖dw Ω v s y‖ := by
      have e : v1 s y = (v1 s y - dw Ω v s y
        - o.P1 (s - ε) (Ω.indicator fun y => v' ε y - v ε y) y)
        + o.P1 (s - ε) (Ω.indicator fun y => v' ε y - v ε y) y + dw Ω v s y := by abel
      conv_lhs => rw [e]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  -- the competitor solves the system in the strong sense
  have bh : ∀ s ∈ Ioc 0 T, ∀ y ∈ closure Ω, ‖-(u' s y • v1 s y)‖ ≤ Mu * Bg := fun s hs y hy => by
    rw [norm_neg, norm_smul]
    exact mul_le_mul (bu s (ii s hs) y hy) (bg s hs y hy) (norm_nonneg _) hMu
  have hu := o.hol_of_bd hT Su (B := Mu * Bg + (|κ| + K + Mu)) (by positivity)
    (fun s hs y hy => (bh s hs y hy).trans (by linarith [abs_nonneg κ]))
    (fun s hs y hy => by
      have h1 := (abs_sub (κ - f (u' s y) * w' s y) (u' s y)).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add le_rfl (bk' s (ii s hs) y hy))) (bu s (ii s hs) y hy))
      linarith [mul_nonneg hMu hBg])
    (fun s hs y hy => (bu s hs y hy).trans (by linarith [abs_nonneg κ, mul_nonneg hMu hBg]))
  have hw := o.hol_of_bd hT Sw (B := Mv + Mw) (by positivity)
    (fun s hs y hy => by rw [norm_zero]; positivity)
    (fun s hs y hy => (abs_sub _ _).trans (add_le_add (bv s (ii s hs) y hy) (bw s (ii s hs) y hy)))
    (fun s hs y hy => (bw s hs y hy).trans (by linarith))
  have S' : o.Sys κ T u0 v0 w0 (fun s y => f (u' s y) * w' s y) u' v' w' u1 v1 w1 u2 v2 w2 :=
    ⟨Su, Sv, Sw, ck', (HolF.lip2 hL pL hu hw).congr fun s hs y hy => ek' s (ii s hs) y hy,
      iu, iv, iw⟩
  exact o.sys_unique (K := K + K) (B := R + Mu) hL (by positivity) pL G S'
    (fun s hs y hy => ek s (ii s hs) y hy) (fun s hs y hy => ek' s (ii s hs) y hy)
    (fun s hs y hy => (abs_sub _ _).trans (add_le_add (bk s (ii s hs) y hy) (bk' s (ii s hs) y hy)))
    (fun s hs y hy => (bu s (ii s hs) y hy).trans (by linarith))
    (fun s hs y hy => (g.bg s hs.1 y hy).trans (by linarith)) ht hx

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff ENNReal Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

variable {n : ℕ} {Ω : Set (EE n)}

/-- the convolution product used for mollification -/
private noncomputable abbrev Lm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip

private lemma norm_clm_le_sum (L : EE n →L[ℝ] ℝ) {B : Fin n → ℝ} (hB : ∀ i, 0 ≤ B i)
    (h : ∀ i, |L (EuclideanSpace.single i 1)| ≤ B i) : ‖L‖ ≤ ∑ i, B i := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => hB i) fun x => ?_
  have e : x = ∑ i, x i • (EuclideanSpace.single i 1 : EE n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul (h i) (EuclideanSpace.norm_eq x ▸ Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))) (norm_nonneg _) (hB i)

/-- mollification of a function with bounded weak derivatives: gradient bound -/
private lemma moll_deriv (hO : IsOpen Ω) {v g : EE n → ℝ} {i : Fin n} {B : ℝ}
    (hv : LocallyIntegrable (Ω.indicator v) volume) (hB : 0 ≤ B)
    (hg : ∀ᵐ x ∂volume.restrict Ω, |g x| ≤ B) (hw : IsWeakPartialDerivOn Ω i v g)
    (φ : ContDiffBump (0 : EE n)) {p : EE n} (hp : Metric.closedBall p φ.rOut ⊆ Ω) :
    |fderiv ℝ (Ω.indicator v ⋆[Lm, volume] φ.normed volume) p (EuclideanSpace.single i 1)|
      ≤ B := by
  have cφ : ContDiff ℝ ∞ (φ.normed volume) := φ.contDiff_normed
  have sφ : HasCompactSupport (φ.normed volume) := φ.hasCompactSupport_normed
  have c1 : ContDiff ℝ 1 (φ.normed volume) := cφ.of_le (by simp)
  have hη : ContDiff ℝ ∞ fun y => φ.normed volume (p - y) :=
    cφ.comp (contDiff_const.sub contDiff_id)
  have hηs : tsupport (fun y => φ.normed volume (p - y)) ⊆ Metric.closedBall p φ.rOut := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    have h1 : p - y ∈ Function.support (φ.normed volume) := hy
    rw [φ.support_normed_eq, mem_ball_zero_iff] at h1
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact h1.le
  have T : IsTestFunctionOn Ω fun y => φ.normed volume (p - y) :=
    ⟨hη, (ProperSpace.isCompact_closedBall p φ.rOut).of_isClosed_subset (isClosed_tsupport _) hηs,
      hηs.trans hp⟩
  have e1 : ∀ y, partialDeriv i (fun y => φ.normed volume (p - y)) y
      = -fderiv ℝ (φ.normed volume) (p - y) (EuclideanSpace.single i 1) := fun y => by
    have d := ((c1.differentiable one_ne_zero (p - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const p y).sub (hasFDerivAt_id y))).fderiv
    unfold partialDeriv
    change fderiv ℝ (φ.normed volume ∘ HSub.hSub p) y _ = _
    rw [d]
    simp
  have D := (sφ.hasFDerivAt_convolution_right Lm hv c1 p).fderiv
  rw [D, convolution_precompR_apply Lm hv (sφ.fderiv ℝ) (c1.continuous_fderiv one_ne_zero)]
  have e2 : (Ω.indicator v ⋆[Lm, volume] fun a => fderiv ℝ (φ.normed volume) a
      (EuclideanSpace.single i 1)) p = ∫ x in Ω, g x * φ.normed volume (p - x) := by
    have h1 := hw _ T
    simp_rw [e1] at h1
    rw [convolution_def]
    have h2 : ∀ t, Lm (Ω.indicator v t) (fderiv ℝ (φ.normed volume) (p - t)
        (EuclideanSpace.single i 1))
        = Ω.indicator (fun t => v t * fderiv ℝ (φ.normed volume) (p - t)
        (EuclideanSpace.single i 1)) t := fun t => by
      by_cases ht : t ∈ Ω
      · simp [ht, mul_comm]
      · simp [ht]
    simp_rw [h2]
    rw [integral_indicator hO.measurableSet]
    simp_rw [mul_neg, integral_neg] at h1
    exact neg_injective h1
  rw [e2]
  have i0 : Integrable (φ.normed volume : EE n → ℝ) := φ.integrable_normed
  have i1 : Integrable fun x => φ.normed volume (p - x) := i0.comp_sub_left p
  have h3 : ‖∫ x in Ω, g x * φ.normed volume (p - x)‖
      ≤ ∫ x in Ω, B * φ.normed volume (p - x) := by
    refine norm_integral_le_of_norm_le (i1.integrableOn.const_mul B) ?_
    filter_upwards [hg] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_right hx (φ.nonneg_normed _)
  rw [← Real.norm_eq_abs]
  refine h3.trans ?_
  rw [integral_const_mul]
  refine mul_le_of_le_one_right hB ?_
  refine (setIntegral_le_integral i1 (ae_of_all _ fun x => φ.nonneg_normed _)).trans ?_
  rw [integral_sub_left_eq_self (φ.normed volume) volume p, φ.integral_normed]

/-- a continuous function with bounded weak derivatives is Lipschitz on segments -/
private lemma weak_lip_segment (hO : IsOpen Ω) {v : EE n → ℝ} {g : Fin n → EE n → ℝ} {B : Fin n → ℝ}
    (hv : LocallyIntegrable (Ω.indicator v) volume) (cv : ContinuousOn v Ω) (hB : ∀ i, 0 ≤ B i)
    (hg : ∀ i, ∀ᵐ x ∂volume.restrict Ω, |g i x| ≤ B i)
    (hw : ∀ i, IsWeakPartialDerivOn Ω i v (g i)) {a b : EE n} (hs : segment ℝ a b ⊆ Ω) :
    |v a - v b| ≤ (∑ i, B i) * ‖a - b‖ := by
  have ck : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hsub⟩ := ck.exists_cthickening_subset_open hO hs
  have ha := left_mem_segment ℝ a b
  have hb := right_mem_segment ℝ a b
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have near : ∀ x ∈ Ω, ∃ r > 0, ∀ y ∈ Metric.ball x r,
      dist (Ω.indicator v y) (Ω.indicator v x) ≤ ε / 2 := fun x hx => by
    have c : ContinuousAt (Ω.indicator v) x :=
      ((cv x hx).continuousAt (hO.mem_nhds hx)).congr (by
        filter_upwards [hO.mem_nhds hx] with y hy
        rw [indicator_of_mem hy])
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.1 c (ε / 2) (by positivity)
    exact ⟨r, hr, fun y hy => (h hy).le⟩
  obtain ⟨r1, hr1, h1⟩ := near a (hs ha)
  obtain ⟨r2, hr2, h2⟩ := near b (hs hb)
  set ρ := min δ (min r1 r2) with hρ
  have hρ0 : 0 < ρ := lt_min hδ (lt_min hr1 hr2)
  let φ : ContDiffBump (0 : EE n) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have m : AEStronglyMeasurable (Ω.indicator v) (volume : Measure (EE n)) := hv.aestronglyMeasurable
  have q : ∀ x r, ρ ≤ r →
      (∀ y ∈ Metric.ball x r, dist (Ω.indicator v y) (Ω.indicator v x) ≤ ε / 2) →
      |(Ω.indicator v ⋆[Lm, volume] φ.normed volume) x - Ω.indicator v x| ≤ ε / 2 :=
    fun x r hr h => by
      rw [convolution_flip, ← Real.dist_eq]
      exact φ.dist_normed_convolution_le m fun y hy => h y (Metric.ball_subset_ball hr hy)
  have qa := q a r1 ((min_le_right _ _).trans (min_le_left _ _)) h1
  have qb := q b r2 ((min_le_right _ _).trans (min_le_right _ _)) h2
  rw [indicator_of_mem (hs ha)] at qa
  rw [indicator_of_mem (hs hb)] at qb
  have sφ : HasCompactSupport (φ.normed volume : EE n → ℝ) := φ.hasCompactSupport_normed
  have c1 : ContDiff ℝ 1 (φ.normed volume : EE n → ℝ) := φ.contDiff_normed
  have M := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := Ω.indicator v ⋆[Lm, volume] φ.normed volume) (C := ∑ i, B i)
    (fun x _ => (sφ.hasFDerivAt_convolution_right Lm hv c1 x).differentiableAt)
    (fun x hx => norm_clm_le_sum _ hB fun i => moll_deriv hO hv (hB i) (hg i) (hw i) φ
      (((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans
        (Metric.closedBall_subset_cthickening hx δ)).trans hsub)) hb ha
  rw [Real.norm_eq_abs] at M
  have t := abs_sub_le (v a) ((Ω.indicator v ⋆[Lm, volume] φ.normed volume) a) (v b)
  have t' := abs_sub_le ((Ω.indicator v ⋆[Lm, volume] φ.normed volume) a)
    ((Ω.indicator v ⋆[Lm, volume] φ.normed volume) b) (v b)
  rw [abs_sub_comm (v a) ((Ω.indicator v ⋆[Lm, volume] φ.normed volume) a)] at t
  linarith

namespace Geo

variable (o : Geo Ω)

include o in
/-- **Lipschitz representative**: `W^{1,∞}` together with continuity gives a Lipschitz bound -/
private theorem exists_lip_v0 {v0 : EE n → ℝ} (hv : MemW1InftyOn Ω v0)
    (cv : ContinuousOn v0 (closure Ω)) : ∃ Lg : ℝ, 0 ≤ Lg ∧
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v0 x - v0 y| ≤ Lg * ‖x - y‖ := by
  have hO : IsOpen Ω := o.dom.isOpen
  have hK : IsCompact (closure Ω) := o.dom.isCompact_closure
  have li : LocallyIntegrable (Ω.indicator v0) (volume : Measure (EE n)) :=
    ((integrable_indicator_iff hO.measurableSet).2
      ((cv.integrableOn_compact hK).mono_set subset_closure)).locallyIntegrable
  choose g hg hw using hv.2
  have hb : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂volume.restrict Ω, |g i x| ≤ B := fun i => by
    refine ⟨(eLpNorm (g i) ∞ (volume.restrict Ω)).toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [ae_le_eLpNormEssSup (f := g i) (μ := volume.restrict Ω)] with x hx
    have m := (hg i).aestronglyMeasurable
    rw [← eLpNorm_exponent_top m] at hx
    simpa using ENNReal.toReal_mono (hg i).eLpNorm_ne_top hx
  choose B hB hgB using hb
  have hC : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB i
  obtain ⟨r2, hr2, Q⟩ := o.quasiconvex
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn cv
  refine ⟨max (10 * ∑ i, B i) (2 * |M| / r2), le_max_of_le_left (by positivity),
    fun x hx y hy => ?_⟩
  rcases le_or_gt ‖x - y‖ r2 with h | h
  · have h1 := Q ℝ v0 (∑ i, B i) hC cv x hx y hy h fun a b hs _ _ =>
      weak_lip_segment hO li (cv.mono subset_closure) hB hgB hw hs
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have h1 : |v0 x - v0 y| ≤ 2 * |M| := by
      refine (abs_sub _ _).trans ?_
      have := (hM x hx).trans (le_abs_self M)
      have := (hM y hy).trans (le_abs_self M)
      rw [Real.norm_eq_abs] at *
      linarith
    refine h1.trans ?_
    have h2 : 2 * |M| = 2 * |M| / r2 * r2 := by field_simp
    calc 2 * |M| = 2 * |M| / r2 * r2 := h2
      _ ≤ 2 * |M| / r2 * ‖x - y‖ := mul_le_mul_of_nonneg_left h.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff NNReal

variable {n : ℕ} {Ω : Set (EE n)}

private lemma exp_neg_le1 {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 1 / x := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [add_one_le_exp x])

private lemma exp_neg_le2 {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 2 / x ^ 2 := by
  rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
  have := quadratic_le_exp_of_nonneg hx.le
  nlinarith

/-- Gaussian jets of a source at positive distance are small -/
private lemma exists_far {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : EE n → ℝ) (M : ℝ), Bdd g M →
    ∀ p : EE n, (∀ z, ‖p - z‖ < d → g z = 0) → ∀ t ∈ Ioc (0 : ℝ) 1, ‖JH t g p‖ ≤ C * M * t := by
  have hc := cG_pos (n := n)
  refine ⟨3 * cG n * 4 * cG n * (512 / d ^ 4), by positivity, fun g M hg p h0 t ht => ?_⟩
  have ht0 := ht.1
  have hM := hg.nonneg
  rw [JH_eq ht0 hg p]
  have key : ∀ z, ‖g z • JG t (p - z)‖
      ≤ (3 * cG n * 4 * cG n * (512 / d ^ 4)) * M * t * G (4 * t) (p - z) := by
    intro z
    have g4 := G_nonneg (n := n) (t := 4 * t) (by linarith) (p - z)
    have g2 := G_nonneg (n := n) (t := 2 * t) (by linarith) (p - z)
    by_cases hz : ‖p - z‖ < d
    · rw [h0 z hz, zero_smul, norm_zero]; positivity
    rw [not_lt] at hz
    obtain ⟨w1, w2, -, w4, w5, -⟩ := pows ht0
    have b0 : 0 ≤ cG n * G (2 * t) (p - z) := by positivity
    have hwB : wB t ≤ 4 / t := by
      rw [wB, le_div_iff₀ ht0]
      have : 1 / t * t = 1 := by field_simp
      nlinarith [ht.2]
    have w0 : 0 ≤ wB t := by linarith
    have n1 : ‖JG t (p - z)‖ ≤ 3 * cG n * wB t * G (2 * t) (p - z) := by
      refine prod3_norm_le ?_ ?_ ?_
      · refine (norm_G_le ht0 (p - z)).trans ?_
        nlinarith
      · refine (norm_dG_le ht0 (p - z)).trans ?_
        rw [div_eq_mul_one_div]
        nlinarith [mul_le_mul_of_nonneg_left (w4.trans w2) b0]
      · refine (norm_d2G_le ht0 (p - z)).trans ?_
        rw [div_eq_mul_one_div]
        nlinarith [mul_le_mul_of_nonneg_left w5 b0]
    have n2 : G (2 * t) (p - z) ≤ cG n * (512 / d ^ 4 * t ^ 2) * G (4 * t) (p - z) := by
      rw [G_double (by linarith : 0 < 2 * t), show 2 * (2 * t) = 4 * t by ring]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.le) g4
      have q : 0 < d ^ 2 / (16 * t) := by positivity
      refine (exp_le_exp.2 ?_).trans ((exp_neg_le2 q).trans (le_of_eq ?_))
      · rw [neg_div, neg_le_neg_iff, show 8 * (2 * t) = 16 * t by ring]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hd.le hz 2) (by positivity)
      · field_simp; norm_num
    rw [norm_smul]
    calc _ ≤ M * (3 * cG n * (4 / t) * (cG n * (512 / d ^ 4 * t ^ 2) * G (4 * t) (p - z))) := by
          refine mul_le_mul (hg.le z) (n1.trans ?_) (norm_nonneg _) hM
          exact mul_le_mul (mul_le_mul_of_nonneg_left hwB (by positivity)) n2 g2 (by positivity)
      _ = _ := by field_simp
  refine (norm_integral_le_of_norm_le ((integrable_G_sub (by linarith : 0 < 4 * t) p).const_mul _)
    (ae_of_all _ key)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_G_sub (by linarith : 0 < 4 * t) p, mul_one]

/-- Gaussian averages of a function that is small near the center -/
private lemma GA_far {d : ℝ} (hd : 0 < d) {ψ : EE n → ℝ} {M N1 N2 : ℝ} (hψ : Bdd ψ M) (_h1 : 0 ≤ N1)
    (h2 : 0 ≤ N2) (x : EE n) (hn : ∀ y, ‖x - y‖ < d → |ψ y| ≤ N1) (hf : ∀ y, |ψ y| ≤ N1 + N2)
    {τ : ℝ} (hτ : 0 < τ) : GA τ ψ x ≤ N1 + N2 * (cG n * (8 / d ^ 2) * τ) := by
  have hc := cG_pos (n := n)
  have i1 := integrable_G_sub (n := n) hτ x
  have i2 := integrable_G_sub (n := n) (by linarith : 0 < 2 * τ) x
  have key : ∀ y, |ψ y| * G τ (x - y) ≤ N1 * G τ (x - y)
      + N2 * (cG n * (8 / d ^ 2) * τ) * G (2 * τ) (x - y) := by
    intro y
    have g1 := G_nonneg (n := n) hτ (x - y)
    have g2 := G_nonneg (n := n) (t := 2 * τ) (by linarith) (x - y)
    by_cases hy : ‖x - y‖ < d
    · have := mul_le_mul_of_nonneg_right (hn y hy) g1
      have : 0 ≤ N2 * (cG n * (8 / d ^ 2) * τ) * G (2 * τ) (x - y) := by positivity
      linarith
    rw [not_lt] at hy
    have n2 : G τ (x - y) ≤ cG n * (8 / d ^ 2 * τ) * G (2 * τ) (x - y) := by
      rw [G_double hτ]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.le) g2
      have q : 0 < d ^ 2 / (8 * τ) := by positivity
      refine (exp_le_exp.2 ?_).trans ((exp_neg_le1 q).trans (le_of_eq ?_))
      · rw [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hd.le hy 2) (by positivity)
      · field_simp
    have := mul_le_mul_of_nonneg_right (hf y) g1
    have := mul_le_mul_of_nonneg_left n2 h2
    linarith
  rw [GA]
  refine (integral_mono (integrable_abs_mul_G hτ hψ x) ((i1.const_mul N1).add
    (i2.const_mul (N2 * (cG n * (8 / d ^ 2) * τ)))) key).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (i1.const_mul N1) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_G_sub hτ x, integral_G_sub (by linarith : 0 < 2 * τ) x, mul_one, mul_one]

private lemma dG_scale {R : ℝ} (hR : 0 < R) (z : EE n) :
    dG (R ^ 2) (R • z) = (R ^ n)⁻¹ • R⁻¹ • dG 1 z := by
  have e : G (R ^ 2) (R • z) = (R ^ n)⁻¹ * G 1 z := by
    rw [G_eq, G_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have e1 : (4 * π * R ^ 2) ^ (-(n : ℝ) / 2) = (R ^ n)⁻¹ * (4 * π * 1) ^ (-(n : ℝ) / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_one, mul_comm]
      congr 1
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R n,
        ← Real.rpow_neg hR.le]
      congr 1
      push_cast
      ring
    have e2 : -(R * ‖z‖) ^ 2 / (4 * R ^ 2) = -‖z‖ ^ 2 / (4 * 1) := by
      field_simp
    rw [e1, e2]
    ring
  rw [dG, dG, e, map_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- the gradient of the heat flow of a bounded Lipschitz function converges at every point of
differentiability -/
private lemma H1_tendsto {V : EE n → ℝ} {M : ℝ} {L : ℝ≥0} (hV : Bdd V M) (hL : LipschitzWith L V)
    {x : EE n} (hx : DifferentiableAt ℝ V x) :
    ∃ l, Tendsto (fun t => H1 t V x) (𝓝[>] 0) (𝓝 l) := by
  have hc := cG_pos (n := n)
  have e : ∀ R : ℝ, 0 < R → H1 (R ^ 2) V x
      = ∫ z, (R⁻¹ * (V (x - R • z) - V x)) • dG 1 z := by
    intro R hR
    have hR2 : 0 < R ^ 2 := by positivity
    have s0 : Bdd (fun y => V y - V x * (fun _ => (1 : ℝ)) y) (M + |V x| * 1) :=
      hV.sub_mul bdd_one _
    have s1 : H1 (R ^ 2) V x = ∫ y, (V y - V x) • dG (R ^ 2) (x - y) := by
      have h1 := H1_one hR2 x
      rw [H1] at h1 ⊢
      have h2 : ∫ y, V x • dG (R ^ 2) (x - y) = 0 := by
        rw [integral_smul]
        simp only [one_smul] at h1
        rw [h1, smul_zero]
      simp_rw [sub_smul]
      rw [integral_sub (int_dG hR2 hV x), h2, sub_zero]
      have h3 : Integrable fun y => dG (R ^ 2) (x - y) := by
        simpa only [one_smul] using int_dG hR2 (bdd_one (n := n)) x
      exact h3.smul (V x)
    have s2 : ∫ y, (V y - V x) • dG (R ^ 2) (x - y) = ∫ y, (V (x - y) - V x) • dG (R ^ 2) y := by
      rw [← integral_sub_left_eq_self (fun y => (V (x - y) - V x) • dG (R ^ 2) y) volume x]
      simp only [sub_sub_cancel]
    have s3 := Measure.integral_comp_smul (volume : Measure (EE n))
      (fun y => (V (x - y) - V x) • dG (R ^ 2) y) R
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at s3
    have hRn : R ^ n ≠ 0 := by positivity
    have s4 : ∫ y, (V (x - y) - V x) • dG (R ^ 2) y
        = R ^ n • ∫ y, (V (x - R • y) - V x) • dG (R ^ 2) (R • y) := by
      rw [s3, smul_smul, mul_inv_cancel₀ hRn, one_smul]
    rw [s1, s2, s4, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [dG_scale hR, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  refine ⟨∫ z, (fderiv ℝ V x (-z)) • dG 1 z, ?_⟩
  have lim : Tendsto (fun R : ℝ => ∫ z, (R⁻¹ * (V (x - R • z) - V x)) • dG 1 z) (𝓝[>] 0)
      (𝓝 (∫ z, (fderiv ℝ V x (-z)) • dG 1 z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => L * (cG n * 8 * G (2 * 1) z)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with R hR
      have c : Continuous fun z : EE n => R⁻¹ * (V (x - R • z) - V x) := by
        have := hL.continuous
        fun_prop
      exact (c.smul (continuous_dG one_pos)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with R hR
      refine ae_of_all _ fun z => ?_
      have hR' : 0 < R := hR
      have h1 : |R⁻¹ * (V (x - R • z) - V x)| ≤ L * ‖z‖ := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hR')]
        have h2 := hL.dist_le_mul (x - R • z) x
        rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hR'] at h2
        calc _ ≤ R⁻¹ * (L * (R * ‖z‖)) := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hR').le
          _ = _ := by field_simp
      rw [norm_smul, norm_dG 1 one_pos, Real.norm_eq_abs]
      have h3 : ‖z‖ ^ 2 * G 1 z ≤ cG n * 8 * G (2 * 1) z :=
        G_moment one_pos z (by simpa using exp_moment2 one_pos (r := ‖z‖))
      have g0 := G_nonneg (n := n) one_pos z
      calc _ ≤ L * ‖z‖ * (‖z‖ * G 1 z / (2 * 1)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = L * (‖z‖ ^ 2 * G 1 z / 2) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ L.2
            exact (half_le_self (by positivity)).trans h3
    · have := integrable_G_sub (n := n) (by norm_num : (0 : ℝ) < 2 * 1) 0
      simp only [zero_sub, G_neg] at this
      exact (this.const_mul _).const_mul _
    · refine ae_of_all _ fun z => ?_
      refine Tendsto.smul_const ?_ _
      have d1 : HasDerivAt (fun r : ℝ => x - r • z) (-z) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const z).const_sub x
        simpa using this
      have d2 : HasFDerivAt V (fderiv ℝ V x) ((fun r : ℝ => x - r • z) 0) := by
        simpa using hx.hasFDerivAt
      have d3 := (d2.comp_hasDerivAt (0 : ℝ) d1).tendsto_slope_zero_right
      refine d3.congr fun R => ?_
      simp
  have sq : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_sqrt.tendsto (0 : ℝ))
      rw [sqrt_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using sqrt_pos.2 ht
  refine (lim.comp sq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [Function.comp_apply, ← e _ (sqrt_pos.2 ht'), sq_sqrt ht'.le]

namespace Geo

variable (o : Geo Ω)

/-- the reflected jets of a source supported in the domain are small at interior points -/
private lemma exists_refl {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : EE n → ℝ) (M : ℝ),
    Bdd (Ω.indicator g) M → ∀ y ∈ Ω, d ≤ signedDist Ω y → ∀ t ∈ Ioc (0 : ℝ) 1,
    ‖o.M1 y (JH t (Ω.indicator g) (o.rho y))‖ ≤ C * M * t ∧
    |o.PR t (Ω.indicator g) y| ≤ C * M * t := by
  obtain ⟨C, hC, h⟩ := exists_far (n := n) hd
  obtain ⟨A, hA, a1, -, -, -, -, -, -, -, a2⟩ := o.exists_coef_bound
  have hA0 : 0 ≤ A := by linarith
  refine ⟨2 * A * C, by positivity, fun g M hg y hy hdy t ht => ?_⟩
  have hM := hg.nonneg
  have ht0 := ht.1.le
  by_cases hf : 3 / 2 * o.r < |signedDist Ω y|
  · obtain ⟨-, m1, -, m2⟩ := o.coef_zero hf
    rw [Geo.PR, m1, m2]
    simp only [_root_.zero_apply, norm_zero, abs_zero]
    exact ⟨by positivity, by positivity⟩
  · rw [not_lt] at hf
    have hr := o.r_pos
    have J := h _ M hg (o.rho y) (fun z hz => by
      refine indicator_of_notMem (fun hzΩ => ?_) _
      have := (o.rho_dist (subset_closure hy) (hf.trans (by linarith)) hzΩ).1
      linarith) t ht
    have J1 : ‖(JH t (Ω.indicator g) (o.rho y)).1‖ ≤ ‖JH t (Ω.indicator g) (o.rho y)‖ :=
      norm_fst_le _
    have J2 : ‖(JH t (Ω.indicator g) (o.rho y)).2.1‖ ≤ ‖JH t (Ω.indicator g) (o.rho y)‖ :=
      (norm_fst_le _).trans (norm_snd_le _)
    rw [Real.norm_eq_abs] at J1
    constructor
    · refine (a1 y _).trans ?_
      calc _ ≤ A * (C * M * t + C * M * t) :=
            mul_le_mul_of_nonneg_left (add_le_add (J1.trans J) (J2.trans J)) hA0
        _ = _ := by ring
    · refine (a2 y _).trans ?_
      calc _ ≤ A * (C * M * t) := mul_le_mul_of_nonneg_left J hA0
        _ ≤ _ := by nlinarith [show 0 ≤ A * (C * M * t) by positivity]

variable {U : ℝ → EE n → ℝ} {U1 : ℝ → EE n → EE n →L[ℝ] ℝ} {U2 : ℝ → EE n → Bil n}
  {k : ℝ → EE n → ℝ}

/-- the gradient of a solution is close to the gradient of the parametrix at interior points -/
private lemma grad_interior {K : ℝ}
    (H : o.Sol 1 U U1 U2 (fun _ _ => 0) (fun _ _ => 0) (fun s y => k s y - U s y))
    (ck : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioc 0 1 ×ˢ closure Ω))
    (hk : ∀ t ∈ Ioc 0 1, ∀ x ∈ closure Ω, |k t x| ≤ K) (hH : HolF Ω 1 (9 / 16) (1 / 32) k)
    {x : EE n} (hx : x ∈ Ω) : ∃ A : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1,
    ‖U1 t x - o.P1 t (Ω.indicator (U 0)) x‖ ≤ A * t ^ (1 / 2 : ℝ) := by
  have c0 : ContinuousOn (U 0) (closure Ω) := H.cU0 o zero_le_one
  have hxc := subset_closure hx
  obtain ⟨M, hM, hU⟩ := H.bound
  have hK : 0 ≤ K := (abs_nonneg _).trans (hk 1 ⟨one_pos, le_rfl⟩ x hxc)
  have b0 : Bdd (Ω.indicator (U 0)) M := o.bdd_ind c0 (hU 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨N, Φ, hN, hΦ, -, e, Cl⟩ := o.heat_solver one_pos c0 ck hk hH
  have cF : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2 - o.So (U 0) Φ p.1 p.2)
      (Ioc 0 1 ×ˢ closure Ω) :=
    ck.sub (Cl.c0.mono (prod_mono Ioc_subset_Icc_self subset_rfl))
  have S := Cl.toSol o (F := fun s y => k s y - o.So (U 0) Φ s y) cF fun _ _ _ _ => rfl
  have hun := fun t ht => (o.heat_unique H S (fun y _ => (So_zero o y).symm) (t := t) ht)
  obtain ⟨M1, hM1, hS⟩ := S.bound
  obtain ⟨-, -, N', hN', hVR⟩ := o.bdF_V hΦ hN (by norm_num) (by norm_num)
  obtain ⟨C, hC, hs⟩ := o.exists_simple_bound 1 one_pos
  obtain ⟨D, hD, hG⟩ := o.exists_GA_bound
  have hC0 : 0 ≤ C := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hsd : 0 < signedDist Ω x := (o.dom.mem_iff).1 hx
  set d := signedDist Ω x / 2 with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨E, hE, hr⟩ := o.exists_refl hd0
  have hc := cG_pos (n := n)
  set N1 := K + E * M + N' + M1 with hN1
  have hN10 : 0 ≤ N1 := by positivity
  set B := cG n * (8 / d ^ 2) * 18 with hB
  have hB0 : 0 ≤ B := by positivity
  -- size of the density
  have dens : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ω, |Φ s y| ≤ N1 + C * M * s ^ (-(1 / 2) : ℝ) ∧
      (‖x - y‖ < d → |Φ s y| ≤ N1) := by
    intro s hs' y hy
    have hyc := subset_closure hy
    have h1 := hk s hs' y hyc
    have h2 := hVR s hs' y hyc
    rw [show (-(1 / 2 + 1 / 2 - 1) : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one,
      Real.norm_eq_abs] at h2
    have h3 := hS s ⟨hs'.1.le, hs'.2⟩ y hyc
    have h4 := (hs _ M b0 (fun y hy => indicator_of_notMem hy _) y hyc s hs').2.2
    rw [Real.norm_eq_abs] at h4
    have tri : |Φ s y| ≤ |k s y| + (|o.PR s (Ω.indicator (U 0)) y| + |o.VR Φ s y|)
        + |o.So (U 0) Φ s y| := by
      rw [e s hs' y hyc]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add le_rfl (abs_add_le _ _))) le_rfl)
    refine ⟨?_, fun hxy => ?_⟩
    · have : 0 ≤ E * M := by positivity
      linarith
    · have h5 := (abs_le.1 (abs_sd_sub_le (Ω := Ω) x y)).2
      have h6 := (hr _ M b0 y hy (by linarith) s hs').2
      have h7 : E * M * s ≤ E * M := mul_le_of_le_one_right (by positivity) hs'.2
      linarith
  refine ⟨D * 2 * N1 * Ib (1 / 2) 0 + D * 2 * (C * M * B) * Ib 0 (1 / 2), fun t ht => ?_⟩
  have ht0 := ht.1
  rw [(hun t ht).2 x hxc, So1, add_sub_cancel_left, V1]
  have := norm_time_le2 (F := EE n →L[ℝ] ℝ) (a := 1 / 2) (b := 0) (a' := 0) (b' := 1 / 2)
    (C := D * 2 * N1) (C' := D * 2 * (C * M * B)) (by norm_num) (by norm_num) le_rfl (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) ht0
    (f := fun s => o.P1 (t - s) (ex Ω Φ s) x) (fun s hs' => ?_)
  · refine this.trans (le_of_eq ?_)
    rw [show (1 - 1 / 2 - 0 : ℝ) = 1 / 2 by norm_num, show (1 - 0 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    ring
  · have hτ : 0 < t - s := by linarith [hs'.2]
    have hτ1 : t - s ≤ 1 := by linarith [hs'.1, ht.2]
    have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs'.1, by linarith [hs'.2, ht.2]⟩
    have b1 := o.bdd_ex hΦ hN hs1
    have p1 := (hG _ _ b1 ex_zero x hxc _ hτ).2.1
    have sp : 0 ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hs1.1.le _
    have tp : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hτ.le _
    have p2 := GA_far hd0 b1 hN10 (show 0 ≤ C * M * s ^ (-(1 / 2) : ℝ) by positivity) x
      (fun y hy => by
        by_cases hyΩ : y ∈ Ω
        · rw [ex, indicator_of_mem hyΩ]; exact (dens s hs1 y hyΩ).2 hy
        · rw [ex_zero y hyΩ, abs_zero]; exact hN10)
      (fun y => by
        by_cases hyΩ : y ∈ Ω
        · rw [ex, indicator_of_mem hyΩ]; exact (dens s hs1 y hyΩ).1
        · rw [ex_zero y hyΩ, abs_zero]; positivity) (show 0 < 18 * (t - s) by positivity)
    have wa : wA (t - s) ≤ 2 * (t - s) ^ (-(1 / 2) : ℝ) := by
      have := wA_le hτ hτ1
      rwa [Real.one_rpow, one_add_one_eq_two] at this
    have g0 := GA_nonneg (t := 18 * (t - s)) (by positivity) (ex Ω Φ s) x
    have e1 : (t - s) ^ (-(1 / 2) : ℝ) * (t - s) ≤ 1 := by
      have h1 : (t - s) ^ (-(1 / 2) : ℝ) * (t - s) = (t - s) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one (t - s), ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]
        norm_num
      rw [h1]
      exact Real.rpow_le_one hτ.le hτ1 (by norm_num)
    rw [neg_zero, Real.rpow_zero, Real.rpow_zero, mul_one, one_mul]
    have q0 : 0 ≤ D * 2 * (C * M * B) * s ^ (-(1 / 2) : ℝ) := by positivity
    calc _ ≤ D * wA (t - s) * GA (18 * (t - s)) (ex Ω Φ s) x := p1
      _ ≤ D * (2 * (t - s) ^ (-(1 / 2) : ℝ)) * (N1 + C * M * s ^ (-(1 / 2) : ℝ)
          * (cG n * (8 / d ^ 2) * (18 * (t - s)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left wa hD0) p2 g0 (by positivity)
      _ = D * 2 * N1 * (t - s) ^ (-(1 / 2) : ℝ) + D * 2 * (C * M * B) * s ^ (-(1 / 2) : ℝ)
          * ((t - s) ^ (-(1 / 2) : ℝ) * (t - s)) := by rw [hB]; ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left e1 q0
          linarith

/-- **initial trace of the gradient**: pointwise convergence almost everywhere -/
private theorem grad_tendsto {K Lg : ℝ} (hLg : 0 ≤ Lg)
    (H : o.Sol 1 U U1 U2 (fun _ _ => 0) (fun _ _ => 0) (fun s y => k s y - U s y))
    (ck : ContinuousOn (fun p : ℝ × EE n => k p.1 p.2) (Ioc 0 1 ×ˢ closure Ω))
    (hk : ∀ t ∈ Ioc 0 1, ∀ x ∈ closure Ω, |k t x| ≤ K) (hH : HolF Ω 1 (9 / 16) (1 / 32) k)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |U 0 x - U 0 y| ≤ Lg * ‖x - y‖) :
    ∀ᵐ x, x ∈ Ω → ∃ l, Tendsto (fun t => U1 t x) (𝓝[>] 0) (𝓝 l) := by
  have c0 : ContinuousOn (U 0) (closure Ω) := H.cU0 o zero_le_one
  obtain ⟨M, hM, hU⟩ := H.bound
  have hU0 := hU 0 ⟨le_rfl, zero_le_one⟩
  have b0 : Bdd (Ω.indicator (U 0)) M := o.bdd_ind c0 hU0
  have l0 : LipschitzOnWith ⟨Lg, hLg⟩ (U 0) (closure Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, dist_eq_norm]; exact hL x hx y hy
  obtain ⟨V0, hV0, eV0⟩ := l0.extend_real
  have hV : LipschitzWith ⟨Lg, hLg⟩ fun x => max (min (V0 x) M) (-M) :=
    (hV0.min_const M).max_const (-M)
  set V := fun x => max (min (V0 x) M) (-M) with hVd
  have bV : Bdd V M := ⟨hV.continuous.aestronglyMeasurable, fun y => abs_le.2
    ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩⟩
  have eV : ∀ y ∈ closure Ω, V y = U 0 y := fun y hy => by
    have h1 := abs_le.1 (hU0 y hy)
    rw [hVd]
    simp only
    rw [← eV0 hy, min_eq_left h1.2, max_eq_left h1.1]
  filter_upwards [hV.ae_differentiableAt (μ := (volume : Measure (EE n)))] with x hx hxΩ
  obtain ⟨l, hl⟩ := H1_tendsto bV hV hx
  refine ⟨l, ?_⟩
  obtain ⟨A, hA⟩ := o.grad_interior H ck hk hH hxΩ
  have hsd : 0 < signedDist Ω x := (o.dom.mem_iff).1 hxΩ
  obtain ⟨C, hC, h1⟩ := exists_far (n := n) hsd
  obtain ⟨E, hE, h2⟩ := o.exists_refl hsd
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, ‖U1 t x - H1 t V x‖
      ≤ A * t ^ (1 / 2 : ℝ) + (E * M * t + C * (M + |1| * M) * t) := by
    intro t ht
    have q1 := hA t ht
    have q2 := (h2 _ M b0 x hxΩ le_rfl t ht).1
    have q3 := h1 _ _ (bV.sub_mul b0 1) x (fun z hz => by
      have hz' : z ∈ Ω := o.mem_of_dist_lt (by rwa [norm_sub_rev])
      rw [indicator_of_mem hz', eV z (subset_closure hz'), one_mul, sub_self]) t ht
    rw [JH_sub_mul ht.1 bV b0, one_smul] at q3
    have q4 : ‖H1 t V x - H1 t (Ω.indicator (U 0)) x‖
        ≤ ‖JH t V x - JH t (Ω.indicator (U 0)) x‖ :=
      (norm_fst_le (JH t V x - JH t (Ω.indicator (U 0)) x).2).trans (norm_snd_le _)
    have e : U1 t x - H1 t V x = (U1 t x - o.P1 t (Ω.indicator (U 0)) x)
        + (o.M1 x (JH t (Ω.indicator (U 0)) (o.rho x))
          - (H1 t V x - H1 t (Ω.indicator (U 0)) x)) := by
      rw [Geo.P1]; abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add q1 ((norm_sub_le _ _).trans
      (add_le_add q2 (q4.trans q3))))
  have z : Tendsto (fun t : ℝ => A * t ^ (1 / 2 : ℝ) + (E * M * t + C * (M + |1| * M) * t))
      (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun t : ℝ => A * t ^ (1 / 2 : ℝ)
        + (E * M * t + C * (M + |1| * M) * t) := by
      have := Real.continuous_rpow_const (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      fun_prop
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have s : Tendsto (fun t => U1 t x - H1 t V x) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using key t ht
  have := s.add hl
  simpa using this

end Geo

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

section

set_option maxSynthPendingDepth 3

namespace Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

open MeasureTheory Real Filter Topology Set Laplacian
open WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
open scoped RealInnerProductSpace ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)

variable {n : ℕ} {Ω : Set (EE n)}

private lemma cont_swap0 {F : Type*} [TopologicalSpace F] {ψ : ℝ → EE n → F}
    (h : ∀ T, 0 < T → ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (Icc 0 T ×ˢ closure Ω)) :
    ContinuousOn (fun p : EE n × ℝ => ψ p.2 p.1) (closure Ω ×ˢ Ici 0) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have ht' : (0 : ℝ) ≤ t := ht
  have h2 : ContinuousWithinAt (fun p : ℝ × EE n => ψ p.1 p.2) (Ici 0 ×ˢ closure Ω) (t, x) :=
    (h (t + 1) (by linarith) (t, x) ⟨⟨ht', by simp⟩, hx⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((continuous_fst.tendsto (t, x)).eventually (Iio_mem_nhds (lt_add_one t)))]
        with p hp h using ⟨⟨hp.1, h.le⟩, hp.2⟩)
  exact h2.comp (f := Prod.swap) (x := (x, t)) continuous_swap.continuousWithinAt
    fun p hp => ⟨hp.2, hp.1⟩

private lemma cont_swap {F : Type*} [TopologicalSpace F] {ψ : ℝ → EE n → F}
    (h : ∀ T, 0 < T → ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (Ioc 0 T ×ˢ closure Ω)) :
    ContinuousOn (fun p : EE n × ℝ => ψ p.2 p.1) (closure Ω ×ˢ Ioi 0) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have ht' : (0 : ℝ) < t := ht
  have h2 : ContinuousWithinAt (fun p : ℝ × EE n => ψ p.1 p.2) (Ioi 0 ×ˢ closure Ω) (t, x) :=
    (h (t + 1) (by linarith) (t, x) ⟨⟨ht', by simp⟩, hx⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((continuous_fst.tendsto (t, x)).eventually (Iio_mem_nhds (lt_add_one t)))]
        with p hp h using ⟨⟨hp.1, h.le⟩, hp.2⟩)
  exact h2.comp (f := Prod.swap) (x := (x, t)) continuous_swap.continuousWithinAt
    fun p hp => ⟨hp.2, hp.1⟩

/-- the reverse change of the order of the variables -/
private lemma cont_back {F : Type*} [TopologicalSpace F] {ψ : ℝ → EE n → F} {S S' : Set ℝ}
    (hS : S ⊆ S')
    (h : ContinuousOn (fun p : EE n × ℝ => ψ p.2 p.1) (closure Ω ×ˢ S')) :
    ContinuousOn (fun p : ℝ × EE n => ψ p.1 p.2) (S ×ˢ closure Ω) :=
  h.comp (f := Prod.swap) continuous_swap.continuousOn fun _ hp => ⟨hp.2, hS hp.1⟩

private lemma clm_sum (p : EE n →L[ℝ] ℝ) : p = ∑ i, p (ei i) • ip n (ei i) := by
  ext v
  obtain ⟨a, rfl⟩ := exists_ip p
  have h := dot_ip a (ip n v)
  rw [dot] at h
  rw [ip_apply, real_inner_comm, ← ip_apply, ← h, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, ip_apply v, ip_apply (ei i) v, real_inner_comm v]

private lemma bil_sum (B : Bil n) :
    B = ∑ j, ∑ i, B (ei j) (ei i) • (ip n (ei j)).smulRight (ip n (ei i)) := by
  ext v w
  have hv : v = ∑ j, (ip n (ei j) v) • ei j := by
    obtain h := (sum_ei v).symm
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    congr 1
    rw [ip_apply, ei, EuclideanSpace.inner_single_left]
    simp
  conv_lhs => rw [hv, map_sum]
  rw [_root_.sum_apply, _root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, _root_.smul_apply, clm_sum (B (ei j)), _root_.sum_apply, _root_.sum_apply,
    _root_.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← clm_sum]
  simp only [_root_.smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  ring

private lemma cd2 {f : EE n → ℝ} {s : Set (EE n)} (hs : UniqueDiffOn ℝ s)
    (d1 : DifferentiableOn ℝ f s)
    (d2 : DifferentiableOn ℝ (fderivWithin ℝ f s) s)
    (c : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ f s) s) s) : ContDiffOn ℝ 2 f s := by
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f s) s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderivWithin hs]
    exact ⟨d2, by simp, contDiffOn_zero.2 c⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm,
    contDiffOn_succ_iff_fderivWithin hs]
  exact ⟨d1, by simp, h1⟩

private lemma dw_interior (hO : IsOpen Ω) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : ℝ → EE n → F) (t : ℝ) {x : EE n} (hx : x ∈ Ω) : dw Ω U t x = fderiv ℝ (U t) x :=
  fderivWithin_of_mem_nhds (mem_of_superset (hO.mem_nhds hx) subset_closure)

private lemma lap_eq (hO : IsOpen Ω) (U : ℝ → EE n → ℝ) (t : ℝ) {x : EE n} (hx : x ∈ Ω) :
    Δ (fun y => U t y) x = tr (dw Ω (dw Ω U) t x) := by
  have e : dw Ω (dw Ω U) t x = fderiv ℝ (fderiv ℝ (U t)) x := by
    rw [dw_interior hO _ t hx]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hO.mem_nhds hx] with y hy using dw_interior hO U t hy
  rw [e, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => U t y)
    (EuclideanSpace.basisFun (Fin n) ℝ), tr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp

private lemma inner_grad (hO : IsOpen Ω) (U V : ℝ → EE n → ℝ) (t : ℝ) {x : EE n} (hx : x ∈ Ω) :
    ⟪gradient (fun y => U t y) x, gradient (fun y => V t y) x⟫
      = dot (dw Ω V t x) (dw Ω U t x) := by
  have h : ∀ W : ℝ → EE n → ℝ, ip n (gradient (fun y => W t y) x) = dw Ω W t x := fun W => by
    rw [dw_interior hO W t hx]
    ext v
    rw [ip_apply, gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h U, ← h V, dot_ip, ip_apply]

namespace Geo

variable (o : Geo Ω)

/-- the spatial regularity of one component -/
private structure Reg (u : ℝ → EE n → ℝ) : Prop where
  c0 : ContinuousOn (fun p : EE n × ℝ => u p.2 p.1) (closure Ω ×ˢ Ici 0)
  c1 : ContinuousOn (fun p : EE n × ℝ => dw Ω u p.2 p.1) (closure Ω ×ˢ Ioi 0)
  c2 : ContinuousOn (fun p : EE n × ℝ => dw Ω (dw Ω u) p.2 p.1) (closure Ω ×ˢ Ioi 0)
  d1 : ∀ t, 0 < t → ∀ x ∈ closure Ω, HasFDerivWithinAt (u t) (dw Ω u t x) (closure Ω) x
  d2 : ∀ t, 0 < t → ∀ x ∈ closure Ω,
    HasFDerivWithinAt (dw Ω u t) (dw Ω (dw Ω u) t x) (closure Ω) x

variable {u : ℝ → EE n → ℝ}

include o in
private lemma hess_eq {t : ℝ} {x : EE n} (hx : x ∈ closure Ω)
    (d2 : HasFDerivWithinAt (dw Ω u t) (dw Ω (dw Ω u) t x) (closure Ω) x) (i j : Fin n) :
    hessWithin Ω (fun p => u p.2 p.1) t x i j = dw Ω (dw Ω u) t x (ei j) (ei i) := by
  have h := (((ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)).hasFDerivAt.comp_hasFDerivWithinAt
    x d2).fderivWithin (o.uniqueDiffOn x hx))
  have e : hessWithin Ω (fun p => u p.2 p.1) t x i j = fderivWithin ℝ
    (⇑(ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)) ∘ dw Ω u t) (closure Ω) x (ei j) := rfl
  rw [e, h]
  rfl

private lemma reg_of_cls {R : ℝ → EE n → ℝ} (H : ∀ T, 0 < T → o.Cls T u (dw Ω u) (dw Ω (dw Ω u)) R)
    :
    Reg (Ω := Ω) u where
  c0 := cont_swap0 fun T hT => (H T hT).c0
  c1 := cont_swap fun T hT => (H T hT).c1
  c2 := cont_swap fun T hT => (H T hT).c2
  d1 := fun t ht => (H t ht).d1 t ⟨ht, le_rfl⟩
  d2 := fun t ht => (H t ht).d2 t ⟨ht, le_rfl⟩

include o in
private lemma reg_of_classical {U : EE n × ℝ → ℝ} (c0 : ContinuousOn U (closure Ω ×ˢ Ici 0))
    (d : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => U (y, t)) (closure Ω))
    (g : ∀ i : Fin n, ContinuousOn (fun p : EE n × ℝ => gradWithin Ω U p.2 p.1 i)
      (closure Ω ×ˢ Ioi 0))
    (h : ∀ i j : Fin n, ContinuousOn (fun p : EE n × ℝ => hessWithin Ω U p.2 p.1 i j)
      (closure Ω ×ˢ Ioi 0)) : Reg (Ω := Ω) (fun t x => U (x, t)) := by
  have d1 : ∀ t, 0 < t → ∀ x ∈ closure Ω, HasFDerivWithinAt (fun x => U (x, t))
      (dw Ω (fun t x => U (x, t)) t x) (closure Ω) x := fun t ht x hx =>
    ((d t ht).differentiableOn two_ne_zero x hx).hasFDerivWithinAt
  have d2 : ∀ t, 0 < t → ∀ x ∈ closure Ω, HasFDerivWithinAt (dw Ω (fun t x => U (x, t)) t)
      (dw Ω (dw Ω (fun t x => U (x, t))) t x) (closure Ω) x := fun t ht x hx =>
    (((d t ht).fderivWithin o.uniqueDiffOn (m := 1)
      (by rw [one_add_one_eq_two])).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  refine ⟨c0, ?_, ?_, d1, d2⟩
  · refine (continuousOn_finsetSum (t := closure Ω ×ˢ Ioi (0 : ℝ)) Finset.univ fun i _ =>
      (g i).smul continuousOn_const (g := fun _ => ip n (ei i))).congr fun p _ => ?_
    exact clm_sum _
  · refine (continuousOn_finsetSum (t := closure Ω ×ˢ Ioi (0 : ℝ)) Finset.univ fun j _ =>
      continuousOn_finsetSum Finset.univ fun i _ => (h i j).smul continuousOn_const
        (g := fun _ => (ip n (ei j)).smulRight (ip n (ei i)))).congr fun p hp => ?_
    refine (bil_sum _).trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_)
    rw [← o.hess_eq hp.1 (d2 p.2 hp.2 p.1 hp.1) i j]
    rfl

/-- the pieces of the classical solution class for one component -/
private lemma pieces {R : ℝ → EE n → ℝ} (H : ∀ T, 0 < T → o.Cls T u (dw Ω u) (dw Ω (dw Ω u)) R) :
    (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (fun y => u t y) (closure Ω)) ∧
    (∀ x ∈ closure Ω, ContDiffOn ℝ 1 (fun s => u s x) (Ioi 0)) ∧
    (∀ i : Fin n, ContinuousOn (fun p : EE n × ℝ => gradWithin Ω (fun p => u p.2 p.1) p.2 p.1 i)
      (closure Ω ×ˢ Ioi 0)) ∧
    (∀ i j : Fin n, ContinuousOn
      (fun p : EE n × ℝ => hessWithin Ω (fun p => u p.2 p.1) p.2 p.1 i j)
      (closure Ω ×ˢ Ioi 0)) ∧
    ContinuousOn (fun p : EE n × ℝ => timeDeriv (fun p => u p.2 p.1) p.1 p.2)
      (closure Ω ×ˢ Ioi 0) ∧
    (∀ x ∈ closure Ω, ∀ t : ℝ, 0 < t → deriv (fun s => u s x) t = R t x) ∧
    (∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → (fderivWithin ℝ (fun y => u t y) (closure Ω) x)
      (gradient (signedDist Ω) x) = 0) := by
  have r := o.reg_of_cls H
  have cR : ContinuousOn (fun p : EE n × ℝ => R p.2 p.1) (closure Ω ×ˢ Ioi 0) :=
    cont_swap fun T hT => (H T hT).cR
  have dt : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => u s x) (R t x) t :=
    fun x hx t ht => (H (t + 1) (by linarith)).dt t ⟨ht, by linarith⟩ x hx
  refine ⟨fun t ht => ?_, fun x hx => ?_, fun i => ?_, fun i j => ?_, ?_,
    fun x hx t ht => (dt x hx t ht).deriv, fun x hx t ht => ?_⟩
  · refine cd2 o.uniqueDiffOn (fun x hx => (r.d1 t ht x hx).differentiableWithinAt)
      (fun x hx => (r.d2 t ht x hx).differentiableWithinAt) ?_
    exact r.c2.comp (f := fun x => (x, t)) (by fun_prop) fun x hx => ⟨hx, ht⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht => (dt x hx t ht).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 ?_⟩
    exact (cR.comp (f := fun s => (x, s)) (by fun_prop) fun s hs => ⟨hx, hs⟩).congr
      fun t ht => (dt x hx t ht).deriv
  · exact r.c1.clm_apply (continuousOn_const (c := (ei i : EE n)))
  · refine ((r.c2.clm_apply (continuousOn_const (c := (ei j : EE n)))).clm_apply
      (continuousOn_const (c := (ei i : EE n)))).congr fun p hp => ?_
    exact o.hess_eq hp.1 (r.d2 p.2 hp.2 p.1 hp.1) i j
  · exact cR.congr fun p hp => (dt p.1 hp.1 p.2 hp.2).deriv
  · have h := (H t ht).bU t ⟨ht, le_rfl⟩ x hx
    rw [o.nu_frontier hx] at h
    exact h

/-- a pure heat component of a competitor, as a solution in the strong sense -/
private lemma sol_heat {F : ℝ → EE n → ℝ} (r : Reg (Ω := Ω) u) {T : ℝ}
    (cF : ContinuousOn (fun p : ℝ × EE n => F p.1 p.2) (Ioc 0 T ×ˢ closure Ω))
    (ct : ∀ x ∈ closure Ω, ContDiffOn ℝ 1 (fun s => u s x) (Ioi 0))
    (e : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → deriv (fun s => u s x) t = Δ (fun y => u t y) x + F t x)
    (b : ∀ x ∈ frontier Ω, ∀ t : ℝ, 0 < t → (fderivWithin ℝ (fun y => u t y) (closure Ω) x)
      (gradient (signedDist Ω) x) = 0) :
    o.Sol T u (dw Ω u) (dw Ω (dw Ω u)) (fun _ _ => 0) (fun _ _ => 0) F where
  c0 := cont_back Icc_subset_Ici_self r.c0
  c1 := cont_back Ioc_subset_Ioi_self r.c1
  c2 := cont_back Ioc_subset_Ioi_self r.c2
  ch := continuousOn_const
  ch1 := continuousOn_const
  cF := cF
  d1 := fun t ht => r.d1 t ht.1
  d2 := fun t ht => r.d2 t ht.1
  dh := fun t ht x hx => hasFDerivWithinAt_const _ _ _
  eq := fun t ht x hx => by
    have d := ((ct x (subset_closure hx)).differentiableOn one_ne_zero t ht.1).differentiableAt
      (Ioi_mem_nhds ht.1)
    refine d.hasDerivAt.congr_deriv ?_
    rw [e x hx t ht.1, lap_eq o.dom.isOpen u t hx, tr_zero, add_zero]
  bU := fun t ht x hx => by
    rw [o.nu_frontier hx]; exact b x hx t ht.1
  bh := fun _ _ _ _ => rfl

include o in
/-- the initial trace of the gradient in `L^q` -/
private lemma grad_cauchy {v : ℝ → EE n → ℝ} {R : ℝ} (_hR : 0 ≤ R) (hn : 1 ≤ n) (r : Reg (Ω := Ω) v)
    (bg : ∀ t, 0 < t → ∀ x ∈ closure Ω, ‖dw Ω v t x‖ ≤ R)
    (lim : ∀ᵐ x, x ∈ Ω → ∃ l, Tendsto (fun t => dw Ω v t x) (𝓝[>] 0) (𝓝 l)) (q : ℝ)
    (hq : (n : ℝ) < q) (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < δ → 0 < t₂ → t₂ < δ → ∀ i : Fin n, eLpNorm
      (fun x => gradWithin Ω (fun p => v p.2 p.1) t₁ x i
        - gradWithin Ω (fun p => v p.2 p.1) t₂ x i)
      (ENNReal.ofReal q) (volume.restrict Ω) < ENNReal.ofReal ε := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by linarith
  have hO := o.dom.isOpen
  have ne : ∀ i : Fin n, ‖(ei i : EE n)‖ = 1 := fun i => by simp [ei]
  -- slices
  have cs : ∀ (i : Fin n) (t : ℝ), 0 < t → ContinuousOn (fun x => dw Ω v t x (ei i)) Ω :=
    fun i t ht => (r.c1.clm_apply (continuousOn_const (c := (ei i : EE n)))).comp
      (f := fun x => (x, t)) (by fun_prop) fun x hx => ⟨subset_closure hx, ht⟩
  have ms : ∀ (i : Fin n) (t s : ℝ), 0 < t → 0 < s → AEStronglyMeasurable
      (fun x => dw Ω v t x (ei i) - dw Ω v s x (ei i)) (volume.restrict Ω) := fun i t s ht hs =>
    ((cs i t ht).sub (cs i s hs)).aestronglyMeasurable hO.measurableSet
  have vf : (volume.restrict Ω) univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]; exact o.volume_ne_top
  have key : ∀ i : Fin n, Tendsto (fun p : ℝ × ℝ => ∫⁻ x in Ω,
      ‖dw Ω v p.1 x (ei i) - dw Ω v p.2 x (ei i)‖ₑ ^ q) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    intro i
    have pos : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, 0 < p.1 ∧ 0 < p.2 :=
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).prod_mk
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
    have h := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := volume.restrict Ω) (l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (f := fun _ => 0)
      (F := fun (p : ℝ × ℝ) x => ‖dw Ω v p.1 x (ei i) - dw Ω v p.2 x (ei i)‖ₑ ^ q)
      (fun _ => ENNReal.ofReal (R + R) ^ q) ?_ ?_ ?_ ?_
    · simpa using h
    · filter_upwards [pos] with p hp
      exact (ms i p.1 p.2 hp.1 hp.2).eNorm.pow_const q
    · filter_upwards [pos] with p hp
      filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
      refine ENNReal.rpow_le_rpow ?_ hq0.le
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
      · have := (dw Ω v p.1 x).le_opNorm (ei i)
        rw [ne, mul_one] at this
        exact this.trans (bg p.1 hp.1 x (subset_closure hx))
      · have := (dw Ω v p.2 x).le_opNorm (ei i)
        rw [ne, mul_one] at this
        exact this.trans (bg p.2 hp.2 x (subset_closure hx))
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top) vf
    · filter_upwards [ae_restrict_of_ae lim, ae_restrict_mem hO.measurableSet] with x hx hxΩ
      obtain ⟨l, hl⟩ := hx hxΩ
      have h1 : Tendsto (fun t => dw Ω v t x (ei i)) (𝓝[>] 0) (𝓝 (l (ei i))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (ei i : EE n)).continuous.tendsto l).comp hl
      have h2 := ((h1.comp tendsto_fst).sub (h1.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))))
      rw [sub_self] at h2
      have h3 := ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
        ((continuous_eNorm.tendsto (0 : ℝ)).comp h2)
      rw [eNorm_zero, ENNReal.zero_rpow_of_pos hq0] at h3
      exact h3
  have hε' : 0 < ENNReal.ofReal ε ^ q := ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε)
    ENNReal.ofReal_ne_top
  have ev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ i : Fin n, ∫⁻ x in Ω,
      ‖dw Ω v p.1 x (ei i) - dw Ω v p.2 x (ei i)‖ₑ ^ q < ENNReal.ofReal ε ^ q :=
    eventually_all.2 fun i => (key i).eventually (gt_mem_nhds hε')
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := eventually_prod_iff.1 ev
  obtain ⟨a, ha, ha'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hp1
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hp2
  refine ⟨min a b, lt_min ha hb, fun t₁ t₂ h1 h1' h2 h2' i => ?_⟩
  have m := ms i t₁ t₂ h1 h2
  have i1 := hp (ha' ⟨h1, h1'.trans_le (min_le_left _ _)⟩)
    (hb' ⟨h2, h2'.trans_le (min_le_right _ _)⟩) i
  change eLpNorm (fun x => dw Ω v t₁ x (ei i) - dw Ω v t₂ x (ei i)) _ _ < _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top m,
    ENNReal.toReal_ofReal hq0.le, one_div]
  exact (ENNReal.rpow_inv_lt_iff hq0).2 i1

end Geo

/-- **the theorem**, in the notation of the statement -/
private theorem main (hn : 1 ≤ n) (hΩ : IsSmoothBoundedDomain Ω) (f : ℝ → ℝ) (κ α : ℝ) (hκ : 0 ≤ κ)
    (hf_C1 : ContDiffOn ℝ 1 f (Set.Ici 0))
    (hf_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ f s) (hf_zero : f 0 = 0)
    (Kf : ℝ) (hKf : 0 < Kf) (hf_growth : ∀ s : ℝ, 1 ≤ s → f s ≤ Kf * s ^ α)
    (hα : α < 2 / (n : ℝ)) (u0 v0 w0 : EE n → ℝ) (hu0_cont : ContinuousOn u0 (closure Ω))
    (hu0_nonneg : ∀ x ∈ closure Ω, 0 ≤ u0 x) (hv0_mem : MemW1InftyOn Ω v0)
    (hv0_cont : ContinuousOn v0 (closure Ω)) (hv0_nonneg : ∀ x ∈ closure Ω, 0 ≤ v0 x)
    (hw0_cont : ContinuousOn w0 (closure Ω)) (hw0_nonneg : ∀ x ∈ closure Ω, 0 ≤ w0 x) :
    ∃ u v w : EE n × ℝ → ℝ, IsClassicalSolution Ω f κ u0 v0 w0 u v w ∧
      IsNonnegativeSolution Ω u v w ∧ IsBoundedSolution Ω u v w ∧
      ∀ u' v' w' : EE n × ℝ → ℝ, IsClassicalSolution Ω f κ u0 v0 w0 u' v' w' →
        IsNonnegativeSolution Ω u' v' w' → Set.EqOn u' u (closure Ω ×ˢ Set.Ici 0) ∧
          Set.EqOn v' v (closure Ω ×ˢ Set.Ici 0) ∧ Set.EqOn w' w (closure Ω ×ˢ Set.Ici 0) := by
  obtain ⟨r, col⟩ := exists_collar hn hΩ
  let o : Geo Ω := ⟨r, col⟩
  have hO := o.dom.isOpen
  obtain ⟨Lg, hLg, hL⟩ := o.exists_lip_v0 hv0_mem hv0_cont
  obtain ⟨R, u, v, w, hR, G⟩ := o.exists_glob hn hκ hf_C1 hf_nonneg hf_zero hKf hf_growth hα
    hu0_cont hv0_cont hw0_cont hu0_nonneg hv0_nonneg hw0_nonneg hLg hL
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := o.pieces G.cu
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := o.pieces G.cv
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := o.pieces G.cw
  have ru := o.reg_of_cls G.cu
  have rv := o.reg_of_cls G.cv
  have rw' := o.reg_of_cls G.cw
  have S1 := G.S 1 one_pos
  obtain ⟨M, hM⟩ : ∃ K : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closure Ω, |f (u t x) * w t x| ≤ K := by
    obtain ⟨L, hL0, h1, -⟩ := exists_lip_f hf_C1 R
    refine ⟨L * R, fun t ht x hx => ?_⟩
    obtain ⟨p1, -, p3⟩ := G.bd t ht.1.le x hx
    rw [abs_mul, abs_of_nonneg p3.1]
    exact mul_le_mul (h1 _ p1) p3.2 p3.1 hL0
  have lim := o.grad_tendsto hLg S1.sv S1.ck hM S1.kH (fun x hx y hy => by
    rw [S1.iv x hx, S1.iv y hy]; exact hL x hx y hy)
  refine ⟨fun p => u p.2 p.1, fun p => v p.2 p.1, fun p => w p.2 p.1,
    ⟨ru.c0, rv.c0, rw'.c0, fun t ht => (u1 t ht).mono subset_closure,
      fun t ht => (v1 t ht).mono subset_closure, fun t ht => (w1 t ht).mono subset_closure,
      u1, v1, w1, u2, v2, w2, u3, v3, w3, u4, v4, w4, u5, v5, w5,
      o.grad_cauchy hR hn rv G.bg lim, fun x hx t ht => ?_, fun x hx t ht => ?_,
      fun x hx t ht => ?_, u7, v7, w7, fun x hx => ⟨S1.iu x hx, S1.iv x hx, S1.iw x hx⟩⟩,
    fun x hx t ht => ?_, ?_, fun u' v' w' H N => ?_⟩
  · have e := u6 x (subset_closure hx) t ht
    simp only at e ⊢
    rw [e, lap_eq hO u t hx, lap_eq hO v t hx, inner_grad hO u v t hx, dot_comm (-(dw Ω v t x)),
      dot_neg_right, dot_comm (dw Ω u t x)]
    ring
  · have e := v6 x (subset_closure hx) t ht
    simp only at e ⊢
    rw [e, lap_eq hO v t hx]
    ring
  · have e := w6 x (subset_closure hx) t ht
    simp only at e ⊢
    rw [e, lap_eq hO w t hx]
    ring
  · obtain ⟨p1, p2, p3⟩ := G.bd t ht x hx
    exact ⟨p1.1, p2.1, p3.1⟩
  · -- boundedness
    refine ⟨R + (R + ∑ _i : Fin n, R) + R + 1, by positivity, fun t ht => ?_⟩
    have ms : ∀ {g : EE n → ℝ}, ContinuousOn g Ω → (∀ x ∈ Ω, |g x| ≤ R) →
        eLpNorm g ∞ (volume.restrict Ω) ≤ ENNReal.ofReal R := fun {g} cg bg => by
      rw [eLpNorm_exponent_top (cg.aestronglyMeasurable hO.measurableSet)]
      refine eLpNormEssSup_le_of_ae_bound ?_
      filter_upwards [ae_restrict_mem hO.measurableSet] with x hx using bg x hx
    have sl : ∀ {g : ℝ → EE n → ℝ}, Geo.Reg (Ω := Ω) g → ContinuousOn (fun y => g t y) Ω :=
      fun {g} rg => rg.c0.comp (f := fun x => (x, t)) (by fun_prop)
        fun x hx => ⟨subset_closure hx, ht.le⟩
    have bu := ms (sl ru) fun x hx => by
      obtain ⟨p1, -, -⟩ := G.bd t ht.le x (subset_closure hx)
      rw [abs_of_nonneg p1.1]; exact p1.2
    have bv := ms (sl rv) fun x hx => by
      obtain ⟨-, p1, -⟩ := G.bd t ht.le x (subset_closure hx)
      rw [abs_of_nonneg p1.1]; exact p1.2
    have bw := ms (sl rw') fun x hx => by
      obtain ⟨-, -, p1⟩ := G.bd t ht.le x (subset_closure hx)
      rw [abs_of_nonneg p1.1]; exact p1.2
    have pe : ∀ i : Fin n, ∀ x ∈ Ω, partialDeriv i (fun y => v t y) x = dw Ω v t x (ei i) :=
      fun i x hx => by rw [dw_interior hO v t hx]; rfl
    have bd : ∀ i : Fin n, eLpNorm (partialDeriv i (fun y => v t y)) ∞ (volume.restrict Ω)
        ≤ ENNReal.ofReal R := fun i => by
      refine ms ?_ fun x hx => ?_
      · refine ContinuousOn.congr (f := fun x => dw Ω v t x (ei i)) ?_ (pe i)
        exact (rv.c1.clm_apply (continuousOn_const (c := (ei i : EE n)))).comp
          (f := fun x => (x, t)) (by fun_prop) fun x hx => ⟨subset_closure hx, ht⟩
      · rw [pe i x hx]
        have h := (dw Ω v t x).le_opNorm (ei i)
        rw [show ‖(ei i : EE n)‖ = 1 by simp [ei], mul_one] at h
        exact h.trans (G.bg t ht x (subset_closure hx))
    have tot := add_le_add (add_le_add bu (add_le_add bv
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bd i))) bw
    refine tot.trans_lt ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hR, ← ENNReal.ofReal_add hR (by positivity),
      ← ENNReal.ofReal_add hR (by positivity), ← ENNReal.ofReal_add (by positivity) hR]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  · -- uniqueness
    obtain ⟨cu, cv, cw, -, -, -, du, dv, dw', tu, tv, tw, gu, gv, gw, hu, hv, hw, -, -, -, -,
      eu, ev, ew, bu, bv, bw, ini⟩ := H
    have Ru := o.reg_of_classical cu du gu hu
    have Rv := o.reg_of_classical cv dv gv hv
    have Rw := o.reg_of_classical cw dw' gw hw
    have st : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 < t → u t x = u' (x, t) ∧ v t x = v' (x, t) ∧
        w t x = w' (x, t) := by
      intro x hx t ht
      have c0u : ContinuousOn (fun p : ℝ × EE n => u' (p.2, p.1)) (Ioc 0 t ×ˢ closure Ω) :=
        cont_back (ψ := fun s y => u' (y, s)) (fun s hs => hs.1.le) cu
      have c0v : ContinuousOn (fun p : ℝ × EE n => v' (p.2, p.1)) (Ioc 0 t ×ˢ closure Ω) :=
        cont_back (ψ := fun s y => v' (y, s)) (fun s hs => hs.1.le) cv
      have c0w : ContinuousOn (fun p : ℝ × EE n => w' (p.2, p.1)) (Ioc 0 t ×ˢ closure Ω) :=
        cont_back (ψ := fun s y => w' (y, s)) (fun s hs => hs.1.le) cw
      have c1u := cont_back (S := Ioc 0 t) Ioc_subset_Ioi_self Ru.c1
      have c1v := cont_back (S := Ioc 0 t) Ioc_subset_Ioi_self Rv.c1
      have c2u := cont_back (S := Ioc 0 t) Ioc_subset_Ioi_self Ru.c2
      have c2v := cont_back (S := Ioc 0 t) Ioc_subset_Ioi_self Rv.c2
      have cf : ContinuousOn (fun p : ℝ × EE n => f (u' (p.2, p.1)) * w' (p.2, p.1))
          (Ioc 0 t ×ˢ closure Ω) :=
        (hf_C1.continuousOn.comp c0u fun p hp => (N p.2 hp.2 p.1 hp.1.1.le).1).mul c0w
      have Sv := o.sol_heat Rv (T := t) (F := fun s y => f (u' (y, s)) * w' (y, s) - v' (y, s))
        (cf.sub c0v) tv (fun x hx t ht => (ev x hx t ht).trans (by ring)) bv
      have Sw := o.sol_heat Rw (T := t) (F := fun s y => v' (y, s) - w' (y, s))
        (c0v.sub c0w) tw (fun x hx t ht => (ew x hx t ht).trans (by ring)) bw
      have Su : o.Sol t (fun s y => u' (y, s)) (dw Ω fun s y => u' (y, s))
          (dw Ω (dw Ω fun s y => u' (y, s)))
          (fun s y => -(u' (y, s) • dw Ω (fun s y => v' (y, s)) s y))
          (fun s y => -((dw Ω (fun s y => u' (y, s)) s y).smulRight
            (dw Ω (fun s y => v' (y, s)) s y) + u' (y, s) • dw Ω (dw Ω fun s y => v' (y, s)) s y))
          (fun s y => κ - f (u' (y, s)) * w' (y, s) - u' (y, s)) :=
        { c0 := cont_back (ψ := fun s y => u' (y, s)) Icc_subset_Ici_self cu
          c1 := c1u
          c2 := c2u
          ch := (c0u.smul c1v).neg
          ch1 := ((((ContinuousLinearMap.smulRightL ℝ (EE n)
            (EE n →L[ℝ] ℝ)).continuous.comp_continuousOn c1u).clm_apply c1v).add
            (c0u.smul c2v)).neg
          cF := (continuousOn_const.sub cf).sub c0u
          d1 := fun s hs => Ru.d1 s hs.1
          d2 := fun s hs => Ru.d2 s hs.1
          dh := fun s hs y hy => (((Ru.d1 s hs.1 y hy).smul (Rv.d2 s hs.1 y hy)).neg).congr_fderiv
            (by rw [add_comm])
          eq := fun s hs y hy => by
            have d := ((tu y (subset_closure hy)).differentiableOn one_ne_zero s
              hs.1).differentiableAt (Ioi_mem_nhds hs.1)
            refine d.hasDerivAt.congr_deriv ?_
            rw [eu y hy s hs.1, lap_eq hO (fun s y => u' (y, s)) s hy,
              lap_eq hO (fun s y => v' (y, s)) s hy,
              inner_grad hO (fun s y => u' (y, s)) (fun s y => v' (y, s)) s hy, ← neg_one_smul ℝ,
              tr_smul, tr_add', tr_smulRight, tr_smul, dot_comm (dw Ω (fun s y => u' (y, s)) s y)]
            ring
          bU := fun s hs y hy => by
            rw [o.nu_frontier hy]; exact bu y hy s hs.1
          bh := fun s hs y hy => by
            have h : dw Ω (fun s y => v' (y, s)) s y (gradient (signedDist Ω) y) = 0 :=
              bv y hy s hs.1
            rw [o.nu_frontier hy, _root_.neg_apply, _root_.smul_apply, h, smul_zero, neg_zero] }
      exact o.glob_unique hR hf_C1 G ht Su Sv Sw (fun y hy => (ini y hy).1)
        (fun y hy => (ini y hy).2.1) (fun y hy => (ini y hy).2.2)
        (fun s hs y hy => ⟨(N y hy s hs.1).1, (N y hy s hs.1).2.2⟩) ⟨ht, le_rfl⟩ hx
    have all : ∀ p ∈ closure Ω ×ˢ Ici (0 : ℝ), u' p = u p.2 p.1 ∧ v' p = v p.2 p.1 ∧
        w' p = w p.2 p.1 := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h | h
      · subst h
        obtain ⟨q1, q2, q3⟩ := ini x hx
        exact ⟨q1.trans (S1.iu x hx).symm, q2.trans (S1.iv x hx).symm, q3.trans (S1.iw x hx).symm⟩
      · obtain ⟨q1, q2, q3⟩ := st x hx t h
        exact ⟨q1.symm, q2.symm, q3.symm⟩
    exact ⟨fun p hp => (all p hp).1, fun p hp => (all p hp).2.1, fun p hp => (all p hp).2.2⟩

end Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness

end

namespace WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted

open Laplacian MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

/-- **Global boundedness of the chemotaxis May-Nowak model under mildly
saturated conversion.** Let `Ω ⊂ ℝⁿ` be a smooth bounded domain (`n ≥ 1`),
`κ ≥ 0`, and `f ∈ C^1([0,∞))` with `f ≥ 0`, `f(0) = 0` and
`f(s) ≤ K_f s^α` for all `s ≥ 1` for some `K_f > 0` and `α ∈ ℝ`. If
`α < 2/n` then for all nonnegative `u0 ∈ C^0(closure Ω)`,
`v0 ∈ W^{1,∞}(Ω)`, `w0 ∈ C^0(closure Ω)` the system
`u_t = Δu - ∇·(u∇v) - u - f(u)w + κ`,
`v_t = Δv - v + f(u)w`, `w_t = Δw - w + v` on `Ω × (0,∞)` with homogeneous
Neumann boundary conditions has a unique nonnegative global classical solution,
and it is bounded uniformly in time. In particular in one dimension even
superlinear `f(s) = s^α` with `α < 2` cannot blow up.

Smoothness is encoded by `C^∞` signed distance on a neighbourhood of `∂Ω` with
unit gradient (the inward normal); the Neumann condition is vanishing
`fderivWithin` on `closure Ω` paired with that gradient; `n ≥ 1` is supplied
since `2/n` needs it. The `W^{1,∞}` initial regularity uses weak derivatives;
the `W^{1,∞}` norm in the bound uses classical derivatives. Following the
source, `v0` is the continuous representative on `closure Ω` (hence
`ContinuousOn` and nonnegativity there). Classical solutions are jointly
`C^{2,1}` up to the boundary with `v ∈ C^0([0,∞); W^{1,q})` for `q > n`
(via Cauchy gradients at `t = 0`); uniqueness is equality on
`closure Ω × [0,∞)` (`Set.EqOn`).

Source: M. Fuest, "Boundedness enforced by mildly saturated conversion in a
chemotaxis-May-Nowak model for virus infection", arXiv (2018), system (P) and
Theorem 1.1 in Section 1, https://doi.org/10.48550/arXiv.1809.10960.
Published version: J. Math. Anal. Appl. 472(2) (2019), 1729-1740,
https://doi.org/10.1016/j.jmaa.2018.12.020. -/
public theorem exists_unique_globalBounded_of_subcritical {n : ℕ}
    (hn : 1 ≤ n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ : IsSmoothBoundedDomain Ω) (f : ℝ → ℝ) (κ α : ℝ) (hκ : 0 ≤ κ)
    (hf_C1 : ContDiffOn ℝ 1 f (Set.Ici 0))
    (hf_nonneg : ∀ s ∈ Set.Ici (0 : ℝ), 0 ≤ f s) (hf_zero : f 0 = 0)
    (Kf : ℝ) (hKf : 0 < Kf)
    (hf_growth : ∀ s : ℝ, 1 ≤ s → f s ≤ Kf * s ^ α)
    (hα : α < 2 / (n : ℝ))
    (u0 v0 w0 : EuclideanSpace ℝ (Fin n) → ℝ)
    (hu0_cont : ContinuousOn u0 (closure Ω))
    (hu0_nonneg : ∀ x ∈ closure Ω, 0 ≤ u0 x)
    (hv0_mem : MemW1InftyOn Ω v0)
    (hv0_cont : ContinuousOn v0 (closure Ω))
    (hv0_nonneg : ∀ x ∈ closure Ω, 0 ≤ v0 x)
    (hw0_cont : ContinuousOn w0 (closure Ω))
    (hw0_nonneg : ∀ x ∈ closure Ω, 0 ≤ w0 x) :
    ∃ u v w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsClassicalSolution Ω f κ u0 v0 w0 u v w ∧
      IsNonnegativeSolution Ω u v w ∧
      IsBoundedSolution Ω u v w ∧
      ∀ u' v' w' : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
        IsClassicalSolution Ω f κ u0 v0 w0 u' v' w' →
        IsNonnegativeSolution Ω u' v' w' →
          Set.EqOn u' u (closure Ω ×ˢ Set.Ici 0) ∧
          Set.EqOn v' v (closure Ω ×ˢ Set.Ici 0) ∧
          Set.EqOn w' w (closure Ω ×ˢ Set.Ici 0) :=
  Domains.Biology.Epidemiology.ChemotaxisMayNowakBoundedness.main hn hΩ f κ α hκ
    hf_C1 hf_nonneg hf_zero Kf hKf hf_growth hα u0 v0 w0 hu0_cont hu0_nonneg hv0_mem hv0_cont
    hv0_nonneg hw0_cont hw0_nonneg

end WantedExt.Biology.ChemotaxisMayNowakBoundednessWanted
