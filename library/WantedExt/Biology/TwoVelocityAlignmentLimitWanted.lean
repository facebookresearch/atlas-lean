/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.TwoVelocityAlignment
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.TwoVelocityAlignmentLimitWanted

open MeasureTheory Set
open TwoVelocityAlignment (velocity collision)

/-- `f` is a nonnegative mild solution on `[0, T]` of the hyperbolically scaled problem
`ε (∂_t f_j + j ∂_x f_j) = collision γ f_j f_{-j}`, `j = ±1`, with initial datum `F`, on the
one-dimensional torus read as `1`-periodic functions on `ℝ`. The two orientations are the two values
of `Bool`, of velocity `+1` for `true` and `-1` for `false`, and `!j` is opposite to `j`; the
turning term is `collision`. Integrating along the characteristic `s ↦ x - velocity j * (t - s)`
turns the equation into the integral form below, which needs no derivative of `f` and keeps its
meaning at `ε = 0`. Each component is jointly continuous in time and space on `[0, T] × ℝ`, and the
turning term is interval integrable along every characteristic, so the integral is the actual one
and not the default value `0`. -/
def IsMildSolution (γ ε T : ℝ) (F : Bool → ℝ → ℝ) (f : ℝ → Bool → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, ∀ j, Continuous (f t j) ∧ Function.Periodic (f t j) 1 ∧
      ∀ x, 0 ≤ f t j x) ∧
    (∀ j, ContinuousOn (fun p : ℝ × ℝ => f p.1 j p.2) (Icc (0 : ℝ) T ×ˢ univ)) ∧
    (∀ j x, f 0 j x = F j x) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ j x,
      IntervalIntegrable
        (fun s => collision γ (f s j (x - velocity j * (t - s)))
          (f s (!j) (x - velocity j * (t - s))))
        volume 0 t ∧
      ε * (f t j x - F j (x - velocity j * t)) =
        ∫ s in (0 : ℝ)..t,
          collision γ (f s j (x - velocity j * (t - s))) (f s (!j) (x - velocity j * (t - s)))

/-- `h` is an initial layer solution for sensitivity `γ`, total density `ϱ₀` and initial value
`h₀`: for each `x`, the function `τ ↦ h τ x` starts at `h₀ x` and solves on `[0, ∞)` the ordinary
differential equation `∂_τ h = collision γ h (ϱ₀ - h)`, the space-homogeneous dynamics of the
minority orientation at the conserved total density `ϱ₀`, in the stretched time `τ = t / ε`. The
right side is `((ϱ₀ - h) h ^ γ - h (ϱ₀ - h) ^ γ) / ((ϱ₀ - h) ^ γ + h ^ γ)` where `ϱ₀ x > 0`, and
it is zero where `ϱ₀ x ≤ 0`. -/
def IsLayerSolution (γ : ℝ) (ϱ₀ h₀ : ℝ → ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, h 0 x = h₀ x) ∧
    ∀ x, ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun σ => h σ x) (collision γ (h τ x) (ϱ₀ x - h τ x)) (Ici (0 : ℝ)) τ

/-- The bulk term of the aligned picture for the majority orientation `k` and total initial
density `ϱ₀`: all the mass is transported rigidly in the direction `k`, so the `k`-component is
`ϱ₀ (x - velocity k * t)` and the other component vanishes. -/
noncomputable def bulk (k : Bool) (ϱ₀ : ℝ → ℝ) (t : ℝ) (j : Bool) (x : ℝ) : ℝ :=
  if j = k then ϱ₀ (x - velocity k * t) else 0

/-- The initial layer term of the aligned picture, in the stretched time `τ = t / ε`: the layer
solution `h` is subtracted from the majority orientation `k` and added to the minority one. -/
def layerTerm (k : Bool) (h : ℝ → ℝ → ℝ) (τ : ℝ) (j : Bool) (x : ℝ) : ℝ :=
  if j = k then -h τ x else h τ x

/-- **Aligned hyperbolic limit of the two-velocity kinetic alignment model.** Fix a sensitivity
`γ > 1`, a lower bound `μ > 0`, a horizon `T > 0` and an orientation `k`. There is a dominance
constant `cγ > 0` such that for every initial datum `F` that is nonnegative, `1`-periodic and
twice continuously differentiable in space, with the minority orientation bounded below,
`F (!k) ≥ μ > 0`, and with the majority orientation dominating, `min F k ≥ cγ * max F (!k)`,
written here as `cγ * F (!k) y ≤ F k x` for all `x` and `y`, there are `ε₀ > 0`, an error
constant `cT ≥ 0` and a decay rate `δ > 0` with: the initial layer problem at the total density
`ϱ₀ = F true + F false` with initial value `F (!k)` has a solution `h`, which is positive and
decays as `F (!k) x * exp (-δ τ)`, uniformly in `x`; and for every `ε ∈ (0, ε₀)` the Cauchy
problem for the hyperbolically scaled equation has a nonnegative mild solution `f` on `[0, T]`
that the bulk transport and that layer approximate to order `ε`.

The statement follows the page's two corrections of the source's printed formulas: the bulk term
transports the total density `ϱ₀ = F true + F false`, not `F k`, and the layer equation runs at
that same total density, which the space-homogeneous dynamics conserve. Four further points of
form: the torus is read as `1`-periodic functions on `ℝ`, as the source reads it; the dominance
constant is chosen before the initial datum, as in the source's proof, where it depends on `γ`
alone, since choosing it after the datum would let an unsatisfiable dominance hypothesis carry
the statement; the source's range `ε ∈ [0, ε₀)` is narrowed to `ε ∈ (0, ε₀)`, since the
stretched time `t / ε` of the layer term needs a positive `ε`; and the error is bounded
componentwise and pointwise rather than in the source's norm `‖g‖ = ∑_j sup_x |g (j, x)|`, which
is the same statement up to the value of the existentially quantified `cT`. The layer solution
is asserted to exist rather than assumed, so that the estimate is not vacuous; the source's
Lemma 5.1 also gives its uniqueness and, for continuously differentiable data, a decay estimate
for its space derivative, neither of which is stated here.

Here one constant `cγ`, chosen from `γ`, `μ`, `T` and `k` alone, serves all data, with no upper
bound on the minority orientation and no bound on the derivatives of the data. A statement that
fixes such bounds before the constant is a different one; neither is proved here.

Source: Jacek Banasiak and Mirosław Lachowicz, "On a macroscopic limit of a kinetic model of
alignment", Mathematical Models and Methods in Applied Sciences 23(14) (2013), 2647–2670,
https://doi.org/10.1142/s0218202513500425; read as arXiv:1207.2643, whose numbering is used
here: Section 2 (model), equations (41) and (42) for the initial layer problem, Lemma 5.1 and
Theorem 5.2. -/
theorem_wanted aligned_hyperbolic_limit (γ μ T : ℝ) (k : Bool)
    (hγ : 1 < γ) (hμ : 0 < μ) (hT : 0 < T) :
    ∃ cγ > 0, ∀ F : Bool → ℝ → ℝ,
      (∀ j, Function.Periodic (F j) 1) → (∀ j, ContDiff ℝ 2 (F j)) →
      (∀ j x, 0 ≤ F j x) → (∀ x, μ ≤ F (!k) x) → (∀ x y : ℝ, cγ * F (!k) y ≤ F k x) →
        ∃ ε₀ > 0, ∃ cT ≥ 0, ∃ δ > 0, ∃ h : ℝ → ℝ → ℝ,
          IsLayerSolution γ (fun x => F true x + F false x) (F (!k)) h ∧
          (∀ τ ∈ Ici (0 : ℝ), ∀ x, 0 < h τ x ∧ h τ x ≤ F (!k) x * Real.exp (-δ * τ)) ∧
          ∀ ε ∈ Ioo 0 ε₀, ∃ f : ℝ → Bool → ℝ → ℝ, IsMildSolution γ ε T F f ∧
            ∀ t ∈ Icc (0 : ℝ) T, ∀ j x,
              |f t j x - bulk k (fun y => F true y + F false y) t j x
                  - layerTerm k h (t / ε) j x| ≤ cT * ε

end WantedExt.Biology.TwoVelocityAlignmentLimitWanted
