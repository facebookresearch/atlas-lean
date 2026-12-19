/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace MathlibExt.Economics.StaticCompetitiveSearchWanted

open Set Filter MeasureTheory
open scoped Topology NNReal

/-- **Worker meeting rate with a prescribed value at infinite tightness.**
Real-valued rate as a function of tightness: `m` on finite `θ`, and the
supplied endpoint `mTop` at `θ = ∞`. `mTop` need not be the limit of `m`,
and the bare function is not necessarily probability-valued; the limit and
probability interpretations belong to the equilibrium model. -/
noncomputable def workerMeet (m : ℝ → ℝ) (mTop : ℝ) : ENNReal → ℝ :=
  fun θ => WithTop.recTopCoe mTop (fun r : ℝ≥0 => m r) θ

/-- **Employer meeting rate at finite and infinite tightness.**
Real-valued rate `m(θ)/θ`, with the page's conventions: the right derivative
`m'(0)` at `θ = 0` and `0` at `θ = ∞`. The bare function is not necessarily
probability-valued; the probability interpretation belongs to the equilibrium
model. -/
noncomputable def employerMeet (m : ℝ → ℝ) : ENNReal → ℝ :=
  fun θ => WithTop.recTopCoe 0
    (fun r : ℝ≥0 => if r = 0 then derivWithin m (Ici 0) 0 else m r / r) θ

/-- **Worker surplus integrated up to the hiring cutoff.**
The oriented integral of `(w - v - b) * f v` from the lower bound `vLo` to
the hiring cutoff `c`; it represents expected surplus when `f` is the
disutility density. -/
noncomputable def workerSurplus (w b vLo : ℝ) (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ v in vLo..c, (w - v - b) * f v

/-- **Static competitive search economy with private match-specific disutility.**
A unit mass of risk-neutral workers (all initially unemployed) and a large mass
of risk-neutral employers meet in a one-period labor market. Posting a vacancy
costs `k > 0`; a match produces `y`; an unemployed worker gets `b ≥ 0` with
`y - vLo > b`. Each worker privately draws a match-specific disutility `v` from
the distribution function `F` on `ℝ`, with `F v = 0` below `vLo`, `F vLo = 0`,
and `F v = 1` at and above `vHi` (`vLo < vHi`); on `[vLo, vHi]`, `F` has
one-sided density `f > 0` relative to the closed interval
(`HasDerivWithinAt` on `Icc vLo vHi`, one-sided at the endpoints, so the
uniform distribution satisfies it), and the hazard ratio `F / f` has strictly
positive within-interval derivative on the whole closed interval, one-sided at
the endpoints (monotone hazard rate condition).
Search is directed over posted wages `w ≥ 0`: in the submarket with tightness
`θ`, a worker meets a firm with probability `m θ` and a firm meets a worker
with probability `m θ / θ`, where `m : [0, ∞) → [0, 1]` satisfies
`m θ ≤ min θ 1` and is continuous with `m' > 0` and `m'' < 0` on all of
`[0, ∞)` including `0`, stated with within-domain derivatives on `Ici 0`
(right derivatives at `0`, so no condition is imposed on any extension to
negative tightness). At `θ = 0` the employer probability means `m'(0)`
(here the right derivative), at `θ = ∞` it means `0`, and `mTop` is the limit
of `m` at infinity; these conventions at `θ ∈ {0, ∞}` and for `m(∞)` are the
page's reading. A worker of type `v` who meets a firm offering `w` accepts if
and only if `w - v ≥ b`.

This predicate holds exactly when the parameters form the environment above and
`(W, Vhat, Theta, U)` is a competitive search equilibrium: posted wages `W`,
hiring cutoffs `Vhat`, tightnesses `Theta` and utility level `U ≥ 0` satisfying
profit maximization with free entry, optimal application (with complementary
slackness, and `U` the attained maximum worker value over `W`, or `b` when no
wage is posted), and the optimal acceptance cutoff `Vhat w = w - b`.
`Vhat` and `Theta` are total on the reals; every equilibrium condition
quantifies only over `w ≥ 0`, so their values at negative wages are
unrestricted.

The density is taken to vanish at every point outside `[vLo, vHi]` (the
source's full support on `[vLo, vHi]`); the maximum over posted wages is stated
with attainment (`IsGreatest`); the `dF` integrals are stated via the density
`f` together with `F vLo = 0`, so no endpoint atom is missed.

Source: V. Guerrieri, "Inefficient unemployment dynamics under asymmetric
information", Journal of Political Economy 116(4):667–708, 2008,
https://doi.org/10.1086/591910 (version read: the typeset journal article on the
author's site,
https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf):
Section II (environment, matching frictions, employment contracts and the
acceptance rule (1)) and Definition 1. -/
def_wanted staticCompetitiveSearchEquilibrium
    (k y b vLo vHi : ℝ) (F f m : ℝ → ℝ) (mTop : ℝ)
    (W : Set ℝ) (Vhat : ℝ → ℝ) (Theta : ℝ → ENNReal) (U : ℝ) :
    { eq : Prop // eq ↔
      (0 < k ∧
      0 ≤ b ∧
      b < y - vLo ∧
      vLo < vHi ∧
      (∀ v, v < vLo → F v = 0) ∧
      F vLo = 0 ∧
      (∀ v, vHi ≤ v → F v = 1) ∧
      DifferentiableOn ℝ F (Icc vLo vHi) ∧
      (∀ v ∈ Icc vLo vHi, HasDerivWithinAt F (f v) (Icc vLo vHi) v ∧ 0 < f v) ∧
      (∀ v ∉ Icc vLo vHi, f v = 0) ∧
      (∀ v ∈ Icc vLo vHi,
        DifferentiableWithinAt ℝ (fun u => F u / f u) (Icc vLo vHi) v ∧
        0 < derivWithin (fun u => F u / f u) (Icc vLo vHi) v) ∧
      (∀ θ, 0 ≤ θ → m θ ∈ Icc 0 1) ∧
      (∀ θ, 0 ≤ θ → m θ ≤ min θ 1) ∧
      ContinuousOn m (Ici 0) ∧
      (∀ θ ∈ Ici 0,
        DifferentiableWithinAt ℝ m (Ici 0) θ ∧ 0 < derivWithin m (Ici 0) θ) ∧
      (∀ θ ∈ Ici 0,
        DifferentiableWithinAt ℝ (fun u => derivWithin m (Ici 0) u) (Ici 0) θ ∧
        derivWithin (fun u => derivWithin m (Ici 0) u) (Ici 0) θ < 0) ∧
      Tendsto m atTop (nhds mTop) ∧
      W ⊆ Ici 0 ∧
      0 ≤ U ∧
      (∀ w, 0 ≤ w →
        employerMeet m (Theta w) * F (Vhat w) * (y - w) - k ≤ 0 ∧
        (w ∈ W → employerMeet m (Theta w) * F (Vhat w) * (y - w) - k = 0)) ∧
      (∀ w, 0 ≤ w →
        U ≥ workerMeet m mTop (Theta w) * workerSurplus w b vLo f (Vhat w) + b ∧
        (workerMeet m mTop (Theta w) < 1 →
          U = workerMeet m mTop (Theta w) * workerSurplus w b vLo f (Vhat w) + b)) ∧
      ((W = ∅ → U = b) ∧
        (W.Nonempty →
          IsGreatest
            ((fun w' =>
              workerMeet m mTop (Theta w') * workerSurplus w' b vLo f (Vhat w') + b) '' W)
            U)) ∧
      (∀ w, 0 ≤ w → Vhat w = w - b)) }

end MathlibExt.Economics.StaticCompetitiveSearchWanted
