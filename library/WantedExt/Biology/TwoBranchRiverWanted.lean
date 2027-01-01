/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Fisher–KPP steady states on a river with two branches

One function on the real line represents both profiles: its restrictions to the two closed
half-lines share a value at zero, but need not have the same derivative there.
-/

@[expose] public section

namespace WantedExt.Biology.TwoBranchRiverWanted

open Filter Set Topology

namespace Internal

-- The upper branch lies to the left of zero. Both derivatives point downstream.
def IsSteadyState (βU βL aU aL α : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Iio 0) ∧ ContDiffOn ℝ 2 φ (Ioi 0) ∧
  (∀ x, φ x ∈ Ioo (0 : ℝ) 1) ∧ φ 0 = α ∧
  (∀ x < 0, -deriv (deriv φ) x + βU * deriv φ x = φ x - φ x ^ 2) ∧
  (∀ x > 0, -deriv (deriv φ) x + βL * deriv φ x = φ x - φ x ^ 2) ∧
  ∃ dU dL : ℝ, HasDerivWithinAt φ dU (Iic 0) 0 ∧ HasDerivWithinAt φ dL (Ici 0) 0 ∧
    aU * dU = aL * dL

-- The comparison function g describes the upstream tail up to a positive constant.
def HasShape (φ g : ℝ → ℝ) : Prop :=
  StrictMono φ ∧ Tendsto φ atBot (𝓝 0) ∧ Tendsto φ atTop (𝓝 1) ∧
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun x => φ x / g x) atBot (𝓝 C)

end Internal

/-- **Steady states of a two-branch river.** Let the speeds $\beta_U,\beta_L$ and areas $a_U,a_L$
be positive with $a_L\beta_L = a_U\beta_U$. A profile $0 < \varphi < 1$ is $C^2$ on each open
half-line and solves $-\varphi'' + \beta_i\varphi' = \varphi - \varphi^2$ with $i=U$ on the left
and $i=L$ on the right. At zero it has value $\alpha \in (0,1)$ and one-sided derivatives with
$a_U\varphi'(0^-) = a_L\varphi'(0^+)$. There are no such profiles if $\beta_U < 2$. If both
speeds are at least two, each $\alpha$ gives exactly one profile. If $\beta_U \ge 2 > \beta_L$,
there is a threshold $\alpha_0 \in (0,1)$ with exactly one profile for each
$\alpha \in [\alpha_0,1)$ and none below $\alpha_0$.

Every profile increases strictly from limit zero upstream to limit one downstream. As
$x \to -\infty$, its ratio to $e^{(\beta_U - \sqrt{\beta_U^2-4})x/2}$ (to $|x|e^x$ when
$\beta_U=2$) tends to a positive constant, except at the threshold $\alpha=\alpha_0$, where
the comparison function is $e^{(\beta_U + \sqrt{\beta_U^2-4})x/2}$ ($e^x$ when $\beta_U=2$).

Source: Yihong Du, Bendong Lou, Rui Peng and Maolin Zhou, *The Fisher-KPP equation over simple
graphs: varied persistence states in river networks*, Journal of Mathematical Biology (2020),
§1.1, Eqs. (1.4)–(1.10), Theorem 1.1. -/
theorem_wanted steadyState_classification (βU βL aU aL : ℝ)
    (hβU : 0 < βU) (hβL : 0 < βL) (haU : 0 < aU) (haL : 0 < aL)
    (hflow : aL * βL = aU * βU) :
    let steady := Internal.IsSteadyState βU βL aU aL
    let slow := fun x : ℝ => if βU = 2 then |x| * Real.exp x
      else Real.exp ((βU - Real.sqrt (βU ^ 2 - 4)) / 2 * x)
    let fast := fun x : ℝ => Real.exp ((βU + Real.sqrt (βU ^ 2 - 4)) / 2 * x)
    (βU < 2 → ∀ α ∈ Ioo (0 : ℝ) 1, ¬ ∃ φ, steady α φ) ∧
    (2 ≤ βU → 2 ≤ βL → ∀ α ∈ Ioo (0 : ℝ) 1,
      (∃! φ, steady α φ) ∧ ∀ φ, steady α φ → Internal.HasShape φ slow) ∧
    (2 ≤ βU → βL < 2 → ∃ α₀ ∈ Ioo (0 : ℝ) 1,
      (∀ α ∈ Ioo 0 α₀, ¬ ∃ φ, steady α φ) ∧
      ∀ α ∈ Ico α₀ 1, (∃! φ, steady α φ) ∧
        ∀ φ, steady α φ → Internal.HasShape φ (if α = α₀ then fast else slow))

end WantedExt.Biology.TwoBranchRiverWanted
