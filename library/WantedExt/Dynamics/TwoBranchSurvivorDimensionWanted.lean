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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import MathlibExt.Dynamics.TwoBranchSurvivor

/-!
# Hausdorff dimension of a two-branch survivor

The forward survivor of two disjoint compact intervals, each mapped over both by a continuously
differentiable interval map that expands by factors between `α > 1` and `β`, has Hausdorff
dimension between `log 2 / log β` and `log 2 / log α`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§11.7, Theorem 11.23,
  (11.58) and (11.60), p. 312)][teschl2012ode]
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Dynamics.TwoBranchSurvivorDimension

open Set
open MathlibExt.Dynamics.TwoBranchSurvivor (twoBranchSurvivor)

/-- **Hausdorff dimension bounds from expansion on two separated interval branches.** Let $I$ be
a real interval and $F$ a self-map of $I$ that is continuously differentiable on $I$. Suppose
$I_0, I_1 \subseteq I$ are disjoint nonempty compact intervals with $I_0 \cup I_1 \subseteq
F(I_0)$ and $I_0 \cup I_1 \subseteq F(I_1)$, and that $1 < \alpha \le |F'(x)| \le \beta$ for
every $x \in I_0 \cup I_1$, where $F'$ is the derivative of $F$ on $I$, one-sided at an end of
$I$. Let $K$ be the forward survivor (`twoBranchSurvivor F I₀ I₁`): the points whose iterates,
the point itself included, all lie in $I_0 \cup I_1$. Then
$$\frac{\log 2}{\log \beta} \le \dim_H K \le \frac{\log 2}{\log \alpha},$$
where $\dim_H$ is Mathlib's Hausdorff dimension in the Euclidean metric, which for subsets of
$\mathbb{R}$ is $\inf\{s \ge 0 : \mathcal{H}^s(K) = 0\}$ for the Hausdorff measures
$\mathcal{H}^s$.

Both intervals are taken nonempty: with two empty intervals every other hypothesis holds, the
survivor is empty, and the lower bound fails, for instance for $\alpha = \beta = 2$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§11.7,
Theorem 11.23, (11.58) and (11.60), p. 312)][teschl2012ode]. -/
theorem_wanted dimH_twoBranchSurvivor_bounds {I I₀ I₁ : Set ℝ} {F : ℝ → ℝ} {α β : ℝ}
    (hI : I.OrdConnected) (hFI : MapsTo F I I) (hF : ContDiffOn ℝ 1 F I)
    (hI₀ : IsCompact I₀) (hI₀c : I₀.OrdConnected) (hI₀n : I₀.Nonempty)
    (hI₁ : IsCompact I₁) (hI₁c : I₁.OrdConnected) (hI₁n : I₁.Nonempty)
    (hI₀I : I₀ ⊆ I) (hI₁I : I₁ ⊆ I) (hdisj : Disjoint I₀ I₁)
    (hF₀ : I₀ ∪ I₁ ⊆ F '' I₀) (hF₁ : I₀ ∪ I₁ ⊆ F '' I₁) (hα : 1 < α)
    (hderiv : ∀ x ∈ I₀ ∪ I₁, α ≤ |derivWithin F I x| ∧ |derivWithin F I x| ≤ β) :
    ENNReal.ofReal (Real.log 2 / Real.log β) ≤ dimH (twoBranchSurvivor F I₀ I₁) ∧
      dimH (twoBranchSurvivor F I₀ I₁) ≤ ENNReal.ofReal (Real.log 2 / Real.log α)

end WantedExt.Dynamics.TwoBranchSurvivorDimension
