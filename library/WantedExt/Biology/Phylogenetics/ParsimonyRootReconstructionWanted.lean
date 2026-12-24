/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.ParsimonyRootReconstruction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Root reconstruction by parsimony under weighted two-state substitution

A statement-only request: on the infinite complete binary tree under the Cavender–Farris–Neyman
model, the reconstruction accuracy of parsimony is bounded away from $1/2$ uniformly over the
cutsets when the edge weights have a positive infimum and a weighted branching number above
$3/2$, in particular when every substitution probability is at most some $p_* < 1/8$, and, with
high probability, when the weights are independent and identically distributed with mean above
$3/4$, as [Roch and Wang][roch2017parsimony] prove. That the hypotheses of the first statement
follow from those of the second is
`Domains.Biology.Phylogenetics.ParsimonyRootReconstruction.branching_hypotheses_of_le`.

## References

* [S. Roch and K.-C. Wang, *Sufficient condition for root reconstruction by parsimony on binary
  trees with general weights*][roch2017parsimony]
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.ParsimonyRootReconstructionWanted

open Domains.Biology.Phylogenetics.ParsimonyRootReconstruction
open MeasureTheory ProbabilityTheory

universe u

/-- **Parsimony reconstructs the root state under heterogeneous two-state substitution.** On the
infinite complete binary tree rooted at $\rho$, with a weight $\theta_z$ on the edge into each
vertex $z \ne \rho$, a *cutset* (`IsCutset`) is a finite set $\pi$ of vertices that every infinite
path from $\rho$ visits, no proper subset doing so. For weights in $[0, 1]$, the reconstruction
accuracy $\mathrm{RA}^\pi$ (`reconstructionAccuracy`) is the probability that parsimony returns
the root state from the states on $\pi$, when the root state is uniform, each child copies its
parent's state with probability $\theta_z$ and is otherwise drawn uniformly (the
Cavender–Farris–Neyman model), and parsimony returns the unique state of Fitch's root set, or a
uniformly random state when that set is $\{0, 1\}$.

Deterministic weights (Theorem 1): if $\theta_z \in [0, 1]$ for every $z \ne \rho$,
$\theta_* = \inf_{z \ne \rho} \theta_z > 0$ and

$$\sup\Big\{\kappa > 0 : \inf_\pi \sum_{x \in \pi}
\prod_{\rho \ne z \le x} \kappa^{-1}\theta_z > 0\Big\} > \frac32,$$

where $\pi$ ranges over the cutsets (`IsCutset`) and $z$ over the vertices other than $\rho$ on
the path from $\rho$ to $x$, $x$ included, then $\inf_\pi \mathrm{RA}^\pi > 1/2$. In particular
(Corollary 1), if $\theta_z \in [0, 1]$ and the substitution probability $p_z = (1 - \theta_z)/2$
is at most some $p_* < 1/8$ for every $z \ne \rho$, then $\inf_\pi \mathrm{RA}^\pi > 1/2$.

Random weights (Theorem 2): if the weights $\theta_z$, $z \ne \rho$, are independent random
variables, each with the same law $\Theta$ on $(0, 1]$, whose mean $\mu$ satisfies $\mu > 3/4$,
then for every $\delta > 0$ there is $\varepsilon > 0$ such that
$\inf_\pi \mathrm{RA}^\pi > \frac12 (1 + \varepsilon)$ with probability at least $1 - \delta$.

Source: [S. Roch and K.-C. Wang, *Sufficient condition for root reconstruction by parsimony on
binary trees with general weights* (the setting, p. 1; Definition 1, the Cavender–Farris model,
the parsimony estimator, Theorem 1 and condition (1), p. 2; Definition 2, Corollary 1 and
Theorem 2, p. 3)][roch2017parsimony], whose setting takes the weights in $[0, 1]$. -/
public theorem_wanted parsimony_reconstructs_root :
    (∀ θ : List Bool → ℝ, (∀ z, z ≠ [] → θ z ∈ Set.Icc 0 1) →
      0 < (⨅ z : {z : List Bool // z ≠ []}, θ z) →
      3 / 2 < sSup {κ : ℝ | 0 < κ ∧ 0 < ⨅ π : {π : Finset (List Bool) // IsCutset π},
        ∑ x ∈ π.1, ∏ i ∈ Finset.range x.length, κ⁻¹ * θ (x.take (i + 1))} →
      1 / 2 < ⨅ π : {π : Finset (List Bool) // IsCutset π}, reconstructionAccuracy θ π) ∧
    (∀ (θ : List Bool → ℝ) (p : ℝ), (∀ z, z ≠ [] → θ z ∈ Set.Icc 0 1) →
      (∀ z, z ≠ [] → (1 - θ z) / 2 ≤ p) → p < 1 / 8 →
      1 / 2 < ⨅ π : {π : Finset (List Bool) // IsCutset π}, reconstructionAccuracy θ π) ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (θ : Ω → List Bool → ℝ) (Θ : Measure ℝ) [IsProbabilityMeasure Θ],
      (∀ z, z ≠ [] → Measurable fun ω => θ ω z) →
      iIndepFun (fun (z : {z : List Bool // z ≠ []}) ω => θ ω z.1) P →
      (∀ z, z ≠ [] → P.map (fun ω => θ ω z) = Θ) →
      Θ (Set.Ioc 0 1) = 1 →
      3 / 4 < ∫ t, t ∂Θ →
      ∀ δ > 0, ∃ ε > 0, ENNReal.ofReal (1 - δ) ≤
        P {ω | 1 / 2 * (1 + ε) < ⨅ π : {π : Finset (List Bool) // IsCutset π},
          reconstructionAccuracy (θ ω) π}

end WantedExt.Biology.Phylogenetics.ParsimonyRootReconstructionWanted
