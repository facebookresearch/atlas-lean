/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.BMSSpikingNetwork
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.GDelta.Basic

/-!
# Genericity of periodic dynamics in the Beslon–Mazet–Soula network

This module states, as a target, a genericity theorem for the Beslon–Mazet–Soula network in the
form of the ATLAS roadmap page *Generic periodicity of the Beslon–Mazet–Soula spiking network*:
for $N \ge 1$ neurons, a fixed threshold $\theta > 0$ and a leak rate $0 \le \gamma < 1$, the
synaptic weights and external currents for which the ω-limit set touches the threshold set,
$d(\Omega, \mathcal S) = 0$, form a meagre set of Lebesgue measure zero. Cessac states the result
for parameters in a compact set (Theorem 3).

## Implementation notes

Weights and currents range over `(Fin N → Fin N → ℝ) × (Fin N → ℝ)`, that is
$\mathbb R^{N \times N} \times \mathbb R^N$, with the product topology and Lebesgue measure. The
source restricts them to a compact set $H \subseteq \mathbb R^{N^2 + N}$ carrying a probability
measure with a density, and calls a subset of $H$ non-generic when it is the complement of a
countable intersection of dense sets (topologically) or has measure zero. The statement here uses
the standard reading of the first notion, a meagre set (`IsMeagre`, contained in a countable
union of nowhere dense sets), and Lebesgue measure, both in the whole parameter space.

## References

* [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
  the spontaneous dynamics*][cessac2007discrete]
-/

public section

namespace Domains.Biology.Neuroscience.BMSSpikingNetwork

/-- **Generic positivity of the distance to the threshold in the Beslon–Mazet–Soula network.** Fix
$N \ge 1$ neurons, a threshold $\theta > 0$ and a leak rate $0 \le \gamma < 1$. For synaptic weights
$W = (W_{ij})$ and external currents $I^{\mathrm{ext}} = (I^{\mathrm{ext}}_i)$, let $F$ be the
update $F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$, with
$Z(x) = 1$ for $x \ge \theta$ and $Z(x) = 0$ otherwise; let $\mathcal M = [V_{\min}, V_{\max}]^N$
with $V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$; let
$\Omega$ be the union over $x \in \mathcal M$ of the sets of accumulation points of $F^t(x)$ as
$t \to \infty$; and let
$d(\Omega, \mathcal S) = \inf_{y \in \Omega} \inf_{t \ge 0} \min_i |F^t(y)_i - \theta|$ be the
distance of $\Omega$ to the threshold set $\mathcal S = \{V : V_i = \theta \text{ for some } i\}$.
The set of pairs $(W, I^{\mathrm{ext}}) \in \mathbb R^{N \times N} \times \mathbb R^N$ with
$d(\Omega, \mathcal S) = 0$ is meagre, that is contained in a countable union of nowhere dense sets,
and has Lebesgue measure zero.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.5, Theorem 3, p. 31)][cessac2007discrete], stated there for parameters
in a compact subset of $\mathbb R^{N^2 + N}$, with non-generic meaning the complement of a countable
intersection of dense sets, or of measure zero for a probability measure with a density (p. 30); the
form over all of $\mathbb R^{N \times N} \times \mathbb R^N$, with open dense sets, is the one of
the ATLAS roadmap page *Generic periodicity of the Beslon–Mazet–Soula spiking network*. -/
theorem_wanted generic_thresholdDist_pos {N : ℕ} [NeZero N] {θ γ : ℝ} (hθ : 0 < θ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsMeagre {q : (Fin N → Fin N → ℝ) × (Fin N → ℝ) |
        (⟨q.1, θ, γ, q.2⟩ : Network N).thresholdDist = 0} ∧
      MeasureTheory.volume {q : (Fin N → Fin N → ℝ) × (Fin N → ℝ) |
        (⟨q.1, θ, γ, q.2⟩ : Network N).thresholdDist = 0} = 0

end Domains.Biology.Neuroscience.BMSSpikingNetwork
