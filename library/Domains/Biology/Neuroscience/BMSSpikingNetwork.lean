/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# The Beslon–Mazet–Soula spiking network

The Beslon–Mazet–Soula model is a network of $N$ leaky integrate-and-fire neurons in discrete
time. The membrane potentials $V_i$ are updated synchronously by $V(t + 1) = F(V(t))$, where
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$ and $Z(x)$ is $1$
when $x \ge \theta$ (the neuron fires and is reset) and $0$ otherwise. On each set of potentials
with a fixed firing pattern, $F$ is affine with diagonal linear part $\gamma (1 - Z(V_i))$.

This file defines the phase space $\mathcal M = [V_{\min}, V_{\max}]^N$, which $F$ maps into
itself when $0 \le \gamma < 1$, the ω-limit set $\Omega$ of $\mathcal M$, the distance
$d(\Omega, \mathcal S)$ of its orbits to the threshold set
$\mathcal S = \{V : V_i = \theta \text{ for some } i\}$, the largest asymptotic potential $V^{+}$,
ghost orbits and raster plots.

## Main results

* `Network.neural_death`: for $N \ge 1$ and $0 \le \gamma < 1$, if $V^{+} < \theta$, then
  $V^{+} = \max_i I^{\mathrm{ext}}_i / (1 - \gamma)$, $d(\Omega, \mathcal S) = \theta - V^{+}$
  and $\Omega$ is a single fixed point at which no neuron fires.
* `Network.trichotomy`: for $N \ge 1$ and $0 \le \gamma < 1$, exactly one of the following
  holds: $V^{+} < \theta$; $d(\Omega, \mathcal S) > 0$ and $V^{+} > \theta$;
  $d(\Omega, \mathcal S) = 0$. Moreover, $d(\Omega, \mathcal S) = 0$ implies $V^{+} \ge \theta$.
* `Network.omegaSet_finite_periodic_stable`: for $0 \le \gamma < 1$, if
  $d(\Omega, \mathcal S) > 0$, then $\Omega$ is finite, $F$ maps $\Omega$ into itself, every
  point of $\Omega$ is periodic, every point within distance $d(\Omega, \mathcal S)$ of a point
  $y \in \Omega$ approaches the orbit of $y$ at rate $\gamma^t$, and distinct points of $\Omega$
  have distinct raster plots.
* `Network.eventually_periodic_raster`: for $0 \le \gamma < 1$, if $d(\Omega, \mathcal S) > 0$,
  then every orbit from $\mathcal M$ approaches the orbit of a point of $\Omega$ and has an
  eventually periodic raster plot.
* `Network.isGhostOrbit_of_critical_current`: for one neuron with $W_{11} = 0$, $\theta > 0$,
  $0 < \gamma < 1$ and $I^{\mathrm{ext}}_1 = \theta (1 - \gamma)$, the set $\Omega$ contains a
  point whose orbit is a ghost orbit, and $d(\Omega, \mathcal S) = 0$.

## Implementation notes

Potentials are vectors in `Fin N → ℝ`, whose distance is the largest coordinate distance, the
distance of eq. (20) of the source. The infimum defining $d(\Omega, \mathcal S)$ and the suprema
and limits superior defining $V^{+}$ are taken in `ℝ`; the conventions for empty or unbounded
sets are stated in the docstrings.

## References

* [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
  the spontaneous dynamics*][cessac2007discrete]
-/

public section

open Filter Set Function Topology

namespace Domains.Biology.Neuroscience.BMSSpikingNetwork

/-- **Beslon–Mazet–Soula network.** A network of $N$ neurons given by the synaptic weight $W_{ij}$
from neuron $j$ to neuron $i$, the firing threshold $\theta$, the leak rate $\gamma$ and the
constant external current $I^{\mathrm{ext}}_i$ of neuron $i$, all real numbers; the neurons are
indexed by $\{0, \dots, N - 1\}$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§1.1, pp. 6–7)][cessac2007discrete], where $N > 0$, $\theta > 0$ and
$0 \le \gamma < 1$. -/
structure Network (N : ℕ) where
  /-- The synaptic weight $W_{ij}$ from neuron $j$ to neuron $i$. -/
  W : Fin N → Fin N → ℝ
  /-- The firing threshold $\theta$. -/
  θ : ℝ
  /-- The leak rate $\gamma$. -/
  γ : ℝ
  /-- The external current $I^{\mathrm{ext}}_i$ of neuron $i$. -/
  I : Fin N → ℝ

namespace Network

variable {N : ℕ} (p : Network N)

/-- **Beslon–Mazet–Soula update.** For a network of $N$ neurons with weights $W_{ij}$, threshold
$\theta$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$, the synchronous update of
the membrane potentials $V \in \mathbb R^N$ is the map $F$ with

$$F_i(V) = \gamma V_i \bigl(1 - Z(V_i)\bigr) + \sum_{j} W_{ij} Z(V_j) + I^{\mathrm{ext}}_i,$$

where $Z(x) = 1$ if $x \ge \theta$ and $Z(x) = 0$ otherwise.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§1.1, eqs. (1)–(2), p. 7)][cessac2007discrete]. -/
noncomputable def map (V : Fin N → ℝ) : Fin N → ℝ := fun i =>
  p.γ * V i * (1 - (Ici p.θ).indicator 1 (V i)) +
    (∑ j, p.W i j * (Ici p.θ).indicator 1 (V j)) + p.I i

/-- **Lower edge of the Beslon–Mazet–Soula phase space.** For a network of $N$ neurons with weights
$W_{ij}$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$,

$$V_{\min} = \min\Bigl(0, \frac{1}{1 - \gamma} \min_i \Bigl(\sum_j \min(W_{ij}, 0) +
I^{\mathrm{ext}}_i\Bigr)\Bigr),$$

with $1/0$ read as $0$ and a minimum over no neurons read as $0$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§2.1, eq. (10), p. 10)][cessac2007discrete]. -/
noncomputable def lowerBound : ℝ :=
  min 0 ((⨅ i, ((∑ j, min (p.W i j) 0) + p.I i)) / (1 - p.γ))

/-- **Upper edge of the Beslon–Mazet–Soula phase space.** For a network of $N$ neurons with weights
$W_{ij}$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$,

$$V_{\max} = \max\Bigl(0, \frac{1}{1 - \gamma} \max_i \Bigl(\sum_j \max(W_{ij}, 0) +
I^{\mathrm{ext}}_i\Bigr)\Bigr),$$

with $1/0$ read as $0$ and a maximum over no neurons read as $0$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§2.1, eq. (11), p. 10)][cessac2007discrete]. -/
noncomputable def upperBound : ℝ :=
  max 0 ((⨆ i, ((∑ j, max (p.W i j) 0) + p.I i)) / (1 - p.γ))

/-- **Phase space of a Beslon–Mazet–Soula network.** For a network of $N$ neurons with weights
$W_{ij}$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$, the phase space is the box
$\mathcal M = [V_{\min}, V_{\max}]^N \subseteq \mathbb R^N$, where
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$, with
division by $0$ read as $0$ and a minimum or maximum over no neurons read as $0$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§2.1, eqs. (10)–(11), p. 10)][cessac2007discrete]. -/
noncomputable def phaseSpace : Set (Fin N → ℝ) :=
  univ.pi fun _ => Icc p.lowerBound p.upperBound

/-- **ω-limit set of a Beslon–Mazet–Soula network.** For a network of $N$ neurons with weights
$W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$, let $F$
be its update, $F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$ with
$Z(x) = 1$ for $x \ge \theta$ and $Z(x) = 0$ otherwise, and let
$\mathcal M = [V_{\min}, V_{\max}]^N$ be its phase space, with
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$. The
ω-limit set $\Omega$ is the set of points $y \in \mathbb R^N$ such that, for some
$x \in \mathcal M$, every neighbourhood of $y$ contains $F^t(x)$ for arbitrarily large times $t$:
the union over $x \in \mathcal M$ of the ω-limit sets of the orbits of $x$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.1, Definition 1, p. 16)][cessac2007discrete]. -/
noncomputable def omegaSet : Set (Fin N → ℝ) :=
  ⋃ x ∈ p.phaseSpace, omegaLimit atTop (fun t V => p.map^[t] V) {x}

/-- **Distance of the Beslon–Mazet–Soula ω-limit set to the threshold.** For a network of $N$
neurons with weights $W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents
$I^{\mathrm{ext}}_i$, let $F$ be its update,
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$ with $Z(x) = 1$ for
$x \ge \theta$ and $Z(x) = 0$ otherwise, and let $\Omega$ be the union, over the points $x$ of the
phase space $\mathcal M = [V_{\min}, V_{\max}]^N$, where
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ (division
by $0$ read as $0$), of the sets of accumulation points of $F^t(x)$ as $t \to \infty$. The distance
of $\Omega$ to the singularity set $\mathcal S = \{V : V_i = \theta \text{ for some } i\}$ is

$$d(\Omega, \mathcal S) = \inf_{y \in \Omega} \inf_{t \ge 0} \min_i |F^t(y)_i - \theta|,$$

with an infimum or minimum over an empty set read as $0$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.2, eqs. (28)–(29), pp. 18–19)][cessac2007discrete]. -/
noncomputable def thresholdDist : ℝ :=
  ⨅ y : p.omegaSet, ⨅ t : ℕ, ⨅ i, |(p.map^[t] (y : Fin N → ℝ)) i - p.θ|

/-- **Largest asymptotic potential of a Beslon–Mazet–Soula network.** For a network of $N$ neurons
with weights $W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents
$I^{\mathrm{ext}}_i$, let $F$ be its update,
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$ with $Z(x) = 1$ for
$x \ge \theta$ and $Z(x) = 0$ otherwise, and let $\mathcal M = [V_{\min}, V_{\max}]^N$ be its phase
space, where
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ (division
by $0$ read as $0$). The largest asymptotic potential is

$$V^{+} = \max_i \sup_{x \in \mathcal M} \limsup_{t \to \infty} F^t(x)_i,$$

with a supremum of a set unbounded above, an infinite limit superior, and a maximum over no neurons
read as $0$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.6, eqs. (45)–(46), p. 37)][cessac2007discrete]. -/
noncomputable def supPotential : ℝ :=
  ⨆ i, sSup ((fun V => limsup (fun t => (p.map^[t] V) i) atTop) '' p.phaseSpace)

/-- **Ghost orbit of a Beslon–Mazet–Soula network.** For a network of $N$ neurons with weights
$W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$, let $F$
be its update, $F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$ with
$Z(x) = 1$ for $x \ge \theta$ and $Z(x) = 0$ otherwise. The orbit of $V \in \mathbb R^N$ is a ghost
orbit if some neuron $i$ never fires after time $0$, that is $F^t(V)_i < \theta$ for every $t > 0$,
while $\limsup_{t \to \infty} F^t(V)_i = \theta$, an infinite limit superior being read as $0$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.4, Definition 3, pp. 24–25)][cessac2007discrete]. -/
def IsGhostOrbit (V : Fin N → ℝ) : Prop :=
  ∃ i, (∀ t, 0 < t → (p.map^[t] V) i < p.θ) ∧
    limsup (fun t => (p.map^[t] V) i) atTop = p.θ

/-- **Raster plot of a Beslon–Mazet–Soula orbit.** For a network of $N$ neurons with weights
$W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$, let $F$
be its update, $F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$ with
$Z(x) = 1$ for $x \ge \theta$ and $Z(x) = 0$ otherwise. The raster plot of $V \in \mathbb R^N$ is
the sequence of firing patterns $(\eta_t)_{t \ge 0}$ in $\{0, 1\}^N$, written with true for $1$ and
false for $0$, where $\eta_{t, i} = 1$ exactly when $F^t(V)_i \ge \theta$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.3, pp. 19–20)][cessac2007discrete]. -/
noncomputable def raster (V : Fin N → ℝ) (t : ℕ) (i : Fin N) : Bool :=
  decide (p.θ ≤ (p.map^[t] V) i)

/-! ### Unfolding the definitions -/

-- Unfolds `map`, with the firing indicator written as a case split.
theorem map_apply (V : Fin N → ℝ) (i : Fin N) :
    p.map V i = (if p.θ ≤ V i then 0 else p.γ * V i) +
      (∑ j, (if p.θ ≤ V j then p.W i j else 0)) + p.I i := by
  simp only [map, Set.indicator_apply, mem_Ici, Pi.one_apply]
  congr 2
  · split_ifs <;> ring
  · exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

-- Unfolds `lowerBound`.
theorem lowerBound_def :
    p.lowerBound = min 0 ((⨅ i, ((∑ j, min (p.W i j) 0) + p.I i)) / (1 - p.γ)) := by
  rw [lowerBound]

-- Unfolds `upperBound`.
theorem upperBound_def :
    p.upperBound = max 0 ((⨆ i, ((∑ j, max (p.W i j) 0) + p.I i)) / (1 - p.γ)) := by
  rw [upperBound]

-- Unfolds membership in `phaseSpace`.
theorem mem_phaseSpace {V : Fin N → ℝ} :
    V ∈ p.phaseSpace ↔ ∀ i, V i ∈ Icc p.lowerBound p.upperBound := mem_univ_pi

-- Unfolds membership in `omegaSet`.
theorem mem_omegaSet {y : Fin N → ℝ} :
    y ∈ p.omegaSet ↔ ∃ x ∈ p.phaseSpace, y ∈ omegaLimit atTop (fun t V => p.map^[t] V) {x} := by
  simp only [omegaSet, mem_iUnion₂, exists_prop]

-- Unfolds `thresholdDist`.
theorem thresholdDist_def :
    p.thresholdDist = ⨅ y : p.omegaSet, ⨅ t : ℕ, ⨅ i, |(p.map^[t] (y : Fin N → ℝ)) i - p.θ| := by
  rw [thresholdDist]

-- Unfolds `supPotential`.
theorem supPotential_def : p.supPotential =
    ⨆ i, sSup ((fun V => limsup (fun t => (p.map^[t] V) i) atTop) '' p.phaseSpace) := by
  rw [supPotential]

-- Unfolds `raster`.
theorem raster_apply (V : Fin N → ℝ) (t : ℕ) (i : Fin N) :
    p.raster V t i = decide (p.θ ≤ (p.map^[t] V) i) := by
  rw [raster]

-- Unfolds `IsGhostOrbit`.
theorem isGhostOrbit_iff {V : Fin N → ℝ} : p.IsGhostOrbit V ↔
    ∃ i, (∀ t, 0 < t → (p.map^[t] V) i < p.θ) ∧ limsup (fun t => (p.map^[t] V) i) atTop = p.θ := by
  rw [IsGhostOrbit]

/-! ### The map on a cell of fixed firing pattern -/

/-- **The Beslon–Mazet–Soula update is affine on each firing cell.** For a network of $N$ neurons
with weights $W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents
$I^{\mathrm{ext}}_i$, let $F$ be its update,
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$, with $Z(x) = 1$
for $x \ge \theta$ and $Z(x) = 0$ otherwise. If $V, U \in \mathbb R^N$ have the same firing
pattern, $V_j \ge \theta \iff U_j \ge \theta$ for every $j$, then for every $i$,
$F_i(V) - F_i(U) = 0$ if $V_i \ge \theta$ and $F_i(V) - F_i(U) = \gamma (V_i - U_i)$ otherwise.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results
on the spontaneous dynamics* (§2.3, Proposition 1, items 1–2, and its proof, p. 13, extended to
all potential vectors on p. 14)][cessac2007discrete], where $\theta > 0$ and $0 \le \gamma < 1$;
the case of other real $\theta$ and $\gamma$ is derived here. -/
theorem map_sub_map_of_iff {V U : Fin N → ℝ} (h : ∀ j, (p.θ ≤ V j ↔ p.θ ≤ U j)) (i : Fin N) :
    p.map V i - p.map U i = if p.θ ≤ V i then 0 else p.γ * (V i - U i) := by
  have hs : (∑ j, (if p.θ ≤ V j then p.W i j else 0)) =
      ∑ j, (if p.θ ≤ U j then p.W i j else 0) :=
    Finset.sum_congr rfl fun j _ => by simp only [h j]
  rw [map_apply, map_apply, hs]
  by_cases hV : p.θ ≤ V i
  · simp [hV, (h i).1 hV]
  · have hU : ¬ p.θ ≤ U i := fun hU => hV ((h i).2 hU)
    simp only [hV, hU, ite_false]
    ring

theorem dist_map_le (hγ : 0 ≤ p.γ) {V U : Fin N → ℝ} (h : ∀ j, (p.θ ≤ V j ↔ p.θ ≤ U j)) :
    dist (p.map V) (p.map U) ≤ p.γ * dist V U := by
  refine (dist_pi_le_iff (mul_nonneg hγ dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, map_sub_map_of_iff p h]
  split_ifs
  · simpa using mul_nonneg hγ dist_nonneg
  · rw [abs_mul, abs_of_nonneg hγ, ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist V U i) hγ

theorem dist_iterate_le_of_forall_iff (hγ : 0 ≤ p.γ) {V U : Fin N → ℝ}
    (h : ∀ t j, (p.θ ≤ (p.map^[t] V) j ↔ p.θ ≤ (p.map^[t] U) j)) (t : ℕ) :
    dist (p.map^[t] V) (p.map^[t] U) ≤ p.γ ^ t * dist V U := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ']
    calc dist (p.map (p.map^[t] V)) (p.map (p.map^[t] U))
        ≤ p.γ * dist (p.map^[t] V) (p.map^[t] U) := p.dist_map_le hγ (h t)
      _ ≤ p.γ * (p.γ ^ t * dist V U) := mul_le_mul_of_nonneg_left ih hγ
      _ = p.γ * p.γ ^ t * dist V U := by ring

theorem iff_of_dist_lt {δ : ℝ} {V y : Fin N → ℝ} (hy : ∀ j, δ ≤ |y j - p.θ|)
    (h : dist V y < δ) (j : Fin N) : (p.θ ≤ V j ↔ p.θ ≤ y j) := by
  have hj : |V j - y j| < δ := by
    rw [← Real.dist_eq]; exact (dist_le_pi_dist V y j).trans_lt h
  have hyj := hy j
  rw [abs_lt] at hj
  constructor
  · intro hV
    by_contra hy'
    rw [abs_of_neg (sub_neg.2 (not_le.1 hy'))] at hyj
    linarith
  · intro hy'
    rw [abs_of_nonneg (sub_nonneg.2 hy')] at hyj
    linarith

theorem shadow (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ ≤ 1) {δ : ℝ} {V y : Fin N → ℝ}
    (hy : ∀ t j, δ ≤ |(p.map^[t] y) j - p.θ|) (h : dist V y < δ) (t : ℕ) :
    dist (p.map^[t] V) (p.map^[t] y) ≤ p.γ ^ t * dist V y ∧
      ∀ j, (p.θ ≤ (p.map^[t] V) j ↔ p.θ ≤ (p.map^[t] y) j) := by
  induction t with
  | zero => exact ⟨by simp, p.iff_of_dist_lt (hy 0) (by simpa using h)⟩
  | succ t ih =>
    have h1 : dist (p.map^[t + 1] V) (p.map^[t + 1] y) ≤ p.γ ^ (t + 1) * dist V y := by
      rw [iterate_succ_apply', iterate_succ_apply', pow_succ']
      calc dist (p.map (p.map^[t] V)) (p.map (p.map^[t] y))
          ≤ p.γ * dist (p.map^[t] V) (p.map^[t] y) := p.dist_map_le hγ0 ih.2
        _ ≤ p.γ * (p.γ ^ t * dist V y) := mul_le_mul_of_nonneg_left ih.1 hγ0
        _ = p.γ * p.γ ^ t * dist V y := by ring
    refine ⟨h1, p.iff_of_dist_lt (hy (t + 1)) (h1.trans_lt ?_)⟩
    calc p.γ ^ (t + 1) * dist V y ≤ 1 * dist V y :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0 hγ1) dist_nonneg
      _ < δ := by simpa using h

/-! ### The absorbing phase space -/

/-- **The Beslon–Mazet–Soula phase space is absorbing.** For a network of $N$ neurons with
weights $W_{ij}$, threshold $\theta$, leak rate $0 \le \gamma < 1$ and external currents
$I^{\mathrm{ext}}_i$, let $F$ be its update,
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$, with $Z(x) = 1$
for $x \ge \theta$ and $Z(x) = 0$ otherwise, and let $\mathcal M = [V_{\min}, V_{\max}]^N$ with
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$. Then
$F$ maps $\mathcal M$ into itself.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results
on the spontaneous dynamics* (§2.1, pp. 10–11)][cessac2007discrete], where $\theta > 0$; the case
$\theta \le 0$ is derived here. -/
theorem mapsTo_phaseSpace (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) :
    MapsTo p.map p.phaseSpace p.phaseSpace := by
  intro V hV
  simp only [phaseSpace, mem_univ_pi, mem_Icc] at hV ⊢
  intro i
  have h1 : 0 < 1 - p.γ := sub_pos.2 hγ1
  have hlb0 : p.lowerBound ≤ 0 := min_le_left _ _
  have hub0 : 0 ≤ p.upperBound := le_max_left _ _
  have hm : p.lowerBound - p.γ * p.lowerBound ≤ (∑ j, min (p.W i j) 0) + p.I i := by
    have hl : p.lowerBound ≤ (⨅ k, ((∑ j, min (p.W k j) 0) + p.I k)) / (1 - p.γ) :=
      min_le_right _ _
    have hle : (⨅ k, ((∑ j, min (p.W k j) 0) + p.I k)) ≤ (∑ j, min (p.W i j) 0) + p.I i :=
      ciInf_le (Set.finite_range _).bddBelow i
    rw [le_div_iff₀ h1] at hl
    linarith
  have hM : (∑ j, max (p.W i j) 0) + p.I i ≤ p.upperBound - p.γ * p.upperBound := by
    have hu : (⨆ k, ((∑ j, max (p.W k j) 0) + p.I k)) / (1 - p.γ) ≤ p.upperBound :=
      le_max_right _ _
    have hle : (∑ j, max (p.W i j) 0) + p.I i ≤ (⨆ k, ((∑ j, max (p.W k j) 0) + p.I k)) :=
      le_ciSup (f := fun k => (∑ j, max (p.W k j) 0) + p.I k) (Set.finite_range _).bddAbove i
    rw [div_le_iff₀ h1] at hu
    linarith
  have hsumlo : ∑ j, min (p.W i j) 0 ≤ ∑ j, (if p.θ ≤ V j then p.W i j else 0) :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  have hsumhi : ∑ j, (if p.θ ≤ V j then p.W i j else 0) ≤ ∑ j, max (p.W i j) 0 :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  have hleadlo : p.γ * p.lowerBound ≤ (if p.θ ≤ V i then 0 else p.γ * V i) := by
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos hγ0 hlb0
    · exact mul_le_mul_of_nonneg_left (hV i).1 hγ0
  have hleadhi : (if p.θ ≤ V i then 0 else p.γ * V i) ≤ p.γ * p.upperBound := by
    split_ifs
    · exact mul_nonneg hγ0 hub0
    · exact mul_le_mul_of_nonneg_left (hV i).2 hγ0
  rw [map_apply]
  constructor <;> linarith

private theorem iterate_mem_phaseSpace (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) {x : Fin N → ℝ}
    (hx : x ∈ p.phaseSpace) (t : ℕ) : p.map^[t] x ∈ p.phaseSpace :=
  (p.mapsTo_phaseSpace hγ0 hγ1).iterate t hx

private theorem isCompact_phaseSpace : IsCompact p.phaseSpace :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem zero_mem_phaseSpace : (0 : Fin N → ℝ) ∈ p.phaseSpace := by
  simp only [phaseSpace, mem_univ_pi, mem_Icc, Pi.zero_apply]
  exact fun _ => ⟨min_le_left _ _, le_max_left _ _⟩

private theorem iterate_apply_mem_Icc (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) {x : Fin N → ℝ}
    (hx : x ∈ p.phaseSpace) (t : ℕ) (i : Fin N) :
    (p.map^[t] x) i ∈ Icc p.lowerBound p.upperBound :=
  p.iterate_mem_phaseSpace hγ0 hγ1 hx t i (mem_univ i)

theorem omegaLimit_subset_phaseSpace (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) {x : Fin N → ℝ}
    (hx : x ∈ p.phaseSpace) :
    omegaLimit atTop (fun t V => p.map^[t] V) {x} ⊆ p.phaseSpace := by
  refine (omegaLimit_subset_closure_image2 atTop _ {x} univ_mem).trans
    (closure_minimal ?_ p.isCompact_phaseSpace.isClosed)
  rintro _ ⟨t, -, y, rfl, rfl⟩
  exact p.iterate_mem_phaseSpace hγ0 hγ1 hx t

theorem omegaSet_subset_phaseSpace (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) :
    p.omegaSet ⊆ p.phaseSpace := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  exact p.omegaLimit_subset_phaseSpace hγ0 hγ1 hx hyx

/-! ### The distance to the threshold -/

private theorem thresholdDist_nonneg : 0 ≤ p.thresholdDist :=
  Real.iInf_nonneg fun _ => Real.iInf_nonneg fun _ => Real.iInf_nonneg fun _ => abs_nonneg _

theorem thresholdDist_le {y : Fin N → ℝ} (hy : y ∈ p.omegaSet) (t : ℕ) (i : Fin N) :
    p.thresholdDist ≤ |(p.map^[t] y) i - p.θ| := by
  set g : ℕ → (Fin N → ℝ) → ℝ := fun s z => ⨅ k, |(p.map^[s] z) k - p.θ| with hg
  have h0 : ∀ s z, 0 ≤ g s z := fun _ _ => Real.iInf_nonneg fun _ => abs_nonneg _
  have h1 : p.thresholdDist ≤ ⨅ s : ℕ, g s y := by
    have hb : BddBelow (range fun z : p.omegaSet => ⨅ s : ℕ, g s (z : Fin N → ℝ)) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact Real.iInf_nonneg fun s => h0 s _⟩
    exact ciInf_le hb ⟨y, hy⟩
  have h2 : (⨅ s : ℕ, g s y) ≤ g t y :=
    ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact h0 s y⟩ t
  have h3 : g t y ≤ |(p.map^[t] y) i - p.θ| :=
    ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩ i
  exact h1.trans (h2.trans h3)

/-! ### Points of the ω-limit set when the distance to the threshold is positive -/

/- Proof route. If `d = thresholdDist > 0`, every point within distance `d` of a point `y` of the
ω-limit set has the firing pattern of `y`, so one step contracts their distance by `γ`
(`shadow`). Points of the ω-limit set return arbitrarily close to themselves, which with this
contraction makes them periodic; two periodic points closer than `d` coincide, so the ω-limit
set is `d`-separated inside the compact phase space, hence finite. -/

private theorem frequently_dist_lt_of_mem_omegaLimit {x y : Fin N → ℝ}
    (hy : y ∈ omegaLimit atTop (fun t V => p.map^[t] V) {x}) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ t in atTop, dist (p.map^[t] x) y < ε := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
  exact hy.frequently (Metric.ball_mem_nhds y hε)

private theorem recurrent_of_mem_omegaSet (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) (hd : 0 < p.thresholdDist)
    {y : Fin N → ℝ} (hy : y ∈ p.omegaSet) {ε : ℝ} (hε : 0 < ε) (S : ℕ) :
    ∃ s, S ≤ s ∧ dist (p.map^[s] y) y < ε := by
  obtain ⟨x, -, hyx⟩ := mem_iUnion₂.1 hy
  set d := p.thresholdDist
  have hδ : ∀ t j, d ≤ |(p.map^[t] y) j - p.θ| := fun t j => p.thresholdDist_le hy t j
  obtain ⟨T0, hT0⟩ := (p.frequently_dist_lt_of_mem_omegaLimit hyx hd).exists
  have hsh : ∀ s, dist (p.map^[s] (p.map^[T0] x)) (p.map^[s] y) ≤ p.γ ^ s * d := fun s =>
    (p.shadow hγ0 hγ1.le hδ hT0 s).1.trans (mul_le_mul_of_nonneg_left hT0.le (pow_nonneg hγ0 s))
  have hpow : Tendsto (fun n => p.γ ^ n * d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const d
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨t, ht, htx⟩ := frequently_atTop.1
    (p.frequently_dist_lt_of_mem_omegaLimit hyx (half_pos hε)) (T0 + max S R)
  refine ⟨t - T0, by omega, ?_⟩
  have hts : p.map^[t] x = p.map^[t - T0] (p.map^[T0] x) := by
    rw [← iterate_add_apply]; congr 1; omega
  have h1 := hsh (t - T0)
  rw [← hts] at h1
  have h2 := hR (t - T0) (by omega)
  calc dist (p.map^[t - T0] y) y ≤ dist (p.map^[t - T0] y) (p.map^[t] x) + dist (p.map^[t] x) y :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by rw [dist_comm] at h1; exact add_lt_add_of_le_of_lt (h1.trans h2.le) htx
    _ = ε := add_halves ε

theorem isPeriodicPt_of_mem_omegaSet (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) (hd : 0 < p.thresholdDist)
    {y : Fin N → ℝ} (hy : y ∈ p.omegaSet) : ∃ n, 0 < n ∧ IsPeriodicPt p.map n y := by
  set d := p.thresholdDist
  have hδ : ∀ t j, d ≤ |(p.map^[t] y) j - p.θ| := fun t j => p.thresholdDist_le hy t j
  obtain ⟨P, hP1, hPd⟩ := p.recurrent_of_mem_omegaSet hγ0 hγ1 hd hy hd 1
  have hasym : ∀ r, dist (p.map^[r] (p.map^[P] y)) (p.map^[r] y) ≤ p.γ ^ r * d := fun r =>
    (p.shadow hγ0 hγ1.le hδ hPd r).1.trans (mul_le_mul_of_nonneg_left hPd.le (pow_nonneg hγ0 r))
  refine ⟨P, hP1, eq_of_forall_dist_le fun ε hε => ?_⟩
  have hpow : Tendsto (fun n => p.γ ^ n * d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const d
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hpow.eventually (gt_mem_nhds (div_pos hε three_pos)))
  set ε' := min (ε / 3) (d / 2)
  have hε' : 0 < ε' := lt_min (div_pos hε three_pos) (half_pos hd)
  obtain ⟨r, hrR, hr⟩ := p.recurrent_of_mem_omegaSet hγ0 hγ1 hd hy hε' R
  have hrd : dist (p.map^[r] y) y < d := hr.trans_le ((min_le_right _ _).trans (half_le_self hd.le))
  have h1 : dist (p.map^[P] (p.map^[r] y)) (p.map^[P] y) ≤ ε' :=
    (p.shadow hγ0 hγ1.le hδ hrd P).1.trans
      ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ hγ0 hγ1.le)).trans hr.le)
  have h2 : dist (p.map^[P] (p.map^[r] y)) (p.map^[r] y) < ε / 3 := by
    have : p.map^[P] (p.map^[r] y) = p.map^[r] (p.map^[P] y) := by
      rw [← iterate_add_apply, ← iterate_add_apply, add_comm]
    rw [this]
    exact (hasym r).trans_lt (hR r hrR)
  calc dist (p.map^[P] y) y ≤ dist (p.map^[P] y) (p.map^[P] (p.map^[r] y)) +
        dist (p.map^[P] (p.map^[r] y)) y := dist_triangle _ _ _
    _ ≤ dist (p.map^[P] y) (p.map^[P] (p.map^[r] y)) +
        (dist (p.map^[P] (p.map^[r] y)) (p.map^[r] y) + dist (p.map^[r] y) y) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by
        rw [dist_comm] at h1
        refine add_le_add (h1.trans (min_le_left _ _)) (add_le_add h2.le ?_)
        exact hr.le.trans (min_le_left _ _)
    _ = ε := by ring

private theorem eq_of_isPeriodicPt_of_contract (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) {y z : Fin N → ℝ}
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hy : IsPeriodicPt p.map m y) (hz : IsPeriodicPt p.map n z)
    (h : dist (p.map^[m * n] y) (p.map^[m * n] z) ≤ p.γ ^ (m * n) * dist y z) : y = z := by
  rw [(hy.mul_const n).eq, (hz.const_mul m).eq] at h
  by_contra hne
  have hpos : 0 < dist y z := dist_pos.2 hne
  have hlt : p.γ ^ (m * n) < 1 := pow_lt_one₀ hγ0 hγ1 (Nat.mul_ne_zero hm.ne' hn.ne')
  nlinarith

private theorem mapsTo_omegaSet (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) (hd : 0 < p.thresholdDist) :
    MapsTo p.map p.omegaSet p.omegaSet := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hyx ⊢
  have hδ : ∀ j, p.thresholdDist ≤ |y j - p.θ| := fun j => by
    simpa using p.thresholdDist_le hy 0 j
  have hcont : ContinuousAt p.map y := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min p.thresholdDist ε, lt_min hd hε, fun {V} hV => ?_⟩
    calc dist (p.map V) (p.map y)
        ≤ p.γ * dist V y := p.dist_map_le hγ0 (p.iff_of_dist_lt hδ (hV.trans_le (min_le_left _ _)))
      _ ≤ dist V y := mul_le_of_le_one_left dist_nonneg hγ1.le
      _ < ε := hV.trans_le (min_le_right _ _)
  have hshift : (p.map ∘ fun t => p.map^[t] x) = (fun t => p.map^[t] x) ∘ (· + 1) :=
    funext fun t => (iterate_succ_apply' p.map t x).symm
  have h := hyx.continuousAt_comp hcont
  rw [hshift] at h
  exact MapClusterPt.of_comp (tendsto_add_atTop_nat 1) h

/-- **Stable periodic regime of the Beslon–Mazet–Soula network.** Consider a network of $N$ neurons
with weights $W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents
$I^{\mathrm{ext}}_i$. Let $F$ be its update,
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$, with $Z(x) = 1$ for
$x \ge \theta$ and $Z(x) = 0$ otherwise. Let its phase space be
$\mathcal M = [V_{\min}, V_{\max}]^N$, with
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$. Let
$\Omega$ be the union over $x \in \mathcal M$ of the sets of accumulation points of $F^t(x)$ as
$t \to \infty$. Let
$d(\Omega, \mathcal S) = \inf_{y \in \Omega} \inf_{t \ge 0} \min_i |F^t(y)_i - \theta|$ be the
distance of $\Omega$ to the threshold set $\mathcal S = \{V : V_i = \theta \text{ for some } i\}$.
Distances in $\mathbb R^N$ are $\|V - U\|_\infty = \max_i |V_i - U_i|$, and the raster plot of $V$
is the sequence of firing patterns $(\eta_t)_{t \ge 0}$ with $\eta_{t, i} = 1$ if
$F^t(V)_i \ge \theta$ and $\eta_{t, i} = 0$ otherwise.

If $0 \le \gamma < 1$ and $d = d(\Omega, \mathcal S) > 0$, then $\Omega$ is finite;
$F(\Omega) \subseteq \Omega$; every $y \in \Omega$ is periodic, $F^n(y) = y$ for some $n \ge 1$;
every $V$ with $\|V - y\|_\infty < d$ satisfies
$\|F^t(V) - F^t(y)\|_\infty \le \gamma^t \|V - y\|_\infty$ for all $t \ge 0$; and distinct points
of $\Omega$ have distinct raster plots.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.3, Theorem 1, item 2, and its proof, pp. 22–23; §2.4, p. 15; §3.2,
eq. (26), p. 18, and Proposition 2 and the paragraph after eq. (29), p. 19)][cessac2007discrete],
where $\theta > 0$; the case $\theta \le 0$ is derived here. -/
theorem omegaSet_finite_periodic_stable (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1)
    (hd : 0 < p.thresholdDist) :
    p.omegaSet.Finite ∧ MapsTo p.map p.omegaSet p.omegaSet ∧
      (∀ y ∈ p.omegaSet, ∃ n, 0 < n ∧ IsPeriodicPt p.map n y) ∧
      (∀ y ∈ p.omegaSet, ∀ V, dist V y < p.thresholdDist →
        ∀ t, dist (p.map^[t] V) (p.map^[t] y) ≤ p.γ ^ t * dist V y) ∧
      InjOn p.raster p.omegaSet := by
  set d := p.thresholdDist
  have hper := fun y (hy : y ∈ p.omegaSet) => p.isPeriodicPt_of_mem_omegaSet hγ0 hγ1 hd hy
  have hstab : ∀ y ∈ p.omegaSet, ∀ V, dist V y < d →
      ∀ t, dist (p.map^[t] V) (p.map^[t] y) ≤ p.γ ^ t * dist V y := fun y hy V hV t =>
    (p.shadow hγ0 hγ1.le (fun t j => p.thresholdDist_le hy t j) hV t).1
  have hsep : ∀ y ∈ p.omegaSet, ∀ z ∈ p.omegaSet, dist z y < d → z = y := by
    intro y hy z hz hzy
    obtain ⟨m, hm, hym⟩ := hper y hy
    obtain ⟨n, hn, hzn⟩ := hper z hz
    exact p.eq_of_isPeriodicPt_of_contract hγ0 hγ1 hn hm hzn hym
      (by rw [mul_comm n m]; exact hstab y hy z hzy (m * n))
  refine ⟨?_, p.mapsTo_omegaSet hγ0 hγ1 hd, hper, hstab, ?_⟩
  · obtain ⟨c, hc, hcov⟩ := Metric.totallyBounded_iff.1
      p.isCompact_phaseSpace.totallyBounded (d / 2) (half_pos hd)
    have hmem : ∀ y ∈ p.omegaSet, ∃ z ∈ c, y ∈ Metric.ball z (d / 2) := fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov (p.omegaSet_subset_phaseSpace hγ0 hγ1 hy))
      exact ⟨z, hz, hyz⟩
    choose! g hgc hgb using hmem
    refine Set.Finite.of_finite_image (f := g) (hc.subset ?_) fun y hy z hz hyz => ?_
    · rintro _ ⟨y, hy, rfl⟩; exact hgc y hy
    · refine (hsep y hy z hz ?_).symm
      have h1 := hgb y hy
      have h2 := hgb z hz
      rw [hyz, Metric.mem_ball] at h1
      rw [Metric.mem_ball] at h2
      calc dist z y ≤ dist z (g z) + dist y (g z) := dist_triangle_right _ _ _
        _ < d / 2 + d / 2 := add_lt_add h2 h1
        _ = d := add_halves d
  · intro y hy z hz hyz
    obtain ⟨m, hm, hym⟩ := hper y hy
    obtain ⟨n, hn, hzn⟩ := hper z hz
    have hiff : ∀ t j, (p.θ ≤ (p.map^[t] y) j ↔ p.θ ≤ (p.map^[t] z) j) := fun t j => by
      have := congrFun (congrFun hyz t) j
      simpa [raster] using this
    exact p.eq_of_isPeriodicPt_of_contract hγ0 hγ1 hm hn hym hzn
      (p.dist_iterate_le_of_forall_iff hγ0 hiff (m * n))

/-- **Eventually periodic spike trains of the Beslon–Mazet–Soula network.** Consider a network of
$N$ neurons with weights $W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents
$I^{\mathrm{ext}}_i$. Let $F$ be its update,
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$, with $Z(x) = 1$ for
$x \ge \theta$ and $Z(x) = 0$ otherwise. Let its phase space be
$\mathcal M = [V_{\min}, V_{\max}]^N$, with
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$. Let
$\Omega$ be the union over $x \in \mathcal M$ of the sets of accumulation points of $F^t(x)$ as
$t \to \infty$. Let
$d(\Omega, \mathcal S) = \inf_{y \in \Omega} \inf_{t \ge 0} \min_i |F^t(y)_i - \theta|$ be the
distance of $\Omega$ to the threshold set $\mathcal S = \{V : V_i = \theta \text{ for some } i\}$.
Distances in $\mathbb R^N$ are $\|V - U\|_\infty = \max_i |V_i - U_i|$, and the raster plot of $V$
is the sequence of firing patterns $(\eta_t(V))_{t \ge 0}$ with $\eta_{t, i}(V) = 1$ if
$F^t(V)_i \ge \theta$ and $\eta_{t, i}(V) = 0$ otherwise.

If $0 \le \gamma < 1$ and $d = d(\Omega, \mathcal S) > 0$, then for every $x \in \mathcal M$ there
are $y \in \Omega$ and $T \ge 0$ such that, for all $s \ge 0$,
$\|F^{T + s}(x) - F^s(y)\|_\infty \le \gamma^s d$ and $\eta_{T + s}(x) = \eta_s(y)$; and there is
$n \ge 1$ with $\eta_{t + n}(x) = \eta_t(x)$ for all $t \ge T$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§5.4, Theorem 6 and its proof, p. 48)][cessac2007discrete], which states,
for $\theta > 0$ and generic weights and currents, that the ω-limit set of every point of
$\mathcal M$ is a stable periodic orbit; the ATLAS roadmap page *Generic periodicity of the
Beslon–Mazet–Soula spiking network* for the eventual periodicity of spike trains; the statement
under the hypothesis $d(\Omega, \mathcal S) > 0$ and the rate $\gamma^s d$ are derived here. -/
theorem eventually_periodic_raster (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) (hd : 0 < p.thresholdDist)
    {x : Fin N → ℝ} (hx : x ∈ p.phaseSpace) :
    ∃ y ∈ p.omegaSet, ∃ T, (∀ s, dist (p.map^[T + s] x) (p.map^[s] y) ≤ p.γ ^ s * p.thresholdDist ∧
      p.raster x (T + s) = p.raster y s) ∧
      ∃ n, 0 < n ∧ ∀ t, T ≤ t → p.raster x (t + n) = p.raster x t := by
  have hsub : closure (image2 (fun t V => p.map^[t] V) (univ : Set ℕ) {x}) ⊆ p.phaseSpace := by
    refine closure_minimal ?_ p.isCompact_phaseSpace.isClosed
    rintro _ ⟨t, -, y, rfl, rfl⟩
    exact p.iterate_mem_phaseSpace hγ0 hγ1 hx t
  have hne : (omegaLimit atTop (fun t V => p.map^[t] V) {x}).Nonempty :=
    nonempty_omegaLimit_of_isCompact_absorbing atTop _ {x} p.isCompact_phaseSpace
      ⟨univ, univ_mem, hsub⟩ (singleton_nonempty x)
  obtain ⟨y, hyx⟩ := hne
  have hy : y ∈ p.omegaSet := mem_iUnion₂.2 ⟨x, hx, hyx⟩
  obtain ⟨T, hT⟩ := (p.frequently_dist_lt_of_mem_omegaLimit hyx hd).exists
  have hδ : ∀ t j, p.thresholdDist ≤ |(p.map^[t] y) j - p.θ| := fun t j => p.thresholdDist_le hy t j
  have hsh := p.shadow hγ0 hγ1.le hδ hT
  have hTs : ∀ s, p.map^[T + s] x = p.map^[s] (p.map^[T] x) := fun s => by
    rw [← iterate_add_apply, add_comm]
  have hras : ∀ s, p.raster x (T + s) = p.raster y s := fun s => by
    funext j
    simp only [raster, hTs s]
    exact decide_eq_decide.2 ((hsh s).2 j)
  obtain ⟨n, hn, hyn⟩ := p.isPeriodicPt_of_mem_omegaSet hγ0 hγ1 hd hy
  refine ⟨y, hy, T, fun s => ⟨?_, hras s⟩, n, hn, fun t ht => ?_⟩
  · rw [hTs s]
    exact (hsh s).1.trans (mul_le_mul_of_nonneg_left hT.le (pow_nonneg hγ0 s))
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_assoc, hras (s + n), hras s]
    funext j
    simp only [raster, iterate_add_apply, hyn.eq]

/-! ### Asymptotic potentials -/

private theorem limsup_le_upperBound (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) {x : Fin N → ℝ}
    (hx : x ∈ p.phaseSpace) (i : Fin N) :
    limsup (fun t => (p.map^[t] x) i) atTop ≤ p.upperBound :=
  limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun t => (p.iterate_apply_mem_Icc hγ0 hγ1 hx t i).1)
    (Eventually.of_forall fun t => (p.iterate_apply_mem_Icc hγ0 hγ1 hx t i).2)

private theorem bddAbove_limsup_image (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) (i : Fin N) :
    BddAbove ((fun V => limsup (fun t => (p.map^[t] V) i) atTop) '' p.phaseSpace) :=
  ⟨p.upperBound, by rintro _ ⟨x, hx, rfl⟩; exact p.limsup_le_upperBound hγ0 hγ1 hx i⟩

private theorem sSup_le_supPotential (i : Fin N) :
    sSup ((fun V => limsup (fun t => (p.map^[t] V) i) atTop) '' p.phaseSpace) ≤ p.supPotential :=
  le_ciSup (f := fun i => sSup ((fun V => limsup (fun t => (p.map^[t] V) i) atTop) '' p.phaseSpace))
    (Set.finite_range _).bddAbove i

private theorem limsup_le_supPotential (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) {x : Fin N → ℝ}
    (hx : x ∈ p.phaseSpace) (i : Fin N) :
    limsup (fun t => (p.map^[t] x) i) atTop ≤ p.supPotential :=
  (le_csSup (p.bddAbove_limsup_image hγ0 hγ1 i) ⟨x, hx, rfl⟩).trans (p.sSup_le_supPotential i)

theorem supPotential_le_upperBound [NeZero N] (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) :
    p.supPotential ≤ p.upperBound :=
  ciSup_le fun i => csSup_le ⟨_, ⟨0, p.zero_mem_phaseSpace, rfl⟩⟩ (by
    rintro _ ⟨x, hx, rfl⟩; exact p.limsup_le_upperBound hγ0 hγ1 hx i)

theorem exists_mem_omegaLimit_eq_limsup (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) {x : Fin N → ℝ}
    (hx : x ∈ p.phaseSpace) (i : Fin N) :
    ∃ y ∈ omegaLimit atTop (fun t V => p.map^[t] V) {x},
      y i = limsup (fun t => (p.map^[t] x) i) atTop := by
  have hb : ∀ t, (p.map^[t] x) i ∈ Icc p.lowerBound p.upperBound := fun t =>
    p.iterate_apply_mem_Icc hγ0 hγ1 hx t i
  obtain ⟨φ, hφL, hφ⟩ := exists_seq_tendsto_limsup (f := atTop)
    (u := fun t => (p.map^[t] x) i) (isCoboundedUnder_le_of_le atTop fun t => (hb t).1)
    (isBoundedUnder_of ⟨p.upperBound, fun t => (hb t).2⟩)
  obtain ⟨y, -, ψ, hψ, hlim⟩ := p.isCompact_phaseSpace.tendsto_subseq
    (fun n => p.iterate_mem_phaseSpace hγ0 hγ1 hx (φ n))
  refine ⟨y, ?_, tendsto_nhds_unique (((continuous_apply i).tendsto y).comp hlim)
    (hφL.comp hψ.tendsto_atTop)⟩
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  exact MapClusterPt.of_comp (hφ.comp hψ.tendsto_atTop) hlim.mapClusterPt

/-! ### Neural death -/

/-- **Neural death in the Beslon–Mazet–Soula network.** Consider a network of $N$ neurons with
weights $W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents $I^{\mathrm{ext}}_i$.
Let $F$ be its update,
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$, with $Z(x) = 1$ for
$x \ge \theta$ and $Z(x) = 0$ otherwise. Let its phase space be
$\mathcal M = [V_{\min}, V_{\max}]^N$, with
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$. Let
$\Omega$ be the union over $x \in \mathcal M$ of the sets of accumulation points of $F^t(x)$ as
$t \to \infty$. Let
$d(\Omega, \mathcal S) = \inf_{y \in \Omega} \inf_{t \ge 0} \min_i |F^t(y)_i - \theta|$ be the
distance of $\Omega$ to the threshold set $\mathcal S = \{V : V_i = \theta \text{ for some } i\}$,
and let $V^{+} = \max_i \sup_{x \in \mathcal M} \limsup_{t \to \infty} F^t(x)_i$ be the largest
asymptotic potential.

If $N \ge 1$, $0 \le \gamma < 1$ and $V^{+} < \theta$, then
$V^{+} = \max_i I^{\mathrm{ext}}_i / (1 - \gamma)$ and $d(\Omega, \mathcal S) = \theta - V^{+}$;
moreover $\Omega$ consists of the single point $V^\ast$ with
$V^\ast_i = I^{\mathrm{ext}}_i / (1 - \gamma)$, which is a fixed point of $F$ at which no neuron
fires: $V^\ast_i < \theta$ for every $i$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.6, Theorem 4, item 1, p. 37)][cessac2007discrete], where $\theta > 0$;
the case $\theta \le 0$ is derived here. -/
theorem neural_death [NeZero N] (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) (h : p.supPotential < p.θ) :
    p.supPotential = (⨆ i, p.I i / (1 - p.γ)) ∧ p.thresholdDist = p.θ - p.supPotential ∧
      p.omegaSet = {fun i => p.I i / (1 - p.γ)} ∧ IsFixedPt p.map (fun i => p.I i / (1 - p.γ)) ∧
      ∀ i, p.I i / (1 - p.γ) < p.θ := by
  set V : Fin N → ℝ := fun i => p.I i / (1 - p.γ) with hV
  have h1 : 1 - p.γ ≠ 0 := (sub_pos.2 hγ1).ne'
  have hconv : ∀ x ∈ p.phaseSpace, Tendsto (fun t => p.map^[t] x) atTop (𝓝 V) := by
    intro x hx
    have hev : ∀ᶠ t in atTop, ∀ i, (p.map^[t] x) i < p.θ := by
      rw [eventually_all]
      intro i
      exact eventually_lt_of_limsup_lt ((p.limsup_le_supPotential hγ0 hγ1 hx i).trans_lt h)
        (isBoundedUnder_of ⟨p.upperBound, fun t => (p.iterate_apply_mem_Icc hγ0 hγ1 hx t i).2⟩)
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
    have key : ∀ s, p.map^[s + T] x = fun i => V i + p.γ ^ s * ((p.map^[T] x) i - V i) := by
      intro s
      induction s with
      | zero => funext i; simp
      | succ s ih =>
        have hq : ∀ j, ¬ p.θ ≤ (p.map^[s + T] x) j := fun j => not_le.2 (hT _ (by omega) j)
        rw [show s + 1 + T = (s + T) + 1 by omega, iterate_succ_apply']
        funext i
        rw [map_apply, ite_eq_right (hq i), Finset.sum_eq_zero (fun j _ => ite_eq_right (hq j)), ih]
        simp only [hV]
        field_simp
        ring
    have hlim : Tendsto (fun s => p.map^[s + T] x) atTop (𝓝 V) := by
      simp only [key]
      refine tendsto_pi_nhds.2 fun i => ?_
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const
        ((p.map^[T] x) i - V i)).const_add (V i)
      simpa using this
    exact (tendsto_add_atTop_iff_nat T).1 hlim
  have hω : ∀ x ∈ p.phaseSpace, omegaLimit atTop (fun t V => p.map^[t] V) {x} = {V} := by
    intro x hx
    refine Set.ext fun y => ?_
    rw [mem_omegaLimit_singleton_iff_mapClusterPt, mem_singleton_iff]
    exact ⟨fun hy => eq_of_nhds_neBot (ClusterPt.mono hy (hconv x hx)).neBot,
      fun e => e ▸ (hconv x hx).mapClusterPt⟩
  have hΩ : p.omegaSet = {V} := by
    refine Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      rwa [hω x hx] at hyx
    · exact mem_iUnion₂.2 ⟨0, p.zero_mem_phaseSpace, by rw [hω 0 p.zero_mem_phaseSpace]; exact hy⟩
  have hlimsup : ∀ x ∈ p.phaseSpace, ∀ i, limsup (fun t => (p.map^[t] x) i) atTop = V i :=
    fun x hx i => (((continuous_apply i).tendsto V).comp (hconv x hx)).limsup_eq
  have hsup : p.supPotential = ⨆ i, V i := by
    refine iSup_congr fun i => ?_
    have : (fun V => limsup (fun t => (p.map^[t] V) i) atTop) '' p.phaseSpace = {V i} := by
      refine Set.ext fun a => ⟨?_, fun ha => ⟨0, p.zero_mem_phaseSpace, ?_⟩⟩
      · rintro ⟨x, hx, rfl⟩; exact hlimsup x hx i
      · rw [mem_singleton_iff.1 ha]; exact hlimsup 0 p.zero_mem_phaseSpace i
    rw [this, csSup_singleton]
  have hlt : ∀ i, V i < p.θ := fun i =>
    (le_ciSup (Set.finite_range V).bddAbove i).trans_lt (hsup ▸ h)
  have hfix : IsFixedPt p.map V := by
    funext i
    rw [map_apply, ite_eq_right (not_le.2 (hlt i)),
      Finset.sum_eq_zero (fun j _ => ite_eq_right (not_le.2 (hlt j)))]
    simp only [hV]
    field_simp
    ring
  refine ⟨hsup, le_antisymm ?_ ?_, hΩ, hfix, hlt⟩
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := V)
    have hVΩ : V ∈ p.omegaSet := hΩ ▸ mem_singleton V
    calc p.thresholdDist ≤ |(p.map^[0] V) i - p.θ| := p.thresholdDist_le hVΩ 0 i
      _ = p.θ - p.supPotential := by
        rw [iterate_zero_apply, abs_of_neg (sub_neg.2 (hlt i)), hsup, ← hi]; ring
  · have hne : Nonempty p.omegaSet := ⟨⟨V, hΩ ▸ mem_singleton V⟩⟩
    refine le_ciInf fun y => le_ciInf fun t => le_ciInf fun i => ?_
    have hy : (y : Fin N → ℝ) = V := by simpa [hΩ] using y.2
    rw [hy, hfix.iterate t, abs_of_neg (sub_neg.2 (hlt i)), hsup]
    linarith [le_ciSup (Set.finite_range V).bddAbove i]

/-! ### The trichotomy -/

theorem supPotential_le_sub_or_add_le (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) [NeZero N] :
    p.supPotential ≤ p.θ - p.thresholdDist ∨ p.θ + p.thresholdDist ≤ p.supPotential := by
  set d := p.thresholdDist
  set A : Fin N → Set ℝ := fun i =>
    (fun V => limsup (fun t => (p.map^[t] V) i) atTop) '' p.phaseSpace with hA
  have helem : ∀ i, ∀ a ∈ A i, a ≤ p.θ - d ∨ p.θ + d ≤ a := by
    rintro i _ ⟨x, hx, rfl⟩
    obtain ⟨y, hyx, hyi⟩ := p.exists_mem_omegaLimit_eq_limsup hγ0 hγ1 hx i
    have hy : y ∈ p.omegaSet := mem_iUnion₂.2 ⟨x, hx, hyx⟩
    have := p.thresholdDist_le hy 0 i
    rw [iterate_zero_apply, le_abs'] at this
    dsimp only
    rw [← hyi]
    rcases this with h | h
    · left; linarith
    · right; linarith
  have hcomp : ∀ i, sSup (A i) ≤ p.θ - d ∨ p.θ + d ≤ sSup (A i) := by
    intro i
    by_cases hex : ∃ a ∈ A i, p.θ + d ≤ a
    · obtain ⟨a, ha, hle⟩ := hex
      exact Or.inr (hle.trans (le_csSup (p.bddAbove_limsup_image hγ0 hγ1 i) ha))
    · simp only [not_exists, not_and, not_le] at hex
      refine Or.inl (csSup_le ⟨_, ⟨0, p.zero_mem_phaseSpace, rfl⟩⟩ fun a ha => ?_)
      exact (helem i a ha).resolve_right (not_le.2 (hex a ha))
  by_cases hex : ∃ i, p.θ + d ≤ sSup (A i)
  · obtain ⟨i, hi⟩ := hex
    exact Or.inr (hi.trans (p.sSup_le_supPotential i))
  · simp only [not_exists, not_le] at hex
    exact Or.inl (ciSup_le fun i => (hcomp i).resolve_right (not_le.2 (hex i)))

/-- **Asymptotic trichotomy for the Beslon–Mazet–Soula network.** Consider a network of $N$ neurons
with weights $W_{ij}$, threshold $\theta$, leak rate $\gamma$ and external currents
$I^{\mathrm{ext}}_i$. Let $F$ be its update,
$F_i(V) = \gamma V_i (1 - Z(V_i)) + \sum_j W_{ij} Z(V_j) + I^{\mathrm{ext}}_i$, with $Z(x) = 1$ for
$x \ge \theta$ and $Z(x) = 0$ otherwise. Let its phase space be
$\mathcal M = [V_{\min}, V_{\max}]^N$, with
$V_{\min} = \min(0, \min_i (\sum_j \min(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$ and
$V_{\max} = \max(0, \max_i (\sum_j \max(W_{ij}, 0) + I^{\mathrm{ext}}_i) / (1 - \gamma))$. Let
$\Omega$ be the union over $x \in \mathcal M$ of the sets of accumulation points of $F^t(x)$ as
$t \to \infty$. Let
$d(\Omega, \mathcal S) = \inf_{y \in \Omega} \inf_{t \ge 0} \min_i |F^t(y)_i - \theta|$ be the
distance of $\Omega$ to the threshold set $\mathcal S = \{V : V_i = \theta \text{ for some } i\}$,
and let $V^{+} = \max_i \sup_{x \in \mathcal M} \limsup_{t \to \infty} F^t(x)_i$ be the largest
asymptotic potential.

If $N \ge 1$ and $0 \le \gamma < 1$, then exactly one of the following holds: $V^{+} < \theta$;
$d(\Omega, \mathcal S) > 0$ and $V^{+} > \theta$; $d(\Omega, \mathcal S) = 0$. Moreover,
$d(\Omega, \mathcal S) = 0$ implies $V^{+} \ge \theta$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.6, Theorem 4, p. 37)][cessac2007discrete], where $\theta > 0$, for the
three cases and for $V^{+} \ge \theta$ when $d(\Omega, \mathcal S) = 0$; the ATLAS roadmap
page *Generic periodicity of the Beslon–Mazet–Soula spiking network* for the claim that exactly one
case holds; the case $\theta \le 0$ is derived here. -/
theorem trichotomy [NeZero N] (hγ0 : 0 ≤ p.γ) (hγ1 : p.γ < 1) :
    (p.supPotential < p.θ ∨ (0 < p.thresholdDist ∧ p.θ < p.supPotential) ∨ p.thresholdDist = 0) ∧
      ¬ (p.supPotential < p.θ ∧ 0 < p.thresholdDist ∧ p.θ < p.supPotential) ∧
      ¬ (p.supPotential < p.θ ∧ p.thresholdDist = 0) ∧
      ¬ ((0 < p.thresholdDist ∧ p.θ < p.supPotential) ∧ p.thresholdDist = 0) ∧
      (p.thresholdDist = 0 → p.θ ≤ p.supPotential) := by
  have hd0 := p.thresholdDist_nonneg
  have hdeath : p.supPotential < p.θ → p.thresholdDist ≠ 0 := fun h hz => by
    have := (p.neural_death hγ0 hγ1 h).2.1
    linarith
  refine ⟨?_, fun ⟨h1, _, h2⟩ => by linarith, fun ⟨h1, h2⟩ => hdeath h1 h2,
    fun ⟨⟨h1, _⟩, h2⟩ => by linarith, fun hz => not_lt.1 fun h => hdeath h hz⟩
  rcases lt_trichotomy p.supPotential p.θ with h | h | h
  · exact Or.inl h
  · right; right
    by_contra hne
    have hpos : 0 < p.thresholdDist := lt_of_le_of_ne hd0 (Ne.symm hne)
    rcases p.supPotential_le_sub_or_add_le hγ0 hγ1 with h' | h' <;> linarith
  · rcases eq_or_lt_of_le hd0 with hz | hpos
    · exact Or.inr (Or.inr hz.symm)
    · exact Or.inr (Or.inl ⟨hpos, h⟩)

/-! ### A ghost orbit in the ω-limit set -/

/-- **A ghost orbit in the ω-limit set of a one-neuron Beslon–Mazet–Soula network.** Consider one
neuron with synaptic weight $W_{11} = 0$, threshold $\theta > 0$, leak rate $0 < \gamma < 1$ and
external current $I^{\mathrm{ext}}_1 = \theta (1 - \gamma)$. Its update is
$F(V) = \gamma V + \theta (1 - \gamma)$ for $V < \theta$ and $F(V) = \theta (1 - \gamma)$ for
$V \ge \theta$. Let its phase space be $\mathcal M = [V_{\min}, V_{\max}]$, with
$V_{\min} = \min(0, (\min(W_{11}, 0) + I^{\mathrm{ext}}_1) / (1 - \gamma))$ and
$V_{\max} = \max(0, (\max(W_{11}, 0) + I^{\mathrm{ext}}_1) / (1 - \gamma))$, let $\Omega$ be the
union over $x \in \mathcal M$ of the sets of accumulation points of $F^t(x)$ as $t \to \infty$,
and let $d(\Omega, \mathcal S) = \inf_{y \in \Omega} \inf_{t \ge 0} |F^t(y) - \theta|$ be the
distance of $\Omega$ to the threshold set $\mathcal S = \{\theta\}$. The orbit of $V$ is a ghost
orbit if $F^t(V) < \theta$ for every $t > 0$ and $\limsup_{t \to \infty} F^t(V) = \theta$.

Then the orbit of $0$ is a ghost orbit, $\theta$ belongs to $\Omega$, the orbit of $\theta$ is a
ghost orbit, and $d(\Omega, \mathcal S) = 0$.

Source: [B. Cessac, *A discrete time neural network model with spiking neurons. Rigorous results on
the spontaneous dynamics* (§3.4, Example 1, p. 25)][cessac2007discrete] for the ghost orbit of $0$;
the other three claims are derived here. -/
theorem isGhostOrbit_of_critical_current (p : Network 1) (hW : p.W = 0) (hθ : 0 < p.θ)
    (hγ0 : 0 < p.γ) (hγ1 : p.γ < 1) (hI : p.I = fun _ => p.θ * (1 - p.γ)) :
    p.IsGhostOrbit 0 ∧ (fun _ => p.θ) ∈ p.omegaSet ∧ p.IsGhostOrbit (fun _ => p.θ) ∧
      p.thresholdDist = 0 := by
  have hlt : ∀ t, p.θ * (1 - p.γ ^ t) < p.θ := fun t => by nlinarith [pow_pos hγ0 t]
  have horb : ∀ t, p.map^[t] 0 = fun _ => p.θ * (1 - p.γ ^ t) := by
    intro t
    induction t with
    | zero => funext i; simp
    | succ t ih =>
      rw [iterate_succ_apply', ih]
      funext i
      rw [map_apply, ite_eq_right (not_le.2 (hlt t)), hW, hI]
      simp
      ring
  have hmap : p.map (fun _ => p.θ) = p.map 0 := by
    funext i
    rw [map_apply, map_apply, hW]
    simp [not_le.2 hθ]
  have horbθ : ∀ t, 0 < t → p.map^[t] (fun _ => p.θ) = p.map^[t] 0 := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt ht
    rw [show 0 + s + 1 = s + 1 by omega, iterate_succ_apply, iterate_succ_apply, hmap]
  have hlim0 : Tendsto (fun t => p.map^[t] 0) atTop (𝓝 fun _ => p.θ) := by
    simp only [horb]
    refine tendsto_pi_nhds.2 fun i => ?_
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_sub 1).const_mul p.θ
    simpa using this
  have hghost0 : p.IsGhostOrbit 0 := by
    refine ⟨0, fun t _ => by rw [horb]; exact hlt t, ?_⟩
    exact (((continuous_apply 0).tendsto _).comp hlim0).limsup_eq
  have hmem : (fun _ => p.θ) ∈ p.omegaSet := by
    refine mem_iUnion₂.2 ⟨0, p.zero_mem_phaseSpace, ?_⟩
    rw [mem_omegaLimit_singleton_iff_mapClusterPt]
    exact hlim0.mapClusterPt
  refine ⟨hghost0, hmem, ⟨0, fun t ht => by rw [horbθ t ht, horb]; exact hlt t, ?_⟩, ?_⟩
  · have hlimθ : Tendsto (fun t => p.map^[t] (fun _ => p.θ)) atTop (𝓝 fun _ => p.θ) := by
      refine (tendsto_add_atTop_iff_nat 1).1 ?_
      simp only [fun t => horbθ (t + 1) (Nat.succ_pos t)]
      exact (tendsto_add_atTop_iff_nat 1).2 hlim0
    exact (((continuous_apply 0).tendsto _).comp hlimθ).limsup_eq
  · refine le_antisymm ?_ p.thresholdDist_nonneg
    simpa using p.thresholdDist_le hmem 0 0

end Network

end Domains.Biology.Neuroscience.BMSSpikingNetwork
