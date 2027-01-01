/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.SynapticKernel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The current-sum LFP proxy of an integrate-and-fire network

A network of leaky integrate-and-fire neurons in two populations, pyramidal cells and
interneurons, is coupled by AMPA and GABA synapses whose currents are sums of delayed
difference-of-exponentials pulses. Its local field potential proxy sums the absolute synaptic
currents onto the pyramidal cells.

* `Network`: the populations, the connectivity and the parameters, with $\tau_m > 0$,
  $0 < \tau_r < \tau_d$ and nonnegative efficacies; `Network.HasPageValues`: the values of the
  page's network.
* `Network.pulse`, `Network.current`: the pulse of one presynaptic spike, and the AMPA and GABA
  currents of the neurons for given spike trains.
* `Network.IsTrajectory`: membrane potentials and spike trains that follow the integrate-and-fire
  dynamics on a time interval.
* `Network.lfp`: the current-sum LFP proxy.
* `Network.pulse_eq`: for every network, the closed form of a pulse.
* `Network.pulse_impulseResponse`: for every network, a pulse is the impulse response of a linear
  two-stage cascade, integrable with area $\tau_m J$, and nonnegative when $J \ge 0$.
* `Network.lfp_eq_sum`: for every network and all spike trains, the currents are nonnegative and
  the LFP is the sum of the AMPA and GABA currents onto the pyramidal cells.
* `Network.isTrajectory_rest`: for a network with a positive threshold, the silent network at
  rest is a trajectory on every interval, with zero LFP.

## Conventions

Times are in ms and potentials in mV. Spike trains are finite sets of spike times, for example
the spikes of a finite simulation. The connectivity and the external spike trains are given data.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory
open WantedExt.Biology.SynapticKernel (biexpKernel synInput synaptic_biexponential_alpha)

namespace Domains.Biology.Neuroscience.CurrentSumLFP

/-- **Populations of an integrate-and-fire network.** In a network of leaky integrate-and-fire
neurons, each neuron is a pyramidal cell (excitatory) or an interneuron (inhibitory).

Source: as defined on the repository page [Current-sum LFP proxy of an integrate-and-fire
network](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/lfp-spectra-of-excitatory-inhibitory-networks/current-sum-lfp-proxy-of-an-integrate-and-fire-network.md),
which credits [A. Mazzoni, S. Panzeri, N. K. Logothetis and N. Brunel, *Encoding of naturalistic
stimuli by local field potential spectra in networks of excitatory and inhibitory neurons*
(Methods, network model (Equations 1–5, Tables 2–3))][mazzoni2008encoding]
(not read; unverified). -/
inductive Population
  | pyramidal
  | interneuron
  deriving DecidableEq

/-- **Synapse types of an integrate-and-fire network.** In a network of leaky integrate-and-fire
neurons, a synapse is of AMPA type (excitatory) or of GABA type (inhibitory).

Source: as defined on the repository page [Current-sum LFP proxy of an integrate-and-fire
network](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/lfp-spectra-of-excitatory-inhibitory-networks/current-sum-lfp-proxy-of-an-integrate-and-fire-network.md),
which credits [A. Mazzoni, S. Panzeri, N. K. Logothetis and N. Brunel, *Encoding of naturalistic
stimuli by local field potential spectra in networks of excitatory and inhibitory neurons*
(Methods, network model (Equations 1–5, Tables 2–3))][mazzoni2008encoding]
(not read; unverified). -/
inductive Synapse
  | ampa
  | gaba
  deriving DecidableEq

/-- **A network of leaky integrate-and-fire neurons with AMPA and GABA synapses.** A network of
$N$ neurons consists of: the population of each neuron, pyramidal cell or interneuron; for each
neuron $k$, the finite set of its presynaptic neurons, those projecting to $k$; the membrane time
constant $\tau_m$ of each population; the firing threshold $V_{\mathrm{thr}}$ and the reset
potential $V_{\mathrm{res}}$; the refractory period $\tau_{\mathrm{ref}}$ of each population; the
synaptic latency $\tau_L$; the rise time $\tau_r$ and the decay time $\tau_d$ of each synapse type,
AMPA or GABA, onto each receiving population; the efficacy $J$ of the synapses from each
presynaptic population onto each postsynaptic population; and the efficacy of the external
synapses onto each population. The conditions are $\tau_m > 0$, $0 < \tau_r < \tau_d$ and
nonnegative efficacies. The resting potential is $0$. The connectivity is a parameter of the
network; the page's network draws it at random, each directed pair of neurons independently with
probability $0.2$.

The encoding for any number of neurons, any connectivity and any parameter values is introduced
here.

Source: introduced here, for the network of the repository page [Current-sum LFP proxy of an
integrate-and-fire network](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/lfp-spectra-of-excitatory-inhibitory-networks/current-sum-lfp-proxy-of-an-integrate-and-fire-network.md),
which is defined there for $5000$ neurons with the values of the page's network, and which credits
[A. Mazzoni, S. Panzeri, N. K. Logothetis and N. Brunel, *Encoding of naturalistic stimuli by local
field potential spectra in networks of excitatory and inhibitory neurons* (Methods, network model
(Equations 1–5, Tables 2–3))][mazzoni2008encoding] (not read; unverified). -/
structure Network (N : ℕ) where
  /-- The population of each neuron. -/
  pop : Fin N → Population
  /-- The presynaptic neurons of each neuron, those projecting to it. -/
  pre : Fin N → Finset (Fin N)
  /-- The membrane time constant of each population. -/
  τm : Population → ℝ
  /-- The firing threshold. -/
  Vthr : ℝ
  /-- The reset potential. -/
  Vres : ℝ
  /-- The refractory period of each population. -/
  τref : Population → ℝ
  /-- The synaptic latency. -/
  τL : ℝ
  /-- The rise time of each synapse type onto each receiving population. -/
  τr : Synapse → Population → ℝ
  /-- The decay time of each synapse type onto each receiving population. -/
  τd : Synapse → Population → ℝ
  /-- The efficacy of the synapses from a presynaptic onto a postsynaptic population. -/
  J : Population → Population → ℝ
  /-- The efficacy of the external synapses onto each population. -/
  Jext : Population → ℝ
  /-- The membrane time constants are positive. -/
  τm_pos : ∀ p, 0 < τm p
  /-- The rise times are positive. -/
  τr_pos : ∀ s p, 0 < τr s p
  /-- Every rise time is shorter than the corresponding decay time. -/
  τr_lt_τd : ∀ s p, τr s p < τd s p
  /-- The efficacies are nonnegative. -/
  J_nonneg : ∀ p q, 0 ≤ J p q
  /-- The external efficacies are nonnegative. -/
  Jext_nonneg : ∀ p, 0 ≤ Jext p

namespace Network

variable {N : ℕ} (M : Network N)

/-- **Postsynaptic pulse of one spike.** For a receiving population $p$, with membrane time
constant $\tau_m$, a synapse type $s$, with rise and decay times $\tau_r < \tau_d$ onto $p$, an
efficacy $J$ and a presynaptic spike at time $t^*$, the pulse at time $t$ is

$$J\,\frac{\tau_m}{\tau_d - \tau_r}\Bigl(e^{-(t - t^* - \tau_L)/\tau_d} -
e^{-(t - t^* - \tau_L)/\tau_r}\Bigr)$$

if $t \ge t^* + \tau_L$, with $\tau_L$ the synaptic latency, and $0$ otherwise: the bi-exponential
synaptic kernel of total charge $\tau_m J$, delayed by $t^* + \tau_L$.

Normalizing by the membrane time constant of the receiving population is introduced here.

Source: as defined on the repository page [Current-sum LFP proxy of an integrate-and-fire
network](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/lfp-spectra-of-excitatory-inhibitory-networks/current-sum-lfp-proxy-of-an-integrate-and-fire-network.md),
which credits [A. Mazzoni, S. Panzeri, N. K. Logothetis and N. Brunel, *Encoding of naturalistic
stimuli by local field potential spectra in networks of excitatory and inhibitory neurons*
(Methods, network model (Equations 1–5, Tables 2–3))][mazzoni2008encoding]
(not read; unverified). -/
def pulse (p : Population) (s : Synapse) (J tstar t : ℝ) : ℝ :=
  if tstar + M.τL ≤ t then
    biexpKernel (M.τm p * J) (M.τr s p) (M.τd s p) (t - tstar - M.τL)
  else 0

/-- **AMPA and GABA currents.** Let each neuron have a finite set of spike times and receive a
finite set of external spike times. The AMPA current $I_{A,k}(t)$ of a neuron $k$ of population
$p$ is the sum of the AMPA pulses onto $p$ of the spikes of the pyramidal presynaptic neurons of
$k$, with efficacy $J(\text{pyramidal}, p)$, plus the AMPA pulses onto $p$ of the external spikes
arriving at $k$, with the external efficacy of $p$. Its GABA current $I_{G,k}(t)$ is the sum of
the GABA pulses onto $p$ of the spikes of the interneurons presynaptic to $k$, with efficacy
$J(\text{interneuron}, p)$. Each pulse is the delayed difference-of-exponentials pulse of the
spike. The external spike trains are given data; the page's network draws them as Poisson spike
trains with a common time-varying rate.

Recording spike trains as finite sets of spike times is introduced here.

Source: as defined on the repository page [Current-sum LFP proxy of an integrate-and-fire
network](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/lfp-spectra-of-excitatory-inhibitory-networks/current-sum-lfp-proxy-of-an-integrate-and-fire-network.md),
which credits [A. Mazzoni, S. Panzeri, N. K. Logothetis and N. Brunel, *Encoding of naturalistic
stimuli by local field potential spectra in networks of excitatory and inhibitory neurons*
(Methods, network model (Equations 1–5, Tables 2–3))][mazzoni2008encoding]
(not read; unverified). -/
def current (spikes ext : Fin N → Finset ℝ) : Synapse → Fin N → ℝ → ℝ
  | .ampa, k, t =>
      (∑ j ∈ (M.pre k).filter (fun j => M.pop j = .pyramidal), ∑ u ∈ spikes j,
        M.pulse (M.pop k) .ampa (M.J .pyramidal (M.pop k)) u t) +
      ∑ u ∈ ext k, M.pulse (M.pop k) .ampa (M.Jext (M.pop k)) u t
  | .gaba, k, t =>
      ∑ j ∈ (M.pre k).filter (fun j => M.pop j = .interneuron), ∑ u ∈ spikes j,
        M.pulse (M.pop k) .gaba (M.J .interneuron (M.pop k)) u t

/-- **Trajectories of the network.** Let $T$ be a time, let each neuron $k$ have a finite set of
spike times and a membrane potential $V_k$, and let external spike trains be given. These form a
trajectory on $[0, T]$ when, for every neuron $k$, of population $p$, with refractory period
$\tau_{\mathrm{ref}}$, membrane time constant $\tau_m$ and AMPA and GABA currents $I_{A,k}$ and
$I_{G,k}$:

1. every spike time $u$ of $k$ lies in $(0, T]$, and $V_k(t)$ tends to the threshold
   $V_{\mathrm{thr}}$ as $t$ increases to $u$;
2. after every spike time $u$ of $k$, $V_k = V_{\mathrm{res}}$ on $[u, u + \tau_{\mathrm{ref}}]$;
3. $V_k < V_{\mathrm{thr}}$ on $[0, T]$;
4. at every time $t \in (0, T)$ outside the intervals $[u, u + \tau_{\mathrm{ref}}]$ of the spike
   times $u$ of $k$, $V_k$ is differentiable with
   $\tau_m V_k'(t) = -V_k(t) + I_{A,k}(t) - I_{G,k}(t)$;
5. $V_k$ is right-continuous at $0$ and at the end $u + \tau_{\mathrm{ref}} < T$ of each of these
   intervals.

This encodes the page's rule: the neuron spikes when its potential reaches the threshold, is reset
to $V_{\mathrm{res}}$ and is refractory for $\tau_{\mathrm{ref}}$, and otherwise follows the
membrane equation. For degenerate parameters: if $\tau_{\mathrm{ref}} < 0$ the refractory
intervals are empty, and if $\tau_{\mathrm{ref}} \ge 0$ and $V_{\mathrm{res}} \ge V_{\mathrm{thr}}$
no trajectory has a spike, since item 2 gives $V_k(u) = V_{\mathrm{res}}$ at a spike time $u$ while
item 3 requires $V_k(u) < V_{\mathrm{thr}}$.

Holding the potential at $V_{\mathrm{res}}$ during the refractory period is introduced here.

Source: as defined on the repository page [Current-sum LFP proxy of an integrate-and-fire
network](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/lfp-spectra-of-excitatory-inhibitory-networks/current-sum-lfp-proxy-of-an-integrate-and-fire-network.md),
which credits [A. Mazzoni, S. Panzeri, N. K. Logothetis and N. Brunel, *Encoding of naturalistic
stimuli by local field potential spectra in networks of excitatory and inhibitory neurons*
(Methods, network model (Equations 1–5, Tables 2–3))][mazzoni2008encoding]
(not read; unverified). -/
def IsTrajectory (spikes ext : Fin N → Finset ℝ) (V : Fin N → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ k : Fin N,
    (∀ u ∈ spikes k, 0 < u ∧ u ≤ T ∧ Tendsto (V k) (𝓝[<] u) (𝓝 M.Vthr)) ∧
    (∀ u ∈ spikes k, ∀ t ∈ Icc u (u + M.τref (M.pop k)), V k t = M.Vres) ∧
    (∀ t ∈ Icc 0 T, V k t < M.Vthr) ∧
    (∀ t ∈ Ioo 0 T, (∀ u ∈ spikes k, t ∉ Icc u (u + M.τref (M.pop k))) →
      HasDerivAt (V k)
        ((-V k t + M.current spikes ext .ampa k t - M.current spikes ext .gaba k t) /
          M.τm (M.pop k)) t) ∧
    ContinuousWithinAt (V k) (Ici 0) 0 ∧
    (∀ u ∈ spikes k, u + M.τref (M.pop k) < T →
      ContinuousWithinAt (V k) (Ici (u + M.τref (M.pop k))) (u + M.τref (M.pop k)))

/-- **Current-sum LFP proxy for given spike trains.** Consider a network of leaky
integrate-and-fire neurons, pyramidal cells and interneurons. The potential of a neuron $k$
follows $\tau_m V_k' = -V_k + I_{A,k} - I_{G,k}$ between spikes, where $\tau_m$ is the membrane
time constant of its population, and the neuron spikes when $V_k$ reaches the threshold, is reset
and is refractory. Here $I_{A,k}$ and $I_{G,k}$ are its
AMPA and GABA currents, sums of delayed difference-of-exponentials pulses of the spikes of its
presynaptic neurons and, for AMPA, of the external spikes it receives. Given the spike times of
the neurons and the external spike times, the simulated local field potential at time $t$ is

$$\mathrm{LFP}(t) = \sum_{k \in \text{pyramidal}} \bigl(|I_{A,k}(t)| + |I_{G,k}(t)|\bigr),$$

the sum over the pyramidal cells of the absolute values of their AMPA and GABA currents at $t$.
Along a trajectory of the network, the spike trains are those its dynamics generate.

Source: as defined on the repository page [Current-sum LFP proxy of an integrate-and-fire
network](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/lfp-spectra-of-excitatory-inhibitory-networks/current-sum-lfp-proxy-of-an-integrate-and-fire-network.md),
which credits [A. Mazzoni, S. Panzeri, N. K. Logothetis and N. Brunel, *Encoding of naturalistic
stimuli by local field potential spectra in networks of excitatory and inhibitory neurons*
(Methods, network model (Equations 1–5, Tables 2–3) and "Generation of Simulated Local Field
Potentials")][mazzoni2008encoding] (not read; unverified). -/
def lfp (spikes ext : Fin N → Finset ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k => M.pop k = .pyramidal),
    (|M.current spikes ext .ampa k t| + |M.current spikes ext .gaba k t|)

/-- **Values of the 5000-neuron network.** A network has these values when it has $N = 5000$
neurons, $4000$ of them pyramidal cells and the others interneurons, membrane time constants
$20$ ms for pyramidal cells and $10$ ms for interneurons, threshold $V_{\mathrm{thr}} = 18$ mV,
reset potential $V_{\mathrm{res}} = 11$ mV, refractory periods $2$ ms for pyramidal cells and
$1$ ms for interneurons, and latency $\tau_L = 1$ ms. The synaptic time constants, the efficacies
and the connectivity are free.

Source: as defined on the repository page [Current-sum LFP proxy of an integrate-and-fire
network](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/lfp-spectra-of-excitatory-inhibitory-networks/current-sum-lfp-proxy-of-an-integrate-and-fire-network.md),
which credits [A. Mazzoni, S. Panzeri, N. K. Logothetis and N. Brunel, *Encoding of naturalistic
stimuli by local field potential spectra in networks of excitatory and inhibitory neurons*
(Methods, network model (Equations 1–5, Tables 2–3))][mazzoni2008encoding]
(not read; unverified). -/
def HasPageValues : Prop :=
  N = 5000 ∧ (Finset.univ.filter (fun k : Fin N => M.pop k = .pyramidal)).card = 4000 ∧
    M.τm .pyramidal = 20 ∧ M.τm .interneuron = 10 ∧ M.Vthr = 18 ∧ M.Vres = 11 ∧
    M.τref .pyramidal = 2 ∧ M.τref .interneuron = 1 ∧ M.τL = 1

-- Closed form of a pulse: for every receiving population `p`, synapse type `s`, efficacy `J`,
-- spike time `t*` and time `t`, the pulse is `J τm / (τd - τr) * (exp (-(t - t* - τL) / τd) -
-- exp (-(t - t* - τL) / τr))` if `t* + τL ≤ t` and `0` otherwise.
theorem pulse_eq (p : Population) (s : Synapse) (J tstar t : ℝ) :
    M.pulse p s J tstar t =
      if tstar + M.τL ≤ t then
        J * (M.τm p / (M.τd s p - M.τr s p)) *
          (Real.exp (-(t - tstar - M.τL) / M.τd s p) - Real.exp (-(t - tstar - M.τL) / M.τr s p))
      else 0 := by
  unfold pulse biexpKernel
  split_ifs <;> ring

private lemma biexpKernel_eq_mul (A τr τd t : ℝ) :
    biexpKernel A τr τd t = A * biexpKernel 1 τr τd t := by
  unfold biexpKernel
  ring

private lemma synInput_eq_mul (A τr t : ℝ) : synInput A τr t = A * synInput 1 τr t := by
  unfold synInput
  ring

/-- A pulse is the kernel, restricted to nonnegative times, shifted to the arrival time. -/
private lemma pulse_eq_indicator (p : Population) (s : Synapse) (J tstar t : ℝ) :
    M.pulse p s J tstar t =
      (Ici 0).indicator (fun u => biexpKernel (M.τm p * J) (M.τr s p) (M.τd s p) u)
        (t - (tstar + M.τL)) := by
  unfold pulse
  rw [indicator_apply]
  simp only [mem_Ici, sub_nonneg, sub_sub]

-- Pulses are impulse responses: with `c = t* + τL` and `x(t) = (τm J / τr) exp (-(t - c) / τr)`,
-- the pulse `I` vanishes up to `c`, `x(c) = τm J / τr`, after `c` the cascade
-- `τr x' = -x`, `τd I' = -I + x` holds, `I ≥ 0` when `J ≥ 0`, and `I` is integrable with area
-- `τm J` (the claims of the page's expansion, from `synaptic_biexponential_alpha`).
theorem pulse_impulseResponse (p : Population) (s : Synapse) (J tstar : ℝ) :
    (∀ t, t < tstar + M.τL → M.pulse p s J tstar t = 0) ∧
      M.pulse p s J tstar (tstar + M.τL) = 0 ∧
      synInput (M.τm p * J) (M.τr s p) (tstar + M.τL - (tstar + M.τL)) =
        M.τm p * J / M.τr s p ∧
      (∀ t, tstar + M.τL < t →
        HasDerivAt (fun t => synInput (M.τm p * J) (M.τr s p) (t - (tstar + M.τL)))
            (-synInput (M.τm p * J) (M.τr s p) (t - (tstar + M.τL)) / M.τr s p) t ∧
          HasDerivAt (M.pulse p s J tstar)
            ((-M.pulse p s J tstar t +
                synInput (M.τm p * J) (M.τr s p) (t - (tstar + M.τL))) / M.τd s p) t) ∧
      (0 ≤ J → ∀ t, 0 ≤ M.pulse p s J tstar t) ∧
      Integrable (M.pulse p s J tstar) ∧
      ∫ t, M.pulse p s J tstar t = M.τm p * J := by
  set A := M.τm p * J with hA
  set c := tstar + M.τL with hc
  have hτr := M.τr_pos s p
  have hτd : 0 < M.τd s p := hτr.trans (M.τr_lt_τd s p)
  have hk := synaptic_biexponential_alpha.1 (M.τr s p) (M.τd s p) 1 hτr hτd one_pos
    (M.τr_lt_τd s p).ne
  obtain ⟨-, hdu, hdg, -, -, -, hpos, hint, hval, -⟩ := hk
  have hind := M.pulse_eq_indicator p s J tstar
  have hlate : ∀ t, c ≤ t → M.pulse p s J tstar t = biexpKernel A (M.τr s p) (M.τd s p) (t - c) :=
    fun t ht => by
      rw [hind, indicator_of_mem (mem_Ici.2 (sub_nonneg.2 ht))]
  have hnn1 : ∀ u, 0 ≤ u → 0 ≤ biexpKernel 1 (M.τr s p) (M.τd s p) u := by
    intro u hu
    rcases hu.eq_or_lt with h | h
    · rw [← h]
      unfold biexpKernel
      simp
    · exact (hpos u h).le
  refine ⟨fun t ht => ?_, ?_, ?_, fun t ht => ?_, fun hJ t => ?_, ?_, ?_⟩
  · rw [hind, indicator_of_notMem (by simpa [sub_nonneg] using ht)]
  · rw [hlate c le_rfl, sub_self, biexpKernel_eq_mul]
    unfold biexpKernel
    simp
  · rw [sub_self]
    unfold synInput
    simp
  · have hu : 0 ≤ t - c := (sub_pos.2 ht).le
    refine ⟨?_, ?_⟩
    · have h1 := ((hdu (t - c) hu).const_mul A).comp_sub_const t c
      convert h1 using 1
      · funext x
        exact synInput_eq_mul A _ _
      · rw [synInput_eq_mul]
        ring
    · have h1 := ((hdg (t - c) hu).const_mul A).comp_sub_const t c
      have hev : (fun x => A * biexpKernel 1 (M.τr s p) (M.τd s p) (x - c)) =ᶠ[𝓝 t]
          M.pulse p s J tstar := by
        filter_upwards [lt_mem_nhds ht] with x hx
        rw [hlate x hx.le, biexpKernel_eq_mul A]
      refine (h1.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [hlate t ht.le, biexpKernel_eq_mul A, synInput_eq_mul A]
      ring
  · rw [hind]
    by_cases ht : t - c ∈ Ici (0 : ℝ)
    · rw [indicator_of_mem ht, biexpKernel_eq_mul]
      exact mul_nonneg (mul_nonneg (M.τm_pos p).le hJ) (hnn1 _ ht)
    · rw [indicator_of_notMem ht]
  · have hI : Integrable ((Ici (0 : ℝ)).indicator
        (fun u => biexpKernel A (M.τr s p) (M.τd s p) u)) := by
      rw [integrable_indicator_iff measurableSet_Ici]
      have : (fun u => biexpKernel A (M.τr s p) (M.τd s p) u) =
          fun u => A * biexpKernel 1 (M.τr s p) (M.τd s p) u :=
        funext fun u => biexpKernel_eq_mul A _ _ u
      rw [this]
      exact hint.const_mul A
    have := hI.comp_sub_right c
    convert this using 1
    funext t
    exact hind t
  · have e1 : (fun t => M.pulse p s J tstar t) = fun t => (Ici (0 : ℝ)).indicator
        (fun u => biexpKernel A (M.τr s p) (M.τd s p) u) (t - c) := funext hind
    rw [e1, integral_sub_right_eq_self (fun t => (Ici (0 : ℝ)).indicator
        (fun u => biexpKernel A (M.τr s p) (M.τd s p) u) t) c,
      integral_indicator measurableSet_Ici]
    simp_rw [biexpKernel_eq_mul A]
    rw [integral_const_mul, hval, mul_one]

-- The AMPA and GABA currents are nonnegative, so the LFP is the sum of the currents onto the
-- pyramidal cells.
theorem lfp_eq_sum (spikes ext : Fin N → Finset ℝ) (t : ℝ) :
    (∀ s k, 0 ≤ M.current spikes ext s k t) ∧
      M.lfp spikes ext t = ∑ k ∈ Finset.univ.filter (fun k => M.pop k = .pyramidal),
        (M.current spikes ext .ampa k t + M.current spikes ext .gaba k t) := by
  have hp : ∀ p s J u, 0 ≤ J → 0 ≤ M.pulse p s J u t := fun p s J u hJ =>
    (M.pulse_impulseResponse p s J u).2.2.2.2.1 hJ t
  have hc : ∀ s k, 0 ≤ M.current spikes ext s k t := by
    intro s k
    cases s
    · exact add_nonneg
        (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun u _ => hp _ _ _ _ (M.J_nonneg _ _))
        (Finset.sum_nonneg fun u _ => hp _ _ _ _ (M.Jext_nonneg _))
    · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun u _ =>
        hp _ _ _ _ (M.J_nonneg _ _)
  refine ⟨hc, ?_⟩
  unfold lfp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_of_nonneg (hc .ampa k), abs_of_nonneg (hc .gaba k)]

-- Non-vacuity: for a positive threshold, the silent network at rest is a trajectory on every
-- interval, with zero LFP.
theorem isTrajectory_rest (hthr : 0 < M.Vthr) (T : ℝ) :
    M.IsTrajectory (fun _ => ∅) (fun _ => ∅) (fun _ _ => 0) T ∧
      ∀ t, M.lfp (fun _ => ∅) (fun _ => ∅) t = 0 := by
  have hcur : ∀ s k t, M.current (fun _ => ∅) (fun _ => ∅) s k t = 0 := by
    intro s k t
    cases s <;> simp [current]
  refine ⟨fun k => ⟨by simp, by simp, fun t _ => hthr, fun t _ _ => ?_,
    continuousWithinAt_const, by simp⟩, fun t => ?_⟩
  · rw [hcur, hcur]
    simpa using hasDerivAt_const t (0 : ℝ)
  · unfold lfp
    simp [hcur]

end Network

end Domains.Biology.Neuroscience.CurrentSumLFP
