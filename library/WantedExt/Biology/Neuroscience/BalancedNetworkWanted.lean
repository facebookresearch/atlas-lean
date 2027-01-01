/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The van Vreeswijk–Sompolinsky sparse balanced network

Two sparse random populations, excitatory and inhibitory, with synaptic weights of order
`1/√K` and an external drive of order `√K`, where `K` is the mean in-degree. The mean input of
a neuron is then of order `√K` times a residual of excitation, inhibition and drive, so it
diverges unless that residual is of order `1/√K`, while the fluctuations of the input stay of
order one however large `K` is. That is the balance the model rests on.

## Source

C. van Vreeswijk and H. Sompolinsky, "Chaos in neuronal networks with balanced excitatory and
inhibitory activity", *Science* 274(5293) (1996), 1724–1726, doi:10.1126/science.274.5293.1724;
and "Chaotic balanced state in a model of cortical circuits", *Neural Computation* 10(6)
(1998), 1321–1371, §2, doi:10.1162/089976698300017214.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace WantedExt.Biology.Neuroscience.BalancedNetworkWanted

/-- The two populations of the model: `E` is excitatory, `I` inhibitory. -/
inductive Pop
  | E
  | I
  deriving DecidableEq

-- `deriving Fintype` fails on this inductive with the pinned toolchain, so the instance is
-- written out.
/-- The two populations form a finite type. -/
instance : Fintype Pop := ⟨{Pop.E, Pop.I}, fun x => by cases x <;> decide⟩

/-- The parameters of a sparse balanced network: the sizes of the two populations, the mean
in-degree, the signed couplings, the external drive weights and rate, and the thresholds. -/
structure Network where
  /-- Size of each population. -/
  N : Pop → ℕ
  /-- Mean in-degree. -/
  K : ℕ
  /-- Coupling from the second population to the first, before the `1/√K` scaling. -/
  J : Pop → Pop → ℝ
  /-- Weight of the external drive on each population. -/
  Eext : Pop → ℝ
  /-- Rate of the external drive. -/
  m0 : ℝ
  /-- Threshold of each population. -/
  θ : Pop → ℝ

/-- The sign and size conditions of the model: positive excitatory and drive couplings,
negative inhibitory couplings, a positive drive rate, and a mean in-degree between one and the
sizes of the populations. -/
structure Network.Valid (P : Network) : Prop where
  excitatory : 0 < P.J Pop.E Pop.E ∧ 0 < P.J Pop.I Pop.E
  inhibitory : P.J Pop.E Pop.I < 0 ∧ P.J Pop.I Pop.I < 0
  drive : 0 < P.Eext Pop.E ∧ 0 < P.Eext Pop.I ∧ 0 < P.m0
  degree : 0 < P.K ∧ ∀ β, P.K ≤ P.N β

/-- A connectivity: for each ordered pair of populations, which neurons of the second send a
synapse to which neuron of the first. -/
abbrev Connectivity (P : Network) : Type :=
  ∀ α β : Pop, Fin (P.N α) → Fin (P.N β) → Bool

/-- A state of the network: each neuron is on or off. -/
abbrev State (P : Network) : Type := ∀ β : Pop, Fin (P.N β) → Bool

/-- The mean activity of a population. -/
noncomputable def activity (P : Network) (σ : State P) (β : Pop) : ℝ :=
  (P.N β : ℝ)⁻¹ * ∑ j : Fin (P.N β), ((σ β j).toNat : ℝ)

/-- The input of a neuron whose own synapses are given by the row `r`: the scaled sum over its
synapses plus the external drive. -/
noncomputable def inputOfRow (P : Network) (r : ∀ β : Pop, Fin (P.N β) → Bool) (σ : State P)
    (α : Pop) : ℝ :=
  (∑ β : Pop, P.J α β / Real.sqrt P.K *
      ∑ j : Fin (P.N β), (if r β j then (1 : ℝ) else 0) * ((σ β j).toNat : ℝ)) +
    Real.sqrt P.K * P.Eext α * P.m0

/-- The total synaptic input of a neuron: its own row of the connectivity, read by
`inputOfRow`. -/
noncomputable def input (P : Network) (c : Connectivity P) (σ : State P) (α : Pop)
    (i : Fin (P.N α)) : ℝ :=
  inputOfRow P (fun β j => c α β i j) σ α

/-- One asynchronous update at a neuron: it turns on exactly when its input exceeds its
threshold. -/
noncomputable def update (P : Network) (c : Connectivity P) (α : Pop) (i : Fin (P.N α))
    (σ : State P) : State P :=
  Function.update σ α (Function.update (σ α) i (decide (P.θ α < input P c σ α i)))

/-- The law of one synapse of the sparse random connectivity from `β`: present with
probability `K / N β`. -/
noncomputable def synapseLaw (P : Network) (β : Pop) : Measure Bool :=
  ENNReal.ofReal ((P.K : ℝ) / P.N β) • Measure.dirac true +
    ENNReal.ofReal (1 - (P.K : ℝ) / P.N β) • Measure.dirac false

/-- The law of the synapses reaching one neuron: they are independent, each present with the
probability of its source population. -/
noncomputable def rowLaw (P : Network) :
    Measure (∀ β : Pop, Fin (P.N β) → Bool) :=
  Measure.pi fun β => Measure.pi fun _ : Fin (P.N β) => synapseLaw P β

/-- **The balance of a sparse strongly coupled network** (the model of van Vreeswijk and
Sompolinsky, with the scaling of its Section 2).

Fix a valid network `P`, a state `σ` with mean activities `m_E` and `m_I`, and a neuron of
population `α`, whose synapses are the row `r`. Over the sparse random connectivity:

1. the mean input of the neuron is `√K (J_{αE} m_E + J_{αI} m_I + E_α m_0)`;
2. its variance is `∑_β J_{αβ}² m_β (1 - K / N_β)`.

The source states Eq. (3.6) without the factor `1 - K / N_β`, neglecting terms of relative
order `K / N` (Eq. (3.12)); the exact variance over the connectivity at a fixed state, with
that factor, is derived here and the source does not prove it.

Source: van Vreeswijk and Sompolinsky, Neural Computation 10 (1998), §3, Eqs. (3.5) and (3.6),
derived in Eqs. (3.11) and (3.12). -/
theorem_wanted balanced_network_input_mean_and_variance
    (P : Network) (hP : P.Valid) (σ : State P) (α : Pop) :
    (∫ r, inputOfRow P r σ α ∂(rowLaw P) =
        Real.sqrt P.K * (∑ β : Pop, P.J α β * activity P σ β + P.Eext α * P.m0)) ∧
      (∫ r, (inputOfRow P r σ α -
            Real.sqrt P.K * (∑ β : Pop, P.J α β * activity P σ β + P.Eext α * P.m0)) ^ 2
          ∂(rowLaw P) =
        ∑ β : Pop, P.J α β ^ 2 * activity P σ β * (1 - (P.K : ℝ) / P.N β))

/-- **Divergence of the mean input off balance.** For a family of networks with the same
couplings and drive, whose mean in-degree tends to infinity while staying small beside the
sizes of the populations, and states whose mean activities keep the balance residual at least
`δ > 0` in absolute value, the mean input of a neuron diverges in absolute value, while its
variance stays bounded by a constant that does not depend on the mean in-degree. Only a
residual of order `1/√K` keeps the input of order one, which is the balance the model rests
on. The validity of the networks and the hypotheses on the drive and on the sparsity are not
needed for the conclusion; they record the regime of the source.

Source: van Vreeswijk and Sompolinsky, Neural Computation 10 (1998), §3, Eqs. (3.5) and (3.6),
derived in Eqs. (3.11) and (3.12). -/
theorem_wanted balanced_network_requires_cancellation
    (P : ℕ → Network) (_hP : ∀ n, (P n).Valid)
    (hJ : ∀ n, (P n).J = (P 0).J)
    (_hE : ∀ n, (P n).Eext = (P 0).Eext) (_hm : ∀ n, (P n).m0 = (P 0).m0)
    (hK : Tendsto (fun n => ((P n).K : ℝ)) atTop atTop)
    (_hsparse : ∀ β, Tendsto (fun n => ((P n).K : ℝ) / (P n).N β) atTop (𝓝 0))
    (σ : ∀ n, State (P n)) (α : Pop) (δ : ℝ) (hδ : 0 < δ)
    (hres : ∀ n, δ ≤ |∑ β : Pop, (P n).J α β * activity (P n) (σ n) β +
      (P n).Eext α * (P n).m0|) :
    Tendsto (fun n => |Real.sqrt (P n).K *
        (∑ β : Pop, (P n).J α β * activity (P n) (σ n) β + (P n).Eext α * (P n).m0)|)
      atTop atTop ∧
      ∃ C : ℝ, ∀ n, (∑ β : Pop, (P n).J α β ^ 2 * activity (P n) (σ n) β *
        (1 - ((P n).K : ℝ) / (P n).N β)) ≤ C

end WantedExt.Biology.Neuroscience.BalancedNetworkWanted
