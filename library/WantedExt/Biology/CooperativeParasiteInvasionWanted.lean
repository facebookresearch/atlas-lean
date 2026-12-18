/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace WantedExt.Biology.CooperativeParasiteInvasionWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

/-- A configuration multigraph is a perfect matching of labelled half-edges;
loops and parallel edges are retained. -/
abbrev Matching (N d : ℕ) : Type :=
  {σ : Equiv.Perm (Fin N × Fin d) // ∀ h, σ h ≠ h ∧ σ (σ h) = h}

/-- A parasite's label is its birth host and its index among that host's offspring.
Each host gives birth at most once. -/
abbrev Particle (N v : ℕ) := Fin N × Fin v

/-- Dead hosts and positions of the parasites already born and still alive. -/
abbrev State (N v : ℕ) := (Fin N → Bool) × (Particle N v → Option (Fin N))

/-- One initially infected host has died and released its offspring. -/
def initialState {N v : ℕ} (i : Fin N) : State N v :=
  (fun j => decide (j = i), fun p => if p.1 = i then some i else none)

/-- One simultaneous generation, with one half-edge choice per parasite and one
Bernoulli trial per host. A single unsuccessful attacker dies; parasites at previously
empty vertices survive. Newly infected hosts release their labelled offspring. -/
def step {N d v : ℕ} (σ : Matching N d) (s : State N v)
    (edge : Particle N v → Fin d) (coin : Fin N → Bool) : State N v :=
  let arrival : Particle N v → Option (Fin N) := fun p =>
    (s.2 p).map fun i => (σ.1 (i, edge p)).1
  let attacks : Fin N → ℕ := fun i => (univ.filter fun p => arrival p = some i).card
  let fresh : Fin N → Bool := fun i => !s.1 i &&
    (decide (2 ≤ attacks i) || (decide (attacks i = 1) && coin i))
  (fun i => s.1 i || fresh i, fun p =>
    if fresh p.1 then some p.1 else
      match arrival p with
      | none => none
      | some i => if s.1 i then some i else none)

/-- The state after `t` generations using the first `t` independent movement and trial arrays. -/
def run {N d v : ℕ} (σ : Matching N d) (i : Fin N) :
    (t : ℕ) → (Fin t × Particle N v → Fin d) → (Fin t × Fin N → Bool) → State N v
  | 0, _, _ => initialState i
  | t + 1, edge, coin =>
      step σ (run σ i t (fun p => edge (p.1.castSucc, p.2))
        (fun p => coin (p.1.castSucc, p.2)))
        (fun p => edge (Fin.last t, p)) (fun j => coin (Fin.last t, j))

/-- Cumulative infections, including the initially infected host. -/
def cumulativeInfections {N v : ℕ} (s : State N v) : ℕ :=
  (univ.filter fun i => s.1 i = true).card

open Classical in
/-- Probability of reaching `u * N` cumulative infections by generation `t`, averaged
uniformly over all half-edge matchings. Conditional on the matching, every parasite chooses
an incident half-edge independently and uniformly each generation, and singleton attacks
use independent Bernoulli trials with success probability `ρ`. For an inadmissible graph
with no matching or no available half-edge, the finite-horizon formula is still defined. -/
noncomputable def finiteInvasionProb {N : ℕ} (d v : ℕ) (ρ : unitInterval)
    (i : Fin N) (u : ℝ) (t : ℕ) : ℝ :=
  let movement : Measure (Fin t × Particle N v → Fin d) :=
    Measure.pi fun _ => uniformOn (Set.univ : Set (Fin d))
  let trials : Measure (Fin t × Fin N → Bool) :=
    Measure.pi fun _ => bernoulliMeasure true false ρ
  (∑ σ : Matching N d, (movement.prod trials).real
    {ω | u * N ≤ (cumulativeInfections (run σ i t ω.1 ω.2) : ℝ)}) /
      (Fintype.card (Matching N d) : ℝ)

/-- Probability of `∃ t, cumulativeInfections t ≥ u * N`. Cumulative infections never
decrease, so this is the supremum of the consistent finite-horizon event probabilities. -/
noncomputable def invasionProb {N : ℕ} (d v : ℕ) (ρ : unitInterval)
    (i : Fin N) (u : ℝ) : ℝ :=
  ⨆ t, finiteInvasionProb d v ρ i u t

/-- The invasion threshold on a regular configuration multigraph. The sequence is indexed
by `n` with `N = n + 1` hosts, so each population is nonempty; positive degrees and even
`N * d n` are the admissibility conditions for the random walk and the half-edge matching.
There is one initially infected host and `v n` offspring at each infection. All movement
choices and singleton-infection trials are independent as in Definition 2.1.

Assume `d n = Θ(N^β)`, `0 < β < 1`, `v n → ∞`, and `ρ n * v n → x ∈ [0,1]`.
If `v n = o(√(d n))`, every fixed positive-fraction invasion probability tends to zero.
If `v n ~ c √(d n)` with `c > 0`, every such probability tends to the survival probability
of the Galton–Watson process with Poisson offspring of mean `c²/2 + x`; when this mean is
at most one, that survival probability and all these invasion limits are zero.
If `√(d n) = o(v n)`, the probability of eventually infecting every host tends to one.

Source: V. Brouard and C. Pokalyuk, "Invasion of cooperative parasites in moderately
structured host populations", Stochastic Processes and their Applications 153 (2022),
221–263, https://doi.org/10.1016/j.spa.2022.06.024; arXiv:2201.02249,
Definition 2.1, Theorem 2.2 and Propositions 3.3, 4.1 and 5.1. -/
theorem_wanted tendsto_invasionProb (d v : ℕ → ℕ) (ρ : ℕ → unitInterval)
    (initial : (n : ℕ) → Fin (n + 1)) (β : ℝ) (x : ℝ≥0)
    (hdegree : ∀ n, 0 < d n) (heven : ∀ n, Even ((n + 1) * d n))
    (hβ : 0 < β ∧ β < 1) (hx : x ≤ 1)
    (hd : Asymptotics.IsTheta atTop (fun n => (d n : ℝ))
      (fun n => ((n + 1 : ℕ) : ℝ) ^ β))
    (hv : Tendsto v atTop atTop)
    (hρv : Tendsto (fun n => (ρ n : ℝ) * v n) atTop (𝓝 (x : ℝ))) :
    (Asymptotics.IsLittleO atTop (fun n => (v n : ℝ)) (fun n => Real.sqrt (d n)) →
      ∀ u : ℝ, 0 < u → u ≤ 1 →
        Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) atTop (𝓝 0)) ∧
    (∀ c : ℝ≥0, 0 < c →
      Asymptotics.IsEquivalent atTop (fun n => (v n : ℝ))
        (fun n => (c : ℝ) * Real.sqrt (d n)) →
      (∀ u : ℝ, 0 < u → u ≤ 1 →
        Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) atTop
          (𝓝 (1 - MathlibExt.Probability.GaltonWatson.extinctionProb
            (poissonMeasure (c ^ 2 / 2 + x))))) ∧
      (c ^ 2 / 2 + x ≤ 1 →
        (1 - MathlibExt.Probability.GaltonWatson.extinctionProb
          (poissonMeasure (c ^ 2 / 2 + x)) = 0) ∧
        ∀ u : ℝ, 0 < u → u ≤ 1 →
          Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) u) atTop (𝓝 0))) ∧
    (Asymptotics.IsLittleO atTop (fun n => Real.sqrt (d n)) (fun n => (v n : ℝ)) →
      Tendsto (fun n => invasionProb (d n) (v n) (ρ n) (initial n) 1) atTop (𝓝 1))

end WantedExt.Biology.CooperativeParasiteInvasionWanted
