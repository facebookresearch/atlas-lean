/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassingWLEquitable
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import MathlibExt.Analysis.ODE.LaSalle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Equitable reduction of the network SIRS equations

A node and a cell use the same SIRS right-hand side. Only the input to its incidence term
changes: the adjacency matrix acts on node infections, the quotient on cell infections.
-/

namespace WantedExt.Biology.Epidemiology.NetworkSIRS

open Filter Topology Matrix MathlibExt.Analysis.ODE
open CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted

open Classical in
/-- **Equitable-partition reduction of mean-field network SIRS with vaccination.**
On a finite connected simple undirected graph with adjacency matrix `A`, write the
probabilities at node `i` as `(Sᵢ, Iᵢ, Rᵢ)`. With infection rate `β ≥ 0` per edge, recovery rate
`δ > 0`, immunity-loss rate `γ > 0` and vaccination rate `σ ≥ 0`, the independence closure gives
infection flux `bᵢ = β Sᵢ (A I)ᵢ` and derivatives
`(-bᵢ + γ Rᵢ - σ Sᵢ, bᵢ - δ Iᵢ, δ Iᵢ - γ Rᵢ + σ Sᵢ)`.
Solutions take derivatives within `[0, ∞)`. Every initial state of nodewise nonnegative triples
summing to one admits a forward solution, and all such solutions stay in this state space.

In an equitable partition into nonempty cells, every node of cell `h` has the same number
`dₕₖ` of neighbours in cell `k`. The quotient matrix `d` and `A` have the same spectral radius.
Lifting cell values to nodes intertwines the two vector fields. If each node starts at its
cell's average triple, it stays at the cell average, and the averages solve the same equations
with `d` replacing `A`.

The disease-free equilibrium is `(γ / (γ + σ), 0, σ / (γ + σ))` at every node. Put `τ = β / δ`
and `τc = ((γ + σ) / γ) / ρ(A)`. The two real rate ratios presuppose nonzero `δ` and `γ`.
The spectral radius `ρ(A)` is taken over `ℂ`, with the reciprocal in the extended nonnegative
reals, so the isolated singleton has threshold `∞`. For `τ ≤ τc` the disease-free equilibrium
is Lyapunov stable and attracts every state.

For `τ > τc` the system is uniformly persistent: a common positive lower bound eventually
holds at every node for all three probabilities of any solution starting with some infection.
There is a unique endemic equilibrium (an equilibrium with some infection), strictly positive
throughout. It is locally asymptotically stable if `δ ≥ σ`; on a regular graph with `δ > σ`
it attracts every strictly positive state constant across nodes. Stability and attraction are
relative to the state space.

Source: [Stefania Ottaviano and Stefano Bonaccorsi, *Some aspects of the Markovian SIRS
epidemic on networks and its mean-field approximation* (arXiv:1912.11287, 2019, §3, Mean-field
approximation, and §4, Stability analysis, equitable partitions, cell invariance and attraction
on regular graphs)][ottaviano2019sirs] (not read; unverified). -/
theorem_wanted equitable_partition_reduction {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (β δ γ σ : ℝ)
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hγ : 0 < γ) (hσ : 0 ≤ σ) :
    let rhs (x : ℝ × ℝ × ℝ) (p : ℝ) :=
      let (S, I, R) := x
      let b := β * S * p
      (-b + γ * R - σ * S, b - δ * I, δ * I - γ * R + σ * S)
    let F (x : V → ℝ × ℝ × ℝ) (i : V) :=
      rhs (x i) ((G.adjMatrix ℝ *ᵥ fun j => (x j).2.1) i)
    let Ω : Set (V → ℝ × ℝ × ℝ) := {x | ∀ i, 0 ≤ (x i).1 ∧ 0 ≤ (x i).2.1 ∧
      0 ≤ (x i).2.2 ∧ (x i).1 + (x i).2.1 + (x i).2.2 = 1}
    let positive (x : V → ℝ × ℝ × ℝ) :=
      ∀ i, 0 < (x i).1 ∧ 0 < (x i).2.1 ∧ 0 < (x i).2.2
    let infected (x : V → ℝ × ℝ × ℝ) := ∃ i, 0 < (x i).2.1
    let solves (x : ℝ → V → ℝ × ℝ × ℝ) := IsIntegralCurveOn x (fun _ => F) (Set.Ici 0)
    let ρ := spectralRadius ℂ (G.adjMatrix ℂ)
    let τ := ENNReal.ofReal (β / δ)
    let τc := ENNReal.ofReal ((γ + σ) / γ) / ρ
    let E₀ := fun _ : V => (γ / (γ + σ), (0 : ℝ), σ / (γ + σ))
    IsForwardInvariant F Ω ∧
    (∀ x, solves x → x 0 ∈ Ω → ∀ t ≥ 0, x t ∈ Ω) ∧
    (∀ (n : ℕ) (π : V → Fin n), Function.Surjective π → IsEquitableColoring G π →
      let avg (x : V → ℝ × ℝ × ℝ) (h : Fin n) :=
        let cell := Finset.univ.filter fun i => π i = h
        (cell.card : ℝ)⁻¹ • ∑ i ∈ cell, x i
      ∃ d : Matrix (Fin n) (Fin n) ℕ,
        (∀ i k, d (π i) k = ((G.neighborFinset i).filter fun j => π j = k).card) ∧
        spectralRadius ℂ (d.map fun m => (m : ℂ)) = ρ ∧
        let Q (y : Fin n → ℝ × ℝ × ℝ) (h : Fin n) :=
          rhs (y h) ((d.map (fun m => (m : ℝ)) *ᵥ fun k => (y k).2.1) h)
        (∀ y, F (y ∘ π) = Q y ∘ π) ∧
        ∀ x, solves x → x 0 ∈ Ω → x 0 = avg (x 0) ∘ π →
          (∀ t ≥ 0, x t = avg (x t) ∘ π) ∧
          IsIntegralCurveOn (avg ∘ x) (fun _ => Q) (Set.Ici 0)) ∧
    E₀ ∈ Ω ∧ F E₀ = 0 ∧
    (τ ≤ τc → LyapunovStable F Ω E₀ ∧
      ∀ x, solves x → x 0 ∈ Ω → Tendsto x atTop (𝓝 E₀)) ∧
    (τc < τ →
      (∃ ε > 0, ∀ x, solves x → x 0 ∈ Ω → infected (x 0) →
        ∀ᶠ t in atTop, ∀ i, ε ≤ (x t i).1 ∧ ε ≤ (x t i).2.1 ∧ ε ≤ (x t i).2.2) ∧
      ∃ E ∈ Ω, positive E ∧ F E = 0 ∧
        (∀ z ∈ Ω, infected z → F z = 0 → z = E) ∧
        (σ ≤ δ → LocallyAsymptoticallyStable F Ω E) ∧
        ∀ d : ℕ, G.IsRegularOfDegree d → σ < δ →
          ∀ x, solves x → x 0 ∈ Ω → positive (x 0) → (∀ i j, x 0 i = x 0 j) →
            Tendsto x atTop (𝓝 E))

end WantedExt.Biology.Epidemiology.NetworkSIRS
