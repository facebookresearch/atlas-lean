/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

/-!
# The Markovian SIRS epidemic on a finite graph

Every vertex of a finite graph is susceptible (`0`), infected (`1`) or recovered (`2`), the
encoding of `Domains.Biology.Epidemiology.DiscreteNetworkSIRS`. In the continuous-time chain on
the configurations `V → Fin 3` one vertex changes state at a time: a susceptible vertex is
infected at rate `β` times its number of infected neighbours, an infected vertex recovers at rate
`δ`, a recovered vertex becomes susceptible again at rate `γ`, and a susceptible vertex is
vaccinated, becoming recovered, at rate `σ`. `sirsRateMatrix` is the rate matrix of this chain,
and `isRateMatrix_sirsRateMatrix` shows that it is a rate matrix for nonnegative rates. The
chain itself is `ProbabilityTheory.ctmcPath` of this rate matrix, and
`sirsRateMatrix_eq_zero_of_infectionFree` shows that it never moves from a configuration without
infected vertices to one with an infected vertex.
-/

public section

namespace Domains.Biology.Epidemiology.NetworkSIRSMarkovChain

open Finset ProbabilityTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

-- The rate matrix `sisRateMatrix` of
-- `Domains.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe` is the SIS epidemic
-- on the sets of infected vertices; the SIRS epidemic needs three states per vertex.

open Classical in
/-- **Transition rates of the network SIRS epidemic.** For a finite graph $G$, real rates
$\beta, \delta, \gamma, \sigma$ and configurations $x, y$ giving each vertex one of the states
$0$ (susceptible), $1$ (infected) and $2$ (recovered), the total rate of the single-vertex
transitions from $x$ to $y$, summed over the vertices $i$: $\beta$ times the number of infected
neighbours of $i$ if $x_i = 0$ and $y$ is $x$ with the state of $i$ set to $1$ (infection),
$\delta$ if $x_i = 1$ and $y$ is $x$ with the state of $i$ set to $2$ (recovery), $\gamma$ if
$x_i = 2$ and $y$ is $x$ with the state of $i$ set to $0$ (loss of immunity), and $\sigma$ if
$x_i = 0$ and $y$ is $x$ with the state of $i$ set to $2$ (vaccination).

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`stochastic-epidemic-models/stochastic-and-network-epidemic-models/network-sirs-epidemic-model/`
`fast-extinction-of-the-markovian-network-sirs-epidemic.md`,
which credits [Stefania Ottaviano and Stefano Bonaccorsi, *Some aspects of the Markovian SIRS
epidemic on networks and its mean-field approximation* (Section 2, The Exact
Model)][ottaviano2019sirs] (not read; unverified). -/
noncomputable def sirsJumpRate (G : SimpleGraph V) (β δ γ σ : ℝ) (x y : V → Fin 3) : ℝ :=
  ∑ i, ((if x i = 0 ∧ y = Function.update x i 1 then
      β * ((univ.filter fun j => G.Adj i j ∧ x j = 1).card : ℝ) else 0) +
    (if x i = 1 ∧ y = Function.update x i 2 then δ else 0) +
    (if x i = 2 ∧ y = Function.update x i 0 then γ else 0) +
    (if x i = 0 ∧ y = Function.update x i 2 then σ else 0))

open Classical in
/-- **Formula for the transition rates of the network SIRS epidemic.** For a finite graph $G$,
real rates $\beta, \delta, \gamma, \sigma$ and configurations $x, y$, the transition rate from $x$
to $y$ is the sum over the vertices $i$ of: $\beta$ times the number of infected neighbours of $i$
if $x_i = 0$ and $y$ is $x$ with the state of $i$ set to $1$, $\delta$ if $x_i = 1$ and $y$ is $x$
with the state of $i$ set to $2$, $\gamma$ if $x_i = 2$ and $y$ is $x$ with the state of $i$ set
to $0$, and $\sigma$ if $x_i = 0$ and $y$ is $x$ with the state of $i$ set to $2$.

Source: derived here. -/
theorem sirsJumpRate_eq (G : SimpleGraph V) (β δ γ σ : ℝ) (x y : V → Fin 3) :
    sirsJumpRate G β δ γ σ x y =
      ∑ i, ((if x i = 0 ∧ y = Function.update x i 1 then
          β * ((univ.filter fun j => G.Adj i j ∧ x j = 1).card : ℝ) else 0) +
        (if x i = 1 ∧ y = Function.update x i 2 then δ else 0) +
        (if x i = 2 ∧ y = Function.update x i 0 then γ else 0) +
        (if x i = 0 ∧ y = Function.update x i 2 then σ else 0)) := by
  rw [sirsJumpRate]

/-- **Rate matrix of the network SIRS epidemic.** For a finite graph $G$ and real rates
$\beta, \delta, \gamma, \sigma$, the matrix indexed by the configurations of the states $0$, $1$,
$2$ on the vertices whose entry from $x$ to $y \neq x$ is the transition rate from $x$ to $y$ of
the network SIRS epidemic, and whose diagonal entry at $x$ is minus the total rate out of $x$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`stochastic-epidemic-models/stochastic-and-network-epidemic-models/network-sirs-epidemic-model/`
`fast-extinction-of-the-markovian-network-sirs-epidemic.md`,
which credits [Stefania Ottaviano and Stefano Bonaccorsi, *Some aspects of the Markovian SIRS
epidemic on networks and its mean-field approximation* (Section 2, The Exact
Model)][ottaviano2019sirs] (not read; unverified). -/
noncomputable def sirsRateMatrix (G : SimpleGraph V) (β δ γ σ : ℝ) :
    Matrix (V → Fin 3) (V → Fin 3) ℝ :=
  fun x y => if y = x then -∑ z ∈ univ.erase x, sirsJumpRate G β δ γ σ x z
    else sirsJumpRate G β δ γ σ x y

/-- **The network SIRS rate matrix is a rate matrix.** For a finite graph $G$ and nonnegative
rates $\beta, \delta, \gamma, \sigma$, the rate matrix of the network SIRS epidemic has
nonnegative off-diagonal entries and rows summing to $0$.

Source: derived here. -/
theorem isRateMatrix_sirsRateMatrix (G : SimpleGraph V) {β δ γ σ : ℝ} (hβ : 0 ≤ β)
    (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ) : IsRateMatrix (sirsRateMatrix G β δ γ σ) where
  nonneg_of_ne {x y} hxy := by
    have h : sirsRateMatrix G β δ γ σ x y = sirsJumpRate G β δ γ σ x y := by
      simp [sirsRateMatrix, Ne.symm hxy]
    rw [h]
    unfold sirsJumpRate
    refine sum_nonneg fun i _ => ?_
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;> split_ifs <;>
      first | exact le_rfl | exact mul_nonneg hβ (Nat.cast_nonneg _) | assumption
  sum_row x := by
    have h₁ : sirsRateMatrix G β δ γ σ x x =
        -∑ z ∈ univ.erase x, sirsJumpRate G β δ γ σ x z := by
      simp [sirsRateMatrix]
    have h₂ : ∀ y ∈ univ.erase x, sirsRateMatrix G β δ γ σ x y = sirsJumpRate G β δ γ σ x y :=
      fun y hy => by simp [sirsRateMatrix, ne_of_mem_erase hy]
    rw [← add_sum_erase _ _ (mem_univ x), h₁, sum_congr rfl h₂]
    exact neg_add_cancel _

open Classical in
/-- **The infection-free configurations are closed.** For a finite graph $G$ and real rates
$\beta, \delta, \gamma, \sigma$, the entry of the rate matrix of the network SIRS epidemic from a
configuration $x$ with no infected vertex to a configuration $y$ with an infected vertex is $0$.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`stochastic-epidemic-models/stochastic-and-network-epidemic-models/network-sirs-epidemic-model/`
`fast-extinction-of-the-markovian-network-sirs-epidemic.md`,
which credits [Stefania Ottaviano and Stefano Bonaccorsi, *Some aspects of the Markovian SIRS
epidemic on networks and its mean-field approximation* (Section 2, The Exact
Model)][ottaviano2019sirs] (not read; unverified). -/
theorem sirsRateMatrix_eq_zero_of_infectionFree (G : SimpleGraph V) (β δ γ σ : ℝ)
    {x y : V → Fin 3} (hx : ∀ i, x i ≠ 1) (hy : ∃ i, y i = 1) :
    sirsRateMatrix G β δ γ σ x y = 0 := by
  have hyx : y ≠ x := by
    rintro rfl
    obtain ⟨i, hi⟩ := hy
    exact hx i hi
  -- Setting one vertex of `x` to a state other than `1` leaves no infected vertex.
  have hupd : ∀ (i : V) (c : Fin 3), c ≠ 1 → y ≠ Function.update x i c := by
    rintro i c hc rfl
    obtain ⟨k, hk⟩ := hy
    by_cases hki : k = i
    · subst hki
      exact hc (by simpa using hk)
    · exact hx k (by rwa [Function.update_of_ne hki] at hk)
  -- No vertex of `x` has an infected neighbour.
  have hnone : ∀ i : V, (univ.filter fun j => G.Adj i j ∧ x j = 1).card = 0 := fun i => by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun j _ h => hx j h.2
  simp only [sirsRateMatrix, hyx, ↓reduceIte, sirsJumpRate]
  refine sum_eq_zero fun i _ => ?_
  simp [hnone i, hx i, hupd i 0 (by decide), hupd i 2 (by decide)]

end Domains.Biology.Epidemiology.NetworkSIRSMarkovChain
