/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Basic.Real.Basic
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
import Mathlib.Tactic.FinCases

/-!
# Discrete-time SIRS on a finite network

The unvaccinated chain has a stochastic transition matrix and, for positive recovery and
immunity-loss probabilities, just one absorbing configuration. The mean-field update is
bounded above by the linear update. The states `0`, `1`, `2` represent susceptible,
infected and recovered vertices, respectively.
-/

@[expose] public noncomputable section

namespace DiscreteNetworkSIRS

open Finset

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (β δ γ : ℝ)

/-- **Single-vertex SIRS update.** Given configuration $X$ on a locally finite simple graph,
vertex $i$ has $m$ infected neighbours. In state $0$ it moves to $1$ with probability
$1-(1-β)^m$, in state $1$ to $2$ with probability $δ$, and in state $2$ to $0$ with
probability $γ$. Otherwise it stays put. States $0,1,2$ mean susceptible, infected and
recovered. The formula extends to all real parameters, with the probability interpretation
for $β,δ,γ$ in $[0,1]$ and the convention $0^0=1$.

Source: [N. Azizan Ruhi and B. Hassibi, *SIRS Epidemics on Complex Networks: Concurrence of
Exact Markov Chain and Approximated Models* (arXiv:1503.07576, 2015, §II)][azizanruhi2015sirs]
(not read; unverified). -/
def nodeProb (X : V → Fin 3) (i : V) : Fin 3 → ℝ :=
  let q := (1 - β) ^ ((G.neighborFinset i).filter fun j => X j = 1).card
  ![![q, 1 - q, 0], ![0, 1 - δ, δ], ![γ, 0, 1 - γ]] (X i)

private theorem sum_nodeProb (X : V → Fin 3) (i : V) : ∑ a, nodeProb G β δ γ X i a = 1 := by
  unfold nodeProb
  generalize X i = b
  fin_cases b <;> simp [Fin.sum_univ_succ]

variable {β δ γ}

private theorem nodeProb_mem (hβ : β ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1)
    (hγ : γ ∈ Set.Icc 0 1) (X : V → Fin 3) (i : V) (a : Fin 3) :
    nodeProb G β δ γ X i a ∈ Set.Icc 0 1 := by
  have hq : ∀ n : ℕ, (1 - β) ^ n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
    ⟨pow_nonneg (sub_nonneg.mpr hβ.2) n,
      pow_le_one₀ (sub_nonneg.mpr hβ.2) (sub_le_self _ hβ.1)⟩
  specialize hq ((G.neighborFinset i).filter fun j => X j = 1).card
  unfold nodeProb
  generalize X i = b
  fin_cases b <;> fin_cases a <;> simp [Set.mem_Icc] at * <;> constructor <;> linarith

section Finite

variable [Fintype V]

/-- **Network SIRS transition matrix.** On a finite simple graph the entry from $X$ to $Y$
is the product of the one-vertex update probabilities at $Y_i$ given $X$. Vertices update
independently conditional on $X$, with transmission probability $β$ per infected neighbour,
recovery probability $δ$ and immunity-loss probability $γ$. -/
def transition (β δ γ : ℝ) : Matrix (V → Fin 3) (V → Fin 3) ℝ :=
  Matrix.of fun X Y => ∏ i, nodeProb G β δ γ X i (Y i)

/-- **Stochasticity of the network SIRS transition matrix.** On any finite simple graph,
for $β,δ,γ$ in $[0,1]$, every entry is nonnegative and every row sums to one. -/
theorem transition_mem_rowStochastic [DecidableEq V] (hβ : β ∈ Set.Icc 0 1)
    (hδ : δ ∈ Set.Icc 0 1) (hγ : γ ∈ Set.Icc 0 1) :
    transition G β δ γ ∈ Matrix.rowStochastic ℝ (V → Fin 3) := by
  refine Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun X Y => ?_, fun X => ?_⟩
  · exact prod_nonneg fun i _ => (nodeProb_mem G hβ hδ hγ X i (Y i)).1
  · change ∑ Y : V → Fin 3, ∏ i, nodeProb G β δ γ X i (Y i) = 1
    rw [← Fintype.prod_sum (nodeProb G β δ γ X)]
    simp [sum_nodeProb]

/-- **Absorbing configurations of network SIRS.** On a finite simple graph with $β$ in
$[0,1]$ and $δ,γ$ in $(0,1]$, the probability of staying in $X$ is one exactly when all
vertices are susceptible. This includes the empty graph. -/
theorem transition_self_eq_one_iff (hβ : β ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Ioc 0 1)
    (hγ : γ ∈ Set.Ioc 0 1) (X : V → Fin 3) : transition G β δ γ X X = 1 ↔ X = 0 := by
  classical
  constructor
  · intro h
    funext i
    have hp := fun j => nodeProb_mem G hβ ⟨hδ.1.le, hδ.2⟩ ⟨hγ.1.le, hγ.2⟩ X j (X j)
    have hi : 1 ≤ nodeProb G β δ γ X i (X i) := by
      have := prod_le_prod_of_subset_of_le_one₀ (subset_univ ({i} : Finset V))
        (fun j _ => (hp j).1) (fun j _ _ => (hp j).2)
      rw [← h]
      rw [prod_singleton] at this
      exact this
    change X i = 0
    unfold nodeProb at hi
    generalize X i = b at hi ⊢
    fin_cases b <;> simp at hi ⊢ <;> linarith [hδ.1, hγ.1]
  · rintro rfl
    simp [transition, nodeProb]

/-- **Absorption without loss of immunity.** On any finite simple graph, with $γ=0$ and
no infected vertices, the diagonal entry at $X$ is one for all real $β,δ$. -/
theorem transition_self_of_no_infection (β δ : ℝ) (X : V → Fin 3) (hX : ∀ i, X i ≠ 1) :
    transition G β δ 0 X X = 1 := by
  apply prod_eq_one
  intro i _
  have hi := hX i
  simp only [nodeProb, filter_false_of_mem (s := G.neighborFinset i) (fun j _ => hX j),
    card_empty, pow_zero]
  generalize X i = b at hi ⊢
  fin_cases b <;> simp_all

private theorem sum_transition_at [DecidableEq V] (β δ γ : ℝ) (X : V → Fin 3) (i : V)
    (a : Fin 3) :
    (∑ Y : V → Fin 3, if Y i = a then transition G β δ γ X Y else 0) =
      nodeProb G β δ γ X i a := by
  let f (j : V) (b : Fin 3) := if j = i then
      (if b = a then nodeProb G β δ γ X j b else 0) else nodeProb G β δ γ X j b
  calc
    _ = ∑ Y : V → Fin 3, ∏ j, f j (Y j) := by
      refine sum_congr rfl fun Y _ => ?_
      split_ifs with h
      · apply prod_congr rfl
        intro j _
        by_cases hj : j = i <;> simp [f, hj, h]
      · exact (prod_eq_zero (mem_univ i) (by simp [f, h])).symm
    _ = ∏ j, ∑ b, f j b := (Fintype.prod_sum f).symm
    _ = _ := by
      rw [prod_eq_single_of_mem i (mem_univ i)]
      · simp [f]
      · intro j _ hj
        simp [f, hj, sum_nodeProb]

end Finite

/-- **Network SIRS mean-field update.** On a locally finite simple graph let $R,I$ be
real vertex functions and $β,δ,γ$ real parameters. In the probability model these parameters
lie in $[0,1]$ and $R,I$ are recovered and infected fractions. At vertex $i$ with neighbour
set $N_i$ the new recovered coordinate is $(1-γ)R_i+δ I_i$. The infected coordinate is
$(1-δ)I_i$ plus
the susceptible fraction $1-R_i-I_i$ times $1-\prod_{j\in N_i}(1-β I_j)$, with empty product one.

Source: [N. Azizan Ruhi and B. Hassibi, *SIRS Epidemics on Complex Networks: Concurrence of
Exact Markov Chain and Approximated Models* (arXiv:1503.07576, 2015, §II)][azizanruhi2015sirs]
(not read; unverified). -/
def meanField (β δ γ : ℝ) (p : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  (fun i => (1 - γ) * p.1 i + δ * p.2 i,
   fun i => (1 - δ) * p.2 i + (1 - ∏ j ∈ G.neighborFinset i, (1 - β * p.2 j)) *
     (1 - p.1 i - p.2 i))

/-- **Linear SIRS update.** For a pair of real vertex functions $(R,I)$ on a locally finite
simple graph, take real parameters $β,δ,γ$. At vertex $i$ with neighbour set $N_i$, the
new recovered and infected coordinates are $(1-γ)R_i+δ I_i$ and
$(1-δ)I_i+β\sum_{j\in N_i}I_j$, with empty sum zero.

Source: [N. Azizan Ruhi and B. Hassibi, *SIRS Epidemics on Complex Networks: Concurrence of
Exact Markov Chain and Approximated Models* (arXiv:1503.07576, 2015, §II)][azizanruhi2015sirs]
(not read; unverified). -/
def linearStep (β δ γ : ℝ) (p : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  (fun i => (1 - γ) * p.1 i + δ * p.2 i,
   fun i => (1 - δ) * p.2 i + β * ∑ j ∈ G.neighborFinset i, p.2 j)

/-- **Mean-field comparison for network SIRS.** For $β$ in $[0,1]$ on a locally finite
simple graph, let the recovered and infected fractions be nonnegative with sum at most one
at each vertex. For any real $δ,γ$ the mean-field update is at most the linear update in
every coordinate, with equality in the recovered coordinates. -/
theorem meanField_le_linearStep (hβ : β ∈ Set.Icc 0 1) (δ γ : ℝ)
    (p : (V → ℝ) × (V → ℝ)) (hp : ∀ i, 0 ≤ p.1 i ∧ 0 ≤ p.2 i ∧ p.1 i + p.2 i ≤ 1) :
    (meanField G β δ γ p).1 = (linearStep G β δ γ p).1 ∧
      meanField G β δ γ p ≤ linearStep G β δ γ p := by
  refine ⟨rfl, le_rfl, fun i => add_le_add_right ?_ _⟩
  have h0 : ∀ j, 0 ≤ β * p.2 j := fun j => mul_nonneg hβ.1 (hp j).2.1
  have h1 : ∀ j, β * p.2 j ≤ 1 := fun j =>
    (mul_le_of_le_one_left (hp j).2.1 hβ.2).trans (by linarith [hp j])
  have hprod : ∏ j ∈ G.neighborFinset i, (1 - β * p.2 j) ≤ 1 :=
    prod_le_one₀ (fun j _ => sub_nonneg.mpr (h1 j)) (fun j _ => sub_le_self _ (h0 j))
  refine (mul_le_of_le_one_right (sub_nonneg.mpr hprod) (by linarith [hp i])).trans ?_
  rw [mul_sum]
  exact MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.one_sub_prod_one_sub_le_sum _
    (fun j _ => h0 j) (fun j _ => h1 j)

/-- **One-step SIRS marginals from a fixed configuration.** For a finite simple graph and
an initial configuration $X$, let $R$ and $I$ be its recovered and infected indicators.
At each vertex the sums of transition entries to states with that vertex recovered and
infected are the two coordinates of the mean-field update at $(R,I)$. This identity holds
for arbitrary real parameters, and gives the conditional probabilities for $β,δ,γ$ in
$[0,1]$. -/
theorem transition_marginals [Fintype V] [DecidableEq V] (β δ γ : ℝ) (X : V → Fin 3) (i : V) :
    let p := meanField G β δ γ (fun j => if X j = 2 then 1 else 0,
      fun j => if X j = 1 then 1 else 0)
    (∑ Y : V → Fin 3, if Y i = 2 then transition G β δ γ X Y else 0) = p.1 i ∧
    (∑ Y : V → Fin 3, if Y i = 1 then transition G β δ γ X Y else 0) = p.2 i := by
  have hq : (∏ j ∈ G.neighborFinset i, (1 - β * (if X j = 1 then 1 else 0))) =
      (1 - β) ^ ((G.neighborFinset i).filter fun j => X j = 1).card := by
    rw [← prod_const, prod_filter]
    refine prod_congr rfl fun j _ => ?_
    split <;> simp
  simp only [sum_transition_at, meanField, hq, nodeProb]
  generalize X i = b
  fin_cases b <;> simp

end DiscreteNetworkSIRS
