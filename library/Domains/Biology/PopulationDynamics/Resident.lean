/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.PairwiseComparisonRanking
public import MathlibExt.Probability.ErgodicMarkovChain
public import MathlibExt.Probability.FiniteMarkovChain
import MathlibExt.Analysis.SpecialFunctions.SigmoidRatio
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.MarkovChain.OccupationStrongLaw
import Mathlib.Tactic.Ring

/-!
# Resident strategies under rare mutation and Fermi imitation

Each step of the resident chain comprises a uniform proposal and its resolution by fixation
or loss, before the next proposal. All rewards are observed in the resulting monomorphic
states, not during the invasion. The payoff matrix gives the row player's payoff against the
column player. The same rule applies to both players, so the matrix need not equal its transpose.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory Topology
open Domains.Biology.Ecology.PairwiseComparisonRanking
open MathlibExt.Probability.BirthDeathChain (prob)
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.FiniteMarkovChainConvergence (tendsto_pow_apply)

namespace Resident

variable {P : Type*}

/-- Mean payoff of a resident `j` among `N - k` residents and `k` mutants `i`, excluding
self-interaction. The game pays `π j i` to `j` against `i`. The model uses `N ≥ 2` and
`0 < k < N`; elsewhere the expression uses real subtraction and total division. This is
`MoranGameGraphShapes.fitB` at unit weight. -/
noncomputable def residentPayoff (π : Matrix P P ℝ) (N : ℕ) (j i : P) (k : ℕ) : ℝ :=
  (((N : ℝ) - k - 1) * π j j + k * π j i) / ((N : ℝ) - 1)

/-- Mean payoff of a mutant `i` among `N - k` residents `j` and `k` mutants, excluding
self-interaction. The game pays `π i j` to `i` against `j`. The model uses `N ≥ 2` and
`0 < k < N`; elsewhere the expression uses real subtraction and total division. This is
`MoranGameGraphShapes.fitA` at unit weight. -/
noncomputable def mutantPayoff (π : Matrix P P ℝ) (N : ℕ) (j i : P) (k : ℕ) : ℝ :=
  (((N : ℝ) - k) * π i j + ((k : ℝ) - 1) * π i i) / ((N : ℝ) - 1)

/-- The rare-mutation transition matrix on a finite strategy set. With `N ≥ 2` players,
selection strength `β ≥ 0` and a nonempty strategy set, each proposal is drawn uniformly from
all strategies, including the resident `j`. The next resident is `i ≠ j` exactly when `i` is
proposed and fixes under Fermi imitation. This specializes `PairwiseComparisonRanking.embeddedChain`
at proposal rate one and uses its mutant-first `matrixAdvantage`. Outside the model the formula
uses total division. -/
noncomputable def chain [Fintype P] [DecidableEq P] (π : Matrix P P ℝ) (N : ℕ) (β : ℝ) :
    Matrix P P ℝ :=
  embeddedChain 1 fun i j => fixation Real.sigmoid β N (matrixAdvantage π N i j)

-- The matrix-game convention takes the mutant first. The role payoffs here take the
-- resident first, in the same order as row and column of the resident chain.
private theorem advantage (π : Matrix P P ℝ) (N : ℕ) (j i : P) :
    matrixAdvantage π N i j = fun k => mutantPayoff π N j i k - residentPayoff π N j i k := by
  funext k
  unfold matrixAdvantage Domains.Biology.Ecology.MoranGameGraphShapes.fitA
    Domains.Biology.Ecology.MoranGameGraphShapes.fitB mutantPayoff residentPayoff
  ring

variable [Fintype P] [DecidableEq P]

private theorem change_resident (π : Matrix P P ℝ) (N : ℕ) (β : ℝ) {i j : P} (h : i ≠ j) :
    chain π N β j i = fixation Real.sigmoid β N
      (fun k => mutantPayoff π N j i k - residentPayoff π N j i k) / Fintype.card P := by
  simp only [chain, embeddedChain, of_apply, h, ite_false, advantage]
  ring

variable [Nonempty P]

-- A proposal equal to the resident always leaves it in place, even for a singleton set.
private theorem chain_pos (π : Matrix P P ℝ) {N : ℕ} (hN : N ≠ 0) (β : ℝ) (j i : P) :
    0 < chain π N β j i := by
  have hd : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  by_cases h : i = j
  · subst i
    simp only [chain, embeddedChain, of_apply, ite_true, sub_pos, one_div, inv_mul_lt_one₀ hd]
    have hcard : ((univ.erase j).card : ℝ) < Fintype.card P := by
      exact_mod_cast (card_erase_lt_of_mem (mem_univ j)).trans_eq card_univ
    apply lt_of_le_of_lt _ hcard
    simpa only [nsmul_eq_mul, mul_one] using
      sum_le_card_nsmul (univ.erase j)
        (fun k => fixation Real.sigmoid β N (matrixAdvantage π N k j)) 1
        (fun _ _ => fixation_le_one Real.sigmoid_pos hN)
  · rw [change_resident π N β h]
    exact div_pos (fixation_pos Real.sigmoid_pos hN) hd

/-- **Rare mutation in the pairwise comparison process.** Let a population of `N ≥ 2` players
use a finite nonempty strategy set. Against strategy `i`, a player using `j` receives `π j i`
and cooperates at rate `γ j i ∈ [0,1]`. Players meet all others once, excluding themselves.
A uniformly drawn learner copies an independently and uniformly drawn model with probability
`1 / (1 + exp (−β x))`, for model minus learner payoff `x` and finite intensity `β ≥ 0`.

For a resident `j` and a single mutant `i`, the probability of reaching `N` mutants by step
`n` tends to `ρ(j,i)`, the reciprocal of the sum over `0 ≤ l < N` of the products of
`exp (−β g(k))` for `1 ≤ k ≤ l`, where `g` is mutant minus resident payoff. The empty product
contributes one. At neutrality fixation has probability `1/N`. If `i = j`, the count tracks a
label, not a change of strategy. The count-chain limit uses
`PairwiseComparisonRanking.tendsto_fixation`.

With each invasion resolved before the next proposal, a uniformly drawn strategy, including
the resident, gives off-diagonal transition probability `ρ(j,i) / |P|`. The resident matrix is
strictly positive, hence irreducible. It has a unique stationary probability vector `w` by
`PairwiseComparisonRanking.existsUnique_stationary_embeddedChain`. From every starting resident,
expected payoff and cooperation converge to the `w`-weighted diagonal averages. On labeling the
strategies by `Fin (m+1)`, the two sample averages converge to those same values almost surely
for any realization of the chain, by `IsFiniteMarkovChain.occupation_strong_law`. These limits
concern resident steps, not a process with overlapping mutations.

Sources:
* M. Kleshnina, C. Hilbe, Š. Šimsa, K. Chatterjee, M. A. Nowak, "The effect of environmental
  information on evolution of cooperation in stochastic games", Nature Communications 14 (2023),
  4153, <https://doi.org/10.1038/s41467-023-39625-9> (PMC10338504), Methods, "Evolutionary
  dynamics", Equations 13–19 (not read; unverified).
* A. Traulsen, M. A. Nowak, J. M. Pacheco, "Stochastic dynamics of invasion and fixation",
  Physical Review E 74 (2006), 011909, <https://doi.org/10.1103/PhysRevE.74.011909>
  (not read; unverified). -/
theorem rareMutation :
    (∀ (N : ℕ) (_hN : 2 ≤ N), ∀ β : ℝ, 0 ≤ β → ∀ π γ : Matrix P P ℝ,
      (∀ i j, γ i j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ j i, let g := fun k => mutantPayoff π N j i k - residentPayoff π N j i k
              let ρ := fixation Real.sigmoid β N g
              let K := Matrix.of (prob (upStep Real.sigmoid β N g) (downStep Real.sigmoid β N g) N)
              Tendsto (fun n : ℕ => (K ^ n) ⟨1, by omega⟩ (Fin.last N)) atTop (𝓝 ρ) ∧
              ρ = (∑ l ∈ range N, ∏ k ∈ range l, Real.exp (-(β * g (k + 1))))⁻¹ ∧
              (β = 0 → ρ = 1 / N) ∧ (i ≠ j → chain π N β j i = ρ / Fintype.card P)) ∧
      chain π N β ∈ rowStochastic ℝ P ∧ (∀ j i, 0 < chain π N β j i) ∧
      (∃! w : P → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ w ᵥ* chain π N β = w) ∧
      ∀ w : P → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → w ᵥ* chain π N β = w → ∀ j,
        Tendsto (fun n : ℕ => ∑ i, (chain π N β ^ n) j i * π i i) atTop (𝓝 (∑ i, w i * π i i)) ∧
        Tendsto (fun n : ℕ => ∑ i, (chain π N β ^ n) j i * γ i i) atTop (𝓝 (∑ i, w i * γ i i))) ∧
    ∀ (m N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 ≤ β → ∀ π γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      (∀ i j, γ i j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ Q : StochasticMatrix m, Q.toMatrix = chain π N β →
      ∀ w : StochasticMatrix.Distribution m, Q.IsStationary w →
      ∀ (Ω : Type) [ms : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : ℕ → Ω → Fin (m + 1)) (ℱ : Filtration ℕ ms), IsFiniteMarkovChain X Q ℱ μ →
        ∀ᵐ ω ∂μ, ∀ f ∈ ({π, γ} : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)),
          Tendsto (fun n : ℕ => (∑ k ∈ range n, f (X k ω) (X k ω)) / n) atTop
            (𝓝 (∑ i, w.val i * f i i)) := by
  constructor
  · intro N hN β _ π γ _
    have hn : N ≠ 0 := by omega
    have hpos := chain_pos π hn β
    have hs : chain π N β ∈ rowStochastic ℝ P ∧
        ∃! w : P → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ w ᵥ* chain π N β = w :=
      existsUnique_stationary_embeddedChain zero_lt_one le_rfl fun _ _ _ =>
        ⟨fixation_pos Real.sigmoid_pos hn, fixation_le_one Real.sigmoid_pos hn⟩
    refine ⟨?_, hs.1, hpos, hs.2, ?_⟩
    · intro j i g ρ K
      refine ⟨(tendsto_fixation Real.sigmoid_pos Real.sigmoid_le_one hn β g).2.2.2, ?_, ?_,
        change_resident π N β⟩
      · rw [show ρ = fixation Real.sigmoid β N g from rfl, fixation_eq]
        congr 1
        refine sum_congr rfl fun l _ => prod_congr rfl fun k _ => ?_
        simpa only [neg_neg] using Real.sigmoid_div_sigmoid_neg (-(β * g (k + 1)))
      · rintro rfl
        exact fixation_zero (Real.sigmoid_pos 0).ne'
    · intro w hw hsum hstat j
      have hprim : (chain π N β).IsPrimitive :=
        ⟨fun i k => (hpos i k).le, 1, one_pos, by rwa [pow_one]⟩
      have h := tendsto_pow_apply hs.1 hprim hw hsum hstat j
      exact ⟨tendsto_finsetSum _ fun i _ => (h i).mul_const (π i i),
        tendsto_finsetSum _ fun i _ => (h i).mul_const (γ i i)⟩
  · intro m N hN β _ π γ _ Q hQ w hw Ω ms μ _ X ℱ hX
    have hirr : Q.IsIrreducible := by
      intro j i
      refine ⟨1, one_pos, ?_⟩
      rw [Q.matPow_eq_pow, pow_one, hQ]
      exact chain_pos π (by omega) β j i
    filter_upwards [hX.occupation_strong_law hirr w hw] with ω hω
    exact fun f _ => hω.2 fun i => f i i

end Resident
