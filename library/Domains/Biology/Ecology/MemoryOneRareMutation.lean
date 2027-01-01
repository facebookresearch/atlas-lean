/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AlternatingDonationGame
public import Domains.Biology.Ecology.MemoryOneAdaptiveDynamics
public import Domains.Biology.Ecology.PairwiseComparisonRanking
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Rare-mutation equilibrium of memory-one strategies

In the donation game with benefit `1` and cost `c`, all payoffs shifted by `c`, the focal player
earns `h₁ = (1, 0, 1 + c, c)` after the outcomes `CC, CD, DC, DD`, own move first
(`donationPayoff`). A memory-one strategy is a vector `p ∈ [0, 1]⁴` (`IsStrategy`) of
cooperation probabilities after each outcome; it is reactive when `p_CC = p_DC` and
`p_CD = p_DD` (`AlternatingDonationGame.IsReactive`). With an implementation error `ε` a player
using `p` acts as the effective strategy `p' = (1 - ε) p + ε (1 - p)`
(`AlternatingDonationGame.withErrors`), and two players using `p, q` play the Markov chain
`markovMatrix p' q'` on the four outcomes. For `0 < ε < 1/2` and `p, q ∈ [0, 1]⁴` all its entries
are positive and it has exactly one stationary distribution `v`; the payoff is `π(p, q) = v · h₁`
(`payoff`) and the cooperation rate `γ(p, q) = v_CC + v_CD` (`cooperationRate`).

In a Moran process of size `N` with `i` players using `p` and `N - i` using `q`, the fitnesses
`f i` (`mutantFitness`) and `g i` (`residentFitness`) are `1 + w · (average payoff against the
other N - 1 players)`, and a single `p` mutant fixes with probability
`ρ(p, q) = (1 + ∑_{j=1}^{N-1} ∏_{i=1}^{j} g i / f i)⁻¹` (`fixationProb`), which is `1 / N` for
`w = 0`. For a finite set of strategies `p_1, …, p_n`, the resident strategy under rare mutations
moves by the matrix `M` with `m_jk = ρ(p_k, p_j) / (n - 1)` for `k ≠ j` and
`m_jj = 1 - ∑_{k ≠ j} m_jk` (`residentChain`, the embedded chain
`PairwiseComparisonRanking.embeddedChain` with mutation weight `n / (n - 1)`). For `0 < c < 1`,
`0 < ε < 1/2`, `0 ≤ w` and `1 ≤ N` this matrix is stochastic with positive off-diagonal entries
and has exactly one stationary distribution `ξ` (`abundance`), the strategy abundances; the
long-run payoff and cooperation rate are `∑_j ξ_j π(p_j, p_j)` (`meanPayoff`) and
`∑_j ξ_j γ(p_j, p_j)` (`meanCooperation`).

## Main definitions

* `donationPayoff`, `payoff`, `cooperationRate`: the repeated game with implementation errors.
* `mutantFitness`, `residentFitness`, `fixationProb`: the Moran process and its fixation
  probability.
* `residentChain`, `abundance`, `meanPayoff`, `meanCooperation`: the chain of resident
  strategies under rare mutations, its stationary distribution and the long-run averages.

## Main results

* `residentChain_apply`: the entries of `residentChain` are `m_jk = ρ(p_k, p_j) / (n - 1)` off
  the diagonal and `1 - ∑_{k ≠ j} m_jk` on it.
* `memoryOne_rareMutation_equilibrium`: the uniqueness of `v` with all entries of the outcome
  chain positive, `ρ = 1 / N` at `w = 0`, and the uniqueness of `ξ` with all off-diagonal
  entries of `M` positive.

## Implementation notes

The outcome chain, its stationary distributions and the long-run payoff come from the
zero-determinant and adaptive-dynamics modules (`markovMatrix`, `IsStationary`,
`MemoryOneQuadraticRatio.longRunPayoff`, `MemoryOneAdaptiveDynamics.existsUnique_isStationary`).
The page leaves the affine form of the fitnesses open; this module takes `1 + w · (average
payoff)`, which is positive for every `w ≥ 0` since the shifted payoffs are nonnegative for
`c ≥ 0`, and averages over the `N - 1` other players as `MoranGameGraphShapes.fitA` does (which
takes `1 - w + w · (average payoff)` instead). The chain `M` is
`PairwiseComparisonRanking.embeddedChain (n / (n - 1)) ρ`; its stationary distributions are
those of `embeddedChain 1 ρ`, whose uniqueness is
`PairwiseComparisonRanking.existsUnique_stationary_embeddedChain`.

## References

* S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one strategies
  of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods.
  https://doi.org/10.1038/srep25676
-/

@[expose] public section

open Finset Matrix
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted
open MathlibExt.Probability.FiniteMarkovChainConvergence
open Domains.Biology.Ecology.MemoryOneQuadraticRatio (stationaryVector longRunPayoff
  isStationary_stationaryVector)
open Domains.Biology.Ecology.MemoryNAdaptiveDynamics (IsInterior)
open Domains.Biology.Ecology.MemoryOneAdaptiveDynamics (markovMatrix_pos existsUnique_isStationary
  isStrategy_of_isInterior)
open Domains.Biology.Ecology.AlternatingDonationGame (withErrors withErrors_mem_Ioo)
open Domains.Biology.Ecology.PairwiseComparisonRanking (embeddedChain
  existsUnique_stationary_embeddedChain)

namespace Domains.Biology.Ecology.MemoryOneRareMutation

/-! ### The repeated game with implementation errors -/

/-- **Payoff vector of the shifted donation game.** For a cost `c`, `h₁ = (1, 0, 1 + c, c)`: the
payoffs to the focal player after the outcomes `CC, CD, DC, DD` (own move first) of the donation
game with benefit `1` and cost `c`, all shifted by `c`. It is `payoffX 1 0 (1 + c) c`.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
def donationPayoff (c : ℝ) : Fin 4 → ℝ :=
  payoffX 1 0 (1 + c) c

/-- **Payoff of a memory-one strategy with implementation errors.** For a cost `c`, an error rate
`ε` and vectors `p, q`, `π(p, q) = v · h₁`, where `h₁` is `donationPayoff c` and `v` is a
stationary distribution of the outcome chain `markovMatrix p' q'` of the effective strategies
`p' = withErrors ε p` and `q' = withErrors ε q`, entries `(1 - ε) p_i + ε (1 - p_i)`. As in
`MemoryOneQuadraticRatio.longRunPayoff`, `v` is the one `Classical.choose` picks when
`p', q' ∈ [0, 1]⁴`, and `0` otherwise. For `0 < ε < 1` and `p, q ∈ [0, 1]⁴` the effective
strategies lie in `(0, 1)⁴` (`AlternatingDonationGame.withErrors_mem_Ioo`), where the stationary
distribution is unique (`MemoryOneAdaptiveDynamics.existsUnique_isStationary`). Playing the chain
with the effective strategies is how this definition reads the implementation error.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def payoff (c ε : ℝ) (p q : Fin 4 → ℝ) : ℝ :=
  longRunPayoff 1 0 (1 + c) c (withErrors ε p) (withErrors ε q)

/-- **Cooperation rate of a memory-one strategy with implementation errors.** For an error rate
`ε` and vectors `p, q`, `γ(p, q) = v_CC + v_CD` (entries `0` and `1`), where `v` is the
stationary distribution `stationaryVector p' q'` of the outcome chain of the effective strategies
`p' = withErrors ε p` and `q' = withErrors ε q`, chosen as in `payoff`.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def cooperationRate (ε : ℝ) (p q : Fin 4 → ℝ) : ℝ :=
  stationaryVector (withErrors ε p) (withErrors ε q) 0 +
    stationaryVector (withErrors ε p) (withErrors ε q) 1

/-! ### The Moran process -/

/-- **Fitness of the mutant type in the Moran process.** In a population of `N` players, `i` of
them using `p` and `N - i` using `q`, the fitness of a `p` player is
`f i = 1 + w ((i - 1) π(p, p) + (N - i) π(p, q)) / (N - 1)`, with `π = payoff c ε`: one plus the
selection strength `w` times its average payoff against the `N - 1` other players. The page asks
only for fitnesses affine in the average payoffs; this form, and averaging over the other
players, are conventions of this definition. It differs from
`MoranGameGraphShapes.fitA N (π(p, p)) (π(p, q)) w i`, which averages the same way but takes
`1 - w + w · (average payoff)`: that form can be negative for `w > 1`, while this one is at least
`1` for every `w ≥ 0` when the payoffs are nonnegative, as the page lets `w` be any finite
`w ≥ 0`. It accepts any real parameters, with `x / 0` read as `0`.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def mutantFitness (c ε w : ℝ) (N : ℕ) (p q : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  1 + w * (((i : ℝ) - 1) * payoff c ε p p + ((N : ℝ) - i) * payoff c ε p q) / ((N : ℝ) - 1)

/-- **Fitness of the resident type in the Moran process.** In a population of `N` players, `i` of
them using `p` and `N - i` using `q`, the fitness of a `q` player is
`g i = 1 + w (i π(q, p) + (N - i - 1) π(q, q)) / (N - 1)`, with `π = payoff c ε`, under the same
conventions as `mutantFitness` (compare `MoranGameGraphShapes.fitB`).

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def residentFitness (c ε w : ℝ) (N : ℕ) (p q : Fin 4 → ℝ) (i : ℕ) : ℝ :=
  1 + w * ((i : ℝ) * payoff c ε q p + ((N : ℝ) - i - 1) * payoff c ε q q) / ((N : ℝ) - 1)

/-- **Fixation probability of a single mutant.** For the fitnesses `f = mutantFitness` and
`g = residentFitness`,
`ρ(p, q) = (1 + ∑_{j=1}^{N-1} ∏_{i=1}^{j} g i / f i)⁻¹`, read as the probability that a single
`p` mutant takes over a population of `N - 1` players using `q` in the Moran birth–death process:
for positive fitnesses, `MoranFrequencyDependent.fixation_product_formula` proves that this
expression is the limit probability that the chain of that process started from one mutant
reaches `N`. The definition accepts any real parameters and any `N`.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def fixationProb (c ε w : ℝ) (N : ℕ) (p q : Fin 4 → ℝ) : ℝ :=
  (1 + ∑ j ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 j,
    residentFitness c ε w N p q i / mutantFitness c ε w N p q i)⁻¹

/-! ### The chain of resident strategies under rare mutations -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Chain of resident strategies under rare mutations.** For a finite set `ι` of `n`
strategies `s j`, the matrix `M` on `ι` with `m_jk = ρ(s k, s j) / (n - 1)` for `k ≠ j` and
`m_jj = 1 - ∑_{k ≠ j} m_jk`, where `ρ = fixationProb c ε w N` (`residentChain_apply`): from the
homogeneous population of `s j`, a mutant strategy is chosen uniformly among the other `n - 1`
and fixes with probability `ρ(s k, s j)`. It is
`PairwiseComparisonRanking.embeddedChain (n / (n - 1)) ρ`. For `n = 1` it is the identity.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def residentChain (c ε w : ℝ) (N : ℕ) (s : ι → Fin 4 → ℝ) : Matrix ι ι ℝ :=
  embeddedChain ((Fintype.card ι : ℝ) / (Fintype.card ι - 1))
    fun k j => fixationProb c ε w N (s k) (s j)

open scoped Classical in
/-- **Strategy abundances in the selection–mutation equilibrium.** A stationary distribution `ξ`
of `residentChain c ε w N s`: a vector with `ξ ≥ 0`, `∑ ξ = 1` and `ξ M = ξ`, which
`Classical.choose` picks from `exists_stationary` when `ι` is nonempty and the chain is
stochastic, and `0` otherwise. Under the hypotheses of `memoryOne_rareMutation_equilibrium`
(`ι` nonempty, `0 < c < 1`, `0 < ε < 1/2`, `0 ≤ w`, `1 ≤ N`) it is the only stationary
distribution.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def abundance (c ε w : ℝ) (N : ℕ) (s : ι → Fin 4 → ℝ) : ι → ℝ :=
  if h : Nonempty ι ∧ residentChain c ε w N s ∈ rowStochastic ℝ ι then
    haveI := h.1
    Classical.choose (exists_stationary h.2)
  else 0

/-- **Long-run payoff in the selection–mutation equilibrium.** `π̄ = ∑_j ξ_j π(s j, s j)`, with
`ξ = abundance c ε w N s` and `π = payoff c ε`.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def meanPayoff (c ε w : ℝ) (N : ℕ) (s : ι → Fin 4 → ℝ) : ℝ :=
  ∑ j, abundance c ε w N s j * payoff c ε (s j) (s j)

/-- **Long-run cooperation rate in the selection–mutation equilibrium.**
`γ̄ = ∑_j ξ_j γ(s j, s j)`, with `ξ = abundance c ε w N s` and `γ = cooperationRate ε`.

Source: S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak, *Comparing reactive and memory-one
strategies of direct reciprocity*, Scientific Reports 6 (2016), 25676, Model and Methods. -/
noncomputable def meanCooperation (c ε w : ℝ) (N : ℕ) (s : ι → Fin 4 → ℝ) : ℝ :=
  ∑ j, abundance c ε w N s j * cooperationRate ε (s j) (s j)

/-- **Entries of the chain of resident strategies.** For a nonempty finite set `ι` of `n`
strategies, the entry of `residentChain c ε w N s` at `(j, k)` is `ρ(s k, s j) / (n - 1)` for
`k ≠ j` and `1 - ∑_{l ≠ j} ρ(s l, s j) / (n - 1)` for `k = j`, with `ρ = fixationProb c ε w N`.

Source: derived here from the definition. The page cites S. K. Baek, H.-C. Jeong, C. Hilbe and
M. A. Nowak, *Comparing reactive and memory-one strategies of direct reciprocity*, Scientific
Reports 6 (2016), 25676, Model and Methods. -/
theorem residentChain_apply [Nonempty ι] (c ε w : ℝ) (N : ℕ) (s : ι → Fin 4 → ℝ) (j k : ι) :
    residentChain c ε w N s j k =
      if k = j then
        1 - ∑ l ∈ univ.erase j, fixationProb c ε w N (s l) (s j) / (Fintype.card ι - 1)
      else fixationProb c ε w N (s k) (s j) / (Fintype.card ι - 1) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hκ : (Fintype.card ι : ℝ) / (Fintype.card ι - 1) / Fintype.card ι =
      1 / (Fintype.card ι - 1) := by
    rw [div_right_comm, div_self hn]
  simp only [residentChain, embeddedChain, of_apply, hκ]
  split_ifs
  · rw [mul_sum]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  · ring

/-! ### Proofs -/

-- The chosen stationary vector has nonnegative entries.
private theorem stationaryVector_nonneg (p q : Fin 4 → ℝ) (i : Fin 4) :
    0 ≤ stationaryVector p q i := by
  by_cases h : IsStrategy p ∧ IsStrategy q
  · exact (isStationary_stationaryVector h.1 h.2).2.1 i
  · simp [stationaryVector, h]

-- For `0 ≤ c` the payoff is nonnegative.
private theorem payoff_nonneg {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) (p q : Fin 4 → ℝ) :
    0 ≤ payoff c ε p q := by
  simp only [payoff, longRunPayoff, dotProduct]
  refine sum_nonneg fun i _ => mul_nonneg (stationaryVector_nonneg _ _ i) ?_
  fin_cases i <;> simp [payoffX] <;> linarith

-- For `0 ≤ c` and `0 ≤ w` the fixation probability lies in `(0, 1]`.
private theorem fixationProb_pos_le_one {c ε w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (N : ℕ)
    (p q : Fin 4 → ℝ) : 0 < fixationProb c ε w N p q ∧ fixationProb c ε w N p q ≤ 1 := by
  have hS : 0 ≤ ∑ j ∈ Icc 1 (N - 1), ∏ i ∈ Icc 1 j,
      residentFitness c ε w N p q i / mutantFitness c ε w N p q i := by
    refine sum_nonneg fun j hj => prod_nonneg fun i hi => ?_
    rw [Finset.mem_Icc] at hj hi
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have h2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    have hpp := payoff_nonneg hc ε p p
    have hpq := payoff_nonneg hc ε p q
    have hqp := payoff_nonneg hc ε q p
    have hqq := payoff_nonneg hc ε q q
    apply div_nonneg
    · have : 0 ≤ w * ((i : ℝ) * payoff c ε q p + ((N : ℝ) - i - 1) * payoff c ε q q) /
          ((N : ℝ) - 1) := by
        refine div_nonneg (mul_nonneg hw (add_nonneg ?_ ?_)) (by linarith)
        · exact mul_nonneg (by linarith) hqp
        · exact mul_nonneg (by linarith) hqq
      unfold residentFitness
      linarith
    · have : 0 ≤ w * (((i : ℝ) - 1) * payoff c ε p p + ((N : ℝ) - i) * payoff c ε p q) /
          ((N : ℝ) - 1) := by
        refine div_nonneg (mul_nonneg hw (add_nonneg ?_ ?_)) (by linarith)
        · exact mul_nonneg (by linarith) hpp
        · exact mul_nonneg (by linarith) hpq
      unfold mutantFitness
      linarith
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

-- With no selection the fixation probability is `1 / N`.
private theorem fixationProb_zero (c ε : ℝ) {N : ℕ} (hN : 1 ≤ N) (p q : Fin 4 → ℝ) :
    fixationProb c ε 0 N p q = 1 / N := by
  simp only [fixationProb, mutantFitness, residentFitness, zero_mul, zero_div, add_zero,
    div_one, prod_const_one, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  rw [Nat.add_sub_cancel, Nat.cast_sub hN, Nat.cast_one, one_div]
  congr 1
  ring

-- A vector fixed by the embedded chain for one nonzero mutation weight `μ'` is fixed by it for
-- every mutation weight `μ`.
private theorem vecMul_embeddedChain_of {μ μ' : ℝ} (hμ' : μ' ≠ 0) {ρ : ι → ι → ℝ} {x : ι → ℝ}
    (hx : x ᵥ* embeddedChain μ' ρ = x) : x ᵥ* embeddedChain μ ρ = x := by
  have key : μ / μ' * (μ' / Fintype.card ι) = μ / Fintype.card ι := by
    rw [div_mul_div_comm, mul_comm μ μ', mul_div_mul_left _ _ hμ']
  have hM : embeddedChain μ ρ - 1 = (μ / μ') • (embeddedChain μ' ρ - 1) := by
    ext j i
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [embeddedChain, Matrix.of_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte]
      linear_combination (∑ k ∈ univ.erase i, ρ k i) * key
    · simp only [h, Ne.symm h, ↓reduceIte]
      linear_combination (-ρ i j) * key
  have h0 : x ᵥ* (embeddedChain μ' ρ - 1) = 0 := by rw [vecMul_sub, vecMul_one, hx, sub_self]
  have h1 : x ᵥ* (embeddedChain μ ρ - 1) = 0 := by rw [hM, vecMul_smul, h0, smul_zero]
  rwa [vecMul_sub, vecMul_one, sub_eq_zero] at h1

/-- **Rare-mutation equilibrium of memory-one strategies.** Let `0 < c < 1`,
`0 < ε < 1/2`, `0 ≤ w`, `1 ≤ N`, and let `s` be a family of memory-one strategies indexed by a
nonempty finite set `ι` of `n` strategies.

1. For memory-one strategies `p, q ∈ [0, 1]⁴` with effective strategies `p' = withErrors ε p` and
   `q' = withErrors ε q`, every entry of the outcome chain `markovMatrix p' q'` is positive, the
   chain has exactly one stationary distribution, and for that distribution `v`,
   `payoff c ε p q = v · h₁` with `h₁ = donationPayoff c` and `cooperationRate ε p q = v_CC + v_CD`.
2. With no selection (`w = 0`), `fixationProb c ε 0 N p q = 1 / N` for all `p, q`.
3. The chain of resident strategies `M = residentChain c ε w N s` is stochastic, every entry
   `m_jk` with `j ≠ k` is positive, and `M` has exactly one stationary distribution `ξ`
   (`ξ ≥ 0`, `∑ ξ = 1`, `ξ M = ξ`); it is `abundance c ε w N s`, and
   `meanPayoff c ε w N s = ∑_j ξ_j π(s j, s j)` and
   `meanCooperation c ε w N s = ∑_j ξ_j γ(s j, s j)`.

The bound `c < 1` and the hypothesis that each `s j` lies in `[0, 1]⁴` are stated by the page
but not needed by the proof (`_hs`): part 3 uses only `0 ≤ c`, which makes every payoff
nonnegative, so every fitness that `ρ` reads is positive and `0 < ρ ≤ 1`.

Source: derived here. The page cites S. K. Baek, H.-C. Jeong, C. Hilbe and M. A. Nowak,
*Comparing reactive and memory-one strategies of direct reciprocity*, Scientific Reports 6
(2016), 25676, Model and Methods. -/
theorem memoryOne_rareMutation_equilibrium [Nonempty ι] {c ε w : ℝ} {N : ℕ} (hc : c ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 (1 / 2)) (hw : 0 ≤ w) (hN : 1 ≤ N) (s : ι → Fin 4 → ℝ)
    (_hs : ∀ j, IsStrategy (s j)) :
    (∀ p q : Fin 4 → ℝ, IsStrategy p → IsStrategy q →
      (∀ i j, 0 < markovMatrix (withErrors ε p) (withErrors ε q) i j) ∧
      (∃! v, IsStationary (markovMatrix (withErrors ε p) (withErrors ε q)) v) ∧
      ∀ v, IsStationary (markovMatrix (withErrors ε p) (withErrors ε q)) v →
        payoff c ε p q = v ⬝ᵥ donationPayoff c ∧ cooperationRate ε p q = v 0 + v 1) ∧
    (∀ p q : Fin 4 → ℝ, fixationProb c ε 0 N p q = 1 / N) ∧
    residentChain c ε w N s ∈ rowStochastic ℝ ι ∧
    (∀ j k, j ≠ k → 0 < residentChain c ε w N s j k) ∧
    (∃! ξ : ι → ℝ, (∀ j, 0 ≤ ξ j) ∧ ∑ j, ξ j = 1 ∧ ξ ᵥ* residentChain c ε w N s = ξ) ∧
    ∀ ξ : ι → ℝ, (∀ j, 0 ≤ ξ j) → ∑ j, ξ j = 1 → ξ ᵥ* residentChain c ε w N s = ξ →
      ξ = abundance c ε w N s ∧
      meanPayoff c ε w N s = ∑ j, ξ j * payoff c ε (s j) (s j) ∧
      meanCooperation c ε w N s = ∑ j, ξ j * cooperationRate ε (s j) (s j) := by
  -- Part 1: the repeated game.
  have hε1 : ε < 1 := by linarith [hε.2]
  have hgame : ∀ p q : Fin 4 → ℝ, IsStrategy p → IsStrategy q →
      (∀ i j, 0 < markovMatrix (withErrors ε p) (withErrors ε q) i j) ∧
      (∃! v, IsStationary (markovMatrix (withErrors ε p) (withErrors ε q)) v) ∧
      ∀ v, IsStationary (markovMatrix (withErrors ε p) (withErrors ε q)) v →
        payoff c ε p q = v ⬝ᵥ donationPayoff c ∧ cooperationRate ε p q = v 0 + v 1 := by
    intro p q hp hq
    have hp' : IsInterior (withErrors ε p) := fun i => withErrors_mem_Ioo hε.1 hε1 hp i
    have hq' : IsInterior (withErrors ε q) := fun i => withErrors_mem_Ioo hε.1 hε1 hq i
    refine ⟨markovMatrix_pos hp' hq', existsUnique_isStationary hp' hq', fun v hv => ?_⟩
    have hsv := isStationary_stationaryVector (isStrategy_of_isInterior hp')
      (isStrategy_of_isInterior hq')
    obtain rfl := (existsUnique_isStationary hp' hq').unique hv hsv
    exact ⟨rfl, rfl⟩
  -- Part 3: the chain of resident strategies.
  have hρ : ∀ k j, 0 < fixationProb c ε w N (s k) (s j) ∧ fixationProb c ε w N (s k) (s j) ≤ 1 :=
    fun k j => fixationProb_pos_le_one hc.1.le hw N (s k) (s j)
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : ∀ j, ∑ l ∈ univ.erase j,
      fixationProb c ε w N (s l) (s j) / ((Fintype.card ι : ℝ) - 1) ≤ 1 := by
    intro j
    calc ∑ l ∈ univ.erase j, fixationProb c ε w N (s l) (s j) / ((Fintype.card ι : ℝ) - 1)
        ≤ #(univ.erase j) • (1 / ((Fintype.card ι : ℝ) - 1)) :=
          sum_le_card_nsmul _ _ _ fun l _ =>
            div_le_div_of_nonneg_right (hρ l j).2 (by linarith)
      _ = ((Fintype.card ι : ℝ) - 1) * (1 / ((Fintype.card ι : ℝ) - 1)) := by
          rw [nsmul_eq_mul, card_erase_of_mem (mem_univ j), card_univ,
            Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      _ ≤ 1 := by
          rcases eq_or_ne ((Fintype.card ι : ℝ) - 1) 0 with h | h
          · rw [h, zero_mul]
            exact zero_le_one
          · rw [mul_one_div_cancel h]
  have hstoch : residentChain c ε w N s ∈ rowStochastic ℝ ι := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun j k => ?_, fun j => ?_⟩
    · rw [residentChain_apply]
      split_ifs
      · linarith [hsum j]
      · exact div_nonneg (hρ k j).1.le (by linarith)
    · have hrow : ∀ k ∈ univ.erase j, residentChain c ε w N s j k =
          fixationProb c ε w N (s k) (s j) / ((Fintype.card ι : ℝ) - 1) := fun k hk => by
        simp only [residentChain_apply, ne_of_mem_erase hk, ↓reduceIte]
      rw [← add_sum_erase _ _ (mem_univ j), sum_congr rfl hrow, residentChain_apply]
      simp only [↓reduceIte]
      ring
  have hoff : ∀ j k, j ≠ k → 0 < residentChain c ε w N s j k := by
    intro j k hjk
    have : Nontrivial ι := ⟨⟨j, k, hjk⟩⟩
    have h2 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
    simp only [residentChain_apply, Ne.symm hjk, ↓reduceIte]
    exact div_pos (hρ k j).1 (by linarith)
  have huniq : ∃! ξ : ι → ℝ,
      (∀ j, 0 ≤ ξ j) ∧ ∑ j, ξ j = 1 ∧ ξ ᵥ* residentChain c ε w N s = ξ := by
    obtain ⟨-, x, hx, hxu⟩ :=
      existsUnique_stationary_embeddedChain (μ := 1)
        (ρ := fun k j => fixationProb c ε w N (s k) (s j)) one_pos le_rfl fun i j _ => hρ i j
    refine ⟨x, ⟨hx.1, hx.2.1, vecMul_embeddedChain_of one_ne_zero hx.2.2⟩, fun y hy => ?_⟩
    by_cases hμ : (Fintype.card ι : ℝ) / (Fintype.card ι - 1) = 0
    · have hcard : Fintype.card ι = 1 := by
        rcases div_eq_zero_iff.mp hμ with h | h
        · exact absurd h (by linarith)
        · exact_mod_cast (sub_eq_zero.mp h)
      obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hcard
      have hsy : ∑ j, y j = y a := Fintype.sum_eq_single a fun b hb => absurd (ha b) hb
      have hsx : ∑ j, x j = x a := Fintype.sum_eq_single a fun b hb => absurd (ha b) hb
      funext b
      rw [ha b]
      linarith [hy.2.1, hx.2.1]
    · exact hxu y ⟨hy.1, hy.2.1, vecMul_embeddedChain_of hμ hy.2.2⟩
  refine ⟨hgame, fun p q => fixationProb_zero c ε hN p q, hstoch, hoff, huniq,
    fun ξ hξ0 hξ1 hξ => ?_⟩
  have hab : ξ = abundance c ε w N s := by
    have hcond : Nonempty ι ∧ residentChain c ε w N s ∈ rowStochastic ℝ ι := ⟨inferInstance, hstoch⟩
    simp only [abundance, hcond, and_self, ↓reduceDIte]
    exact huniq.unique ⟨hξ0, hξ1, hξ⟩ (Classical.choose_spec (exists_stationary hstoch))
  subst hab
  exact ⟨rfl, rfl, rfl⟩

end Domains.Biology.Ecology.MemoryOneRareMutation
