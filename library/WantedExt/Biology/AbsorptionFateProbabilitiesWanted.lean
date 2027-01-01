/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MarkovChain.FirstEntryTime

/-!
# Absorption probabilities as cell-fate probabilities

For a finite Markov chain with a set of absorbing states that every transient state reaches with
positive probability, the fundamental matrix $(I - Q)^{-1}$ counts the expected visits to
transient states before absorption, and multiplying it by the transitions into the absorbing set
gives the probabilities of the first absorbing state reached, the fate probabilities.
-/

namespace WantedExt.Biology.AbsorptionFateProbabilities

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)

/-- **Absorption probabilities as cell-fate probabilities.** Let a finite Markov chain on cells
have its states split into a set $\mathcal R$ made absorbing (all outgoing transitions of
terminal-state cells removed) and a transient set $\mathcal T$, with transition matrix in block
form $P = \begin{pmatrix} \tilde P & 0 \\ S & Q \end{pmatrix}$, where $Q$ is the restriction to
$\mathcal T$ and $S$ holds transitions from $\mathcal T$ to $\mathcal R$. Assume every transient
state reaches $\mathcal R$ with positive probability. Then $I - Q$ is invertible, and for the
fundamental matrix $M = (I - Q)^{-1}$:

1. $M_{ij}$ is the expected number of visits to $j \in \mathcal T$ before absorption, starting
   from $i \in \mathcal T$;
2. $B = MS$ has entries
   $B_{ir} = \Pr(\text{the first state of } \mathcal R \text{ reached is } r \mid X_0 = i)$, and
   each row of $B$ sums to $1$.

If $\mathcal R$ is partitioned into terminal index sets $R_1, \dots, R_{n_t}$, the fate
probability of transient cell $i$ towards terminal state $t$ is $F_{it} = \sum_{r \in R_t} B_{ir}$,
with $F_{it} \ge 0$ and $\sum_{t=1}^{n_t} F_{it} = 1$; it is the probability that the chain started
at $i$ is first absorbed in $R_t$, and in block form $(I - Q) F_{\cdot t} = S \mathbf 1_{R_t}$.

Conventions: the states are `Fin (M + 1)` and `P` is a `StochasticMatrix M`; the chain started at
`x` is the canonical path-space law `markovChainMeasure (finiteChainKernel P) (Measure.dirac x)`,
written `μ x`, with coordinate process `ω ↦ ω n`. $\mathcal R$ is the finset `R`, made absorbing by
`P.prob r r = 1`, and $\mathcal T$ is its complement, the subtype `{x // x ∉ R}`. The absorption
time is the first entry time `τ` of the chain into `R` (`hittingAfter`, with value `⊤` when `R` is
never entered), and the visits to `j` before absorption are the times `n < τ` with `ω n = j`. The
expectation is a `lintegral`, read in `ℝ` with `ENNReal.toReal`. The fundamental matrix is the
matrix inverse `(1 - Q)⁻¹`. The partition is a labelling `t` of the states of `R` by `Fin nt`, with
$R_k$ the states labelled `k`.

Source: as stated on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/zinb-wave-factor-model-for-single-cell-counts/`
`single-cell-and-bulk-expression-analysis/markov-chain-cell-fate-mapping/`
`absorption-probabilities-as-cell-fate-probabilities.md`, which credits [M. Lange, V. Bergen,
M. Klein, et al., *CellRank for directed single-cell fate mapping* (Methods, Absorption
probabilities disclose cell fates, Computing absorption probabilities, Theorem 1 and
Quantifying multilineage potential through fate probabilities)][lange2022cellrank]
(not read; unverified). -/
public theorem_wanted absorption_fundamentalMatrix {M : ℕ} (P : StochasticMatrix M)
    (R : Finset (Fin (M + 1))) (hR : ∀ r ∈ R, P.prob r r = 1)
    (hreach : ∀ x ∉ R, 0 < markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
      {ω | hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) (R : Set (Fin (M + 1))) 0 ω < ⊤}) :
    let μ : Fin (M + 1) → Measure (ℕ → Fin (M + 1)) :=
      fun x => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
    let τ := hittingAfter (fun n (ω : ℕ → Fin (M + 1)) => ω n) (R : Set (Fin (M + 1))) 0
    let Q : Matrix {x // x ∉ R} {x // x ∉ R} ℝ := fun i j => P.prob i j
    let S : Matrix {x // x ∉ R} {r // r ∈ R} ℝ := fun i r => P.prob i r
    let B := (1 - Q)⁻¹ * S
    IsUnit (1 - Q) ∧
      (∀ i j, (1 - Q)⁻¹ i j = (∫⁻ ω, ∑' n : ℕ,
        (if (n : WithTop ℕ) < τ ω ∧ ω n = j then 1 else 0) ∂μ i).toReal) ∧
      (∀ i r, B i r = (μ i {ω | ∃ n : ℕ, τ ω = n ∧ ω n = r}).toReal) ∧
      (∀ i, ∑ r, B i r = 1) ∧
      ∀ (nt : ℕ) (t : {r // r ∈ R} → Fin nt),
        let F : Matrix {x // x ∉ R} (Fin nt) ℝ := fun i k => ∑ r with t r = k, B i r
        (∀ i k, 0 ≤ F i k) ∧ (∀ i, ∑ k, F i k = 1) ∧
          (∀ i k, F i k = (μ i {ω | ∃ n : ℕ, τ ω = n ∧
            ∃ r : {r // r ∈ R}, ω n = r ∧ t r = k}).toReal) ∧
          (1 - Q) * F = S * Matrix.of fun r k => if t r = k then (1 : ℝ) else 0

end WantedExt.Biology.AbsorptionFateProbabilities
