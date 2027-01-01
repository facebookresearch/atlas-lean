/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.SecretaryAdviceLP
public import Mathlib.Data.Finset.Max

/-!
# The value of the factor-revealing linear program for secretaries with advice

For a finite signal space, the value of the factor-revealing linear program of
`MathlibExt.Probability.SecretaryAdviceLP`, and the memoryless hiring rule that accepts a
best-so-far candidate when its seed coordinate lies below a real threshold depending only on its
position and signal. For thresholds in `[0, 1]` and fresh uniform seed coordinates, independent of
the arrivals and of one another, the threshold is the probability of accepting at a best-so-far
candidate that the rule reaches. The Non-Filtering and History-Irrelevance conditions on the joint
law of ranks and signals and the coefficients, feasible points and objective of the program are
those of that module. The wanted theorem says that, under Non-Filtering and History-Irrelevance, no
admissible rule wins with probability above the value of the linear program, that with independent
uniform seeds the optimal win probability equals it, that every feasible point is realized by a
memoryless rule at the positions and signals whose best-so-far event has positive probability, and
that some memoryless rule is optimal.

## References

* [P. Dütting, S. Lattanzi, R. Paes Leme and S. Vassilvitskii, *Secretaries with Advice*
  (§§2–3, Figure 1, Definitions 6–7, Theorem 8, Propositions 9–10)][dutting2020secretaries]
* [P. Dütting, S. Lattanzi, R. Paes Leme and S. Vassilvitskii, *Secretaries with Advice*,
  Mathematics of Operations Research 49(2) (2024)][dutting2024secretaries] (not read; unverified)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace MathlibExt.Probability.SecretaryAdviceLP

open MathlibExt.Probability.SecretaryWithAdvice

variable {n : ℕ} {S : Type*}

/-- **The value of the factor-revealing LP.** The supremum of `objective μ z` over the vectors `z`
that are feasible in the sense of `IsFeasible μ z`.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(Figure 1, p. 2)][dutting2020secretaries]. -/
noncomputable def adviceLPValue [Fintype S] [MeasurableSpace S] (μ : Measure (Arrival n S)) :
    ℝ :=
  sSup {v : ℝ | ∃ z, IsFeasible μ z ∧ objective μ z = v}

open Classical in
/-- **The memoryless hiring rule with real thresholds `q`.** The seed is a vector
`u : Fin n → [0, 1]`. The rule hires the first candidate `i` that is best so far (`IsBestSoFar`: its
rank is at least that of every candidate at positions `j ≤ i`) and whose seed satisfies
`u i < q i s`, where `s` is its signal, or hires nobody if there is none. A candidate that is not
best so far is never hired, and at a best-so-far candidate it reaches, the rule decides from that
candidate's position, signal and seed coordinate alone. For `q` with values in `[0, 1]` and fresh
uniform seed coordinates, independent of the arrivals and of one another, `q i s` is the probability
of accepting at a best-so-far candidate `i` with signal `s` that the rule reaches.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(§3, memoryless policies, p. 9; proof of Proposition 10, equation (6),
p. 11)][dutting2020secretaries]. Randomizing through seed coordinates in `[0, 1]` compared with
`q` is this definition's choice. -/
noncomputable def memorylessPolicy (q : Fin n → S → ℝ) :
    Arrival n S × (Fin n → I) → Option (Fin n) := fun z =>
  if h : (Finset.univ.filter (fun i : Fin n =>
      IsBestSoFar i z.1 ∧ ((z.2 i : ℝ) < q i (z.1.2 i)))).Nonempty
  then some ((Finset.univ.filter (fun i : Fin n =>
      IsBestSoFar i z.1 ∧ ((z.2 i : ℝ) < q i (z.1.2 i)))).min' h)
  else none

/-- **The factor-revealing LP gives the optimal win probability for secretaries with advice.**
Let `n ≥ 1`, let the signal space `S` be finite with measurable singletons, and let `μ` be a
probability law of the arrival-order ranks and the signals that satisfies Non-Filtering
(`NonFiltering`) and History-Irrelevance (`HistoryIrrelevant`). Then:

1. for every seed space `R` and every probability law `ν` of the seed, the optimal win probability
   `secretaryWithAdvice` is at most the value `adviceLPValue μ` of the LP
   $\max \sum_{i,s} a(i,s)\, z(i,s)$ subject to
   $z(i,s) \le 1 - \sum_{j<i} \sum_{s'} c(i,s,j,s')\, z(j,s')$ and $z \ge 0$ (`IsFeasible`), with
   $a$ and $c$ the coefficients `objectiveCoeff μ` and `constraintCoeff μ`, and with independent
   uniform seeds `u : Fin n → [0, 1]` it equals `adviceLPValue μ`;
2. some feasible `z` has objective equal to `adviceLPValue μ`;
3. for every feasible `z` there are acceptance probabilities `q` with values in `[0, 1]` such
   that the memoryless rule `memorylessPolicy q`, with independent uniform seeds, is admissible,
   wins with probability equal to the objective of `z`, and, for every position `i` and signal
   `s` whose best-so-far event has positive probability, hires the candidate at `i` with
   conditional probability `z i s` given that `i` is best so far with signal `s`;
4. some memoryless rule `memorylessPolicy q`, with `q` valued in `[0, 1]`, is admissible and
   attains the optimal win probability.

Positions are 0-based. Conditional probabilities given an event of probability zero are `0`
(see `constraintCoeff`).

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(§1.1, p. 2; §2, remark after equation (1), p. 6; Figure 1, p. 2; Definitions 6 and 7, p. 8;
Theorem 8, p. 9; Propositions 9 and 10, pp. 10–11, with equation (6))][dutting2020secretaries]:
the remark after equation (1) (a policy may be assumed to hire only best-so-far candidates) and
Proposition 9 give the bound in item 1, Proposition 10 with its proof gives item 3 and, with
Proposition 9, the equality in item 1, and Theorem 8 gives item 4. The source writes the program
with a maximum (Figure 1, p. 2) but does not prove that the maximum is attained (item 2). The
finite signal space with measurable singletons is this statement's restriction: the source
allows any signal space (§1.1, p. 2).

Source: Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries
with Advice*, EC (2021) (not read; unverified); [Mathematics of Operations Research 49(2)
(2024), 856–879][dutting2024secretaries] (not read; unverified). -/
theorem_wanted factorRevealingLP_optimal.{u, v} {S : Type u} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (hn : 0 < n)
    (μ : Measure (Arrival n S)) [IsProbabilityMeasure μ]
    (hNF : NonFiltering μ) (hHI : HistoryIrrelevant μ) :
    (∀ (R : Type v) [MeasurableSpace R] (ν : Measure R) [IsProbabilityMeasure ν],
      (secretaryWithAdvice hn μ ν).val ≤ ENNReal.ofReal (adviceLPValue μ)) ∧
    (secretaryWithAdvice hn μ (volume : Measure (Fin n → I))).val =
      ENNReal.ofReal (adviceLPValue μ) ∧
    (∃ z, IsFeasible μ z ∧ objective μ z = adviceLPValue μ) ∧
    (∀ z, IsFeasible μ z → ∃ q : Fin n → S → ℝ, (∀ i s, 0 ≤ q i s ∧ q i s ≤ 1) ∧
      Admissible (memorylessPolicy q) ∧
      winProbability μ (volume : Measure (Fin n → I)) (memorylessPolicy q) =
        ENNReal.ofReal (objective μ z) ∧
      ∀ i s, μ {x | IsBestSoFar i x ∧ x.2 i = s} ≠ 0 →
        (μ.prod (volume : Measure (Fin n → I)))[{w | memorylessPolicy q w = some i} |
          {w | IsBestSoFar i w.1 ∧ w.1.2 i = s}] = ENNReal.ofReal (z i s)) ∧
    (∃ q : Fin n → S → ℝ, (∀ i s, 0 ≤ q i s ∧ q i s ≤ 1) ∧
      Admissible (memorylessPolicy q) ∧
      winProbability μ (volume : Measure (Fin n → I)) (memorylessPolicy q) =
        (secretaryWithAdvice hn μ (volume : Measure (Fin n → I))).val)

end MathlibExt.Probability.SecretaryAdviceLP
