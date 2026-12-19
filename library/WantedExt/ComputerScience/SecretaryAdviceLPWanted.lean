/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.SecretaryWithAdvice
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ConditionalProbability

/-!
# The factor-revealing linear program for secretaries with advice

For a finite signal space, the Non-Filtering and History-Irrelevance conditions on the joint law
of ranks and signals, the coefficients, feasibility, objective and value of the factor-revealing
linear program, and the memoryless hiring rule that accepts a best-so-far candidate with a
probability depending only on its position and signal. The wanted theorem says that no
admissible rule wins with probability above the value of the linear program, that with
independent uniform seeds the optimal win probability equals it, that every feasible point is
realized by a memoryless rule, and that some memoryless rule is optimal.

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

/-- **The best-so-far event with a given signal.** The arrivals `x` for which the candidate at
position `i` (0-based) has a rank at least that of every candidate at positions `j ≤ i`, and
carries the signal `s`. Larger ranks are better.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(§2, equation (1), p. 6)][dutting2020secretaries]. -/
def recordWithSignal (i : Fin n) (s : S) : Set (Arrival n S) :=
  {x | (∀ j : Fin n, j ≤ i → x.1 j ≤ x.1 i) ∧ x.2 i = s}

/-- **The weight of a position and signal in the factor-revealing LP.** For a law `μ` of ranks
and signals, `adviceLPWeight μ i s` is $a(i, s)$, the `μ`-measure, as a real number, of the
event that the candidate at position `i` (0-based) is the overall best and carries the signal
`s`.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(§3, definition of $a(i, s)$, p. 9; Figure 1, p. 2)][dutting2020secretaries]. -/
noncomputable def adviceLPWeight [MeasurableSpace S] (μ : Measure (Arrival n S)) (i : Fin n)
    (s : S) : ℝ :=
  (μ {x | (∀ j : Fin n, x.1 j ≤ x.1 i) ∧ x.2 i = s}).toReal

/-- **The coefficient of the factor-revealing LP.** For positions `i` and `j` and signals `s`
and `s'`, `adviceLPCoeff μ i s j s'` is the conditional probability $c(i, s, j, s')$, under `μ`,
that the candidate at position `j` is best so far with signal `s'`, given that the candidate at
position `i` is best so far with signal `s`. When the conditioning event has probability zero,
the coefficient is `0`; this convention is this definition's choice, since the source defines
the coefficient only through the conditional probability. The LP uses it only for `j < i`.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(§3, definition of $c(i, s, j, s')$, p. 9; Figure 1, p. 2)][dutting2020secretaries]. -/
noncomputable def adviceLPCoeff [MeasurableSpace S] (μ : Measure (Arrival n S)) (i : Fin n)
    (s : S) (j : Fin n) (s' : S) : ℝ :=
  (μ[recordWithSignal j s' | recordWithSignal i s]).toReal

/-- **Feasibility in the factor-revealing LP.** A real vector `z`, indexed by positions and
signals, is feasible when every entry is nonnegative and, for every position `i` and signal `s`,
$z(i, s) \le 1 - \sum_{j < i} \sum_{s'} z(j, s')\, c(i, s, j, s')$, with $c$ given by
`adviceLPCoeff`.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(Figure 1, p. 2; constraint (4), p. 10)][dutting2020secretaries]. -/
def adviceLPFeasible [Fintype S] [MeasurableSpace S] (μ : Measure (Arrival n S))
    (z : Fin n → S → ℝ) : Prop :=
  (∀ i s, 0 ≤ z i s) ∧
    ∀ i s, z i s ≤ 1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i),
      ∑ s', z j s' * adviceLPCoeff μ i s j s'

/-- **The objective of the factor-revealing LP.** The sum
$\sum_i \sum_s a(i, s)\, z(i, s)$, with $a$ given by `adviceLPWeight`.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(Figure 1, p. 2; equation (5), p. 10)][dutting2020secretaries]. -/
noncomputable def adviceLPObjective [Fintype S] [MeasurableSpace S] (μ : Measure (Arrival n S))
    (z : Fin n → S → ℝ) : ℝ :=
  ∑ i, ∑ s, adviceLPWeight μ i s * z i s

/-- **The value of the factor-revealing LP.** The supremum of `adviceLPObjective μ z` over the
vectors `z` that are feasible in the sense of `adviceLPFeasible`.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(Figure 1, p. 2)][dutting2020secretaries]. -/
noncomputable def adviceLPValue [Fintype S] [MeasurableSpace S] (μ : Measure (Arrival n S)) :
    ℝ :=
  sSup {v : ℝ | ∃ z, adviceLPFeasible μ z ∧ adviceLPObjective μ z = v}

/-- **Non-Filtering.** For all positions `j < i` and signals `s'` and `s`, the conditional law
under `μ` of the history through position `j` (the signals and pairwise rank comparisons of the
first `j + 1` arrivals, `history j`) given that `j` is best so far with signal `s'` is unchanged
by also conditioning on `i` being best so far with signal `s`. The equality is required for
every set of histories, and only when the finer conditioning event has positive probability.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(§2.2, Definition 6, p. 8)][dutting2020secretaries]. Requiring the equality only for a
conditioning event of positive probability is this definition's reading of the source's
conditional probabilities. -/
def NonFiltering [MeasurableSpace S] (μ : Measure (Arrival n S)) : Prop :=
  ∀ (i j : Fin n), j < i → ∀ (s s' : S)
    (A : Set ((Fin (j.val + 1) → S) × (Fin (j.val + 1) → Fin (j.val + 1) → Bool))),
    μ (recordWithSignal j s' ∩ recordWithSignal i s) ≠ 0 →
      μ[history j ⁻¹' A | recordWithSignal j s' ∩ recordWithSignal i s] =
        μ[history j ⁻¹' A | recordWithSignal j s']

/-- **History-Irrelevance.** For every position `i` and signal `s`, conditionally on `i` being
best so far with signal `s`, the history through position `i` (`history i`) and the event that
`i` is the overall best are independent under `μ`: for every set of histories, the conditional
probability of the intersection is the product of the conditional probabilities.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(§2.2, Definition 7, p. 8)][dutting2020secretaries]. -/
def HistoryIrrelevance [MeasurableSpace S] (μ : Measure (Arrival n S)) : Prop :=
  ∀ (i : Fin n) (s : S)
    (A : Set ((Fin (i.val + 1) → S) × (Fin (i.val + 1) → Fin (i.val + 1) → Bool))),
    μ[history i ⁻¹' A ∩ {x | ∀ j : Fin n, x.1 j ≤ x.1 i} | recordWithSignal i s] =
      μ[history i ⁻¹' A | recordWithSignal i s] *
        μ[{x | ∀ j : Fin n, x.1 j ≤ x.1 i} | recordWithSignal i s]

open Classical in
/-- **The memoryless hiring rule with acceptance probabilities `q`.** The seed is a vector
`u : Fin n → [0, 1]`. The rule hires the first candidate `i` that is best so far (its rank is at
least that of every candidate at positions `j ≤ i`) and whose seed satisfies `u i < q i s`,
where `s` is its signal, or hires nobody if there is none. A candidate that is not best so far
is never hired, and at a best-so-far candidate it reaches, the rule decides from that
candidate's position, signal and seed coordinate alone.

Source: [Dütting, Lattanzi, Paes Leme and Vassilvitskii, *Secretaries with Advice*
(§3, memoryless policies, p. 9; proof of Proposition 10, equation (6),
p. 11)][dutting2020secretaries]. Randomizing through seed coordinates in `[0, 1]` compared with
`q` is this definition's choice. -/
noncomputable def memorylessPolicy (q : Fin n → S → ℝ) :
    Arrival n S × (Fin n → I) → Option (Fin n) := fun z =>
  if h : (Finset.univ.filter (fun i : Fin n =>
      (∀ j : Fin n, j ≤ i → z.1.1 j ≤ z.1.1 i) ∧ ((z.2 i : ℝ) < q i (z.1.2 i)))).Nonempty
  then some ((Finset.univ.filter (fun i : Fin n =>
      (∀ j : Fin n, j ≤ i → z.1.1 j ≤ z.1.1 i) ∧ ((z.2 i : ℝ) < q i (z.1.2 i)))).min' h)
  else none

/-- **The factor-revealing LP gives the optimal win probability for secretaries with advice.**
Let `n ≥ 1`, let the signal space `S` be finite with measurable singletons, and let `μ` be a
probability law of the arrival-order ranks and the signals that satisfies Non-Filtering and
History-Irrelevance. Then:

1. for every seed space `R` and every probability law `ν` of the seed, the optimal win
   probability `secretaryWithAdvice` is at most the value `adviceLPValue μ` of the LP
   $\max \sum_{i,s} a(i,s)\, z(i,s)$ subject to
   $z(i,s) \le 1 - \sum_{j<i} \sum_{s'} c(i,s,j,s')\, z(j,s')$ and $z \ge 0$, and with
   independent uniform seeds `u : Fin n → [0, 1]` it equals `adviceLPValue μ`;
2. some feasible `z` has objective equal to `adviceLPValue μ`;
3. for every feasible `z` there are acceptance probabilities `q` with values in `[0, 1]` such
   that the memoryless rule `memorylessPolicy q`, with independent uniform seeds, is admissible,
   wins with probability equal to the objective of `z`, and, for every position `i` and signal
   `s` whose best-so-far event has positive probability, hires the candidate at `i` with
   conditional probability `z i s` given that `i` is best so far with signal `s`;
4. some memoryless rule `memorylessPolicy q`, with `q` valued in `[0, 1]`, is admissible and
   attains the optimal win probability.

Positions are 0-based. Conditional probabilities given an event of probability zero are `0`
(see `adviceLPCoeff`).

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
    (hNF : NonFiltering μ) (hHI : HistoryIrrelevance μ) :
    (∀ (R : Type v) [MeasurableSpace R] (ν : Measure R) [IsProbabilityMeasure ν],
      (secretaryWithAdvice hn μ ν).val ≤ ENNReal.ofReal (adviceLPValue μ)) ∧
    (secretaryWithAdvice hn μ (volume : Measure (Fin n → I))).val =
      ENNReal.ofReal (adviceLPValue μ) ∧
    (∃ z, adviceLPFeasible μ z ∧ adviceLPObjective μ z = adviceLPValue μ) ∧
    (∀ z, adviceLPFeasible μ z → ∃ q : Fin n → S → ℝ, (∀ i s, 0 ≤ q i s ∧ q i s ≤ 1) ∧
      Admissible (memorylessPolicy q) ∧
      winProbability μ (volume : Measure (Fin n → I)) (memorylessPolicy q) =
        ENNReal.ofReal (adviceLPObjective μ z) ∧
      ∀ i s, μ (recordWithSignal i s) ≠ 0 →
        (μ.prod (volume : Measure (Fin n → I)))[{w | memorylessPolicy q w = some i} |
          {w | w.1 ∈ recordWithSignal i s}] = ENNReal.ofReal (z i s)) ∧
    (∃ q : Fin n → S → ℝ, (∀ i s, 0 ≤ q i s ∧ q i s ≤ 1) ∧
      Admissible (memorylessPolicy q) ∧
      winProbability μ (volume : Measure (Fin n → I)) (memorylessPolicy q) =
        (secretaryWithAdvice hn μ (volume : Measure (Fin n → I))).val)

end MathlibExt.Probability.SecretaryAdviceLP
