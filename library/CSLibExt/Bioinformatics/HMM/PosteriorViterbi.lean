/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.PosteriorDecoding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Posterior-Viterbi decoding of label sequences under a topology grammar

A hidden Markov model for a protein sequence has hidden states `Fin n`, and each state `s`
carries a topology label `ℓ s` (cytoplasmic, membrane, non-cytoplasmic, …); several states may
share a label. The allowed first states and state transitions form a **topology grammar**
(`Grammar`), and a state path that respects it is admissible (`Grammar.Admissible`). The
most probable label sequence `argmax_y Pr(y | o)`, with `Pr(y | o)` the total posterior of the
state paths labelled `y` (`labelSeqPosterior`), need not be the labelling of the Viterbi path;
Reynolds, Käll, Riffle, Bilmes and Noble (2008) estimate it with a two-stage decoder.

1. The posterior label marginals `π i a = Pr(ℓ (z i) = a | x 0, …, x T)` (`labelPosterior`) are
   sums of forward–backward state posteriors (`smoothed` of
   `CSLibExt/MachineLearning/Sequence/ForwardBackward.lean`) over the states labelled `a`.
2. The decoder (`posteriorViterbiPath`) runs the tabulated Viterbi algorithm of
   `CSLibExt/MachineLearning/Sequence/HiddenMarkov.lean` on the decoding model
   `decodingHMM G ℓ π`, whose initial and transition weights are the `0/1` admissibility
   indicators of the grammar `G` and whose emission at position `i` from state `s` is
   `π i (ℓ s)` (the observation at position `i` is the position itself, so the emissions are
   position dependent).

The joint weight of a state path in the decoding model is its score `∏ i, π i (ℓ (z i))`
(`score`) when the path is admissible and `0` otherwise (`pathProb_decodingHMM`). For
nonnegative weights `π`, the decoded path therefore has the largest score among admissible
paths, and it is admissible as soon as some admissible path has a positive score; for the label
posteriors of a model with nonnegative weights and positive likelihood, under the grammar of the
model's own nonzero initial and transition weights (`Grammar.ofHMM`), this always holds.

## Main results

* `pathProb_decodingHMM`: the joint weight of a path in the decoding model is its score if the
  path is admissible and `0` otherwise; `viterbi_decodingHMM_succ`: the Viterbi recursion with
  `0/1` transitions and emissions `π i`; `sup'_viterbi_decodingHMM`: for nonnegative weights its
  value is the largest score of an admissible path (paths that are not admissible count as `0`).
* `score_le_posteriorViterbiPath`, `admissible_posteriorViterbiPath`,
  `isGreatest_score_posteriorViterbiPath`: for nonnegative weights, **the decoded path has the
  largest product of the marginals among admissible paths**, and it is admissible when some
  admissible path has a positive score.
* `admissible_posteriorViterbiPath_ofHMM`: for a model with nonnegative weights and nonzero
  likelihood, the decoder run on its label marginals under `Grammar.ofHMM` always returns an
  admissible path.
* `sum_log_le_posteriorViterbiPath`: for positive real weights the decoded path maximizes
  `∑ i, log (π i (ℓ (z i)))` over admissible paths.
* `le_posteriorViterbiPath_of_labelAdmissible`, `label_posteriorViterbiPath_eq`: for nonnegative
  weights, when the position-wise maximizers (`posteriorLabelPath`) form an admissible label
  sequence and have positive weights, every decoded label is a position-wise maximizer, and the
  decoded labels are the position-wise maximizers when these are unique.
* `labelPosterior_eq_sum_pathProb`, `sum_labelPosterior`, `labelPosterior_nonneg`: at a position
  `i ≤ T` the label marginal of `a` is the joint weight of the paths labelled `a` at `i` over the
  likelihood; the marginals sum to `1` when the likelihood is nonzero, and they are nonnegative
  for nonnegative weights. `sum_labelSeqPosterior`: the label-sequence posteriors sum to `1`
  when the likelihood is nonzero. `expectedCorrectLabels_eq_sum_labelPosterior`: the posterior
  expected number of correctly labelled positions of a label sequence is the sum of its
  marginals.
* Confidence scores: `typePosterior_eq_sum_pathProb` (posterior of a summary map read at the
  last position), `runs`, `segments`, `getElem?_of_mem_segments` and `getLast?_segments` (the
  segments of a label sequence), `segmentScore` (mean marginal of a segment's label over the
  segment) and `topologyScore` (minimum segment score over membrane and terminal segments) with
  `topologyScore_le` and, for weights in `[0, 1]` and a nonempty sequence,
  `exists_topologyScore_eq`.

## Scope

The source works with dynamic Bayesian networks; here the first stage is a hidden Markov
model and the second stage is its decoding model. The protein-type posterior of the source is
read from a summary variable of the network; here it is the posterior of a map from states to
types at the last position (`typePosterior`), which is that posterior when the summary is a
function of the last state. No claim is made that the decoder returns the most probable label
sequence; the test file has a model whose Viterbi path is not labelled by the most probable
label sequence and a model whose position-wise maximizers form a label sequence that is not
admissible.

## Cost model

Semiring operations, as in `CSLibExt/MachineLearning/Sequence/HiddenMarkov.lean`: given the
marginals, `viterbiTab` on the decoding model does `O(n²)` operations per position, `O(T n²)`
in total (backtracking in `viterbiPath` recomputes the table, `O(T² n²)`). `labelPosterior` is a
specification: it sums the untabulated `smoothed` state weights, which `smoothedTab` of the
forward–backward file tabulates.

## References

* S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology
  and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4 (2008),
  e1000213, Methods ("Decoding", "Confidence Scores") and Background ("Virtual evidence").
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.HMM.PosteriorViterbi

open Cslib.MachineLearning.Sequence.HiddenMarkov

variable {S L : Type*}

/-- **Topology grammar.** A topology grammar on a set of hidden states $S$ says which states may
occupy the first position (`start`) and which transitions from a state $s$ to a state $s'$ are
allowed (`step`).

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the grammar
defined by the state transition matrix). -/
structure Grammar (S : Type*) where
  /-- Whether a state may occupy the first position. -/
  start : S → Bool
  /-- Whether a transition from the first state to the second is allowed. -/
  step : S → S → Bool

namespace Grammar

/-- **Admissible state path.** A state path $z = (z_0, \dots, z_T)$ is admissible for a
topology grammar $G$ when $z_0$ is an allowed first state and every transition from $z_t$ to
$z_{t+1}$, for $t < T$, is allowed.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (permissible
sequences of states). -/
def Admissible (G : Grammar S) {T : ℕ} (z : Fin (T + 1) → S) : Prop :=
  G.start (z 0) = true ∧ ∀ t : Fin T, G.step (z t.castSucc) (z t.succ) = true

instance (G : Grammar S) {T : ℕ} (z : Fin (T + 1) → S) : Decidable (G.Admissible z) := by
  unfold Admissible; infer_instance

/-- **Admissible label sequence.** A label sequence $y = (y_0, \dots, y_T)$ obeys a topology
grammar $G$ under a labelling $\ell$ of the states when some admissible state path $z$ carries
it, $\ell(z_i) = y_i$ for every $i \le T$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (label sequences
that obey the grammar of the underlying model). -/
def LabelAdmissible (G : Grammar S) (ℓ : S → L) {T : ℕ} (y : Fin (T + 1) → L) : Prop :=
  ∃ z : Fin (T + 1) → S, G.Admissible z ∧ ∀ i, ℓ (z i) = y i

instance [Fintype S] [DecidableEq S] [DecidableEq L] (G : Grammar S) (ℓ : S → L) {T : ℕ}
    (y : Fin (T + 1) → L) : Decidable (G.LabelAdmissible ℓ y) := by
  unfold LabelAdmissible; infer_instance

/-- **Topology grammar of a hidden Markov model.** The grammar of a hidden Markov model allows
exactly the first states of nonzero initial weight and the transitions of nonzero transition
weight.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Background, "Hidden Markov Models"
(the state transition graph shows the allowed, non-zero probability, transitions). -/
def ofHMM {O K : Type*} [Zero K] [DecidableEq K] (g : HMM S O K) : Grammar S where
  start s := decide (g.init s ≠ 0)
  step s s' := decide (g.trans s s' ≠ 0)

end Grammar

section Decoding

variable {R : Type*}

/-- **Score of a state path.** For position-dependent label weights $\pi_i(a)$ and a labelling
$\ell$ of the states, the score of a state path $z = (z_0, \dots, z_T)$ is the product
$\prod_{i=0}^{T} \pi_i(\ell(z_i))$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the product of
the posterior label probabilities). -/
def score [CommMonoid R] (π : ℕ → L → R) (ℓ : S → L) {T : ℕ} (z : Fin (T + 1) → S) : R :=
  ∏ i : Fin (T + 1), π i (ℓ (z i))

/-- **Decoding model of the second stage.** For a topology grammar $G$, a labelling $\ell$ of
the states and label weights $\pi_i(a)$, the decoding model is the hidden Markov model over the
observations $i \in \mathbb{N}$ (the positions) whose initial weight of $s$ is $1$ if $s$ is an
allowed first state and $0$ otherwise, whose transition weight from $s$ to $s'$ is $1$ if the
transition is allowed and $0$ otherwise, and whose emission weight of the position $i$ from
$s$ is $\pi_i(\ell(s))$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (second-stage
graph with the virtual evidence $\Pr[\mathrm{topoVE}_i \mid \mathrm{topoState}_i = a]$ equal
to the first-stage posterior of $a$) and Background, "Virtual evidence". -/
def decodingHMM [Zero R] [One R] (G : Grammar S) (ℓ : S → L) (π : ℕ → L → R) :
    HMM S ℕ R where
  init s := if G.start s then 1 else 0
  trans s s' := if G.step s s' then 1 else 0
  emit s i := π i (ℓ s)

/-- **Joint weight in the decoding model.** In the decoding model of a grammar $G$, a labelling
$\ell$ and label weights $\pi$, with the positions as observations, the joint weight of a state
path $z = (z_0, \dots, z_T)$ is $\prod_{i \le T} \pi_i(\ell(z_i))$ if $z$ is admissible and
$0$ otherwise.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem pathProb_decodingHMM [CommSemiring R] (G : Grammar S) (ℓ : S → L) (π : ℕ → L → R)
    (T : ℕ) (z : Fin (T + 1) → S) :
    pathProb (decodingHMM G ℓ π) id T z = if G.Admissible z then score π ℓ z else 0 := by
  rw [pathProb_eq_prod]
  simp only [decodingHMM, id_eq, Finset.prod_boole, Finset.mem_univ, true_implies,
    Grammar.Admissible, score]
  by_cases h0 : G.start (z 0) = true <;>
    by_cases h1 : ∀ t : Fin T, G.step (z t.castSucc) (z t.succ) = true <;> simp [h0, h1]

/-- **Initial Viterbi variables of the decoding model.** The Viterbi variable at position $0$ of
the decoding model of $G$, $\ell$ and $\pi$ is $[s \text{ allowed first}] \cdot \pi_0(\ell(s))$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem viterbi_decodingHMM_zero [CommSemiring R] [LinearOrder R] (G : Grammar S) (ℓ : S → L)
    (π : ℕ → L → R) [Fintype S] [Nonempty S] (s : S) :
    viterbi (decodingHMM G ℓ π) id 0 s = (if G.start s then 1 else 0) * π 0 (ℓ s) := rfl

/-- **Viterbi recursion of the decoding model.** The Viterbi variables of the decoding model of
$G$, $\ell$ and $\pi$ satisfy
$\delta_{i+1}(s) = \bigl(\max_{s'} \delta_i(s') \, [s' \to s \text{ allowed}]\bigr) \,
\pi_{i+1}(\ell(s))$: transition weights are replaced by $0/1$ admissibility indicators and
emissions by the label weights.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem viterbi_decodingHMM_succ [CommSemiring R] [LinearOrder R] (G : Grammar S) (ℓ : S → L)
    (π : ℕ → L → R) [Fintype S] [Nonempty S] (i : ℕ) (s : S) :
    viterbi (decodingHMM G ℓ π) id (i + 1) s =
      Finset.univ.sup' Finset.univ_nonempty
        (fun s' => viterbi (decodingHMM G ℓ π) id i s' * if G.step s' s then 1 else 0) *
        π (i + 1) (ℓ s) := rfl

variable {n : ℕ} [NeZero n]

/-- **Posterior-Viterbi decoder.** For a topology grammar $G$ on the states $0, \dots, n - 1$, a
labelling $\ell$ and label weights $\pi$, the decoded path of length $T + 1$ is the backtracked
Viterbi path of the decoding model of $G$, $\ell$ and $\pi$ (ties are broken towards the first
state).

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the Viterbi
assignment of the second-stage graph). -/
def posteriorViterbiPath [CommSemiring R] [LinearOrder R] (G : Grammar (Fin n)) (ℓ : Fin n → L)
    (π : ℕ → L → R) (T : ℕ) : Fin (T + 1) → Fin n :=
  viterbiPath id (decodingHMM G ℓ π) T

section Optimality

variable [CommSemiring R] [LinearOrder R] [IsOrderedRing R] {G : Grammar (Fin n)}
  {ℓ : Fin n → L} {π : ℕ → L → R}

/-- **The decoding model has nonnegative weights.** If every label weight $\pi_i(a)$ is
nonnegative, the decoding model of $G$, $\ell$ and $\pi$ has nonnegative weights.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem decodingHMM_nonneg {S : Type*} {G : Grammar S} {ℓ : S → L} (hπ : ∀ i a, 0 ≤ π i a) :
    (decodingHMM G ℓ π).Nonneg where
  init s := by simp only [decodingHMM]; split_ifs <;> simp
  trans s s' := by simp only [decodingHMM]; split_ifs <;> simp
  emit _ _ := hπ _ _

/-- **Scores are nonnegative.** If every label weight is nonnegative, so is the score of every
state path.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem score_nonneg {S : Type*} {ℓ : S → L} (hπ : ∀ i a, 0 ≤ π i a) {T : ℕ}
    (z : Fin (T + 1) → S) : 0 ≤ score π ℓ z :=
  Finset.prod_nonneg fun _ _ => hπ _ _

/-- **The decoded path has the largest score among admissible paths.** For nonnegative label
weights $\pi$, every admissible state path $z = (z_0, \dots, z_T)$ has score at most the score
of the posterior-Viterbi path of length $T + 1$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the
permissible sequence of states that maximizes the product of the posterior label
probabilities). -/
theorem score_le_posteriorViterbiPath (hπ : ∀ i a, 0 ≤ π i a) {T : ℕ}
    {z : Fin (T + 1) → Fin n} (hz : G.Admissible z) :
    score π ℓ z ≤ score π ℓ (posteriorViterbiPath G ℓ π T) := by
  have h := pathProb_le_viterbiPath id (decodingHMM G ℓ π) (decodingHMM_nonneg hπ) T z
  rw [pathProb_decodingHMM, pathProb_decodingHMM] at h
  simp only [hz, ↓reduceIte] at h
  change score π ℓ z ≤ score π ℓ (viterbiPath id (decodingHMM G ℓ π) T)
  split_ifs at h
  · exact h
  · exact h.trans (score_nonneg hπ _)

/-- **The decoded path obeys the grammar.** For nonnegative label weights $\pi$, if some
admissible state path of length $T + 1$ has positive score, then the posterior-Viterbi path of
length $T + 1$ is admissible.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (enforcing the
grammar defined by the state transition matrix). -/
theorem admissible_posteriorViterbiPath (hπ : ∀ i a, 0 ≤ π i a) {T : ℕ}
    {z : Fin (T + 1) → Fin n} (hz : G.Admissible z) (hpos : 0 < score π ℓ z) :
    G.Admissible (posteriorViterbiPath G ℓ π T) := by
  by_contra hv
  have hv' : ¬ G.Admissible (viterbiPath id (decodingHMM G ℓ π) T) := hv
  have h := pathProb_le_viterbiPath id (decodingHMM G ℓ π) (decodingHMM_nonneg hπ) T z
  rw [pathProb_decodingHMM, pathProb_decodingHMM] at h
  simp only [hz, hv', ↓reduceIte] at h
  exact absurd hpos (not_lt.2 h)

/-- **Posterior-Viterbi decoding is an argmax over admissible paths.** For nonnegative label
weights $\pi$, if some admissible state path of length $T + 1$ has positive score, then the
score of the posterior-Viterbi path is the greatest score of an admissible path, and it is
attained by an admissible path.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem isGreatest_score_posteriorViterbiPath (hπ : ∀ i a, 0 ≤ π i a) {T : ℕ}
    {z : Fin (T + 1) → Fin n} (hz : G.Admissible z) (hpos : 0 < score π ℓ z) :
    IsGreatest ((fun w : Fin (T + 1) → Fin n => score π ℓ w) '' {w | G.Admissible w})
      (score π ℓ (posteriorViterbiPath G ℓ π T)) :=
  ⟨⟨_, admissible_posteriorViterbiPath hπ hz hpos, rfl⟩,
    fun _ ⟨_, hw, he⟩ => he ▸ score_le_posteriorViterbiPath hπ hw⟩

/-- **Value of the decoding recursion.** For nonnegative label weights $\pi$, the largest
Viterbi variable at position $T$ of the decoding model of $G$, $\ell$ and $\pi$ equals the
largest value, over all state paths $z$ of length $T + 1$, of the score of $z$ if $z$ is
admissible and $0$ otherwise.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem sup'_viterbi_decodingHMM (hπ : ∀ i a, 0 ≤ π i a) (T : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (viterbi (decodingHMM G ℓ π) id T) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun z : Fin (T + 1) → Fin n => if G.Admissible z then score π ℓ z else 0) := by
  rw [sup'_viterbi_eq id (decodingHMM_nonneg hπ) T]
  simp only [pathProb_decodingHMM]

end Optimality

end Decoding

section Coincidence

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ} [NeZero n]
  {G : Grammar (Fin n)} {ℓ : Fin n → L} {π : ℕ → L → R}

/-- **Decoding attains position-wise maxima carried by an admissible path.** Let the label
weights $\pi$ be nonnegative and let $z = (z_0, \dots, z_T)$ be an admissible state path such
that, at every position $i \le T$, $\pi_i(\ell(z_i)) > 0$ is the largest weight
$\max_b \pi_i(b)$. Then the posterior-Viterbi path $\hat z$ satisfies
$\pi_i(\ell(\hat z_i)) = \pi_i(\ell(z_i))$ at every position $i \le T$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem eq_of_isMax_admissible (hπ : ∀ i a, 0 ≤ π i a) {T : ℕ} {z : Fin (T + 1) → Fin n}
    (hz : G.Admissible z) (hmax : ∀ (i : Fin (T + 1)) b, π i b ≤ π i (ℓ (z i)))
    (hpos : ∀ i : Fin (T + 1), 0 < π i (ℓ (z i))) (i : Fin (T + 1)) :
    π i (ℓ (posteriorViterbiPath G ℓ π T i)) = π i (ℓ (z i)) := by
  set v := posteriorViterbiPath G ℓ π T
  have hle : score π ℓ z ≤ score π ℓ v := score_le_posteriorViterbiPath hπ hz
  have hz0 : 0 < score π ℓ z := Finset.prod_pos fun i _ => hpos i
  have hvpos : ∀ j : Fin (T + 1), 0 < π j (ℓ (v j)) := fun j =>
    lt_of_le_of_ne (hπ _ _) fun h => by
      have h0 : score π ℓ v = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h.symm
      exact absurd (h0 ▸ hle) (not_le.2 hz0)
  by_contra hne
  have hlt : score π ℓ v < score π ℓ z :=
    Finset.prod_lt_prod₀ (fun j _ => hvpos j) (fun j _ => hmax j _)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hmax i _) hne⟩
  exact absurd hle (not_le.2 hlt)

end Coincidence

section PositionWise

variable {R : Type*} [LinearOrder R] {m : ℕ} [NeZero m]

/-- **Position-wise posterior decoding of labels.** For label weights $\pi_i(a)$ on the labels
$0, \dots, m - 1$, the position-wise decoded label sequence of length $T + 1$ takes at each
position $i \le T$ the first label $a$ of largest weight $\pi_i(a)$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (defining a
sequence of labels directly based on the posterior probabilities). -/
def posteriorLabelPath (π : ℕ → Fin m → R) (T : ℕ) : Fin (T + 1) → Fin m :=
  fun i => argmaxFin (π i)

/-- **Position-wise decoding picks largest marginals.** At every position $i \le T$, the
position-wise decoded label has the largest weight $\pi_i(\cdot)$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem le_posteriorLabelPath (π : ℕ → Fin m → R) (T : ℕ) (i : Fin (T + 1)) (b : Fin m) :
    π i b ≤ π i (posteriorLabelPath π T i) :=
  le_argmaxFin _ b

variable [CommSemiring R] [IsStrictOrderedRing R] {n : ℕ} [NeZero n] {G : Grammar (Fin n)}
  {ℓ : Fin n → Fin m} {π : ℕ → Fin m → R}

/-- **Decoded labels are position-wise maximizers when these are admissible.** Let the label
weights $\pi$ be nonnegative. If the position-wise decoded label sequence of length $T + 1$
obeys the grammar $G$ under $\ell$ and has positive weight at every position, then at every
position $i \le T$ the label of the posterior-Viterbi path has the largest weight
$\max_b \pi_i(b)$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem le_posteriorViterbiPath_of_labelAdmissible (hπ : ∀ i a, 0 ≤ π i a) {T : ℕ}
    (hadm : G.LabelAdmissible ℓ (posteriorLabelPath π T))
    (hpos : ∀ i : Fin (T + 1), 0 < π i (posteriorLabelPath π T i)) (i : Fin (T + 1))
    (b : Fin m) : π i b ≤ π i (ℓ (posteriorViterbiPath G ℓ π T i)) := by
  obtain ⟨z, hz, hzl⟩ := hadm
  rw [eq_of_isMax_admissible hπ hz (fun j b => (hzl j).symm ▸ le_posteriorLabelPath π T j b)
    (fun j => (hzl j).symm ▸ hpos j) i, hzl i]
  exact le_posteriorLabelPath π T i b

/-- **Decoding coincides with position-wise decoding when that is admissible.** Let the label
weights $\pi$ be nonnegative. If the position-wise decoded label sequence of length $T + 1$
obeys the grammar $G$ under $\ell$, has positive weight at every position, and its label is
the only one of largest weight at every position, then the posterior-Viterbi path carries
exactly the position-wise decoded labels.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem label_posteriorViterbiPath_eq (hπ : ∀ i a, 0 ≤ π i a) {T : ℕ}
    (hadm : G.LabelAdmissible ℓ (posteriorLabelPath π T))
    (hpos : ∀ i : Fin (T + 1), 0 < π i (posteriorLabelPath π T i))
    (huniq : ∀ (i : Fin (T + 1)) b, π i b = π i (posteriorLabelPath π T i) →
      b = posteriorLabelPath π T i) (i : Fin (T + 1)) :
    ℓ (posteriorViterbiPath G ℓ π T i) = posteriorLabelPath π T i :=
  huniq i _ (le_antisymm (le_posteriorLabelPath π T i _)
    (le_posteriorViterbiPath_of_labelAdmissible hπ hadm hpos i _))

end PositionWise

section LogScore

variable {n : ℕ} [NeZero n] {G : Grammar (Fin n)} {ℓ : Fin n → L} {π : ℕ → L → ℝ}

/-- **Logarithm of a score.** For positive real label weights $\pi$, the logarithm of the score
of a state path $z$ is $\sum_{i \le T} \log \pi_i(\ell(z_i))$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem log_score {S : Type*} {ℓ : S → L} (hπ : ∀ i a, 0 < π i a) {T : ℕ}
    (z : Fin (T + 1) → S) :
    Real.log (score π ℓ z) = ∑ i : Fin (T + 1), Real.log (π i (ℓ (z i))) :=
  Real.log_prod fun _ _ => (hπ _ _).ne'

/-- **Decoding maximizes the sum of log marginals.** For positive real label weights $\pi$ and
an admissible state path $z$ of length $T + 1$, the posterior-Viterbi path is admissible and
$\sum_i \log \pi_i(\ell(z_i)) \le \sum_i \log \pi_i(\ell(\hat z_i))$, where $\hat z$ is the
posterior-Viterbi path.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem sum_log_le_posteriorViterbiPath (hπ : ∀ i a, 0 < π i a) {T : ℕ}
    {z : Fin (T + 1) → Fin n} (hz : G.Admissible z) :
    G.Admissible (posteriorViterbiPath G ℓ π T) ∧
      ∑ i : Fin (T + 1), Real.log (π i (ℓ (z i))) ≤
        ∑ i : Fin (T + 1), Real.log (π i (ℓ (posteriorViterbiPath G ℓ π T i))) := by
  have hπ0 : ∀ i a, 0 ≤ π i a := fun i a => (hπ i a).le
  have hz0 : 0 < score π ℓ z := Finset.prod_pos fun i _ => hπ _ _
  refine ⟨admissible_posteriorViterbiPath hπ0 hz hz0, ?_⟩
  rw [← log_score hπ, ← log_score hπ]
  exact Real.log_le_log hz0 (score_le_posteriorViterbiPath hπ0 hz)

end LogScore

section LabelPosterior

variable {O K : Type*} [Semifield K] [DecidableEq L] {n : ℕ} (x : ℕ → O) (g : HMM (Fin n) O K)
  (ℓ : Fin n → L)

/-- **Posterior label marginals.** For a hidden Markov model $g$ with weights in a semifield,
observations $x_0, \dots, x_T$ and a labelling $\ell$ of the states, the posterior marginal of
the label $a$ at a position $i \le T$ is
$\pi_i(a) = \sum_{s : \ell(s) = a} \gamma_{i, T - i}(s)$, the sum of the forward-backward smoothed
weights of the states labelled $a$. For nonnegative weights and a nonzero likelihood these
marginals are probabilities (`labelPosterior_nonneg`, `sum_labelPosterior`); for general
semifield weights they are only these sums of ratios.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (posterior label
probabilities from the first stage, all other hidden variables marginalized out). -/
def labelPosterior (T i : ℕ) (a : L) : K :=
  ∑ s ∈ Finset.univ.filter (fun s => ℓ s = a), smoothed x g i (T - i) s

/-- **Label marginals are posterior probabilities.** For every position $i \le T$ and label
$a$, the label marginal $\pi_i(a)$ is the total joint weight of the state paths $w$ of length
$T + 1$ with $\ell(w_i) = a$ and the observations $x_0, \dots, x_T$, divided by the likelihood
of $x_0, \dots, x_T$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem labelPosterior_eq_sum_pathProb (T : ℕ) (i : Fin (T + 1)) (a : L) :
    labelPosterior x g ℓ T i a =
      (∑ w : Fin (T + 1) → Fin n, if ℓ (w i) = a then pathProb g x T w else 0) /
        likelihood g x T := by
  simp only [labelPosterior, smoothed_eq_sum_pathProb, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **Label marginals sum to one.** If the likelihood of $x_0, \dots, x_T$ is nonzero, then at
every position $i \le T$ the label marginals $\pi_i(a)$ sum to $1$ over the finitely many
labels $a$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem sum_labelPosterior [Fintype L] {T i : ℕ} (hi : i ≤ T) (hL : likelihood g x T ≠ 0) :
    ∑ a, labelPosterior x g ℓ T i a = 1 := by
  simp only [labelPosterior]
  rw [Finset.sum_fiberwise]
  exact sum_smoothed x g i (T - i) (by rwa [Nat.add_sub_cancel' hi])

/-- **Label marginals are nonnegative.** For a hidden Markov model with nonnegative weights in a
linearly ordered semifield, every label marginal is nonnegative.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem labelPosterior_nonneg [LinearOrder K] [IsStrictOrderedRing K] (hn : g.Nonneg)
    (T i : ℕ) (a : L) : 0 ≤ labelPosterior x g ℓ T i a :=
  Finset.sum_nonneg fun _ _ => smoothed_nonneg x g hn _ _ _

/-- **Posterior of a label sequence.** For a hidden Markov model $g$, observations
$x_0, \dots, x_T$ and a labelling $\ell$, the posterior of a label sequence
$y = (y_0, \dots, y_T)$ is the total joint weight of the state paths $w$ with $\ell(w_i) = y_i$
for every $i \le T$, divided by the likelihood: $\Pr(y \mid x) = \sum_{w : \ell(w) = y}
\Pr(w \mid x)$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the most likely
sequence of labels sums over all assignments that correspond to it). -/
def labelSeqPosterior (T : ℕ) (y : Fin (T + 1) → L) : K :=
  (∑ w : Fin (T + 1) → Fin n, if ∀ i, ℓ (w i) = y i then pathProb g x T w else 0) /
    likelihood g x T

/-- **Label-sequence posteriors sum to one.** If the likelihood of $x_0, \dots, x_T$ is
nonzero, the posteriors of all label sequences of length $T + 1$ over a finite set of labels
sum to $1$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem sum_labelSeqPosterior [Fintype L] (T : ℕ) (hL : likelihood g x T ≠ 0) :
    ∑ y, labelSeqPosterior x g ℓ T y = 1 := by
  simp only [labelSeqPosterior, ← Finset.sum_div]
  rw [Finset.sum_comm, div_eq_one_iff_eq hL]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [← funext_iff]
  rw [Finset.sum_ite_eq]
  simp

/-- **Posterior expected number of correctly labelled positions.** For a label sequence
$y = (y_0, \dots, y_T)$, the sum over all state paths $w$ of $\Pr(w \mid x)$ times the number
of positions $t \le T$ with $\ell(w_t) = y_t$, where $\Pr(w \mid x)$ is the joint weight over
the likelihood.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the optimal
accuracy decoding it compares with). -/
def expectedCorrectLabels (T : ℕ) (y : Fin (T + 1) → L) : K :=
  ∑ w : Fin (T + 1) → Fin n,
    pathProb g x T w / likelihood g x T * ((Finset.univ.filter fun t => ℓ (w t) = y t).card : K)

/-- **Expected accuracy is the sum of the label marginals.** For every label sequence
$y = (y_0, \dots, y_T)$, the posterior expected number of positions $t \le T$ labelled
correctly by $y$ equals $\sum_{t \le T} \pi_t(y_t)$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding". -/
theorem expectedCorrectLabels_eq_sum_labelPosterior (T : ℕ) (y : Fin (T + 1) → L) :
    expectedCorrectLabels x g ℓ T y = ∑ t : Fin (T + 1), labelPosterior x g ℓ T t (y t) := by
  simp only [labelPosterior_eq_sum_pathProb, expectedCorrectLabels, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> ring

/-- **Protein-type posterior.** For a summary map $c$ from states to protein types, the type
posterior of $y$ for observations $x_0, \dots, x_T$ is the posterior marginal of the type $y$
under $c$ at the last position $T$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (posterior
probabilities for pType in the final frame) and "Confidence Scores". -/
def typePosterior {Y : Type*} [DecidableEq Y] (c : Fin n → Y) (T : ℕ) (y : Y) : K :=
  labelPosterior x g c T T y

/-- **The type posterior is a posterior probability.** The type posterior of $y$ under a
summary map $c$ is the total joint weight of the state paths $w$ of length $T + 1$ with
$c(w_T) = y$ and the observations $x_0, \dots, x_T$, divided by their likelihood.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem typePosterior_eq_sum_pathProb {Y : Type*} [DecidableEq Y] (c : Fin n → Y) (T : ℕ)
    (y : Y) : typePosterior x g c T y =
      (∑ w : Fin (T + 1) → Fin n, if c (w (Fin.last T)) = y then pathProb g x T w else 0) /
        likelihood g x T := by
  rw [typePosterior, ← labelPosterior_eq_sum_pathProb, Fin.val_last]

/-- **Decoding the label marginals always obeys the model's grammar.** Let $g$ be a hidden
Markov model on the states $0, \dots, n - 1$ with nonnegative weights in a linearly ordered
semifield, and let the likelihood of $x_0, \dots, x_T$ be nonzero. Then the posterior-Viterbi
path of length $T + 1$ for the label marginals $\pi_i(a)$ of $g$, under the grammar of the
nonzero initial and transition weights of $g$, is admissible for that grammar.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Decoding" (the second stage
enforces the grammar defined by the state transition matrix). -/
theorem admissible_posteriorViterbiPath_ofHMM [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] [NeZero n] (hn : g.Nonneg) (T : ℕ) (hL : likelihood g x T ≠ 0) :
    (Grammar.ofHMM g).Admissible
      (posteriorViterbiPath (Grammar.ofHMM g) ℓ (labelPosterior x g ℓ T) T) := by
  have hL0 : 0 < likelihood g x T :=
    lt_of_le_of_ne (Finset.sum_nonneg fun w _ => pathProb_nonneg x hn T w) hL.symm
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
  have hw0 : 0 < pathProb g x T w := lt_of_le_of_ne (pathProb_nonneg x hn T w) hw.symm
  have hadm : (Grammar.ofHMM g).Admissible w := by
    rw [pathProb_eq_prod, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hw
    exact ⟨by simpa [Grammar.ofHMM] using hw.1.1,
      fun t => by simpa [Grammar.ofHMM] using hw.1.2 t (Finset.mem_univ t)⟩
  refine admissible_posteriorViterbiPath (labelPosterior_nonneg x g ℓ hn T) hadm
    (Finset.prod_pos fun i _ => ?_)
  rw [labelPosterior_eq_sum_pathProb]
  refine div_pos (lt_of_lt_of_le hw0 ?_) hL0
  have := Finset.single_le_sum (f := fun v : Fin (T + 1) → Fin n =>
      if ℓ (v i) = ℓ (w i) then pathProb g x T v else 0)
    (fun v _ => by split_ifs <;> simp [pathProb_nonneg x hn T v]) (Finset.mem_univ w)
  simpa using this

end LabelPosterior

section Runs

variable [DecidableEq L]

/-- **Maximal runs of a label sequence.** The runs of a list of labels are the pairs (label,
length) of its maximal blocks of equal consecutive labels, in order.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores" (the
segments of the Viterbi segmentation). -/
def runs : List L → List (L × ℕ)
  | [] => []
  | a :: l =>
    match runs l with
    | [] => [(a, 1)]
    | (b, k) :: r => if a = b then (b, k + 1) :: r else (a, 1) :: (b, k) :: r

/-- **Runs reassemble the label sequence.** Concatenating, in order, $k$ copies of $a$ for every
run $(a, k)$ of a list of labels gives back the list.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem flatten_runs : ∀ y : List L, ((runs y).map fun p => List.replicate p.2 p.1).flatten = y
  | [] => rfl
  | a :: l => by
    have ih := flatten_runs l
    rw [runs]
    rcases h : runs l with _ | ⟨⟨b, k⟩, r⟩
    · rw [h] at ih
      simp [← ih]
    · rw [h] at ih
      dsimp only
      split_ifs with hab
      · subst hab
        simp only [List.map_cons, List.flatten_cons] at ih ⊢
        rw [List.replicate_succ, List.cons_append, ih]
      · simp only [List.map_cons, List.flatten_cons] at ih ⊢
        rw [ih]
        rfl

/-- **Runs are nonempty.** Every run of a list of labels has positive length.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem pos_of_mem_runs : ∀ (y : List L) (p : L × ℕ), p ∈ runs y → 0 < p.2
  | [] => by simp [runs]
  | a :: l => by
    have ih := pos_of_mem_runs l
    rw [runs]
    rcases h : runs l with _ | ⟨⟨b, k⟩, r⟩
    · simp
    · rw [h] at ih
      intro p hp
      dsimp only at hp
      split_ifs at hp with hab
      · rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · exact ih p (List.mem_cons_of_mem _ hp)
      · rcases List.mem_cons.1 hp with rfl | hp
        · simp
        · exact ih p hp

/-- **Runs are maximal.** Consecutive runs of a list of labels carry different labels.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem isChain_runs : ∀ y : List L, (runs y).IsChain fun p q => p.1 ≠ q.1
  | [] => by simp [runs]
  | a :: l => by
    have ih := isChain_runs l
    rw [runs]
    rcases h : runs l with _ | ⟨⟨b, k⟩, r⟩
    · simp
    · rw [h] at ih
      dsimp only
      split_ifs with hab
      · subst hab
        cases r with
        | nil => simp
        | cons q r => simpa [List.isChain_cons_cons] using ih
      · exact List.IsChain.cons_cons hab ih

/-- **A nonempty label sequence has a run.** The runs of a nonempty list of labels form a
nonempty list.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem runs_ne_nil {y : List L} (hy : y ≠ []) : runs y ≠ [] := by
  intro h
  have := flatten_runs y
  rw [h] at this
  exact hy this.symm

end Runs

/-- **Runs with start positions.** Starting at position $p$, the run $(a, k)$ becomes the
segment $(p, k, a)$ (start, length, label), and the following runs start at $p + k$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
def startsFrom : ℕ → List (L × ℕ) → List (ℕ × ℕ × L)
  | _, [] => []
  | p, (a, k) :: r => (p, k, a) :: startsFrom (p + k) r

private theorem getElem?_of_mem_startsFrom : ∀ (rs : List (L × ℕ)) (q : ℕ) (seg : ℕ × ℕ × L),
    seg ∈ startsFrom q rs → q ≤ seg.1 ∧ ∀ j < seg.2.1,
      ((rs.map fun p => List.replicate p.2 p.1).flatten)[seg.1 - q + j]? = some seg.2.2
  | [], _, _, h => by simp [startsFrom] at h
  | (b, m) :: r, q, seg, h => by
    rw [startsFrom, List.mem_cons] at h
    simp only [List.map_cons, List.flatten_cons]
    rcases h with rfl | h
    · refine ⟨le_rfl, fun j hj => ?_⟩
      rw [List.getElem?_append_left (by simpa using hj)]
      simp [hj]
    · obtain ⟨hq, hs⟩ := getElem?_of_mem_startsFrom r (q + m) seg h
      refine ⟨by omega, fun j hj => ?_⟩
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        show seg.1 - q + j - m = seg.1 - (q + m) + j by omega]
      exact hs j hj

private theorem getLast?_startsFrom : ∀ (rs : List (L × ℕ)) (q : ℕ), rs ≠ [] →
    ∃ seg, (startsFrom q rs).getLast? = some seg ∧
      seg.1 + seg.2.1 = q + (rs.map fun p => p.2).sum
  | [], _, h => absurd rfl h
  | [(a, k)], q, _ => ⟨(q, k, a), by simp [startsFrom]⟩
  | (a, k) :: p :: r, q, _ => by
    obtain ⟨seg, hseg, he⟩ := getLast?_startsFrom (p :: r) (q + k) (List.cons_ne_nil _ _)
    refine ⟨seg, ?_, by simp only [List.map_cons, List.sum_cons] at he ⊢; omega⟩
    rw [startsFrom, List.getLast?_cons, hseg]
    rfl

/-- **Segments of a label sequence.** The segments of a list of labels are its maximal runs as
triples (start position, length, label), with positions counted from $0$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores" (the
Viterbi segmentation). -/
def segments [DecidableEq L] (y : List L) : List (ℕ × ℕ × L) := startsFrom 0 (runs y)

/-- **A segment carries its label at each of its positions.** If $(p, k, a)$ is a segment of the
list of labels $y$, then $y_{p + j} = a$ for every $j < k$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem getElem?_of_mem_segments [DecidableEq L] {y : List L} {seg : ℕ × ℕ × L}
    (h : seg ∈ segments y) {j : ℕ} (hj : j < seg.2.1) : y[seg.1 + j]? = some seg.2.2 := by
  have := (getElem?_of_mem_startsFrom (runs y) 0 seg h).2 j hj
  rwa [flatten_runs, Nat.sub_zero] at this

/-- **The last segment ends at the end of the sequence.** For a nonempty list of labels $y$, the
last segment $(p, k, a)$ satisfies $p + k = |y|$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores" (the
C-terminal segment). -/
theorem getLast?_segments [DecidableEq L] {y : List L} (hy : y ≠ []) :
    ∃ seg, (segments y).getLast? = some seg ∧ seg.1 + seg.2.1 = y.length := by
  obtain ⟨seg, hseg, he⟩ := getLast?_startsFrom (runs y) 0 (runs_ne_nil hy)
  refine ⟨seg, hseg, he.trans ?_⟩
  conv_rhs => rw [← flatten_runs y]
  simp [List.length_flatten, Function.comp_def]

section Scores

variable {K : Type*} [Semifield K]

/-- **Per-segment score.** For label weights $\pi_i(a)$ and a segment $(p, k, a)$, the segment
score is the arithmetic mean $\frac{1}{k} \sum_{j < k} \pi_{p + j}(a)$ of the weights of the
segment's label over the segment.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores" (the
arithmetic mean of the first stage posterior probabilities within the segment for the
Viterbi-assigned label). -/
def segmentScore (π : ℕ → L → K) (seg : ℕ × ℕ × L) : K :=
  (∑ j ∈ Finset.range seg.2.1, π (seg.1 + j) seg.2.2) / seg.2.1

/-- **Topology score.** For label weights $\pi$, a predicate `isMem` marking the membrane
labels and a list of labels $y$, the topology score is the minimum of the segment scores over
the segments of $y$ that carry a membrane label, start at position $0$ (the N-terminal
segment) or end at position $|y|$ (the C-terminal segment), computed as a fold of `min` with
initial value $1$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores" (the
minimum segment score over all predicted membrane segments and the N-terminal and C-terminal
segments). -/
def topologyScore [DecidableEq L] [LinearOrder K] (π : ℕ → L → K) (isMem : L → Bool)
    (y : List L) : K :=
  (((segments y).filter fun seg =>
      isMem seg.2.2 || seg.1 == 0 || seg.1 + seg.2.1 == y.length).map (segmentScore π)).foldr
    min 1

private theorem foldr_min_le {α : Type*} [LinearOrder α] {l : List α} {b x : α}
    (hx : x ∈ l) : l.foldr min b ≤ x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

private theorem foldr_min_mem {α : Type*} [LinearOrder α] {l : List α} {b : α} (hl : l ≠ [])
    (hb : ∀ x ∈ l, x ≤ b) : l.foldr min b ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases l with _ | ⟨c, l⟩
    · simp [min_eq_left (hb a (by simp))]
    · have := ih (List.cons_ne_nil _ _) fun x hx => hb x (List.mem_cons_of_mem _ hx)
      rcases min_choice a ((c :: l).foldr min b) with h | h <;> rw [h]
      · simp
      · exact List.mem_cons_of_mem _ this

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Segment scores of probabilities are probabilities.** If every label weight lies in
$[0, 1]$, then every segment score lies in $[0, 1]$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem segmentScore_mem_Icc {π : ℕ → L → K} (h0 : ∀ i a, 0 ≤ π i a) (h1 : ∀ i a, π i a ≤ 1)
    (seg : ℕ × ℕ × L) : segmentScore π seg ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => h0 _ _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos seg.2.1 with hk | hk
  · simp [segmentScore, hk]
  · rw [segmentScore, div_le_one (by exact_mod_cast hk)]
    calc ∑ j ∈ Finset.range seg.2.1, π (seg.1 + j) seg.2.2
        ≤ ∑ _j ∈ Finset.range seg.2.1, (1 : K) := Finset.sum_le_sum fun _ _ => h1 _ _
      _ = seg.2.1 := by simp

omit [IsStrictOrderedRing K] in
/-- **The topology score bounds every selected segment score.** If a segment of $y$ carries a
membrane label, starts at position $0$ or ends at position $|y|$, then the topology score of $y$
is at most its segment score.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem topologyScore_le [DecidableEq L] (π : ℕ → L → K) (isMem : L → Bool) {y : List L}
    {seg : ℕ × ℕ × L} (h : seg ∈ segments y)
    (hsel : isMem seg.2.2 = true ∨ seg.1 = 0 ∨ seg.1 + seg.2.1 = y.length) :
    topologyScore π isMem y ≤ segmentScore π seg := by
  refine foldr_min_le (List.mem_map.2 ⟨seg, List.mem_filter.2 ⟨h, ?_⟩, rfl⟩)
  rcases hsel with hs | hs | hs <;> simp [hs]

/-- **The topology score is a selected segment score.** If every label weight lies in $[0, 1]$
and $y$ is nonempty, then the topology score of $y$ equals the segment score of some segment of
$y$ that carries a membrane label, starts at position $0$ or ends at position $|y|$.

Source: Reynolds, Käll, Riffle, Bilmes and Noble (2008), Methods, "Confidence Scores". -/
theorem exists_topologyScore_eq [DecidableEq L] {π : ℕ → L → K} (h0 : ∀ i a, 0 ≤ π i a)
    (h1 : ∀ i a, π i a ≤ 1) (isMem : L → Bool) {y : List L} (hy : y ≠ []) :
    ∃ seg ∈ segments y, (isMem seg.2.2 = true ∨ seg.1 = 0 ∨ seg.1 + seg.2.1 = y.length) ∧
      topologyScore π isMem y = segmentScore π seg := by
  obtain ⟨⟨a, k⟩, r, hr⟩ := List.exists_cons_of_ne_nil (runs_ne_nil hy)
  have hmem : (0, k, a) ∈ segments y := by simp [segments, hr, startsFrom]
  set sel := (segments y).filter fun seg =>
    isMem seg.2.2 || seg.1 == 0 || seg.1 + seg.2.1 == y.length
  have hsel : (0, k, a) ∈ sel := List.mem_filter.2 ⟨hmem, by simp⟩
  have hm := foldr_min_mem (l := sel.map (segmentScore π)) (b := 1)
    (by rw [Ne, List.map_eq_nil_iff]; exact List.ne_nil_of_mem hsel) fun x hx => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      exact (segmentScore_mem_Icc h0 h1 s).2
  obtain ⟨seg, hseg, heq⟩ := List.mem_map.1 hm
  obtain ⟨hs, hb⟩ := List.mem_filter.1 hseg
  refine ⟨seg, hs, ?_, heq.symm⟩
  simpa [or_assoc] using hb

end Scores

end Cslib.Bioinformatics.HMM.PosteriorViterbi
