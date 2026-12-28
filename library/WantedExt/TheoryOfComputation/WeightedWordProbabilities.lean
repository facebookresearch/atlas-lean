/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Probability.WordValues
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Weighted word values under Markov sources

Michaliszyn and Otop, *Non-deterministic weighted automata evaluated over Markov chains*,
JCSS 108 (2020), 118–136; corrected version arXiv:1908.04625v2, §2.1 and Theorem 6.
The two transcendence assertions concern different objects: a CDF height for finite
words, but a **location** of mass one for infinite words.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory
open scoped ENNReal

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

section FiniteWords
variable [MeasurableSpace (List α)]

/-- Positive reachability of a stop from every live state of a finite chain implies
almost sure termination: the first-hit masses sum to one. -/
theorem_wanted stopping_probability (M : StoppingSource α S) : IsProbabilityMeasure M.wordLaw

/-- Such a stopping time has a finite mean, even without a positive one-step chance
of stopping from the initial state. -/
theorem_wanted expectedLength_lt_top (M : StoppingSource α S) : M.expectedLength < ⊤

/-- Under a terminating source the negative part of the finite-word value has finite expectation:
$\int \max(-\mathrm{sumValue}(w), 0)\,d\mu(w) < \infty$ for the word law $\mu$. -/
theorem_wanted sum_negativePart_lt_top (A : WeightedNFA α Q) (M : StoppingSource α S) :
    (∫⁻ w, (-(A.sumValue w)).toENNReal ∂M.wordLaw) < ⊤

/-- Let $A$ be a nondeterministic finite automaton over a finite alphabet with a rational weight on
each transition. The value of a word is the least sum of weights along an accepting run, or
$+\infty$ if $A$ rejects the word. Let a Markov source with finitely many states emit letters until
it stops, where a stop can be reached with positive probability from each of its states. The
σ-algebra on the words is assumed to contain every one-word set. Then the value of the emitted word
has expectation $+\infty$ if and only if $A$ rejects some word that is emitted with positive
probability (Michaliszyn and Otop, arXiv:1908.04625v2, Remark 1). -/
theorem_wanted sum_expectation_eq_top_iff [MeasurableSingletonClass (List α)]
    (A : WeightedNFA α Q) (M : StoppingSource α S) :
    signedMean M.wordLaw A.sumValue = ⊤ ↔
      ∃ w, 0 < M.wordMass w ∧ w ∉ A.toNFA.accepts

/-- Let $A$ be a nondeterministic finite automaton over a finite alphabet with a rational weight on
each transition. The value of a word is the least sum of weights along an accepting run, or
$+\infty$ if $A$ rejects the word. Let a Markov source with finitely many states emit letters until
it stops, where a stop can be reached with positive probability from each of its states. The
σ-algebra on the words is assumed to contain every one-word set. Suppose that all weights lie
between the rational numbers $a$ and $b$, and that $A$ accepts every word that is emitted with
positive probability. Then the expectation of the value of the emitted word lies between $aE$ and
$bE$, where $E$ is its expected length (Michaliszyn and Otop, arXiv:1908.04625v2, Remark 1). Taking
the minimum and maximum of the weights as $a$ and $b$ gives the extreme-weight version if there is
at least one transition. -/
theorem_wanted sum_expectation_mem_Icc [MeasurableSingletonClass (List α)]
    (A : WeightedNFA α Q) (M : StoppingSource α S)
    (lo hi : ℚ) (bounds : ∀ s a t (h : t ∈ A.step s a), A.weight s a t h ∈ Set.Icc lo hi)
    (accepts : ∀ w, 0 < M.wordMass w → w ∈ A.toNFA.accepts) :
    signedMean M.wordLaw A.sumValue ∈
      Set.Icc ((M.expectedLength.toReal * (lo : ℝ) : ℝ) : EReal)
        ((M.expectedLength.toReal * (hi : ℝ) : ℝ) : EReal)

end FiniteWords

section InfiniteWords
variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Remark 2: the infimum over runs is measurable for the completion of the word law. -/
theorem_wanted nullMeasurable_limAvgValue (A : WeightedNFA α Q) (M : MarkovSource α S) :
    NullMeasurable A.limAvgValue M.wordLaw

/-- Remark 1: isolated missing runs do not force an infinite expectation; positive
probability of words with no run does. -/
theorem_wanted limAvg_expectation_eq_top_iff (A : WeightedNFA α Q) (M : MarkovSource α S) :
    signedMean M.wordLaw.completion A.limAvgValue = ⊤ ↔
      0 < M.wordLaw {w | ¬ Nonempty (A.InfiniteRun w)}

end InfiniteWords

section Transcendence

local instance (n : ℕ) : MeasurableSpace (List (Fin n)) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (List (Fin n)) := ⟨fun _ => trivial⟩

/-- Theorem 6(1). For uniform letter-or-stop draws there is an integer-weight
sum automaton with a transcendental CDF height at a rational threshold, and there is an
integer-weight sum automaton with a finite transcendental expectation. -/
theorem_wanted exists_transcendental_sum :
    (∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ (r : ℚ) (d : ℝ), Transcendental ℚ d ∧
        wordCDF (StoppingSource.uniform (Fin (k + 1))).wordLaw A.sumValue r = ENNReal.ofReal d ∧
        0 ≤ d) ∧
    (∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ e : ℝ, Transcendental ℚ e ∧
        signedMean (StoppingSource.uniform (Fin (k + 1))).wordLaw A.sumValue = e)

/-- Theorem 6(2). Under iid uniform letters, almost every word has the *same*
transcendental value, which is also the expectation. The mass at that value is one. -/
theorem_wanted exists_transcendental_limAvg :
    ∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ c : ℝ, Transcendental ℚ c ∧
        (∀ᵐ w ∂uniformLetters (Fin (k + 1)), A.limAvgValue w = c) ∧
        signedMean (uniformLetters (Fin (k + 1))).completion A.limAvgValue = c

end Transcendence

end Cslib.Automata.WordProbability
