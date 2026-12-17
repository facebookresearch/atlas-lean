/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordValues

/-!
# When the expectation of an infinite-word value is infinite

A weighted automaton assigns each infinite word the infimum, over its runs, of the limit superior
of the run's average weights, or `⊤` when the word has no run. No run has to attain the infimum.
Under the law of the words that a finite Markov source emits, this file shows that the expectation
of that value is `⊤` exactly when the words with no run have positive probability: words that are
missing runs only on a null set do not make it infinite.

## Main results

* `WeightedNFA.measurableSet_nonempty_infiniteRun`: the words that have an infinite run form a
  measurable set.
* `limAvg_expectation_eq_top_iff`: the expectation of the infinite-word value is `⊤` exactly
  when the words with no run have positive probability.

## Implementation notes

A word has an infinite run exactly when it has runs of every finite length: the runs of length
`n` form a closed set of state sequences, these sets decrease, and the space of state sequences is
compact. Each finite-length condition depends on finitely many letters, so the words with an
infinite run form a measurable set. On its complement the value is `⊤`, so the positive part has
an infinite integral when that set has positive probability. Otherwise almost every word has a
run, its value is at most an upper bound `hi` of the weights, and the positive part has a finite
integral. The negative part always has a finite integral, since every value is at least a lower
bound `lo` of the weights.

`limAvg_expectation_eq_top_iff` keeps the namespace `Cslib.Automata.WordProbability` in which it
was stated, so its full name matches its page.

## References

* [J. Michaliszyn and J. Otop, *Non-deterministic weighted automata evaluated over Markov
  chains* (Section 2.1)][michaliszyn2020nondeterministic]: the probabilistic semantics of
  weighted automata.
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory Topology
open scoped ENNReal

variable {α Q S : Type*} [Fintype α] [Fintype Q] [Fintype S]

namespace WeightedNFA

variable (A : WeightedNFA α Q)

/-- Runs of length `n`: states `s 0, …, s n` from a start state following the first `n` letters. -/
private def HasRunPrefix (w : ℕ → α) (n : ℕ) : Prop :=
  ∃ s : ℕ → Q, s 0 ∈ A.start ∧ ∀ i < n, s (i + 1) ∈ A.step (s i) (w i)

/-- König's lemma for runs: a word has an infinite run exactly when it has runs of every finite
length. -/
private theorem nonempty_infiniteRun_iff (w : ℕ → α) :
    Nonempty (A.InfiniteRun w) ↔ ∀ n, A.HasRunPrefix w n := by
  constructor
  · rintro ⟨r⟩ n
    exact ⟨r.state, r.starts, fun i _ => r.follows i⟩
  · intro h
    let _ : TopologicalSpace Q := ⊥
    have : DiscreteTopology Q := ⟨rfl⟩
    let C : ℕ → Set (ℕ → Q) := fun n =>
      {s | s 0 ∈ A.start ∧ ∀ i < n, s (i + 1) ∈ A.step (s i) (w i)}
    have hclosed : ∀ n, IsClosed (C n) := by
      intro n
      change IsClosed ({s : ℕ → Q | s 0 ∈ A.start} ∩
        {s : ℕ → Q | ∀ i < n, s (i + 1) ∈ A.step (s i) (w i)})
      refine IsClosed.inter ?_ ?_
      · exact (isClosed_discrete A.start).preimage (continuous_apply (A := fun _ : ℕ => Q) 0)
      · have hset : {s : ℕ → Q | ∀ i < n, s (i + 1) ∈ A.step (s i) (w i)} =
            ⋂ i, ⋂ (_ : i < n), {s : ℕ → Q | s (i + 1) ∈ A.step (s i) (w i)} := by
          ext s
          simp
        rw [hset]
        refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
        exact (isClosed_discrete {p : Q × Q | p.2 ∈ A.step p.1 (w i)}).preimage
          ((continuous_apply (A := fun _ : ℕ => Q) i).prodMk
            (continuous_apply (A := fun _ : ℕ => Q) (i + 1)))
    have hmono : ∀ n, C (n + 1) ⊆ C n := fun n s hs =>
      ⟨hs.1, fun i hi => hs.2 i (Nat.lt_succ_of_lt hi)⟩
    obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hmono
      (fun n => h n) ((hclosed 0).isCompact) hclosed
    simp only [Set.mem_iInter] at hs
    exact ⟨⟨s, (hs 0).1, fun i => (hs (i + 1)).2 i (Nat.lt_succ_self i)⟩⟩

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Runs of length `n` depend on the first `n` letters only. -/
private theorem measurableSet_hasRunPrefix (n : ℕ) :
    MeasurableSet {w : ℕ → α | A.HasRunPrefix w n} := by
  classical
  have : {w : ℕ → α | A.HasRunPrefix w n} =
      ⋃ (s : Fin (n + 1) → Q) (_ : s 0 ∈ A.start), ⋂ i : Fin n,
        {w : ℕ → α | s i.succ ∈ A.step (s i.castSucc) (w i)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, HasRunPrefix]
    constructor
    · rintro ⟨s, h0, hs⟩
      exact ⟨fun j => s j, h0, fun i => by simpa using hs i i.isLt⟩
    · rintro ⟨s, h0, hs⟩
      refine ⟨fun j => if hj : j < n + 1 then s ⟨j, hj⟩ else s 0, by simpa using h0, fun i hi => ?_⟩
      simpa [hi, Nat.lt_succ_of_lt hi, Nat.succ_lt_succ hi] using hs ⟨i, hi⟩
  rw [this]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun i => ?_
  exact (measurable_pi_apply (X := fun _ : ℕ => α) (i : ℕ))
    (Set.to_countable {a : α | s i.succ ∈ A.step (s i.castSucc) a}).measurableSet

/-- **The words with an infinite run are measurable.** For a weighted automaton with finitely many
states over a finite alphabet with every set of letters measurable, the infinite words $w$ with
an infinite run, a sequence of states starting at a start state and following every letter of
$w$, form a measurable set for the product σ-algebra.

Source: introduced here, for the automata of [J. Michaliszyn and J. Otop, *Non-deterministic
weighted automata evaluated over Markov chains* (Section 2)][michaliszyn2020nondeterministic],
where words without runs have the value $\infty$. -/
theorem measurableSet_nonempty_infiniteRun :
    MeasurableSet {w : ℕ → α | Nonempty (A.InfiniteRun w)} := by
  have : {w : ℕ → α | Nonempty (A.InfiniteRun w)} = ⋂ n, {w | A.HasRunPrefix w n} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, A.nonempty_infiniteRun_iff]
  rw [this]
  exact MeasurableSet.iInter fun n => A.measurableSet_hasRunPrefix n

end WeightedNFA

section InfiniteWords
variable [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Remark 1: isolated missing runs do not force an infinite expectation; positive
probability of words with no run does. -/
theorem limAvg_expectation_eq_top_iff (A : WeightedNFA α Q) (M : MarkovSource α S) :
    signedMean M.wordLaw.completion A.limAvgValue = ⊤ ↔
      0 < M.wordLaw {w | ¬ Nonempty (A.InfiniteRun w)} := by
  obtain ⟨lo, hi, hb⟩ := A.exists_weight_bounds
  have hμ : M.wordLaw.completion Set.univ = 1 := by
    change M.wordLaw Set.univ = 1
    simp
  have hneg : (∫⁻ w, (-(A.limAvgValue w)).toENNReal ∂M.wordLaw.completion) < ⊤ := by
    calc (∫⁻ w, (-(A.limAvgValue w)).toENNReal ∂M.wordLaw.completion)
        ≤ ∫⁻ _, ((-(lo : ℝ) : ℝ) : EReal).toENNReal ∂M.wordLaw.completion :=
          lintegral_mono fun w => EReal.toENNReal_le_toENNReal <| by
            rw [EReal.coe_neg, EReal.neg_le_neg_iff]
            exact A.le_limAvgValue lo hi hb w
      _ = ENNReal.ofReal (-(lo : ℝ)) := by
          rw [lintegral_const, hμ, mul_one, EReal.real_coe_toENNReal]
      _ < ⊤ := ENNReal.ofReal_lt_top
  unfold signedMean
  constructor
  · intro h
    by_contra hpos
    have hN0 : M.wordLaw {w | ¬ Nonempty (A.InfiniteRun w)} = 0 :=
      le_antisymm (not_lt.mp hpos) zero_le
    have hae : ∀ᵐ w ∂M.wordLaw, Nonempty (A.InfiniteRun w) := by
      rw [ae_iff]
      exact hN0
    have hlt : (∫⁻ w, (A.limAvgValue w).toENNReal ∂M.wordLaw.completion) < ⊤ := by
      calc (∫⁻ w, (A.limAvgValue w).toENNReal ∂M.wordLaw.completion)
          ≤ ∫⁻ _, (((hi : ℝ)) : EReal).toENNReal ∂M.wordLaw.completion :=
            lintegral_mono_ae (hae.mono fun w ⟨r⟩ =>
              EReal.toENNReal_le_toENNReal (A.limAvgValue_le lo hi hb w r))
        _ = ENNReal.ofReal hi := by rw [lintegral_const, hμ, mul_one, EReal.real_coe_toENNReal]
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hle : ((∫⁻ w, (A.limAvgValue w).toENNReal ∂M.wordLaw.completion : ℝ≥0∞) : EReal) -
        ((∫⁻ w, (-(A.limAvgValue w)).toENNReal ∂M.wordLaw.completion : ℝ≥0∞) : EReal) ≤
        ((∫⁻ w, (A.limAvgValue w).toENNReal ∂M.wordLaw.completion : ℝ≥0∞) : EReal) := by
      rw [sub_eq_add_neg]
      exact add_le_of_nonpos_right
        ((EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg _)).trans_eq neg_zero)
    rw [h, top_le_iff, EReal.coe_ennreal_eq_top_iff] at hle
    exact hlt.ne hle
  · intro hpos
    have hNm : MeasurableSet {w : ℕ → α | ¬ Nonempty (A.InfiniteRun w)} :=
      A.measurableSet_nonempty_infiniteRun.compl
    let N : Set (NullMeasurableSpace (ℕ → α) M.wordLaw) := {w | ¬ Nonempty (A.InfiniteRun w)}
    have hN : MeasurableSet N := hNm.nullMeasurableSet
    have hμN : M.wordLaw.completion N = M.wordLaw {w | ¬ Nonempty (A.InfiniteRun w)} := rfl
    have htop : (∫⁻ w, (A.limAvgValue w).toENNReal ∂M.wordLaw.completion) = ⊤ := by
      refine eq_top_iff.mpr ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ w, N.indicator (fun _ => ⊤) w ∂M.wordLaw.completion := by
            rw [lintegral_indicator_const hN, hμN]
            exact (ENNReal.top_mul hpos.ne').symm
        _ ≤ _ := lintegral_mono fun w => by
            by_cases hw : w ∈ N
            · rw [Set.indicator_of_mem hw, (A.limAvgValue_eq_top_iff w).mpr hw, EReal.toENNReal_top]
            · rw [Set.indicator_of_notMem hw]
              exact zero_le
    rw [htop, EReal.coe_ennreal_top]
    exact EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hneg.ne)

end InfiniteWords

end Cslib.Automata.WordProbability
