/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.SequenceForm
public import MathlibExt.GameTheory.ExtensiveFormGame.Kuhn
import Mathlib.Tactic

/-!
# Realization plans of mixed strategies

Fix a player $i$ of a finite extensive-form game. A sequence of $i$ is the list of the information
sets of $i$ met on the path to a node, each with the action chosen there. The realization plan of a
mixed strategy $\mu$ of $i$ gives each sequence $s$ the probability
$\mu(\{\text{pure plans agreeing with every move of } s\})$. The sequences, the sequence-form
constraints ($x(\emptyset) = 1$, $x \ge 0$, and at each information set $h$ with own past $p$, the
sum of $x(p\,(h, a))$ over the actions $a$ equals $x(p)$) and the realization plan of a behavior
strategy are those of the sequence form of a single player; they are defined for every player, and
perfect recall is used only in the last two theorems.

* `mixedSequenceVector`: the realization plan of a mixed strategy, on the sequences of $i$.
* `isSequenceFlow_mixedSequenceVector`: with finite action sets, the realization plan of every
  mixed strategy satisfies the sequence-form constraints, without perfect recall.
* `mixedSequenceVector_behaviorToMixed`: if $i$ has perfect recall and finitely many information
  sets and every action set is finite and nonempty, the realization plan of the product mixture
  of a behavior strategy $\beta$ (the action at each information set drawn independently from
  $\beta$) is the realization plan of $\beta$.
* `mixedSequenceVector_eq_sequenceVector_mixedToBehavior`: if $i$ has perfect recall and every
  action set is finite and nonempty, the realization plan of a mixed strategy $\mu$ is the
  realization plan of the behavior strategy of conditional probabilities of $\mu$, whatever law
  is used at information sets reached with probability $0$.

**Reading.** The constraints hold for mixed strategies in every game, because the pure plans
agreeing with $p$ split according to their action at $h$. Without perfect recall the realization
plans of a behavior strategy and of its product mixture can differ (test): a pure plan chooses one
action at an information set met twice.

## References

* B. von Stengel, *Efficient computation of behavior strategies*, Games and Economic Behavior 14
  (1996).
* B. von Stengel, *Equilibrium computation for two-player games in strategic and extensive form*,
  in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press (2007).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ExtensiveFormGame

open Finset

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w} [DecidableEq ι]

-- The own past at the child of a decision occurrence of `i` extends its own past by the move.
private theorem exists_ownPast_eq_append {t : ExtensiveFormGame ι I A} {i : ι} {h : I i}
    {p : List (OwnMove A i)} (ho : OccursAfter i h t p) (a : A i h) :
    ∃ o, t.ownPast i o = p ++ [⟨h, a⟩] := by
  induction ho with
  | @here next =>
    refine ⟨(some ⟨a, (next a).root⟩ : Option (Σ a, (next a).Occurrence)), ?_⟩
    change ownMove i i h a ++ (next a).ownPast i (next a).root = _
    have hroot : ∀ x : ExtensiveFormGame ι I A, x.ownPast i x.root = [] := fun x => by
      cases x <;> rfl
    rw [hroot, ownMove_self]
    rfl
  | @chance _ _ next b _ _ ih =>
    obtain ⟨o, he⟩ := ih
    exact ⟨(some ⟨b, o⟩ : Option (Σ b, (next b).Occurrence)), he⟩
  | @decision j h' next b _ _ ih =>
    obtain ⟨o, he⟩ := ih
    refine ⟨(some ⟨b, o⟩ : Option (Σ b, (next b).Occurrence)), ?_⟩
    change ownMove i j h' b ++ (next b).ownPast i o = _
    rw [he, List.append_assoc]

-- With nonempty action sets, every own past is the beginning of the trace of a terminal history.
private theorem exists_trace_eq_ownPast_append [∀ j h, Nonempty (A j h)] (i : ι) :
    ∀ (t : ExtensiveFormGame ι I A) (o : t.Occurrence),
      ∃ (l : t.Leaf) (q : List (OwnMove A i)), t.trace i l = t.ownPast i o ++ q
  | .terminal _, _ => ⟨PUnit.unit, [], rfl⟩
  | .chance law next, none => by
    obtain ⟨l⟩ := nonempty_leaf (chance law next)
    exact ⟨l, _, rfl⟩
  | .chance _ next, some ⟨a, o⟩ => by
    obtain ⟨l, q, he⟩ := exists_trace_eq_ownPast_append i (next a) o
    exact ⟨⟨a, l⟩, q, he⟩
  | .decision j h next, none => by
    obtain ⟨l⟩ := nonempty_leaf (decision j h next)
    exact ⟨l, _, rfl⟩
  | .decision _ _ next, some ⟨a, o⟩ => by
    obtain ⟨l, q, he⟩ := exists_trace_eq_ownPast_append i (next a) o
    exact ⟨⟨a, l⟩, q, by simp only [trace_decision, ownPast, he, List.append_assoc]⟩

variable [∀ j h, Fintype (A j h)] (t : ExtensiveFormGame ι I A) (i : ι)

/-- **Realization plan of a mixed strategy.** For a player $i$ and a mixed strategy $\mu$ of $i$,
the realization plan gives each sequence $s$ of $i$ the probability that a pure plan drawn from
$\mu$ agrees with every move of $s$.

Source: in substance B. von Stengel, *Efficient computation of behavior strategies*, Games and
Economic Behavior 14 (1996). -/
noncomputable def mixedSequenceVector (μ : MixedStrategy A i) (s : t.sequenceSet i) : ℝ :=
  (seqMass μ s.val).toReal

-- Membership in the sequence set: the own past of some occurrence.
private theorem mem_sequenceSet_iff {s : List (OwnMove A i)} :
    s ∈ t.sequenceSet i ↔ ∃ o, t.ownPast i o = s := by
  unfold sequenceSet
  simp

/-- **In a finite extensive-form game with finite action sets, the realization plan of every mixed
strategy of a player satisfies the sequence-form constraints, without perfect recall.** The empty
sequence has weight $1$, every weight is nonnegative, and at each information set $h$ of the player
occurring after the own past $p$, the weights of the sequences $p\,(h, a)$ add up to the weight of
$p$.

Source: in substance B. von Stengel, *Efficient computation of behavior strategies*, Games and
Economic Behavior 14 (1996), for games with perfect recall; written here without perfect recall, and
the proof is derived here. -/
theorem isSequenceFlow_mixedSequenceVector (μ : MixedStrategy A i) :
    t.IsSequenceFlow i (t.mixedSequenceVector i μ) := by
  -- the weight of an occurring sequence is its realization probability
  have hw : ∀ s, s ∈ t.sequenceSet i →
      t.sequenceWeight i (t.mixedSequenceVector i μ) s = (seqMass μ s).toReal := fun s hs => by
    simp [sequenceWeight, hs, mixedSequenceVector]
  refine ⟨?_, fun _ => ENNReal.toReal_nonneg, fun h p ho => ?_⟩
  · rw [hw [] ((mem_sequenceSet_iff t i).2 ⟨t.root, by cases t <;> rfl⟩), seqMass_nil,
      ENNReal.toReal_one]
  · obtain ⟨o, -, hp⟩ := exists_occurrence_of_occursAfter ho
    rw [hw p ((mem_sequenceSet_iff t i).2 ⟨o, hp⟩)]
    rw [Finset.sum_congr rfl fun a _ => hw _ ((mem_sequenceSet_iff t i).2
      (exists_ownPast_eq_append ho a))]
    rw [← ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top
      (seqMass_le_one μ _)]
    congr 1
    simp only [seqMass, PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum fun a _ => CompleteLattice.summable]
    refine tsum_congr fun s => ?_
    by_cases hs : Consistent s p
    · rw [Set.indicator_of_mem (show s ∈ {s | Consistent s p} from hs),
        Finset.sum_eq_single (s h)]
      · rw [Set.indicator_of_mem]
        simp [consistent_append, hs]
      · intro a _ ha
        rw [Set.indicator_of_notMem]
        simp [consistent_append, Ne.symm ha]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [Set.indicator_of_notMem (show s ∉ {s | Consistent s p} from hs)]
      refine Finset.sum_eq_zero fun a _ => Set.indicator_of_notMem ?_ _
      simp [consistent_append, hs]

variable [∀ j h, Nonempty (A j h)]

/-- **In a finite extensive-form game with finite nonempty action sets, if player $i$ has perfect
recall and finitely many information sets, the realization plan of the product mixture of a
behavior strategy $\beta$ is the realization plan of $\beta$.** The product mixture draws the
action at every information set of $i$ independently from $\beta$; every sequence $s$ of $i$ gets
the product of the probabilities that $\beta$ gives the moves of $s$.

Source: in substance B. von Stengel, *Efficient computation of behavior strategies*, Games and
Economic Behavior 14 (1996); the proof is derived here. -/
theorem mixedSequenceVector_behaviorToMixed [Fintype (I i)] (hr : t.PerfectRecall i)
    (β : BehaviorStrategy A i) :
    t.mixedSequenceVector i (behaviorToMixed β) = t.sequenceVector i β := by
  funext ⟨s, hs⟩
  obtain ⟨o, rfl⟩ := (mem_sequenceSet_iff t i).1 hs
  obtain ⟨l, q, hl⟩ := exists_trace_eq_ownPast_append i t o
  have hnd := hr.nodup_trace l
  rw [hl, List.map_append] at hnd
  exact congrArg ENNReal.toReal (seqMass_behaviorToMixed β (List.nodup_append.1 hnd).1)

/-- **In a finite extensive-form game with finite nonempty action sets, if player $i$ has perfect
recall, the realization plan of a mixed strategy $\mu$ is the realization plan of the behavior
strategy of conditional probabilities of $\mu$.** At an information set $h$ the behavior strategy
chooses with the law of the action of a pure plan drawn from $\mu$ given that it agrees with the own
past leading to $h$, and with any law $\nu(h)$ when that own past has probability $0$.

Source: in substance B. von Stengel, *Efficient computation of behavior strategies*, Games and
Economic Behavior 14 (1996); the proof is derived here. -/
theorem mixedSequenceVector_eq_sequenceVector_mixedToBehavior (hr : t.PerfectRecall i)
    (μ : MixedStrategy A i) (ν : BehaviorStrategy A i) :
    t.mixedSequenceVector i μ = t.sequenceVector i (t.mixedToBehavior i μ ν) := by
  funext ⟨s, hs⟩
  obtain ⟨o, rfl⟩ := (mem_sequenceSet_iff t i).1 hs
  obtain ⟨l, q, hl⟩ := exists_trace_eq_ownPast_append i t o
  refine congrArg ENNReal.toReal (ownReach_mixedToBehavior t μ ν fun p h a q' he => ?_).symm
  exact hr.ownPrefix_eq (l := l) (q := q' ++ q) (a := a)
    (by rw [hl, show t.ownPast i o = p ++ ⟨h, a⟩ :: q' from he]; simp)

end MathlibExt.GameTheory.ExtensiveFormGame
