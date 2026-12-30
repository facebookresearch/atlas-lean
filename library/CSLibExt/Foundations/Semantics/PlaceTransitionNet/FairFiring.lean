/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.LTS.Fairness
public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
import Cslib.Foundations.Data.OmegaSequence.InfOcc

/-!
# Fair firing sequences of Petri nets

An infinite firing sequence of a marked place/transition net is fair when every transition that is
enabled infinitely often along it also fires infinitely often. Fairness with respect to a family
$\mathcal F$ of sets of transitions asks this of the sets in $\mathcal F$ instead: if some member
of a set is enabled infinitely often, some member of it fires infinitely often. For each condition
the non-termination problem asks whether a net has an infinite firing sequence that satisfies it.

## Main definitions

* `Cslib.MarkedPlaceTransitionNet.IsInfiniteFiringSequence`: infinite firing sequences from the
  initial marking, with the markings they pass through.
* `Cslib.MarkedPlaceTransitionNet.IsFairFiringSequence`: fair firing sequences.
* `Cslib.MarkedPlaceTransitionNet.IsFairFiringSequenceFor`: firing sequences fair with respect to
  a family of sets of transitions.
* `Cslib.MarkedPlaceTransitionNet.fairNonterminationProblem` and
  `Cslib.MarkedPlaceTransitionNet.familyFairNonterminationProblem`: the two non-termination
  problems, each given by its set of positive instances.

## Implementation notes

An infinite firing sequence is an infinite execution (`LTS.OmegaExecution`) of the net's firing
relation `toLTS` that starts at the initial marking, and both fairness conditions are strong
fairness of that execution (`LTS.OmegaExecution.StronglyFair`), for the singleton of each
transition and for each set in the family. The transitions fired determine the markings
(`IsInfiniteFiringSequence.markings_unique`), so the two fairness predicates take the sequence of
transitions alone. `IsInfiniteFiringSequence.isFairFiringSequence_iff` and
`IsInfiniteFiringSequence.isFairFiringSequenceFor_iff` spell the conditions out with
`PlaceTransitionNet.Enabled` and infinite sets of positions.

The nets are weighted; ordinary nets (`PlaceTransitionNet.IsOrdinary`, every arc of weight one)
are a special case. The families are arbitrary sets of sets of transitions, all finite because the
set of transitions is.

## References

* R. R. Howell, L. E. Rosier and H.-C. Yen, *A taxonomy of fairness and temporal logic problems for
  Petri nets*, Theoretical Computer Science 82(2):341–372, 1991, §2, pp. 344–345, and §4,
  pp. 357–358 (not read; unverified): fairness and fairness with respect to a family.
* [J. Esparza and M. Nielsen, *Decidability issues for Petri nets: a survey* (§2, p. 2, and §3,
  “Non-termination”, p. 8)][esparza1994decidabilityv1] (not read; unverified): ordinary nets.
-/

@[expose] public section

namespace Cslib

open PlaceTransitionNet

-- Some transition of a set labels a firing out of a marking exactly when the marking enables it.
theorem PlaceTransitionNet.actionClassEnabled_toLTS_iff {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) (A : Set T) (M : Marking P) :
    N.toLTS.ActionClassEnabled A M ↔ ∃ t ∈ A, N.Enabled M t :=
  ⟨fun ⟨t, ht, _, h⟩ => ⟨t, ht, h.1⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, _, h, fun _ => rfl⟩⟩

namespace MarkedPlaceTransitionNet

variable {P T : Type*} [Fintype P] [Fintype T] (N : MarkedPlaceTransitionNet P T)

/-- **Infinite firing sequence.** Let $N$ be a marked place/transition net with finite sets $P$ of
places and $T$ of transitions, not both empty, input weights $w(p, t) \in \mathbb{N}$, output
weights $w(t, p) \in \mathbb{N}$, zero for a missing arc, and initial marking
$M_0 : P \to \mathbb{N}$. A marking $M$ enables a transition $t$ if $M(p) \ge w(p, t)$ for every
place $p$, and firing $t$ then gives the marking $M'$ with $M'(p) = M(p) - w(p, t) + w(t, p)$ for
every $p$. The transitions $t_0, t_1, \dots$ form an infinite firing sequence of $N$ along the
markings $M_0, M_1, \dots$ if the sequence of markings starts at the initial marking and, for every
$n$, the transition $t_n$ is enabled at $M_n$ and its firing gives $M_{n+1}$.

Source: R. R. Howell, L. E. Rosier and H.-C. Yen, *A taxonomy of fairness and temporal logic
problems for Petri nets*, Theoretical Computer Science 82(2):341–372, 1991, §2, pp. 344–345, and
§4, pp. 357–358 (not read; unverified); [J. Esparza and M. Nielsen, *Decidability issues for Petri
nets: a survey* (§2, p. 2, and §3, “Non-termination”, p. 8)][esparza1994decidabilityv1] (not read;
unverified), for ordinary nets, whose arcs all have weight one. -/
structure IsInfiniteFiringSequence (M : ωSequence (Marking P)) (σ : ωSequence T) : Prop where
  /-- The sequence of markings starts at the initial marking. -/
  start : M 0 = N.initial
  /-- Each transition fires at its marking and gives the next marking. -/
  execution : N.toLTS.OmegaExecution M σ

/-- **Fair firing sequence.** Let $N$ be a marked place/transition net with finite sets $P$ of
places and $T$ of transitions, not both empty, input weights $w(p, t) \in \mathbb{N}$, output
weights $w(t, p) \in \mathbb{N}$, zero for a missing arc, and initial marking
$M_0 : P \to \mathbb{N}$. A marking $M$ enables a transition $t$ if $M(p) \ge w(p, t)$ for every
place $p$, and firing $t$ then gives the marking $M'$ with $M'(p) = M(p) - w(p, t) + w(t, p)$ for
every $p$. In an infinite firing sequence $t_0, t_1, \dots$ from $M_0$, each $t_n$ is enabled at
$M_n$ and its firing gives $M_{n+1}$; the transitions determine the markings. A sequence
$t_0, t_1, \dots$ of transitions is a fair firing sequence of $N$ if it is such an infinite firing
sequence and, for each $t \in T$, if $t$ is enabled at $M_n$ for infinitely many indices $n$, then
$t_m = t$ for infinitely many indices $m$.

Source: R. R. Howell, L. E. Rosier and H.-C. Yen, *A taxonomy of fairness and temporal logic
problems for Petri nets*, Theoretical Computer Science 82(2):341–372, 1991, §2, pp. 344–345, and
§4, pp. 357–358 (not read; unverified); [J. Esparza and M. Nielsen, *Decidability issues for Petri
nets: a survey* (§2, p. 2, and §3, “Non-termination”, p. 8)][esparza1994decidabilityv1] (not read;
unverified), for ordinary nets, whose arcs all have weight one. -/
def IsFairFiringSequence (σ : ωSequence T) : Prop :=
  ∃ (M : ωSequence (Marking P)) (h : N.IsInfiniteFiringSequence M σ),
    ∀ t, h.execution.StronglyFair {t}

/-- **Fairness with respect to a family.** Let $N$ be a marked place/transition net with finite
sets $P$ of places and $T$ of transitions, not both empty, input weights $w(p, t) \in \mathbb{N}$,
output weights $w(t, p) \in \mathbb{N}$, zero for a missing arc, and initial marking
$M_0 : P \to \mathbb{N}$. A marking $M$ enables a transition $t$ if $M(p) \ge w(p, t)$ for every
place $p$, and firing $t$ then gives the marking $M'$ with $M'(p) = M(p) - w(p, t) + w(t, p)$ for
every $p$. In an infinite firing sequence $t_0, t_1, \dots$ from $M_0$, each $t_n$ is enabled at
$M_n$ and its firing gives $M_{n+1}$; the transitions determine the markings. Let $\mathcal F$ be a
family of subsets of $T$. A sequence $t_0, t_1, \dots$ of transitions is a firing sequence of $N$
that is fair with respect to $\mathcal F$ if it is such an infinite firing sequence and, for each
$A \in \mathcal F$, if $M_n$ enables some member of $A$ for infinitely many indices $n$, then
$t_m \in A$ for infinitely many indices $m$. Since $T$ is finite, this says that if some member of
$A$ is enabled at infinitely many positions, then some member of $A$, not necessarily the same one,
fires infinitely often.

Source: R. R. Howell, L. E. Rosier and H.-C. Yen, *A taxonomy of fairness and temporal logic
problems for Petri nets*, Theoretical Computer Science 82(2):341–372, 1991, §2, pp. 344–345, and
§4, pp. 357–358 (not read; unverified). -/
def IsFairFiringSequenceFor (F : Set (Set T)) (σ : ωSequence T) : Prop :=
  ∃ (M : ωSequence (Marking P)) (h : N.IsInfiniteFiringSequence M σ),
    ∀ A ∈ F, h.execution.StronglyFair A

variable {N} {M M' : ωSequence (Marking P)} {σ : ωSequence T}

-- The transitions fired determine the markings.
theorem IsInfiniteFiringSequence.markings_unique (h : N.IsInfiniteFiringSequence M σ)
    (h' : N.IsInfiniteFiringSequence M' σ) : M = M' := by
  refine DFunLike.ext _ _ fun n => ?_
  induction n with
  | zero => exact h.start.trans h'.start.symm
  | succ n ih => exact LTS.Deterministic.eq_of_tr (h.execution n) (ih ▸ h'.execution n)

-- Fairness with respect to a family, with enabling and infinite sets of positions written out.
-- The member that is enabled infinitely often need not be the one that fires infinitely often.
theorem IsInfiniteFiringSequence.isFairFiringSequenceFor_iff (h : N.IsInfiniteFiringSequence M σ)
    (F : Set (Set T)) : N.IsFairFiringSequenceFor F σ ↔
      ∀ A ∈ F, (∃ t ∈ A, {n | N.Enabled (M n) t}.Infinite) → ∃ u ∈ A, {m | σ m = u}.Infinite := by
  have key (A : Set T) : h.execution.StronglyFair A ↔
      ((∃ t ∈ A, {n | N.Enabled (M n) t}.Infinite) → ∃ u ∈ A, {m | σ m = u}.Infinite) := by
    simp only [← Nat.frequently_atTop_iff_infinite, ← ωSequence.frequently_in_finite_type,
      ← A.toFinite.frequently_exists (p := fun t n => N.Enabled (M n) t)]
    simp only [Filter.frequently_atTop, LTS.OmegaExecution.StronglyFair,
      actionClassEnabled_toLTS_iff, ge_iff_le]
  constructor
  · rintro ⟨M', h', hfair⟩ A hA
    obtain rfl := h.markings_unique h'
    exact (key A).mp (hfair A hA)
  · exact fun hfair => ⟨M, h, fun A hA => (key A).mpr (hfair A hA)⟩

-- Fairness is fairness with respect to the family of all singletons.
theorem isFairFiringSequenceFor_range_singleton :
    N.IsFairFiringSequenceFor (Set.range singleton) σ ↔ N.IsFairFiringSequence σ := by
  simp only [IsFairFiringSequenceFor, IsFairFiringSequence, Set.forall_mem_range]

-- Fairness, with enabling and infinite sets of positions written out.
theorem IsInfiniteFiringSequence.isFairFiringSequence_iff (h : N.IsInfiniteFiringSequence M σ) :
    N.IsFairFiringSequence σ ↔
      ∀ t, {n | N.Enabled (M n) t}.Infinite → {m | σ m = t}.Infinite := by
  rw [← isFairFiringSequenceFor_range_singleton, h.isFairFiringSequenceFor_iff]
  simp

variable (P T)

/-- **Fair non-termination problem.** The input is a marked place/transition net $N$ with finite
sets $P$ of places and $T$ of transitions, not both empty, input weights $w(p, t) \in \mathbb{N}$,
output weights $w(t, p) \in \mathbb{N}$, zero for a missing arc, and initial marking
$M_0 : P \to \mathbb{N}$. A marking $M$ enables a transition $t$ if $M(p) \ge w(p, t)$ for every
place $p$, and firing $t$ then gives the marking $M'$ with $M'(p) = M(p) - w(p, t) + w(t, p)$ for
every $p$. The problem asks whether $N$ admits a fair infinite firing sequence: transitions
$t_0, t_1, \dots$ and markings $M_1, M_2, \dots$ such that every $t_n$ is enabled at $M_n$ and its
firing gives $M_{n+1}$, and such that each $t \in T$ that is enabled at $M_n$ for infinitely many
indices $n$ equals $t_m$ for infinitely many indices $m$. The problem is given, for each $P$ and
$T$, by its set of positive instances.

Source: R. R. Howell, L. E. Rosier and H.-C. Yen, *A taxonomy of fairness and temporal logic
problems for Petri nets*, Theoretical Computer Science 82(2):341–372, 1991, §2, pp. 344–345, and
§4, pp. 357–358 (not read; unverified); [J. Esparza and M. Nielsen, *Decidability issues for Petri
nets: a survey* (§2, p. 2, and §3, “Non-termination”, p. 8)][esparza1994decidabilityv1] (not read;
unverified), for ordinary nets, whose arcs all have weight one. -/
def fairNonterminationProblem : Set (MarkedPlaceTransitionNet P T) :=
  {N | ∃ σ, N.IsFairFiringSequence σ}

/-- **Non-termination problem for fairness with respect to a family.** The input is a marked
place/transition net $N$ with finite sets $P$ of places and $T$ of transitions, not both empty,
input weights $w(p, t) \in \mathbb{N}$, output weights $w(t, p) \in \mathbb{N}$, zero for a missing
arc, and initial marking $M_0 : P \to \mathbb{N}$, together with a family $\mathcal F$ of subsets
of $T$. A marking $M$ enables a transition $t$ if $M(p) \ge w(p, t)$ for every place $p$, and
firing $t$ then gives the marking $M'$ with $M'(p) = M(p) - w(p, t) + w(t, p)$ for every $p$. The
problem asks whether $N$ admits an infinite firing sequence that is fair with respect to
$\mathcal F$: transitions $t_0, t_1, \dots$ and markings $M_1, M_2, \dots$ such that every $t_n$ is
enabled at $M_n$ and its firing gives $M_{n+1}$, and such that for each $A \in \mathcal F$, if
$M_n$ enables some member of $A$ for infinitely many indices $n$, then $t_m \in A$ for infinitely
many indices $m$. The problem is given, for each $P$ and $T$, by its set of positive instances.

Source: R. R. Howell, L. E. Rosier and H.-C. Yen, *A taxonomy of fairness and temporal logic
problems for Petri nets*, Theoretical Computer Science 82(2):341–372, 1991, §2, pp. 344–345, and
§4, pp. 357–358 (not read; unverified). -/
def familyFairNonterminationProblem : Set (MarkedPlaceTransitionNet P T × Set (Set T)) :=
  {x | ∃ σ, x.1.IsFairFiringSequenceFor x.2 σ}

end MarkedPlaceTransitionNet

end Cslib
