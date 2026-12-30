/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.SchedulerAutomata.Collapse
public import CSLibExt.Computability.Distributed.SchedulerAutomata.StarMachine
import Mathlib.Tactic

/-!
# The seven classes of distributed automata

Distributed automata fall into seven classes of pairwise different powers. The collapse is
`Cslib.DistributedAutomataSchedulers.exists_samePower`. Four graph languages separate the seven
classes:

| language | in | not in |
| --- | --- | --- |
| stars with an even number of leaves | `DaF`, `DAF` | `daf`, `Daf`, `dAf`, `DAf`, `dAF` |
| some vertex has a given label | `dAf`, `DAf`, `dAF`, `DAF` | `daf`, `Daf`, `DaF` |
| some vertex has two neighbors | `Daf`, `DAf` | `daf`, `dAf` |
| not a complete graph | `dAF` | `dAf`, `DAf` |

## Main results

* `distAuto_seven_classes`: the collapse to seven classes, and their separation.

## Implementation notes

The proof was written from the definitions alone, without consulting the papers cited below.
-/

@[expose] public section

namespace Cslib.DistributedAutomataSchedulers

open Cslib.DistributedAutomataSchedulersWanted

variable {Λ : Type}

private theorem classPower_halting_subset_stable (d : Detection) (s : SelectionMode)
    (f : FairnessMode) :
    classPower (Λ := Λ) ⟨d, AcceptanceMode.halting, s, f⟩ ⊆
      classPower ⟨d, AcceptanceMode.stable, s, f⟩ := by
  intro L
  rw [mem_classPower_iff, mem_classPower_iff]
  rintro ⟨M, hd, -, hM⟩
  exact ⟨M, hd, trivial, hM⟩

end Cslib.DistributedAutomataSchedulers

namespace Cslib.DistributedAutomataSchedulersWanted

open Cslib.DistributedAutomataSchedulers

/-- **Distributed automata with schedulers collapse into seven classes of distinct expressive
power.**

A distributed machine over a labeling alphabet `Λ` with counting bound `β ≥ 1` is a tuple
`M = (Q, δ₀, δ, Y, N)` with finite states `Q`, initialization `δ₀ : Λ → Q`, transition `δ` from a
state and a neighborhood count `Q → {0, …, β}`, and disjoint accepting/rejecting states `Y, N`.
On a nonempty finite connected undirected unweighted labeled graph, each vertex starts in `δ₀` of
its label; a configuration maps vertices to states, and each step a selection of vertices moves to
`δ` of its state and neighborhood count (neighbors per state, capped at `β`). A schedule selects
every vertex infinitely often; a run accepts (rejects) when all agents are eventually always in `Y`
(in `N`). A scheduler gives permitted selections and permitted schedules per graph; a distributed
automaton is a machine with a scheduler where on every graph all permitted runs agree. Four
parameters give classes `xysz`: detection `d` (`β = 1`) or `D` (`β > 1`); acceptance `a` (halting:
`Y, N` absorbing) or `A` (stable consensus); selection synchronous (all vertices), liberal `s`
(any set) or exclusive `S` (one vertex); fairness weak `f` (every schedule with permitted
selections) or strong `F` (exactly the strongly fair schedules). Three letters `xyz` mean liberal
selection. This is the Esparza-Reiter framework on undirected graphs with adversarial scheduling,
distinct from the synchronous Kuusisto-Reiter model on directed graphs. Vertices, states and
labels are formalized in `Type`, which suffices for the finite structures involved. Labeling
alphabets are finite, as in the source. Expressive power is compared as the family of decidable
graph languages across finite alphabets: every parameter combination has the same power as one of
the seven liberal-selection classes `daf`, `Daf`, `dAf`, `DAf`, `DaF`, `dAF`, `DAF`, uniformly in
the alphabet (a single representative class for all finite alphabets), while any two distinct
representatives are separated by some finite alphabet on which their powers differ. Pairwise
distinctness cannot hold alphabet by alphabet: over the empty alphabet there are no labeled graphs
(graphs are nonempty), so every class has the same trivial power there.

Sources: F. T. Principato, J. Esparza and P. Czerner, "Undecidability of the emptiness problem for
weak models of distributed computing", Theoretical Computer Science 1067 (2026), article 115757,
doi:10.1016/j.tcs.2026.115757, read in arXiv:2504.07339v1 (2025), Section 2 and the hierarchy
diagram; the seven-class collapse is due to J. Esparza and F. Reiter, "A classification of weak
asynchronous models of distributed computing", CONCUR 2020, doi:10.4230/LIPIcs.CONCUR.2020.10,
Theorems 4, 5, 6, 7 and 11 with Figure 4 for the collapse and Section 6 for the separations. -/
theorem distAuto_seven_classes :
    (∀ P : ParamQuad, ∃ Q ∈ sevenClassSet, SamePower P Q) ∧
      ∀ Q1 Q2 : ParamQuad, Q1 ∈ sevenClassSet → Q2 ∈ sevenClassSet → Q1 ≠ Q2 →
        ∃ Λ : Type, Finite Λ ∧ classPower (Λ := Λ) Q1 ≠ classPower (Λ := Λ) Q2 := by
  refine ⟨exists_samePower, ?_⟩
  -- even stars separate `DaF` and `DAF` from the other classes
  have a₁ := evenStars_mem
  have a₂ := classPower_halting_subset_stable _ _ _ a₁
  have a₃ := evenStars_notMem_weak Detection.existence
  have a₄ := evenStars_notMem_weak Detection.counting
  have a₅ := fun h => a₃ (classPower_halting_subset_stable _ _ _ h)
  have a₆ := fun h => a₄ (classPower_halting_subset_stable _ _ _ h)
  have a₇ := evenStars_notMem_existence
  -- a given label separates stable consensus from halting acceptance
  have b₁ := someLabel_mem Detection.existence
  have b₂ := someLabel_mem Detection.counting
  have b₃ := classPower_weak_subset_strong _ _ _ b₁
  have b₄ := classPower_weak_subset_strong _ _ _ b₂
  have b₅ := someLabel_notMem Detection.existence
  have b₆ := someLabel_notMem Detection.counting
  have b₇ := fun h => b₅ (classPower_weak_subset_strong _ _ _ h)
  have b₈ := fun h => b₆ (classPower_weak_subset_strong _ _ _ h)
  -- a vertex with two neighbors separates counting from existence detection under weak fairness
  have c₁ := twoNeighbors_mem
  have c₂ := classPower_halting_subset_stable _ _ _ c₁
  have c₃ := twoNeighbors_notMem
  have c₄ := fun h => c₃ (classPower_halting_subset_stable _ _ _ h)
  -- graphs that are not complete separate strong from weak fairness
  have d₁ := notComplete_mem
  have d₂ := notComplete_notMem Detection.existence
  have d₃ := notComplete_notMem Detection.counting
  rintro _ _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl | rfl | rfl | rfl) hne
  all_goals first
    | exact absurd rfl hne
    | exact ⟨Bool, inferInstance, ne_of_mem_of_not_mem' (a := evenStars) ‹_› ‹_›⟩
    | exact ⟨Bool, inferInstance, (ne_of_mem_of_not_mem' (a := evenStars) ‹_› ‹_›).symm⟩
    | exact ⟨Bool, inferInstance, ne_of_mem_of_not_mem' (a := someLabel) ‹_› ‹_›⟩
    | exact ⟨Bool, inferInstance, (ne_of_mem_of_not_mem' (a := someLabel) ‹_› ‹_›).symm⟩
    | exact ⟨Unit, inferInstance, ne_of_mem_of_not_mem' (a := twoNeighbors) ‹_› ‹_›⟩
    | exact ⟨Unit, inferInstance, (ne_of_mem_of_not_mem' (a := twoNeighbors) ‹_› ‹_›).symm⟩
    | exact ⟨Unit, inferInstance, ne_of_mem_of_not_mem' (a := notComplete) ‹_› ‹_›⟩
    | exact ⟨Unit, inferInstance, (ne_of_mem_of_not_mem' (a := notComplete) ‹_› ‹_›).symm⟩

end Cslib.DistributedAutomataSchedulersWanted
