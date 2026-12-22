/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Next-step probabilities on discrete-time Markov chains

We partition the next-state event by the value of the first successor. Each nonempty piece
is a one-step cylinder, so its mass is the corresponding transition probability.
-/

public section

namespace Cslib.Probabilistic.DTMC

open MeasureTheory

variable {S AP : Type*} [Countable S] (D : DTMC S AP)

/-- **Next-step probability.** In a countable chain with finitely many positive-probability
successors at every state, the probability from `s` that the state at time one lies in `A`
is the sum over those successors `t` of `P(s,t)` times the indicator of `A` at `t`.
This finite-sum formula is derived here from the cylinder law.

Source: [I. Tkachev and A. Abate, *Characterization and computation of infinite-horizon
specifications over Markov processes* (authors' copy, §2.1, p. 3, (2.1) and §2.2,
p. 4) (not read; unverified)][tkachev2014characterization].

Source: [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques
for probabilistic systems* (authors' copy, §2.2, Definition 3, pp. 3–4 and §6.1, Definition 13,
p. 26) (not read; unverified)][forejt2011automated]. -/
theorem pathMeasure_next (hfin : ∀ s, (D.transition s).support.Finite) (s : S) (A : Set S) :
    D.pathMeasure s {x | x.states 1 ∈ A} =
      ∑ t ∈ (hfin s).toFinset, D.transition s t * A.indicator 1 t := by
  classical
  let E (t : S) := {x : D.InfinitePath s | x.states 1 = t}
  let T := (hfin s).toFinset.filter (· ∈ A)
  have memT (t : S) : t ∈ T ↔ 0 < D.transition s t ∧ t ∈ A := by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, PMF.apply_pos_iff]
  have cover : {x : D.InfinitePath s | x.states 1 ∈ A} = ⋃ t ∈ T, E t := by
    ext x
    have h : 0 < D.transition s (x.states 1) := by simpa [x.starts] using x.step_pos 0
    simp [E, memT, h]
  have disj : Set.PairwiseDisjoint (↑T) E := by
    intro t _ u _ htu
    exact Set.disjoint_left.mpr fun _ ht hu ↦ htu (ht.symm.trans hu)
  have piece (t : S) (ht : t ∈ T) : MeasurableSet (E t) ∧ D.pathMeasure s (E t) =
      D.transition s t := by
    let p : D.FinitePath s 1 := ⟨![s, t], rfl, Fin.forall_fin_one.mpr ((memT t).mp ht).1⟩
    have he : E t = cylinder p := by
      ext x
      rw [mem_cylinder_iff, Fin.forall_fin_two]
      exact ⟨fun hx ↦ ⟨x.starts, hx⟩, fun hx ↦ hx.2⟩
    rw [he, pathMeasure_cylinder, p.probability_eq_of_transitions (fun _ ↦ D.transition s t)
      (Fin.forall_fin_one.mpr rfl), Fin.prod_univ_one]
    exact ⟨measurableSet_cylinder p, rfl⟩
  rw [cover, measure_biUnion_finset disj (fun t ht ↦ (piece t ht).1),
    Finset.sum_congr rfl (fun t ht ↦ (piece t ht).2), Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t ∈ A <;> simp [ht]

end Cslib.Probabilistic.DTMC
