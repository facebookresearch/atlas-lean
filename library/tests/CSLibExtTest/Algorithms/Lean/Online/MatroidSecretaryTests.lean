/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.MatroidSecretary
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Tactic.FinCases

/-!
# Matroid secretary regression examples

Two arrivals of weights 1 and 3 compete for one place, so accepting the first earns 2 in
expectation, whereas the offline optimum is 3. Other checks cover ties at zero versus positive
ties, one element per block, a shared neighbour in a transversal instance, and the empty ground.
-/

namespace Cslib.Algorithms.Lean.Online.MatroidSecretary

open CompetitiveFramework (Strategy)
open scoped BigOperators NNReal ENNReal

private def rankOne : Matroid (Fin 2) :=
  (Matroid.freeOn (Set.univ : Set Unit)).comap fun _ ↦ ()

private def two : Instance (Fin 2) where
  matroid := rankOne
  ground_eq := by simp [rankOne]
  weight e := if e = 0 then 1 else 3

private def forward : ArrivalOrder (Fin 2) := Equiv.refl _
private def reverse : ArrivalOrder (Fin 2) := Equiv.swap 0 1

private def first : Strategy (Fin 2 × ℝ≥0) Bool := fun xs ↦ xs.length == 1

private theorem rankOne_indep (I : Set (Fin 2)) : rankOne.Indep I ↔ I.Subsingleton := by
  simp [rankOne, Set.InjOn, Set.Subsingleton]

example : two.IsRankOne := ⟨⟨0⟩, rankOne_indep⟩

private theorem forward_arrivals : two.arrivals forward = [(0, 1), (1, 3)] := by
  change [(0, two.weight 0), (1, two.weight 1)] = _
  simp [two]

private theorem trace_singleton {Req Ans : Type*} (A : Strategy Req Ans) (r : Req) :
    CompetitiveFramework.run A [r] = [(r, A [r])] := by
  simpa only [List.nil_append, CompetitiveFramework.run_nil] using
    CompetitiveFramework.run_append_singleton A [] r

private theorem trace_pair {Req Ans : Type*} (A : Strategy Req Ans) (r s : Req) :
    CompetitiveFramework.run A [r, s] = [(r, A [r]), (s, A [r, s])] := by
  simpa only [List.cons_append, List.nil_append, trace_singleton] using
    CompetitiveFramework.run_append_singleton A [r] s

private theorem first_accepted (P : Instance (Fin 2)) (σ : ArrivalOrder (Fin 2)) :
    accepted first (P.arrivals σ) = {σ 0} := by
  simp [accepted, first, Instance.arrivals, List.ofFn_succ, trace_pair]

example : accepted first (two.arrivals forward) = {0} := first_accepted two forward

example : Feasible rankOne first := by
  refine ⟨two.ground_eq, ?_⟩
  intro P _ σ k
  rcases k with _ | _ | k
  · simp [accepted, CompetitiveFramework.run_nil, rankOne_indep]
  · simp [accepted, first, Instance.arrivals, List.ofFn_succ, trace_singleton, rankOne_indep]
  · rw [List.take_of_length_le (by simp [Instance.arrivals]), first_accepted]
    simp [rankOne_indep]

example : ¬ Feasible rankOne (fun _ ↦ true) := by
  intro h
  have hfull := h.2 two rfl forward 2
  have hboth := (rankOne_indep _).1 hfull
  have hkept : accepted (fun _ ↦ true) ((two.arrivals forward).take 2) = {0, 1} := by
    rw [forward_arrivals]
    change accepted (fun _ ↦ true) [(0, 1), (1, 3)] = _
    unfold accepted
    rw [trace_pair (Req := Fin 2 × ℝ≥0) (Ans := Bool) (fun _ ↦ true) (0, 1) (1, 3)]
    ext e
    simp
  rw [hkept] at hboth
  exact (by decide : (0 : Fin 2) ≠ 1) (hboth (by simp) (by simp))

example : two.opt = 3 := by
  classical
  unfold Instance.opt
  apply le_antisymm
  · apply Finset.sup_le
    intro I hI
    have hi := (rankOne_indep _).1 (Finset.mem_filter.1 hI).2
    obtain ⟨e, he⟩ := Finset.card_le_one_iff_subset_singleton.1
      (Finset.card_le_one_iff_subsingleton.2 hi)
    calc
      (∑ x ∈ I, two.weight x) ≤ ∑ x ∈ ({e} : Finset (Fin 2)), two.weight x :=
        Finset.sum_le_sum_of_subset he
      _ ≤ 3 := by simp [two]; split <;> norm_num
  · simpa [two] using
      (Finset.le_sup (f := fun I : Finset (Fin 2) ↦ ∑ x ∈ I, two.weight x)
        (b := {1}) (by simp [rankOne_indep]))

example : two.WellBehaved := by
  intro e f hef hw
  fin_cases e <;> fin_cases f <;> norm_num [two] at *

example : ({ two with weight := fun _ ↦ 0 }).WellBehaved := by
  intro _ _ _ _
  rfl

example : ¬ ({ two with weight := fun _ ↦ 1 }).WellBehaved := by
  intro h
  exact one_ne_zero (h (e := 0) (f := 1) (by decide) rfl)

private theorem forward_ne_reverse : forward ≠ reverse := by
  intro h
  have h0 := congrArg (fun σ : ArrivalOrder (Fin 2) ↦ σ 0) h
  change (0 : Fin 2) = 1 at h0
  exact (by decide : (0 : Fin 2) ≠ 1) h0

private theorem orders : (Finset.univ : Finset (ArrivalOrder (Fin 2))) = {forward, reverse} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_equiv forward]
  simp [forward_ne_reverse]

-- Independently compute both masses directly from the finite uniform law.
private theorem two_mass (σ : ArrivalOrder (Fin 2)) : arrivalLaw (Fin 2) σ = (2 : ℝ≥0∞)⁻¹ := by
  classical
  have hc : Fintype.card (ArrivalOrder (Fin 2)) = 2 := by
    rw [← Finset.card_univ, orders]
    simp [forward_ne_reverse]
  have hc' (F : Fintype (ArrivalOrder (Fin 2))) : @Fintype.card (ArrivalOrder (Fin 2)) F = 2 :=
    (congrArg (@Fintype.card (ArrivalOrder (Fin 2))) (Subsingleton.elim F _)).trans hc
  norm_num [arrivalLaw, PMF.uniformFintype_apply, hc']

example : arrivalLaw (Fin 2) forward = (2 : ℝ≥0∞)⁻¹ ∧
    arrivalLaw (Fin 2) reverse = (2 : ℝ≥0∞)⁻¹ := ⟨two_mass forward, two_mass reverse⟩

example : two.expectedWeight first = 2 := by
  classical
  let _ : MeasurableSpace (ArrivalOrder (Fin 2)) := ⊤
  have : MeasurableSingletonClass (ArrivalOrder (Fin 2)) := ⟨fun _ ↦ trivial⟩
  rw [Instance.expectedWeight, PMF.expect_eq_sum, orders,
    Finset.sum_insert (by simpa using forward_ne_reverse), Finset.sum_singleton]
  simp only [two_mass, first_accepted, Finset.sum_singleton]
  change (2 : ℝ≥0∞)⁻¹.toReal * (two.weight 0 : ℝ) +
    (2 : ℝ≥0∞)⁻¹.toReal * (two.weight 1 : ℝ) = 2
  norm_num [two, ENNReal.toReal_inv]

private def block (e : Fin 3) : Bool := e == 2

private def partition : Instance (Fin 3) where
  matroid := (Matroid.freeOn (Set.univ : Set Bool)).comap block
  ground_eq := by simp only [Matroid.comap_ground_eq, Matroid.freeOn_ground, Set.preimage_univ]
  weight := fun _ ↦ 0

example : partition.IsUnitCapacityPartition block := by
  intro I
  simp only [partition, Matroid.comap_indep_iff, Matroid.freeOn_indep_iff, Set.subset_univ, true_and]

example : partition.matroid.Indep ({0, 2} : Set (Fin 3)) ∧
    ¬ partition.matroid.Indep ({0, 1} : Set (Fin 3)) := by
  simp only [partition, Matroid.comap_indep_iff, Matroid.freeOn_indep_iff, Set.subset_univ,
    true_and, Set.InjOn, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

private def adj (_ : Fin 2) : List (Fin 1) := [0]

example : two.IsTransversal adj := by
  intro I
  rw [show two.matroid = rankOne from rfl, rankOne_indep]
  constructor
  · intro hI
    by_cases he : I = ∅
    · subst I
      exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp⟩
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 he
    have hsingle : I = {e} := Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun f hf ↦ hI hf he⟩
    subst I
    exact ⟨{(e, 0)}, ⟨by simp [adj], by simp_all, by simp_all⟩, by simp⟩
  · rintro ⟨m, hm, rfl⟩ _ ha _ hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    exact congrArg Prod.fst (hm.right p hp q hq (Subsingleton.elim _ _))

example : ¬ ∃ m : Finset (Fin 2 × Fin 1),
    Cslib.Algorithms.Lean.BipartiteMatching.IsMatching adj m ∧ m.image Prod.fst = Finset.univ := by
  rintro ⟨m, hm, hall⟩
  obtain ⟨p, hp, h0⟩ := Finset.mem_image.1 (hall ▸ Finset.mem_univ (0 : Fin 2))
  obtain ⟨q, hq, h1⟩ := Finset.mem_image.1 (hall ▸ Finset.mem_univ (1 : Fin 2))
  have hpq := hm.right p hp q hq (Subsingleton.elim _ _)
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans (hpq ▸ h1))

private def empty : Instance (Fin 0) where
  matroid := Matroid.emptyOn _
  ground_eq := (Set.eq_empty_of_isEmpty Set.univ).symm
  weight := Fin.elim0

private def emptyOrder : ArrivalOrder (Fin 0) := Equiv.refl _

example : empty.arrivals emptyOrder = [] := by simp [Instance.arrivals]

example : empty.opt = 0 := by
  classical
  apply le_antisymm _ zero_le
  apply Finset.sup_le
  intro I _
  simp [Finset.eq_empty_of_isEmpty I]

example : empty.expectedWeight (fun _ ↦ true) = 0 := by
  have noArrivals (σ : ArrivalOrder (Fin 0)) : empty.arrivals σ = [] := by
    simp [Instance.arrivals]
  have noAccepts : accepted (E := Fin 0) (fun _ ↦ true) [] = ∅ := by
    unfold accepted
    rw [CompetitiveFramework.run_nil (Req := Fin 0 × ℝ≥0) (Ans := Bool) (fun _ ↦ true)]
    simp
  simp [Instance.expectedWeight, noArrivals, noAccepts, PMF.expect_const]

-- Client of the public order-mass formula at the empty order.
example : arrivalLaw (Fin 0) emptyOrder = 1 := by
  simp [arrivalLaw_apply]

end Cslib.Algorithms.Lean.Online.MatroidSecretary
