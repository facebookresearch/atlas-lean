/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SpeciesReactionGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Tests for the species-reaction graph criterion
-/

namespace WantedExt.Biology.Biophysics.SpeciesReactionGraphWanted

open SRNetwork

/-- A reversible reaction that preserves one species and consumes the other. -/
private def catalyst : SRNetwork (Fin 2) Unit where
  lhs _ _ := 1
  rhs _ s := if s = 0 then 1 else 0
  reversible _ := true
  lhs_ne_rhs _ h := by
    have he := congrFun h (1 : Fin 2)
    change 1 = (if (1 : Fin 2) = 0 then 1 else 0) at he
    norm_num at he

private lemma catalyst_cycle_length {k : ℕ} (C : catalyst.Cycle k) : k = 0 := by
  have h := Fintype.card_le_of_injective C.rx C.rx_injective
  simp only [Fintype.card_fin, Fintype.card_unit] at h
  omega

private lemma catalyst_sides (C : catalyst.Cycle 0) : C.inSide 0 ≠ C.outSide 0 := by
  intro h
  apply C.edges_ne 0
  rw [show (0 : Fin 1) + 1 = 0 by decide, h]

private lemma catalyst_species (C : catalyst.Cycle 0) : C.sp 0 = 0 := by
  have ht : C.inSide 0 = true ∨ C.outSide 0 = true := by
    cases hi : C.inSide 0 <;> cases ho : C.outSide 0
    · exact (catalyst_sides C (hi.trans ho.symm)).elim
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  by_contra hs
  rcases ht with hi | ho
  · have he := C.in_edge 0
    simp [catalyst, complexOn, hi, hs] at he
  · have he := C.out_edge 0
    rw [show (0 : Fin 1) + 1 = 0 by decide] at he
    simp [catalyst, complexOn, ho, hs] at he

private lemma catalyst_cycle_edges (C : catalyst.Cycle 0) :
    C.edges = {⟨0, (), false⟩, ⟨0, (), true⟩} := by
  have hs := catalyst_species C
  have hside := catalyst_sides C
  have hi (i : Fin (0 + 1)) : i = 0 := Fin.ext (by omega)
  have hin (i : Fin (0 + 1)) : C.inEdge i = ⟨0, (), C.inSide 0⟩ := by
    rw [hi i]
    simp [Cycle.inEdge, hs]
  have hout (i : Fin (0 + 1)) : C.outEdge i = ⟨0, (), C.outSide 0⟩ := by
    rw [hi i]
    simp [Cycle.outEdge, hs]
  ext e
  simp only [Cycle.edges, Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    hin, hout, exists_const]
  cases h : C.inSide 0 <;> cases h' : C.outSide 0
  · exact (hside (h.trans h'.symm)).elim
  · simp only [eq_comm]
  · simp only [eq_comm]
    tauto
  · exact (hside (h.trans h'.symm)).elim

private lemma catalyst_sCycle (C : catalyst.Cycle 0) : C.IsSCycle := by
  have hs := catalyst_species C
  change (∏ i : Fin 1, ((catalyst.coeff (C.inEdge i) : ℚ) /
    catalyst.coeff (C.outEdge i))) = 1
  rw [Fin.prod_univ_one]
  cases hi : C.inSide 0 <;> cases ho : C.outSide 0 <;>
    simp [Cycle.inEdge, Cycle.outEdge, coeff, complexOn, catalyst, hi, ho, hs]

private lemma catalyst_no_intersection {k l : ℕ} (C : catalyst.Cycle k) (D : catalyst.Cycle l) :
    ¬ STORIntersection C D := by
  obtain rfl := catalyst_cycle_length C
  obtain rfl := catalyst_cycle_length D
  intro h
  exact h.2.1 (by rw [catalyst_cycle_edges C, catalyst_cycle_edges D])

private def catalystCycle (side : Bool) : catalyst.Cycle 0 where
  sp _ := 0
  rx _ := ()
  inSide _ := side
  outSide _ := !side
  sp_injective i j _ := Fin.ext (by omega)
  rx_injective i j _ := Fin.ext (by omega)
  in_edge _ := by cases side <;> decide
  out_edge _ := by cases side <;> decide
  edges_ne _ := by cases side <;> decide

private lemma catalystCycle_even (side : Bool) : (catalystCycle side).IsECycle := by
  classical
  cases side <;> simp [Cycle.IsECycle, Cycle.numCPairs, catalystCycle]

example : (catalystCycle false).IsECycle ∧ (catalystCycle true).IsECycle ∧
    ¬ STORIntersection (catalystCycle false) (catalystCycle true) :=
  ⟨catalystCycle_even false, catalystCycle_even true, catalyst_no_intersection _ _⟩

private lemma catalyst_no_multiple : ¬ catalyst.HasCapacityForMultipleEquilibria := by
  apply not_hasCapacityForMultipleEquilibria catalyst
  · intro k C
    obtain rfl := catalyst_cycle_length C
    exact Or.inr (catalyst_sCycle C)
  · exact fun _ _ C D _ _ => catalyst_no_intersection C D

example (c : Fin 2 → ℝ) (hc : ∀ i, 0 < c i)
    (he : catalyst.cfstrField 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) c = 0) :
    c = fun _ => 1 := by
  by_contra h
  apply catalyst_no_multiple
  refine ⟨1, fun _ => 1, fun _ => 1, fun _ => 1, zero_lt_one, fun _ => zero_le_one,
    fun _ => zero_lt_one, fun _ => zero_lt_one, c, fun _ => 1, h, hc, fun _ => zero_lt_one,
    he, ?_⟩
  funext i
  simp [SRNetwork.cfstrField, catalyst]

/-- One reaction consumes both species, and the other converts one species to the other. -/
private def conversion : SRNetwork (Fin 2) (Fin 2) where
  lhs r s := if r = 0 ∨ s = 0 then 1 else 0
  rhs r s := if r = 1 ∧ s = 1 then 1 else 0
  reversible _ := false
  lhs_ne_rhs r h := by
    have he := congrFun h (0 : Fin 2)
    change (if r = 0 ∨ (0 : Fin 2) = 0 then 1 else 0) =
      (if r = 1 ∧ (0 : Fin 2) = 1 then 1 else 0) at he
    norm_num at he

private lemma conversion_edge {r s : Fin 2} {side : Bool}
    (h : 0 < conversion.complexOn r side s) :
    (r = 0 → side = false) ∧ (r = 1 → s = if side then 1 else 0) := by
  fin_cases r <;> fin_cases s <;> cases side <;> norm_num [conversion, complexOn] at h <;> decide

private lemma conversion_oCycle {k : ℕ} (C : conversion.Cycle k) : C.IsOCycle := by
  classical
  have hcard := Fintype.card_le_of_injective C.rx C.rx_injective
  simp only [Fintype.card_fin] at hcard
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · exfalso
    have hzero : (0 : Fin 1) + 1 = 0 := by decide
    have hin := conversion_edge (C.in_edge 0)
    have hout := conversion_edge (C.out_edge 0)
    rw [hzero] at hout
    apply C.edges_ne 0
    rw [hzero]
    congr 1
    have hall (r : Fin 2) : r = 0 ∨ r = 1 := by fin_cases r <;> decide
    have hor := hall (C.rx 0)
    rcases hor with h | h
    · exact (hin.1 h).trans (hout.1 h).symm
    · have he := (hin.2 h).symm.trans (hout.2 h)
      cases hi : C.inSide 0 <;> cases ho : C.outSide 0 <;> simp_all
  · have hr (i : Fin (1 + 1)) :
        C.inSide i = C.outSide i ↔ C.rx i = 0 := by
      have hor : C.rx i = 0 ∨ C.rx i = 1 := by
        have h (r : Fin 2) : r = 0 ∨ r = 1 := by fin_cases r <;> decide
        exact h (C.rx i)
      obtain h | h := hor
      · rw [iff_true_right h]
        exact ((conversion_edge (C.in_edge i)).1 h).trans
          (((conversion_edge (C.out_edge i)).1 h).symm)
      · refine ⟨fun he => ?_, fun hz => (by omega : False).elim⟩
        have hin := (conversion_edge (C.in_edge i)).2 h
        have hout := (conversion_edge (C.out_edge i)).2 h
        have heq := C.sp_injective (hin.trans (he ▸ hout).symm)
        have hne : ∀ j : Fin 2, j ≠ j + 1 := by decide
        exact (hne i heq).elim
    obtain ⟨j, hj⟩ := (Finite.surjective_of_injective C.rx_injective) 0
    have hc : C.numCPairs = 1 := by
      have hfilter : (Finset.univ.filter fun i => C.inSide i = C.outSide i) = {j} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hr]
        exact ⟨fun h => C.rx_injective (h.trans hj.symm), fun h => h.symm ▸ hj⟩
      simp only [Cycle.numCPairs, hfilter, Finset.card_singleton]
    simp [Cycle.IsOCycle, hc]

example : ¬ conversion.HasCapacityForMultipleEquilibria := by
  apply not_hasCapacityForMultipleEquilibria conversion
  · exact fun _ C => Or.inl (conversion_oCycle C)
  · intro k _ C _ he _
    exact ((Nat.not_odd_iff_even.mpr he) (conversion_oCycle C)).elim

end WantedExt.Biology.Biophysics.SpeciesReactionGraphWanted
