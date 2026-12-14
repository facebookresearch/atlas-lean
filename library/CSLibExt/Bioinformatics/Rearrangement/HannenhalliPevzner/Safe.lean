/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Duality
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Bergeron

/-!
# Reversing an oriented gray edge

An oriented gray edge `v`, with ends `p < q` of the same parity, is reversed by reflecting the
positions `p+1..q` (`p` even) or `p..q-1` (`p` odd). The gray edges that cross the reflected
interval are `v` and the gray edges overlapping `v`, and the cut black edges lie on one cycle
(`exists_safe_reversal`). For an oriented gray edge of maximal score (`Bergeron`), no new
unoriented component appears.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)
open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

theorem overlap_symm {s t : Fin (n + 1)} (h : Overlap n π s t) : Overlap n π t s := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h2, h1, h3.symm⟩

theorem ep_ne (h : SValid n π) {t : ℕ} (ht : t ≤ n) : ep0 n π t ≠ ep1 n π t := by
  unfold ep0 ep1
  intro e
  have := pos_injOn h (by omega) (by omega) e
  omega

/-- **A nontrivial gray edge overlaps another gray edge** (a consequence of `black_edge_conn`). -/
theorem nontrivial_overlap (h : SValid n π) {t : Fin (n + 1)} (ht : IsNontrivial n π t) :
    ∃ s, Overlap n π t s := by
  have hG := matching_gray h
  have htn : (t : ℕ) ≤ n := Nat.lt_succ_iff.mp t.2
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have he0 : ep0 n π t < 2 * n + 2 := ep0_lt h htn
  have key : ∀ y, Conn (2 * n + 2) (gray n π) (ep0 n π t) y →
      y = ep0 n π t ∨ y = ep1 n π t ∨ ∃ s, Overlap n π t s := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | @tail r z hr hs ih =>
      obtain ⟨hrN, hzN, hs'⟩ := hs
      rcases ih with e | e | e
      · rcases hs' with rfl | hov
        · right; left; rw [e]; exact gray_ep0 h htn
        · right; right
          refine ⟨chdF n π z, ?_⟩
          have := (covl_iff_overlap h hrN hzN).mp hov
          rw [e, chdF_ep0 h] at this
          exact this
      · rcases hs' with rfl | hov
        · left; rw [e]; exact gray_ep1 h htn
        · right; right
          refine ⟨chdF n π z, ?_⟩
          have := (covl_iff_overlap h hrN hzN).mp hov
          rw [e, chdF_ep1 h] at this
          exact this
      · exact Or.inr (Or.inr e)
  have hc := conn_blk h he0
  rcases key _ hc with e | e | e
  · exact absurd e (blk_ne _)
  · exfalso
    apply ht
    rw [left_eq, right_eq]
    have : ep1 n π t = blk (ep0 n π t) := e.symm
    rw [Nat.even_iff, this, blk_eq]
    split_ifs <;> omega
  · exact e

theorem exists_overlap_of_mem (h : SValid n π) {t s : Fin (n + 1)} (ht : IsNontrivial n π t)
    (hs : s ∈ component n π t) : ∃ s', Overlap n π s s' := by
  rw [mem_component] at hs
  rcases Relation.ReflTransGen.cases_tail hs with e | ⟨r, -, hr⟩
  · subst e
    exact nontrivial_overlap h ht
  · exact ⟨r, overlap_symm hr⟩

/-- The ends of an oriented gray edge, and the reversal that reflects the interval beside it. -/
theorem oriented_params (h : SValid n π) {v : Fin (n + 1)} (hv : IsOriented n π v) :
    left n π v < right n π v ∧ left n π v % 2 = right n π v % 2 ∧
      left n π v / 2 ≤ right n π v / 2 - 1 ∧ right n π v / 2 - 1 < n := by
  have hvn : (v : ℕ) ≤ n := Nat.lt_succ_iff.mp v.2
  have hne := ep_ne h hvn
  have h0 := ep0_lt h hvn
  have h1 := ep1_lt h hvn
  rw [isOriented_iff] at hv
  rw [left_eq, right_eq]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The gray edges crossing the interval reflected beside an oriented gray edge are the gray edge
and its neighbours in the overlap graph. -/
theorem crs_iff_nbr (h : SValid n π) {v : Fin (n + 1)} (hv : IsOriented n π v) (t : Fin (n + 1)) :
    Crs n π (left n π v / 2) (right n π v / 2 - 1) t ↔ (t = v ∨ Overlap n π v t) := by
  have hvn : (v : ℕ) ≤ n := Nat.lt_succ_iff.mp v.2
  have htn : (t : ℕ) ≤ n := Nat.lt_succ_iff.mp t.2
  have hne := ep_ne h hvn
  have h0 := ep0_lt h hvn
  have h1 := ep1_lt h hvn
  have hpar := (oriented_params h hv).2.1
  have hlt := (oriented_params h hv).1
  rw [isOriented_iff] at hv
  rw [left_eq, right_eq] at hpar hlt ⊢
  unfold Crs Cr
  simp only [Set.mem_Icc]
  by_cases hvt : t = v
  · subst hvt
    simp only [true_or, iff_true]
    omega
  · have hvt' : (v : ℕ) ≠ t := fun e => hvt (Fin.ext e.symm)
    obtain ⟨-, d2, d3, d4, d5, -⟩ := ends_ne h hvn htn hvt'
    rw [overlap_iff h]
    simp only [hvt, false_or]
    unfold Ovl
    simp only [Set.uIoo_eq_union, Set.mem_union, Set.mem_Ioo]
    omega

theorem gray_right (h : SValid n π) (v : Fin (n + 1)) :
    gray n π (right n π v) = left n π v := by
  have hvn : (v : ℕ) ≤ n := Nat.lt_succ_iff.mp v.2
  rw [left_eq, right_eq]
  rcases le_total (ep0 n π v) (ep1 n π v) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]; exact gray_ep1 h hvn
  · rw [max_eq_left hle, min_eq_right hle]; exact gray_ep0 h hvn

/-- The two cut black edges of the reversal beside an oriented gray edge are on one cycle, in the
same direction. -/
theorem reach_oriented (h : SValid n π) {v : Fin (n + 1)} (hv : IsOriented n π v) :
    2 * (right n π v / 2 - 1) + 3 ∈ forwardOrbit (cycleStep n π) (2 * (left n π v / 2)) := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have hvn : (v : ℕ) ≤ n := Nat.lt_succ_iff.mp v.2
  obtain ⟨hlt, hpar, -, hj⟩ := oriented_params h hv
  have hq : right n π v < 2 * n + 2 := by
    rw [right_eq]; have := ep0_lt h hvn; have := ep1_lt h hvn; omega
  have hp : left n π v < 2 * n + 2 := by omega
  have hG := gray_right h v
  have hGl : gray n π (left n π v) = right n π v := by
    have := (matching_gray h).inv _ hq
    rw [hG] at this
    exact this
  rcases Nat.mod_two_eq_zero_or_one (left n π v) with he | ho
  · have e1 : 2 * (left n π v / 2) = left n π v := by omega
    have e2 : 2 * (right n π v / 2 - 1) + 3 = right n π v + 1 := by omega
    rw [e1, e2]
    have hs : cycleStep n π (right n π v + 1) = left n π v := by
      rw [cycleStep_eq]
      change gray n π (blk (right n π v + 1)) = _
      have : blk (right n π v + 1) = right n π v := by rw [blk_eq]; split_ifs <;> omega
      rw [this, hG]
    exact (permOn_cycleStep h).reach_symm (by omega) ⟨1, hs⟩
  · have e1 : 2 * (left n π v / 2) = left n π v - 1 := by omega
    have e2 : 2 * (right n π v / 2 - 1) + 3 = right n π v := by omega
    rw [e1, e2]
    refine Function.mem_forwardOrbit.mpr ⟨1, ?_⟩
    rw [Function.iterate_one, cycleStep_eq]
    change gray n π (blk (left n π v - 1)) = _
    have : blk (left n π v - 1) = left n π v := by rw [blk_eq]; split_ifs <;> omega
    rw [this, hGl]

/-- **A safe reversal of an oriented gray edge.** If some gray edge is oriented, there is a
reversal whose cut black edges lie on one cycle in the same direction (so it splits the cycle) and
after which every unoriented component is an untouched unoriented component of `π`.

Source: [A. Bergeron, *A very elementary presentation of the Hannenhalli–Pevzner theory*
(Theorem 1)][bergeron2001hp], for the absence of new unoriented components. That the cut black
edges lie on one cycle, and the proof, are derived here. -/
theorem exists_safe_reversal (h : SValid n π) (hex : ∃ t, IsOriented n π t) :
    ∃ i j, i ≤ j ∧ j < n ∧ 2 * j + 3 ∈ forwardOrbit (cycleStep n π) (2 * i) ∧
      unorientedComponents n (srevBlock π i j) ⊆ untouchedFam n π i j := by
  classical
  have hne : ({t | IsOriented n π t} : Set (Fin (n + 1))).toFinset.Nonempty := by
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, Set.mem_toFinset.mpr ht⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image
    ({t | IsOriented n π t} : Set (Fin (n + 1))).toFinset (score (Overlap n π) (IsOriented n π)) hne
  have hvo : IsOriented n π v := Set.mem_toFinset.mp hv
  obtain ⟨hlt, hpar, hij, hj⟩ := oriented_params h hvo
  refine ⟨left n π v / 2, right n π v / 2 - 1, hij, hj, reach_oriented h hvo, ?_⟩
  generalize hi : left n π v / 2 = i at hij hj ⊢
  generalize hj' : right n π v / 2 - 1 = j at hij hj ⊢
  have hX := crs_iff_nbr h hvo
  rw [hi, hj'] at hX
  have hv' := valid_srev h hij hj
  have hmax' : ∀ u, IsOriented n π u →
      score (Overlap n π) (IsOriented n π) u ≤ score (Overlap n π) (IsOriented n π) v := by
    intro u hu
    apply hmax
    exact Set.mem_toFinset.mpr hu
  intro K' hK'
  obtain ⟨t', ht', hu', hKt'⟩ := mem_unoriented.mp hK'
  have hunt : ∀ s ∈ K', ¬ Crs n π i j s := by
    intro s hs hcr
    have hs' : s ∈ component n (srevBlock π i j) t' := hKt' ▸ hs
    obtain ⟨s', hs'ov⟩ := exists_overlap_of_mem hv' ht' hs'
    obtain ⟨u, hu1, hu2⟩ := no_new_unoriented (Q := Overlap n π)
      (Q' := Overlap n (srevBlock π i j)) (o := IsOriented n π)
      (o' := IsOriented n (srevBlock π i j)) (X := fun t : Fin (n + 1) => Crs n π i j t)
      (v := v) (fun _ _ => overlap_symm) (overlap_irrefl h) (overlap_irrefl hv')
      (fun s t hst => overlap_srev_iff h i j hij hj s t hst)
      (fun t => isOriented_srev_iff h i j hij hj t) hX hvo hmax' hcr ⟨s', hs'ov⟩
    have hmem : u ∈ component n (srevBlock π i j) t' := by
      rw [mem_component] at hs' ⊢
      exact hs'.trans hu1
    exact hu' u hmem hu2
  exact mem_untouchedFam.mpr ⟨(untouched_mem_iff h hij hj hunt).mpr hK', hunt⟩

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
