/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Untouched

/-!
# Components touched by a reversal

A reversal of the entries `i..j` cuts the black edges `(2i, 2i+1)` and `(2j+2, 2j+3)`. A component
with a gray edge crossing the reflected interval is either the component of the position `2i`, or
the component of the position `2j+3`, or separates them (`touched_sep`). So the unoriented
components that survive a reversal are all but these, and `tau` drops by at most one when the two
positions are in one component, by at most two otherwise.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)
open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

theorem mem_points_chdF (h : SValid n π) {x : ℕ} (hx : x < 2 * n + 2) :
    x ∈ points n π (component n π (chdF n π x)) := by
  rw [mem_points_component_iff h]
  refine ⟨hx, ?_⟩
  rcases pos_eq_ep h hx with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have : ep0 n π (chdF n π x) = x := by rw [chdF_val h hx]; exact e1.symm
    rw [this]
    exact Relation.ReflTransGen.refl
  · have : ep0 n π (chdF n π x) = gray n π x := by rw [chdF_val h hx]; exact e2.symm
    rw [this]
    exact (Conn.partner (matching_gray h) hx).symm (matching_gray h)

section Touch

variable (h : SValid n π) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
include h hij hj

/-- **A component with a crossing gray edge is, or separates, the components of the two cut
black edges.** -/
theorem touched_sep {s : Fin (n + 1)} (hs : Crs n π i j s) :
    component n π s = component n π (chdF n π (2 * i)) ∨
      component n π s = component n π (chdF n π (2 * j + 3)) ∨
      Sep (points n π) (component n π s) (component n π (chdF n π (2 * i)))
        (component n π (chdF n π (2 * j + 3))) := by
  have hxN : 2 * i < 2 * n + 2 := by omega
  have hyN : 2 * j + 3 < 2 * n + 2 := by omega
  by_cases hKA : component n π s = component n π (chdF n π (2 * i))
  · exact Or.inl hKA
  by_cases hKB : component n π s = component n π (chdF n π (2 * j + 3))
  · exact Or.inr (Or.inl hKB)
  right; right
  refine ⟨hKA, hKB, 2 * i, mem_points_chdF h hxN, 2 * j + 3, mem_points_chdF h hyN, ?_⟩
  have hx1 : 2 * i ≠ ep0 n π s := fun e => hKA (by rw [e, chdF_ep0 h])
  have hx2 : 2 * i ≠ ep1 n π s := fun e => hKA (by rw [e, chdF_ep1 h])
  have hy1 : 2 * j + 3 ≠ ep0 n π s := fun e => hKB (by rw [e, chdF_ep0 h])
  have hy2 : 2 * j + 3 ≠ ep1 n π s := fun e => hKB (by rw [e, chdF_ep1 h])
  have m0 : ep0 n π s ∈ points n π (component n π s) :=
    (mem_points_iff _ _).mpr ⟨s, mem_self_component h s, Or.inl rfl⟩
  have m1 : ep1 n π s ∈ points n π (component n π s) :=
    (mem_points_iff _ _).mpr ⟨s, mem_self_component h s, Or.inr rfl⟩
  rw [not_sg_iff]
  unfold Crs Cr at hs
  simp only [Set.mem_Icc] at hs
  unfold Out
  simp only [← Set.Ioo_min_max, Set.mem_Ioo]
  by_cases hin : 2 * i + 1 ≤ ep0 n π s ∧ ep0 n π s ≤ 2 * j + 2
  · exact ⟨⟨_, m0, by omega, by omega⟩, ⟨_, m1, by omega⟩⟩
  · exact ⟨⟨_, m1, by omega, by omega⟩, ⟨_, m0, by omega⟩⟩

open Classical in
/-- The unoriented components with no crossing gray edge. -/
noncomputable def untouchedFam (n : ℕ) (π : List ℤ) (i j : ℕ) : Finset (Finset (Fin (n + 1))) :=
  (unorientedComponents n π).filter fun K => ∀ s ∈ K, ¬ Crs n π i j s

omit h hij hj in
theorem mem_untouchedFam {K : Finset (Fin (n + 1))} {i j : ℕ} :
    K ∈ untouchedFam n π i j ↔
      K ∈ unorientedComponents n π ∧ ∀ s ∈ K, ¬ Crs n π i j s := by
  classical
  unfold untouchedFam
  rw [Finset.mem_filter]

omit hij hj in
theorem component_eq_of_mem {t s : Fin (n + 1)} (hs : s ∈ component n π t) :
    component n π s = component n π t :=
  (component_eq_of_conn h ((mem_component_iff h t s).mp hs)).symm

/-- The untouched unoriented components are unoriented components after the reversal, and the
number of hurdles they carry is unchanged. -/
theorem tau_untouched_le :
    tau (points n π) (untouchedFam n π i j) ≤
      tau (points n (srevBlock π i j)) (unorientedComponents n (srevBlock π i j)) := by
  have hv := valid_srev h hij hj
  have hW' := ncFam_compFam hv
  have hsub : untouchedFam n π i j ⊆ unorientedComponents n (srevBlock π i j) := by
    intro K hK
    obtain ⟨hK1, hK2⟩ := mem_untouchedFam.mp hK
    exact (untouched_mem_iff h hij hj hK2).mp hK1
  have hcongr : ∀ U ∈ untouchedFam n π i j, ∀ V ∈ untouchedFam n π i j,
      ∀ W ∈ untouchedFam n π i j, Sep (points n π) U V W ↔
        Sep (points n (srevBlock π i j)) U V W := by
    intro U hU V hV W hW
    obtain ⟨hU1, hU2⟩ := mem_untouchedFam.mp hU
    obtain ⟨hV1, -⟩ := mem_untouchedFam.mp hV
    obtain ⟨hW1, -⟩ := mem_untouchedFam.mp hW
    exact (sep_srev_iff h hij hj (unoriented_subset hU1) (unoriented_subset hV1)
      (unoriented_subset hW1) hU2).symm
  rw [tau_congr hcongr]
  exact tau_mono hW' unoriented_subset hsub

/-- **A reversal lowers `tau` by at most two.** -/
theorem tau_le_pair_srev :
    tau (points n π) (unorientedComponents n π) ≤
      tau (points n (srevBlock π i j)) (unorientedComponents n (srevBlock π i j)) + 2 := by
  have hW := ncFam_compFam h
  have hA : component n π (chdF n π (2 * i)) ∈ compFam n π := mem_compFam.mpr ⟨_, rfl⟩
  have hB : component n π (chdF n π (2 * j + 3)) ∈ compFam n π := mem_compFam.mpr ⟨_, rfl⟩
  have hsub : unorientedComponents n π \ pathSet (points n π) (compFam n π)
      (component n π (chdF n π (2 * i))) (component n π (chdF n π (2 * j + 3))) ⊆
        untouchedFam n π i j := by
    intro K hK
    obtain ⟨hK1, hK2⟩ := Finset.mem_sdiff.mp hK
    refine mem_untouchedFam.mpr ⟨hK1, fun s hs hcr => hK2 ?_⟩
    have hKs : component n π s = K := by
      obtain ⟨t, -, -, rfl⟩ := mem_unoriented.mp hK1
      exact component_eq_of_mem h hs
    rw [mem_pathSet]
    refine ⟨unoriented_subset hK1, ?_⟩
    rw [← hKs]
    exact touched_sep h hij hj hcr
  have h1 := tau_le_of_pair hW unoriented_subset
    (fun K hK => unoriented_subset (mem_untouchedFam.mp hK).1) hA hB hsub
  have h2 := tau_untouched_le h hij hj
  omega

omit hij hj in
theorem conn_blk {x : ℕ} (hx : x < 2 * n + 2) :
    Conn (2 * n + 2) (gray n π) x (blk x) := by
  have hD := chordDiagram_gray h
  have hG := matching_gray h
  obtain ⟨s, rfl | rfl⟩ : ∃ s, x = 2 * s ∨ x = 2 * s + 1 := ⟨x / 2, by omega⟩
  · have e : blk (2 * s) = 2 * s + 1 := by rw [blk_eq]; split_ifs <;> omega
    rw [e]
    exact black_edge_conn hD (by omega)
  · have e : blk (2 * s + 1) = 2 * s := by rw [blk_eq]; split_ifs <;> omega
    rw [e]
    exact (black_edge_conn hD (by omega : 2 * s + 1 < 2 * n + 2)).symm hG

omit hij hj in
/-- **A step of the cycle stays in an unoriented component and keeps the parity of the
position.** -/
theorem unoriented_step {t : Fin (n + 1)} (hu : ∀ s ∈ component n π t, ¬ IsOriented n π s)
    {x : ℕ} (hx : x ∈ points n π (component n π t)) :
    cycleStep n π x ∈ points n π (component n π t) ∧ cycleStep n π x % 2 = x % 2 := by
  have hG := matching_gray h
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have par : ∀ y, y ∈ points n π (component n π t) → gray n π y % 2 ≠ y % 2 := by
    intro y hy
    obtain ⟨hyN, hyc⟩ := (mem_points_component_iff h t y).mp hy
    have c1 := chdF_mem_component h hyN hyc
    have n1 := hu _ c1
    rw [isOriented_iff, chdF_val h hyN] at n1
    rcases pos_eq_ep h hyN with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e2] <;> omega
  obtain ⟨hxN, hc⟩ := (mem_points_component_iff h t x).mp hx
  have hbN : blk x < 2 * n + 2 := blk_lt hN hxN
  have hb : Conn (2 * n + 2) (gray n π) (ep0 n π t) (blk x) := hc.trans (conn_blk h hxN)
  have hbm : blk x ∈ points n π (component n π t) :=
    (mem_points_component_iff h t _).mpr ⟨hbN, hb⟩
  have hgm : gray n π (blk x) ∈ points n π (component n π t) :=
    (mem_points_component_iff h t _).mpr ⟨hG.lt _ hbN, Conn.partner' hG hbN hb⟩
  refine ⟨hgm, ?_⟩
  have p1 := par _ hbm
  have p2 := par _ hgm
  have e : cycleStep n π x = gray n π (blk x) := rfl
  rw [e]
  have : blk x % 2 ≠ x % 2 := by rw [blk_eq]; split_ifs <;> omega
  omega

omit hij hj in
theorem reach_parity {t : Fin (n + 1)} (hu : ∀ s ∈ component n π t, ¬ IsOriented n π s)
    {x y : ℕ} (hx : x ∈ points n π (component n π t)) (hr : y ∈ forwardOrbit (cycleStep n π) x) :
    y ∈ points n π (component n π t) ∧ y % 2 = x % 2 := by
  rw [Function.mem_forwardOrbit] at hr
  obtain ⟨k, rfl⟩ := hr
  induction k with
  | zero => exact ⟨hx, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := unoriented_step h hu ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- **A cycle through both cut black edges in one direction lies in an oriented component.** -/
theorem not_mem_unoriented_of_reach
    (hr : 2 * j + 3 ∈ forwardOrbit (cycleStep n π) (2 * i)) :
    component n π (chdF n π (2 * i)) ∉ unorientedComponents n π := by
  intro hmem
  obtain ⟨t, -, hu, hKt⟩ := mem_unoriented.mp hmem
  have hxN : 2 * i < 2 * n + 2 := by omega
  have hm := mem_points_chdF h hxN
  rw [← hKt] at hm
  have := (reach_parity h hu hm hr).2
  omega

omit hij hj in
theorem component_chdF_eq {x y : ℕ} (hx : x < 2 * n + 2) (hy : y < 2 * n + 2)
    (hc : Conn (2 * n + 2) (gray n π) x y) :
    component n π (chdF n π x) = component n π (chdF n π y) := by
  have hm := (mem_points_component_iff h _ x).mp (mem_points_chdF h hx)
  have h1 : chdF n π y ∈ component n π (chdF n π x) :=
    chdF_mem_component h hy (hm.2.trans hc)
  exact (component_eq_of_mem h h1).symm

theorem untouched_of_ne (hCe : component n π (chdF n π (2 * i)) =
      component n π (chdF n π (2 * j + 3))) {K : Finset (Fin (n + 1))} (hK : K ∈ compFam n π)
    (hne : K ≠ component n π (chdF n π (2 * i))) : ∀ s ∈ K, ¬ Crs n π i j s := by
  intro s hs hcr
  have hKs : component n π s = K := by
    obtain ⟨t, rfl⟩ := mem_compFam.mp hK
    exact component_eq_of_mem h hs
  have hW := ncFam_compFam h
  have hA : component n π (chdF n π (2 * i)) ∈ compFam n π := mem_compFam.mpr ⟨_, rfl⟩
  rcases touched_sep h hij hj hcr with e | e | e
  · exact hne (hKs ▸ e)
  · exact hne (hKs ▸ (e.trans hCe.symm))
  · rw [← hCe] at e
    rw [hKs] at e
    exact not_sep_self hW hK hA e

/-- **A reversal whose cut positions are in one component lowers `tau` by at most one.** -/
theorem tau_le_erase_srev (hc : Conn (2 * n + 2) (gray n π) (2 * i) (2 * j + 3)) :
    tau (points n π) (unorientedComponents n π) ≤
      tau (points n (srevBlock π i j)) (unorientedComponents n (srevBlock π i j)) + 1 := by
  have hW := ncFam_compFam h
  have hCe := component_chdF_eq h (by omega) (by omega) hc
  have hA : component n π (chdF n π (2 * i)) ∈ compFam n π := mem_compFam.mpr ⟨_, rfl⟩
  have hsub : (unorientedComponents n π).erase (component n π (chdF n π (2 * i))) ⊆
      untouchedFam n π i j := by
    intro K hK
    obtain ⟨hne, hK1⟩ := Finset.mem_erase.mp hK
    exact mem_untouchedFam.mpr ⟨hK1, untouched_of_ne h hij hj hCe (unoriented_subset hK1) hne⟩
  have h1 := tau_le_of_erase hW unoriented_subset
    (fun K hK => unoriented_subset (mem_untouchedFam.mp hK).1) hA hsub
  have h2 := tau_untouched_le h hij hj
  omega

/-- **A reversal whose cut positions lie in one oriented component does not lower `tau`.** -/
theorem tau_le_split_srev (hc : Conn (2 * n + 2) (gray n π) (2 * i) (2 * j + 3))
    (hnot : component n π (chdF n π (2 * i)) ∉ unorientedComponents n π) :
    tau (points n π) (unorientedComponents n π) ≤
      tau (points n (srevBlock π i j)) (unorientedComponents n (srevBlock π i j)) := by
  have hW := ncFam_compFam h
  have hCe := component_chdF_eq h (by omega) (by omega) hc
  have hsub : unorientedComponents n π ⊆ untouchedFam n π i j := by
    intro K hK
    refine mem_untouchedFam.mpr ⟨hK, untouched_of_ne h hij hj hCe (unoriented_subset hK) ?_⟩
    rintro rfl
    exact hnot hK
  have h1 := tau_mono hW (fun K hK => unoriented_subset (mem_untouchedFam.mp hK).1) hsub
  have h2 := tau_untouched_le h hij hj
  omega

end Touch

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
