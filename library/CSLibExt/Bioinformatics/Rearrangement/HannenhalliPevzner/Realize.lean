/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Safe

/-!
# Realizing the moves of the hurdle calculus by reversals

When every gray edge is unoriented, a reversal toggles the orientation of the gray edges crossing
the reflected interval, so every component that it touches becomes oriented, and the unoriented
components after it are exactly untouched unoriented components before it
(`subset_untouched_of_unoriented`). The moves of the clearing calculus are realized by reversals:
a cut of one component by the reversal beside one of its gray edges (`exists_cut_reversal`), and
the merge of two components by the reversal between an even position of each
(`exists_merge_reversal`).
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Function (forwardOrbit)
open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

variable {n : ℕ} {π : List ℤ}

section Rev

variable (h : SValid n π) {i j : ℕ} (hij : i ≤ j) (hj : j < n)
include h hij hj

/-- With no oriented gray edge, the unoriented components after a reversal are untouched
unoriented components before it. -/
theorem subset_untouched_of_unoriented (hno : ∀ t, ¬ IsOriented n π t) :
    unorientedComponents n (srevBlock π i j) ⊆ untouchedFam n π i j := by
  intro K' hK'
  obtain ⟨t', -, hu', hKt'⟩ := mem_unoriented.mp hK'
  have hunt : ∀ s ∈ K', ¬ Crs n π i j s := by
    intro s hs hcr
    refine hu' s (hKt' ▸ hs) ((isOriented_srev_iff h i j hij hj s).mpr ⟨fun ho => ?_, fun hn => ?_⟩)
    · exact absurd ho (hno s)
    · exact absurd hcr hn
  exact mem_untouchedFam.mpr ⟨(untouched_mem_iff h hij hj hunt).mpr hK', hunt⟩

theorem untouchedFam_subset_srev :
    untouchedFam n π i j ⊆ unorientedComponents n (srevBlock π i j) := by
  intro K hK
  obtain ⟨hK1, hK2⟩ := mem_untouchedFam.mp hK
  exact (untouched_mem_iff h hij hj hK2).mp hK1

/-- If the unoriented components after a reversal are untouched ones, `tau` does not increase
beyond that of the untouched unoriented components. -/
theorem tau_srev_le_untouched
    (hsub : unorientedComponents n (srevBlock π i j) ⊆ untouchedFam n π i j) :
    tau (points n (srevBlock π i j)) (unorientedComponents n (srevBlock π i j)) ≤
      tau (points n π) (untouchedFam n π i j) := by
  have heq : unorientedComponents n (srevBlock π i j) = untouchedFam n π i j :=
    Finset.Subset.antisymm hsub (untouchedFam_subset_srev h hij hj)
  have hcongr : ∀ U ∈ untouchedFam n π i j, ∀ V ∈ untouchedFam n π i j,
      ∀ W ∈ untouchedFam n π i j, Sep (points n π) U V W ↔
        Sep (points n (srevBlock π i j)) U V W := by
    intro U hU V hV W hW
    obtain ⟨hU1, hU2⟩ := mem_untouchedFam.mp hU
    obtain ⟨hV1, -⟩ := mem_untouchedFam.mp hV
    obtain ⟨hW1, -⟩ := mem_untouchedFam.mp hW
    exact (sep_srev_iff h hij hj (unoriented_subset hU1) (unoriented_subset hV1)
      (unoriented_subset hW1) hU2).symm
  rw [heq]
  exact (tau_congr hcongr).symm.le

end Rev

theorem gray_left (h : SValid n π) (v : Fin (n + 1)) :
    gray n π (left n π v) = right n π v := by
  have hvn : (v : ℕ) ≤ n := Nat.lt_succ_iff.mp v.2
  have hq : right n π v < 2 * n + 2 := by
    rw [right_eq]; have := ep0_lt h hvn; have := ep1_lt h hvn; omega
  have := (matching_gray h).inv _ hq
  rw [gray_right h v] at this
  exact this

/-- **Cutting a component.** When every gray edge is unoriented, the reversal beside a gray edge
of an unoriented component keeps the number of cycles, and afterwards `tau` is at most that of the
other unoriented components.

Source: [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
(Proposition 8)][bergeron2004], for the unchanged number of cycles and the orientation of the cut
component. The bound on `tau` and the proof, in the position model, are derived here. -/
theorem exists_cut_reversal (h : SValid n π) (hno : ∀ t, ¬ IsOriented n π t)
    {X : Finset (Fin (n + 1))} (hX : X ∈ unorientedComponents n π) :
    ∃ i j, i ≤ j ∧ j < n ∧
      numOrbits n (srevBlock π i j) = numOrbits n π ∧
      tau (points n (srevBlock π i j)) (unorientedComponents n (srevBlock π i j)) ≤
        tau (points n π) ((unorientedComponents n π).erase X) := by
  classical
  have hW := ncFam_compFam h
  obtain ⟨t, hnt, hu, rfl⟩ := mem_unoriented.mp hX
  have htn : (t : ℕ) ≤ n := Nat.lt_succ_iff.mp t.2
  have hne := ep_ne h htn
  have h0 := ep0_lt h htn
  have h1 := ep1_lt h htn
  have hor := hno t
  rw [isOriented_iff] at hor
  unfold IsNontrivial at hnt
  rw [left_eq, right_eq, Nat.even_iff] at hnt
  have hpq : left n π t < right n π t := by rw [left_eq, right_eq]; omega
  have hpar : left n π t % 2 ≠ right n π t % 2 := by rw [left_eq, right_eq]; omega
  have hnt' : ¬ (right n π t = left n π t + 1 ∧ left n π t % 2 = 0) := by
    rw [left_eq, right_eq]; exact hnt
  have hq : right n π t < 2 * n + 2 := by rw [right_eq]; omega
  have hij : left n π t / 2 ≤ right n π t / 2 - 1 := by omega
  have hj : right n π t / 2 - 1 < n := by omega
  have hGr := gray_right h t
  have hGl := gray_left h t
  have hN : (2 * n + 2) % 2 = 0 := by omega
  -- the cut black edges lie on one cycle in opposite directions
  have hr : 2 * (right n π t / 2 - 1) + 2 ∈
      forwardOrbit (cycleStep n π) (2 * (left n π t / 2)) := by
    rcases Nat.mod_two_eq_zero_or_one (left n π t) with he | ho
    · have e1 : 2 * (left n π t / 2) = left n π t := by omega
      have e2 : 2 * (right n π t / 2 - 1) + 2 = right n π t - 1 := by omega
      rw [e1, e2]
      have hs : cycleStep n π (right n π t - 1) = left n π t := by
        rw [cycleStep_eq]
        change gray n π (blk (right n π t - 1)) = _
        have : blk (right n π t - 1) = right n π t := by rw [blk_eq]; split_ifs <;> omega
        rw [this, hGr]
      exact (permOn_cycleStep h).reach_symm (by omega) ⟨1, hs⟩
    · have e1 : 2 * (left n π t / 2) = left n π t - 1 := by omega
      have e2 : 2 * (right n π t / 2 - 1) + 2 = right n π t := by omega
      rw [e1, e2]
      refine Function.mem_forwardOrbit.mpr ⟨1, ?_⟩
      rw [Function.iterate_one, cycleStep_eq]
      change gray n π (blk (left n π t - 1)) = _
      have : blk (left n π t - 1) = left n π t := by rw [blk_eq]; split_ifs <;> omega
      rw [this, hGl]
  refine ⟨left n π t / 2, right n π t / 2 - 1, hij, hj,
    numOrbits_srev_of_reach_blk h _ _ hij hj hr, ?_⟩
  have hXt : component n π t ∉ untouchedFam n π (left n π t / 2) (right n π t / 2 - 1) := by
    intro hmem
    obtain ⟨-, hunt⟩ := mem_untouchedFam.mp hmem
    have hp : left n π t ∈ points n π (component n π t) := by
      rw [mem_points_iff]
      exact ⟨t, mem_self_component h t, by rw [left_eq]; omega⟩
    have hbp : blk (left n π t) ∈ points n π (component n π t) := by
      obtain ⟨hpN, hpc⟩ := (mem_points_component_iff h t _).mp hp
      exact (mem_points_component_iff h t _).mpr ⟨blk_lt hN hpN, hpc.trans (conn_blk h hpN)⟩
    have hb : blk (left n π t) = if left n π t % 2 = 0 then left n π t + 1 else left n π t - 1 :=
      blk_eq _
    rcases inn_const_of_untouched h _ _ hunt with hin | hout
    · split_ifs at hb with he
      · have := hin _ hp; simp only [Set.mem_Icc] at this; omega
      · have := hin _ hbp; simp only [Set.mem_Icc] at this; omega
    · split_ifs at hb with he
      · have := hout _ hbp; simp only [Set.mem_Icc] at this; omega
      · have := hout _ hp; simp only [Set.mem_Icc] at this; omega
  have hsub := subset_untouched_of_unoriented h hij hj hno
  have h1 := tau_srev_le_untouched h hij hj hsub
  have hcsub : untouchedFam n π (left n π t / 2) (right n π t / 2 - 1) ⊆
      (unorientedComponents n π).erase (component n π t) := by
    intro K hK
    refine Finset.mem_erase.mpr ⟨fun e => hXt (e ▸ hK), (mem_untouchedFam.mp hK).1⟩
  have h2 := tau_mono hW (fun K hK => unoriented_subset (Finset.mem_of_mem_erase hK)) hcsub
  omega

theorem exists_even_point (h : SValid n π) (t : Fin (n + 1)) :
    ∃ x ∈ points n π (component n π t), x % 2 = 0 := by
  have hN : (2 * n + 2) % 2 = 0 := by omega
  have htn : (t : ℕ) ≤ n := Nat.lt_succ_iff.mp t.2
  have h0 : ep0 n π t ∈ points n π (component n π t) :=
    (mem_points_iff _ _).mpr ⟨t, mem_self_component h t, Or.inl rfl⟩
  by_cases he : ep0 n π t % 2 = 0
  · exact ⟨_, h0, he⟩
  · refine ⟨blk (ep0 n π t), ?_, by rw [blk_eq]; split_ifs; omega⟩
    obtain ⟨hpN, hpc⟩ := (mem_points_component_iff h t _).mp h0
    exact (mem_points_component_iff h t _).mpr ⟨blk_lt hN hpN, hpc.trans (conn_blk h hpN)⟩

theorem pathSet_comm {α : Type*} {P : α → Finset ℕ} {𝒲 : Finset α} (A B : α) :
    pathSet P 𝒲 A B = pathSet P 𝒲 B A := by
  ext K
  rw [mem_pathSet, mem_pathSet]
  constructor
  · rintro ⟨hK, e | e | e⟩
    · exact ⟨hK, Or.inr (Or.inl e)⟩
    · exact ⟨hK, Or.inl e⟩
    · exact ⟨hK, Or.inr (Or.inr (sep_symm e))⟩
  · rintro ⟨hK, e | e | e⟩
    · exact ⟨hK, Or.inr (Or.inl e)⟩
    · exact ⟨hK, Or.inl e⟩
    · exact ⟨hK, Or.inr (Or.inr (sep_symm e))⟩

section Rev2

variable (h : SValid n π) {i j : ℕ}
include h

/-- An untouched component separates no two components that each contain one end of the
reflected interval. -/
theorem not_sep_untouched {K A B : Finset (Fin (n + 1))} (hK : K ∈ compFam n π)
    (hA : A ∈ compFam n π) (hB : B ∈ compFam n π) (hKA : K ≠ A) (hKB : K ≠ B)
    (hunt : ∀ s ∈ K, ¬ Crs n π i j s) {a b : ℕ} (ha : a ∈ points n π A) (hb : b ∈ points n π B)
    (hab : a ≤ b) (haI : 2 * i + 1 = a) (hbI : 2 * j + 2 = b) :
    ¬ Sep (points n π) K A B := by
  have hW := ncFam_compFam h
  rintro ⟨-, -, x', hx', y', hy', hns⟩
  obtain ⟨tK, rfl⟩ := mem_compFam.mp hK
  have n1 : ∀ {x : ℕ}, x ∈ points n π A → x ∉ points n π (component n π tK) :=
    fun hx => mem_not_mem hW hK hA hKA hx
  have n2 : ∀ {x : ℕ}, x ∈ points n π B → x ∉ points n π (component n π tK) :=
    fun hx => mem_not_mem hW hK hB hKB hx
  have s1 := hW.gap _ hK A hA hKA x' hx' a ha
  have s3 := hW.gap _ hK B hB hKB b hb y' hy'
  have s2 : Sg (points n π (component n π tK)) a b := by
    rcases inn_const_of_untouched h i j hunt with hin | hout
    · right
      intro u hu
      have := hin u hu
      have e1 := n1 ha
      have e2 := n2 hb
      simp only [Set.mem_Icc] at this
      have : u ≠ a := fun e => e1 (by rw [← e]; exact hu)
      have : u ≠ b := fun e => e2 (by rw [← e]; exact hu)
      omega
    · left
      intro u hu
      have := hout u hu
      simp only [Set.mem_Icc] at this
      omega
  exact hns ((s1.trans (n1 hx') (n1 ha) (n2 hb) s2).trans (n1 hx') (n2 hb) (n2 hy') s3)

end Rev2

/-- **Merging two components.** When every gray edge is unoriented, the reversal between an even
position `2i` of one unoriented component and the even position `2j + 2` of another merges two
cycles, and afterwards `tau` is at most that of the unoriented components that do not lie on the
path between them.

Source: [A. Bergeron, J. Mixtacki and J. Stoye, *Reversal distance without hurdles and fortresses*
(Propositions 6 and 9)][bergeron2004], for the merge of two cycles and the components on the
path between the two. The bound on `tau` and the proof, in the position model, are derived here. -/
theorem exists_merge_reversal_ordered (h : SValid n π) (hno : ∀ t, ¬ IsOriented n π t)
    {A B : Finset (Fin (n + 1))} (hA : A ∈ unorientedComponents n π)
    (hB : B ∈ unorientedComponents n π) (hAB : A ≠ B) {x y : ℕ}
    (hx : x ∈ points n π A) (hy : y ∈ points n π B) (hxe : x % 2 = 0) (hye : y % 2 = 0)
    (hxy : x < y) :
    ∃ i j, i ≤ j ∧ j < n ∧
      numOrbits n π = numOrbits n (srevBlock π i j) + 2 ∧
      tau (points n (srevBlock π i j)) (unorientedComponents n (srevBlock π i j)) ≤
        tau (points n π) ((unorientedComponents n π) \
          pathSet (points n π) (compFam n π) A B) := by
  classical
  have hW := ncFam_compFam h
  have hN : (2 * n + 2) % 2 = 0 := by omega
  obtain ⟨tA, -, -, rfl⟩ := mem_unoriented.mp hA
  obtain ⟨tB, -, -, rfl⟩ := mem_unoriented.mp hB
  obtain ⟨hxN, hxc⟩ := (mem_points_component_iff h tA x).mp hx
  obtain ⟨hyN, hyc⟩ := (mem_points_component_iff h tB y).mp hy
  obtain ⟨i, hi⟩ : ∃ i, 2 * i = x := ⟨x / 2, by omega⟩
  obtain ⟨j, hj'⟩ : ∃ j, 2 * j + 2 = y := ⟨y / 2 - 1, by omega⟩
  subst hi hj'
  have hij : i ≤ j := by omega
  have hj : j < n := by omega
  have hxb : blk (2 * i) = 2 * i + 1 := by rw [blk_eq]; split_ifs; omega
  have hyb : blk (2 * j + 2) = 2 * j + 3 := by rw [blk_eq]; split_ifs; omega
  have hx1 : 2 * i + 1 ∈ points n π (component n π tA) := by
    rw [← hxb]
    exact (mem_points_component_iff h tA _).mpr ⟨blk_lt hN hxN, hxc.trans (conn_blk h hxN)⟩
  have hy1 : 2 * j + 3 ∈ points n π (component n π tB) := by
    rw [← hyb]
    exact (mem_points_component_iff h tB _).mpr ⟨blk_lt hN hyN, hyc.trans (conn_blk h hyN)⟩
  have hG := matching_gray h
  have hconn : ∀ z, (z = 2 * j + 2 ∨ z = 2 * j + 3) → z ∈ points n π (component n π tB) := by
    rintro z (rfl | rfl)
    · exact hy
    · exact hy1
  have hnr : ∀ z, (z = 2 * j + 2 ∨ z = 2 * j + 3) → z ∉ forwardOrbit (cycleStep n π) (2 * i) := by
    intro z hz hr
    have hz' := hconn z hz
    obtain ⟨hzN, hzc⟩ := (mem_points_component_iff h tB z).mp hz'
    have hc := conn_of_reach h hxN hr
    apply hAB
    exact component_eq_of_conn h (hxc.trans (hc.trans (hzc.symm hG)))
  have hn : numOrbits n π = numOrbits n (srevBlock π i j) + 2 :=
    numOrbits_srev_of_not_reach h i j hij hj (hnr _ (Or.inr rfl)) (hnr _ (Or.inl rfl))
  refine ⟨i, j, hij, hj, hn, ?_⟩
  have hsub : untouchedFam n π i j ⊆ (unorientedComponents n π) \
      pathSet (points n π) (compFam n π) (component n π tA) (component n π tB) := by
    intro K hK
    obtain ⟨hK1, hunt⟩ := mem_untouchedFam.mp hK
    refine Finset.mem_sdiff.mpr ⟨hK1, fun hmem => ?_⟩
    obtain ⟨-, hm⟩ := mem_pathSet.mp hmem
    have hAt : ∀ (tt : Fin (n + 1)), component n π tt = K → False → False := fun _ _ f => f
    rcases hm with e | e | e
    · subst e
      rcases inn_const_of_untouched h i j hunt with hin | hout
      · have := hin _ hx; simp only [Set.mem_Icc] at this; omega
      · have := hout _ hx1; simp only [Set.mem_Icc] at this; omega
    · subst e
      rcases inn_const_of_untouched h i j hunt with hin | hout
      · have := hin _ hy1; simp only [Set.mem_Icc] at this; omega
      · have := hout _ hy; simp only [Set.mem_Icc] at this; omega
    · exact not_sep_untouched h (unoriented_subset hK1) (mem_compFam.mpr ⟨tA, rfl⟩)
        (mem_compFam.mpr ⟨tB, rfl⟩)
        (fun e => by
          subst e
          rcases inn_const_of_untouched h i j hunt with hin | hout
          · have := hin _ hx; simp only [Set.mem_Icc] at this; omega
          · have := hout _ hx1; simp only [Set.mem_Icc] at this; omega)
        (fun e => by
          subst e
          rcases inn_const_of_untouched h i j hunt with hin | hout
          · have := hin _ hy1; simp only [Set.mem_Icc] at this; omega
          · have := hout _ hy; simp only [Set.mem_Icc] at this; omega)
        hunt hx1 hy (by omega) rfl rfl e
  have hs := subset_untouched_of_unoriented h hij hj hno
  have h1 := tau_srev_le_untouched h hij hj hs
  have h2 := tau_mono hW (fun K hK => unoriented_subset (Finset.mem_sdiff.mp hK).1) hsub
  omega

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
