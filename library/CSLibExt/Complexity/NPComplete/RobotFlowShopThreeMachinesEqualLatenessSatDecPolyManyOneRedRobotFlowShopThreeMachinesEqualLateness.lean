/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLatenessDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to the three-machine robot flow shop with equal processing times

The theorem `satDec_polyManyOneRed_robotFlowShopThreeMachinesEqualLateness` reduces SAT via
SUBSET-SUM and PARTITION. Two jobs constrain the item transports to two windows of equal length.
A partition packs the transports into these windows. Conversely, their disjointness bounds the
sum on each side, and the total transport length forces equality.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness

open RobotFlowShopThreeMachinesEqualReleaseMakespan (IsEqualRobotSchedule)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open scoped BigOperators

private def gapEnd (p padding : ℕ) : ℕ := p + padding + p + 1

private def horizon (p padding : ℕ) : ℕ := gapEnd p padding + p

private def itemDue (p padding : ℕ) : ℕ := horizon p padding + padding

private def blockerLength (p padding : ℕ) : ℕ := itemDue p padding + 1

private def blockerDue (p padding : ℕ) : ℕ :=
  horizon p padding + blockerLength p padding + p + p

private def item (d x : ℕ) : ℕ × ℕ × ℕ := (x, 0, d)

private def makeInstance (w : List ℕ) (p padding : ℕ) :
    RobotFlowShopThreeMachinesEqualLatenessInstance :=
  ((padding, 1, horizon p padding) ::
    (blockerLength p padding, 0, blockerDue p padding) :: w.map (item (itemDue p padding)),
    p, (0, 0))

private def withSpecial {α : Type} {n : ℕ} (anchor blocker : α) (items : Fin n → α) :
    Fin (n + 2) → α :=
  Fin.cases anchor (Fin.cases blocker items)

@[simp] private theorem special_anchor {α : Type} {n : ℕ} (a b : α) (f : Fin n → α) :
    withSpecial a b f 0 = a := rfl

@[simp] private theorem special_blocker {α : Type} {n : ℕ} (a b : α) (f : Fin n → α) :
    withSpecial a b f (0 : Fin (n + 1)).succ = b := rfl

@[simp] private theorem special_item {α : Type} {n : ℕ} (a b : α) (f : Fin n → α)
    (j : Fin n) : withSpecial a b f j.succ.succ = f j := rfl

private theorem forall_jobs {n : ℕ} {P : Fin (n + 2) → Prop} :
    (∀ j, P j) ↔ P 0 ∧ P (0 : Fin (n + 1)).succ ∧ ∀ j : Fin n, P j.succ.succ := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ]

private theorem feasible_cast (inst : RobotFlowShopThreeMachinesEqualLatenessInstance)
    {m : ℕ} (h : inst.1.length = m) :
    RobotFlowShopThreeMachinesEqualLatenessFeasible inst ↔
      ∃ a b c e f : Fin m → ℕ, IsEqualRobotSchedule inst.2.1
        (fun j => firstTransport inst (j.cast h.symm))
        (fun j => secondTransport inst (j.cast h.symm)) a b c e f ∧
        ∀ j, f j + inst.2.1 + inst.2.2.2 ≤ dueDate inst (j.cast h.symm) + inst.2.2.1 := by
  subst m
  rfl

private theorem makeInstance_feasible (w : List ℕ) (p padding : ℕ) :
    RobotFlowShopThreeMachinesEqualLatenessFeasible (makeInstance w p padding) ↔
      ∃ a b c e f : Fin (w.length + 2) → ℕ,
        IsEqualRobotSchedule p (withSpecial padding (blockerLength p padding) w.get)
          (withSpecial 1 0 (fun _ => 0)) a b c e f ∧
        ∀ j, f j + p ≤
          withSpecial (horizon p padding) (blockerDue p padding)
            (fun _ => itemDue p padding) j := by
  have h : (makeInstance w p padding).1.length = w.length + 2 := by simp [makeInstance]
  have data (j : Fin (w.length + 2)) :
      (makeInstance w p padding).1.get (j.cast h.symm) =
        withSpecial (padding, 1, horizon p padding)
          (blockerLength p padding, 0, blockerDue p padding)
          (item (itemDue p padding) ∘ w.get) j := by
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        change (w.map (item (itemDue p padding)))[k.val]'(by simp) =
          item (itemDue p padding) w[k.val]
        exact List.getElem_map _
  rw [feasible_cast _ h]
  have h₁ : (fun j => firstTransport (makeInstance w p padding) (j.cast h.symm)) =
      withSpecial padding (blockerLength p padding) w.get := by
    funext j
    rw [firstTransport, data]
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  have h₂ : (fun j => secondTransport (makeInstance w p padding) (j.cast h.symm)) =
      withSpecial 1 0 (fun _ => 0) := by
    funext j
    rw [secondTransport, data]
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  have hd (j : Fin (w.length + 2)) : dueDate (makeInstance w p padding) (j.cast h.symm) =
      withSpecial (horizon p padding) (blockerDue p padding) (fun _ => itemDue p padding) j := by
    rw [dueDate, data]
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [h₁, h₂]
  simp only [hd]
  rfl

private theorem disjoint_of_end_le {a b c d : ℕ} (h : b ≤ c) :
    Disjoint (Finset.Ico a b) (Finset.Ico c d) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    ((Finset.mem_Ico.mp hi).2.trans_le h).not_ge (Finset.mem_Ico.mp hj).1

private theorem end_le_or_end_le {a b x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hd : Disjoint (Finset.Ico a (a + x)) (Finset.Ico b (b + y))) :
    a + x ≤ b ∨ b + y ≤ a := by
  by_contra! h
  exact (Finset.disjoint_left.mp hd) (a := max a b)
    (Finset.mem_Ico.mpr (by omega)) (Finset.mem_Ico.mpr (by omega))

private theorem sum_le_window {n : ℕ} (s : Finset (Fin n)) (b w : Fin n → ℕ) (lo hi : ℕ)
    (hd : (s : Set (Fin n)).PairwiseDisjoint (fun j => Finset.Ico (b j) (b j + w j)))
    (hsub : ∀ j ∈ s, Finset.Ico (b j) (b j + w j) ⊆ Finset.Ico lo hi) :
    ∑ j ∈ s, w j ≤ hi - lo := by
  have h := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)
  rw [Finset.card_biUnion hd] at h
  simpa using h

private theorem pairwise_special {n : ℕ} {S : Fin (n + 2) → Finset ℕ}
    (hab : Disjoint (S 0) (S (0 : Fin (n + 1)).succ))
    (hai : ∀ i : Fin n, Disjoint (S 0) (S i.succ.succ))
    (hbi : ∀ i : Fin n, Disjoint (S (0 : Fin (n + 1)).succ) (S i.succ.succ))
    (hii : ∀ i j : Fin n, i ≠ j → Disjoint (S i.succ.succ) (S j.succ.succ)) :
    ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
  refine forall_jobs.mpr ?_
  refine ⟨forall_jobs.mpr ⟨by simp, fun _ => hab, fun j _ => hai j⟩,
    forall_jobs.mpr ⟨fun _ => hab.symm, by simp, fun j _ => hbi j⟩, fun i =>
    forall_jobs.mpr ⟨fun _ => (hai i).symm, fun _ => (hbi i).symm, fun j h =>
      hii i j (fun e => h (congrArg (fun k : Fin n => k.succ.succ) e))⟩⟩

private theorem schedule_to_windows (w : List ℕ) (p padding : ℕ)
    (hp : 0 < p) (hpad : (w.length + 1) * p ≤ padding)
    (hf : RobotFlowShopThreeMachinesEqualLatenessFeasible (makeInstance w p padding)) :
    ∃ s : Finset (Fin w.length), (∑ j ∈ s, w.get j) ≤ p ∧
      (∑ j ∈ sᶜ, w.get j) ≤ p := by
  classical
  obtain ⟨a, b, c, e, f, ⟨hseq, _, _, _, hfirst, _, hcross⟩, hdeadline⟩ :=
    (makeInstance_feasible w p padding).mp hf
  let q : Fin (w.length + 2) := (0 : Fin (w.length + 1)).succ
  have hpos : 0 < padding := by
    have := Nat.mul_le_mul_right p (show 1 ≤ w.length + 1 by omega)
    omega
  have hanchor := hseq 0
  have hda := hdeadline 0
  simp only [special_anchor, horizon, gapEnd] at hanchor hda
  have hb₀ : b 0 = p := by omega
  have he₀ : e 0 = p + padding + p := by omega
  have hblock := hseq q
  have hdb := hdeadline q
  simp only [q, special_blocker] at hblock hdb
  have hqmax : b q ≤ horizon p padding := by
    unfold blockerDue at hdb
    simp only [q]
    omega
  let start (j : Fin w.length) := b j.succ.succ
  have orders (j : Fin w.length) (hj : 0 < w.get j) :
      p + padding ≤ start j ∧ start j + w.get j ≤ horizon p padding ∧
        (start j + w.get j ≤ p + padding + p ∨ gapEnd p padding ≤ start j) := by
    have hjseq := hseq j.succ.succ
    have hjdue := hdeadline j.succ.succ
    have hl := hfirst 0 j.succ.succ (Fin.succ_ne_zero _).symm
    have hr := hcross j.succ.succ 0
    have hb := hfirst j.succ.succ q ((Fin.succ_injective _).ne (Fin.succ_ne_zero j))
    simp only [special_item, special_anchor, hb₀, he₀] at hjseq hjdue hl hr
    simp only [q, special_item, special_blocker] at hb
    have h₁ := end_le_or_end_le hpos hj hl
    have h₂ := end_le_or_end_le hj (by decide : 0 < 1) hr
    have h₃ := end_le_or_end_le hj (show 0 < blockerLength p padding from Nat.zero_lt_succ _) hb
    simp only [blockerLength] at h₃
    simp only [q] at hqmax
    simp only [start, gapEnd]
    omega
  let s := Finset.univ.filter (fun j : Fin w.length => start j + w.get j ≤ p + padding + p)
  have disjoint (t : Finset (Fin w.length)) :
      (t : Set (Fin w.length)).PairwiseDisjoint
        (fun j => Finset.Ico (start j) (start j + w.get j)) := by
    intro i _ j _ hij
    simpa only [special_item, start] using hfirst i.succ.succ j.succ.succ (by simpa using hij)
  refine ⟨s, ?_, ?_⟩
  · have h := sum_le_window s start w.get (p + padding) (p + padding + p) (disjoint s)
      (fun j hj => by
        by_cases hzero : w.get j = 0
        · rw [hzero, Nat.add_zero, Finset.Ico_self]
          exact Finset.empty_subset _
        · exact Finset.Ico_subset_Ico (orders j (by omega)).1 (Finset.mem_filter.mp hj).2)
    simpa using h
  · have h := sum_le_window sᶜ start w.get (gapEnd p padding) (horizon p padding) (disjoint sᶜ)
      (fun j hj => by
        by_cases hzero : w.get j = 0
        · rw [hzero, Nat.add_zero, Finset.Ico_self]
          exact Finset.empty_subset _
        · obtain ⟨_, hend, hor⟩ := orders j (by omega)
          have hs : ¬start j + w.get j ≤ p + padding + p := by simpa [s] using hj
          exact Finset.Ico_subset_Ico (hor.resolve_left hs) hend)
    simpa [horizon] using h

private theorem prefix_add_le {n : ℕ} (w : Fin n → ℕ) (s t : Finset (Fin n))
    {i : Fin n} (hit : i ∈ t) (hst : s.filter (· < i) ⊆ t) :
    (∑ j ∈ s.filter (· < i), w j) + w i ≤ ∑ j ∈ t, w j := by
  have hsub : insert i (s.filter (· < i)) ⊆ t := Finset.insert_subset hit hst
  have h := Finset.sum_le_sum_of_subset (f := w) hsub
  simpa [Finset.sum_insert, add_comm] using h

private theorem windows_to_schedule (w : List ℕ) (p padding : ℕ)
    (hpad : (w.length + 1) * p ≤ padding)
    (s : Finset (Fin w.length)) (hs : (∑ j ∈ s, w.get j) ≤ p)
    (ht : (∑ j ∈ sᶜ, w.get j) ≤ p) :
    RobotFlowShopThreeMachinesEqualLatenessFeasible (makeInstance w p padding) := by
  classical
  let side (j : Fin w.length) := if j ∈ s then s else sᶜ
  let base (j : Fin w.length) := if j ∈ s then p + padding else gapEnd p padding
  let start (j : Fin w.length) := base j + ∑ k ∈ (side j).filter (· < j), w.get k
  have memSide (j : Fin w.length) : j ∈ side j := by
    by_cases h : j ∈ s <;> simp [side, h]
  have finish (j : Fin w.length) : start j + w.get j ≤ base j + p := by
    have h := prefix_add_le w.get (side j) (side j) (memSide j)
      (Finset.filter_subset _ _)
    have h' : ∑ k ∈ side j, w.get k ≤ p := by
      by_cases hj : j ∈ s
      · simpa only [side, hj, ↓reduceIte] using hs
      · simpa only [side, hj, ↓reduceIte] using ht
    unfold start
    omega
  have startBound (j : Fin w.length) : p + padding ≤ start j := by
    have hb : p + padding ≤ base j := by
      unfold base gapEnd
      split <;> omega
    unfold start
    omega
  have finishBound (j : Fin w.length) : start j + w.get j ≤ horizon p padding := by
    have h := finish j
    simp only [base, horizon, gapEnd] at h ⊢
    split at h <;> omega
  have before {i j : Fin w.length} (hij : i < j) (hside : (i ∈ s ↔ j ∈ s)) :
      start i + w.get i ≤ start j := by
    have hsides : side i = side j := if_congr hside rfl rfl
    have hbases : base i = base j := if_congr hside rfl rfl
    have h := prefix_add_le w.get (side i) ((side j).filter (· < j))
      (Finset.mem_filter.mpr ⟨hsides ▸ memSide i, hij⟩) (fun k hk => by
        obtain ⟨hk, hki⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hsides ▸ hk, hki.trans hij⟩)
    unfold start
    omega
  have separated {i j : Fin w.length} (hi : i ∈ s) (hj : j ∉ s) :
      start i + w.get i ≤ start j := by
    have h := finish i
    have h' : base j ≤ start j := Nat.le_add_right _ _
    simp only [base, hi, hj, ↓reduceIte, gapEnd] at h h'
    omega
  let H := horizon p padding
  let L := blockerLength p padding
  let a := withSpecial 0 ((w.length + 1) * p) (fun j : Fin w.length => (j.val + 1) * p)
  let b := withSpecial p H start
  let c := withSpecial (p + padding) (H + L) (fun j : Fin w.length => H + j.val * p)
  let e := withSpecial (p + padding + p) (H + L + p)
    (fun j : Fin w.length => H + (j.val + 1) * p)
  let f := withSpecial (gapEnd p padding) (H + L + p)
    (fun j : Fin w.length => H + (j.val + 1) * p)
  have padded (j : Fin w.length) : (j.val + 2) * p ≤ padding :=
    (Nat.mul_le_mul_right p (by have := j.isLt; omega)).trans hpad
  have numOrder {i j : Fin w.length} (h : i < j) (k : ℕ) :
      (i.val + k + 1) * p ≤ (j.val + k) * p :=
    Nat.mul_le_mul_right p (by have : i.val < j.val := h; omega)
  have hcblock (j : Fin w.length) : H + (j.val + 2) * p ≤ H + L := by
    have h := padded j
    simp only [L, blockerLength, itemDue, H]
    omega
  apply (makeInstance_feasible w p padding).mpr
  refine ⟨a, b, c, e, f, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine forall_jobs.mpr ?_
    refine ⟨?_, ?_, fun j => ?_⟩
    · simp [a, b, c, e, f, gapEnd]
    · simp only [a, b, c, e, f, special_blocker, Nat.add_zero, le_refl, and_true]
      simp only [H, horizon, gapEnd]
      omega
    · have h₁ := padded j
      have h₂ := startBound j
      have h₃ := finishBound j
      simp [Nat.add_mul] at h₁
      simp only [a, b, c, e, f, H, special_item, Nat.add_zero, le_refl, and_true, Nat.add_mul]
      omega
  · apply pairwise_special
    · simp only [a, special_anchor, special_blocker]
      exact disjoint_of_end_le (by simpa using
        (Nat.mul_le_mul_right p (show 1 ≤ w.length + 1 by omega)))
    · intro j
      simp only [a, special_anchor, special_item]
      exact disjoint_of_end_le (by simpa using
        (Nat.mul_le_mul_right p (show 1 ≤ j.val + 1 by omega)))
    · intro j
      simp only [a, special_blocker, special_item]
      apply Disjoint.symm
      apply disjoint_of_end_le
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right p (by have := j.isLt; omega)
    · intro i j hij
      simp only [a, special_item]
      rcases lt_or_gt_of_ne hij with h | h
      · exact disjoint_of_end_le (by simpa [Nat.add_mul] using numOrder h 1)
      · exact (disjoint_of_end_le (by simpa [Nat.add_mul] using numOrder h 1)).symm
  · apply pairwise_special
    · simp only [c, special_anchor, special_blocker]
      exact disjoint_of_end_le (by simp only [H, horizon, gapEnd]; omega)
    · intro j
      simp only [c, special_anchor, special_item]
      exact disjoint_of_end_le (by simp only [H, horizon, gapEnd]; omega)
    · intro j
      simp only [c, special_blocker, special_item]
      exact (disjoint_of_end_le (by have h := hcblock j; simp [Nat.add_mul] at h; omega)).symm
    · intro i j hij
      simp only [c, special_item]
      rcases lt_or_gt_of_ne hij with h | h
      · exact disjoint_of_end_le (by have h' := numOrder h 0; simp [Nat.add_mul] at h'; omega)
      · exact (disjoint_of_end_le
          (by have h' := numOrder h 0; simp [Nat.add_mul] at h'; omega)).symm
  · apply pairwise_special
    · simp only [f, special_anchor, special_blocker]
      exact disjoint_of_end_le (by simp only [H, horizon]; omega)
    · intro j
      simp only [f, special_anchor, special_item]
      exact disjoint_of_end_le (by simp [H, horizon])
    · intro j
      simp only [f, special_blocker, special_item]
      exact (disjoint_of_end_le (by have h := hcblock j; simp [Nat.add_mul] at h ⊢; omega)).symm
    · intro i j hij
      simp only [f, special_item]
      rcases lt_or_gt_of_ne hij with h | h
      · exact disjoint_of_end_le (by have h' := numOrder h 1; simp [Nat.add_mul] at h' ⊢; omega)
      · exact (disjoint_of_end_le
          (by have h' := numOrder h 1; simp [Nat.add_mul] at h' ⊢; omega)).symm
  · apply pairwise_special
    · simp only [b, special_anchor, special_blocker]
      exact disjoint_of_end_le (by simp only [H, horizon, gapEnd]; omega)
    · intro j
      simpa only [b, special_anchor, special_item] using disjoint_of_end_le (startBound j)
    · intro j
      simpa only [b, special_blocker, special_item] using (disjoint_of_end_le (finishBound j)).symm
    · intro i j hij
      simp only [b, special_item]
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
      · rcases lt_or_gt_of_ne hij with h | h
        · exact disjoint_of_end_le (before h (iff_of_true hi hj))
        · exact (disjoint_of_end_le (before h (iff_of_true hj hi))).symm
      · exact disjoint_of_end_le (separated hi hj)
      · exact (disjoint_of_end_le (separated hj hi)).symm
      · rcases lt_or_gt_of_ne hij with h | h
        · exact disjoint_of_end_le (before h (iff_of_false hi hj))
        · exact (disjoint_of_end_le (before h (iff_of_false hj hi))).symm
  · apply pairwise_special <;>
      simp only [special_blocker, special_item, Nat.add_zero, Finset.Ico_self,
        Finset.disjoint_empty_right, implies_true]
  · intro i
    refine forall_jobs.mpr ⟨?_, ?_, ?_⟩
    · revert i
      refine forall_jobs.mpr ⟨?_, ?_, fun i => ?_⟩
      · simp only [b, e, special_anchor]
        exact disjoint_of_end_le (by omega)
      · simp only [b, e, special_anchor, special_blocker]
        exact (disjoint_of_end_le (by simp only [H, horizon, gapEnd]; omega)).symm
      · simp only [b, e, special_anchor, special_item]
        by_cases hi : i ∈ s
        · apply disjoint_of_end_le
          have h := finish i
          simpa [base, hi] using h
        · apply Disjoint.symm
          apply disjoint_of_end_le
          simp [start, base, hi, gapEnd]
    · simp only [special_blocker, Nat.add_zero, Finset.Ico_self, Finset.disjoint_empty_right]
    · intro j
      simp only [special_item, Nat.add_zero, Finset.Ico_self, Finset.disjoint_empty_right]
  · refine forall_jobs.mpr ?_
    refine ⟨?_, ?_, fun j => ?_⟩
    · simp [f, horizon]
    · exact le_rfl
    · have h := padded j
      simp [Nat.add_mul] at h
      simp only [f, H, special_item, itemDue, Nat.add_mul, Nat.one_mul]
      omega

private theorem accept_instance (w : List ℕ) (p padding : ℕ) (hp : 0 < p) :
    robotFlowShopThreeMachinesEqualLatenessDec (bitEncode (makeInstance w p padding)) = true ↔
      RobotFlowShopThreeMachinesEqualLatenessFeasible (makeInstance w p padding) := by
  simp only [robotFlowShopThreeMachinesEqualLatenessDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact and_iff_right ⟨hp, by simp [makeInstance]⟩

private theorem accept_partition (as : List ℕ) (hp : 0 < as.sum) :
    robotFlowShopThreeMachinesEqualLatenessDec
      (bitEncode (makeInstance (as.map (· * 2)) as.sum ((as.length + 1) * as.sum))) = true ↔
      Partition.PartitionFeasible as := by
  classical
  let w := as.map (· * 2)
  let p := as.sum
  have hmap : (List.finRange w.length).map w.get = w := List.map_get_finRange w
  have hsub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange w.length) w.get p
  rw [hmap] at hsub
  simp only [List.mem_finRange, implies_true, true_and] at hsub
  have hsum : ∑ j : Fin w.length, w.get j = p * 2 := by
    rw [← List.sum_ofFn, List.ofFn_get]
    simpa [w, p] using List.sum_map_mul_right as id 2
  change robotFlowShopThreeMachinesEqualLatenessDec
    (bitEncode (makeInstance w p ((as.length + 1) * p))) = true ↔ _
  rw [accept_instance w p _ hp, Partition.feasible_iff_doubled_sublist, hsub]
  have hpad : (w.length + 1) * p ≤ (as.length + 1) * p := by simp [w]
  constructor
  · intro h
    obtain ⟨s, hs, ht⟩ := schedule_to_windows w p _ hp hpad h
    have he := Finset.sum_add_sum_compl s w.get
    rw [hsum] at he
    exact ⟨s, by omega⟩
  · rintro ⟨s, hs⟩
    have he := Finset.sum_add_sum_compl s w.get
    rw [hsum, hs] at he
    exact windows_to_schedule w p _ hpad s hs.le (by omega)

private theorem accept_zero :
    robotFlowShopThreeMachinesEqualLatenessDec (bitEncode (makeInstance [] 1 1)) = true := by
  classical
  apply (accept_instance [] 1 1 (by decide)).mpr
  exact windows_to_schedule [] 1 1 (by decide) ∅ (by simp) (by simp)

-- The input to this stage consists of the binary capacity followed by the framed item lengths.
private def itemCount (x : List Bool) : ℕ := (marks [false] (afterFrame x)).length

private theorem polyItemCount : PolyCount itemCount :=
  PolyCount.length (polyAfterFrame.comp (polyBlocks _ _ _))

private def plusBits (a b : List Bool) : List Bool := encodeNat (decodeNat a + decodeNat b)

private def paddingBits (x : List Bool) : List Bool :=
  encodeNat ((itemCount x + 1) * decodeNat (firstFrame x))

private theorem polyPaddingBits : IsPolyTime paddingBits := by
  unfold paddingBits
  simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
    (polyEncodeMul (polyItemCount.add (PolyCount.const 1)).binary polyFirstFrame)

private def horizonBits (x : List Bool) : List Bool :=
  let p := firstFrame x
  plusBits (plusBits (plusBits (plusBits p (paddingBits x)) p) (encodeNat 1)) p

private theorem polyHorizonBits : IsPolyTime horizonBits :=
  let hp := polyFirstFrame
  polyEncodeAdd (polyEncodeAdd (polyEncodeAdd (polyEncodeAdd hp polyPaddingBits) hp)
    (polyConst (encodeNat 1))) hp

private def deadlineBits (x : List Bool) : List Bool :=
  plusBits (horizonBits x) (paddingBits x)

private theorem polyDeadlineBits : IsPolyTime deadlineBits :=
  polyEncodeAdd polyHorizonBits polyPaddingBits

private def blockerBits (x : List Bool) : List Bool :=
  plusBits (deadlineBits x) (encodeNat 1)

private theorem polyBlockerBits : IsPolyTime blockerBits :=
  polyEncodeAdd polyDeadlineBits (polyConst (encodeNat 1))

private def blockerDueBits (x : List Bool) : List Bool :=
  plusBits (plusBits (plusBits (horizonBits x) (blockerBits x)) (firstFrame x)) (firstFrame x)

private theorem polyBlockerDueBits : IsPolyTime blockerDueBits :=
  let hp := polyFirstFrame
  polyEncodeAdd (polyEncodeAdd (polyEncodeAdd polyHorizonBits polyBlockerBits) hp) hp

private def jobFrame (u v d : List Bool) : List Bool :=
  delimit (delimit u ++ (delimit v ++ d))

private theorem polyJobFrame {u v d : List Bool → List Bool}
    (hu : IsPolyTime u) (hv : IsPolyTime v) (hd : IsPolyTime d) :
    IsPolyTime (fun x => jobFrame (u x) (v x) (d x)) :=
  (polyPack hu (polyPack hv hd)).comp polyDelimit

private def itemFrame (x : List Bool) (j : ℕ) : List Bool :=
  jobFrame (firstFrame (afterFrame^[j] (afterFrame x))) [] (deadlineBits x)

private theorem polyItemFrames :
    IsPolyTime (fun x => (List.range (itemCount x)).flatMap (itemFrame x)) := by
  apply polyFlatMapRange polyItemCount
  exact polyJobFrame
    ((polyCountIterate polyAfterFrame length_afterFrame_le (PolyCount.length polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)).comp polyFirstFrame)
    (polyConst []) (polyAfterFrame.comp polyDeadlineBits)

private def fillSchedule (x : List Bool) : List Bool :=
  delimit (jobFrame (paddingBits x) (encodeNat 1) (horizonBits x) ++
    (jobFrame (blockerBits x) [] (blockerDueBits x) ++
      (List.range (itemCount x)).flatMap (itemFrame x))) ++
    (delimit (firstFrame x) ++ [false])

private theorem polyFillSchedule : IsPolyTime fillSchedule :=
  polyPack (polyAppend (polyJobFrame polyPaddingBits (polyConst (encodeNat 1)) polyHorizonBits)
    (polyAppend (polyJobFrame polyBlockerBits (polyConst []) polyBlockerDueBits) polyItemFrames))
    (polyPack polyFirstFrame (polyConst [false]))

private theorem capacity_encode (w : List ℕ) (p : ℕ) :
    firstFrame (Karp.encodeSS w p) = encodeNat p := by
  rw [Karp.encodeSS, firstFrame_delimit]

private theorem weights_encode (w : List ℕ) (p : ℕ) :
    afterFrame (Karp.encodeSS w p) = w.flatMap (fun a => delimit (encodeNat a)) := by
  rw [Karp.encodeSS, afterFrame_delimit]

private theorem itemCount_encode (w : List ℕ) (p : ℕ) :
    itemCount (Karp.encodeSS w p) = w.length := by
  have h := marks_frames (w.map encodeNat) [false]
  rw [List.flatten_replicate_singleton, List.length_map] at h
  unfold itemCount
  rw [weights_encode]
  simpa only [List.flatMap_def, List.map_map, Function.comp_def, List.length_replicate] using
    congrArg List.length h

private theorem weight_at (w : List ℕ) (j : Fin w.length) :
    firstFrame (afterFrame^[j.val] (w.flatMap fun a => delimit (encodeNat a))) =
      encodeNat (w.get j) := by
  induction w with
  | nil => exact j.elim0
  | cons a w ih =>
    refine Fin.cases (by simp) (fun k => ?_) j
    simpa [Function.iterate_succ_apply, List.flatMap_cons] using ih k

private theorem frame_items (w : List ℕ) (p : ℕ) :
    (List.range (itemCount (Karp.encodeSS w p))).flatMap (itemFrame (Karp.encodeSS w p)) =
      bitEncode (w.map (item (itemDue p ((w.length + 1) * p)))) := by
  let d := itemDue p ((w.length + 1) * p)
  have frame (j : Fin w.length) :
      itemFrame (Karp.encodeSS w p) j = delimit (bitEncode (item d (w.get j))) := by
    simp only [itemFrame, deadlineBits, horizonBits, paddingBits, plusBits, itemCount_encode,
      weights_encode, capacity_encode, weight_at, decode_encodeNat]
    rfl
  rw [itemCount_encode, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  calc
    _ = (List.finRange w.length).flatMap (fun j => delimit (bitEncode (item d (w.get j)))) :=
      List.flatMap_congr fun j _ => frame j
    _ = w.flatMap (fun v => delimit (bitEncode (item d v))) := by
      conv_rhs => rw [← List.map_get_finRange w, List.flatMap_map]
    _ = _ := by
      simp only [PolyRaw.encode_list, List.flatMap_def, List.map_map, Function.comp_def, d]

private theorem fillSchedule_eq (w : List ℕ) (p : ℕ) :
    fillSchedule (Karp.encodeSS w p) =
      bitEncode (makeInstance w p ((w.length + 1) * p)) := by
  rw [fillSchedule, frame_items]
  simp only [blockerDueBits, blockerBits, deadlineBits, horizonBits, paddingBits, plusBits,
    itemCount_encode, capacity_encode, decode_encodeNat]
  simp only [makeInstance, PolyRaw.encode_pair, PolyRaw.encode_cons,
    BinaryNatEncoding.bitEncode_nat, blockerDue, blockerLength, itemDue, horizon, gapEnd, jobFrame]
  rfl

private def robotBits (x : List Bool) : List Bool :=
  if (firstFrame x).isEmpty then bitEncode (makeInstance [] 1 1) else fillSchedule x

private theorem polyRobotBits : IsPolyTime robotBits :=
  polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst _) polyFillSchedule

private theorem robotBits_correct (as : List ℕ) :
    robotFlowShopThreeMachinesEqualLatenessDec
      (robotBits (Karp.encodeSS (as.map (· * 2)) as.sum)) = true ↔
      Partition.PartitionFeasible as := by
  rw [robotBits, capacity_encode]
  by_cases h : as.sum = 0
  · have he : encodeNat as.sum = [] := h ▸ rfl
    simp only [he, List.isEmpty_nil, ↓reduceIte, accept_zero, true_iff]
    exact ⟨[], List.nil_sublist _, by simp [h]⟩
  · have he : ¬encodeNat as.sum = [] := fun he => h (by
      simpa only [decode_encodeNat] using
        congrArg decodeNat (show encodeNat as.sum = encodeNat 0 from he))
    simp only [List.isEmpty_iff, he, ↓reduceIte, fillSchedule_eq, List.length_map]
    exact accept_partition as (by omega)

private def reduce (x : List Bool) : List Bool :=
  robotBits (Partition.reduceToSubsetSum (Partition.reduceFromSubsetSum x))

private theorem reduce_correct (x : List Bool) :
    Karp.subsetSumDec x = robotFlowShopThreeMachinesEqualLatenessDec (reduce x) := by
  have hencode : ∃ as : List ℕ, Partition.reduceFromSubsetSum x = bitEncode as := by
    unfold Partition.reduceFromSubsetSum
    rcases Karp.SSVerify.decodeSS x with _ | ⟨as, t⟩
    · exact ⟨[1], rfl⟩
    · exact ⟨Partition.fromSubsetSum as t, rfl⟩
  obtain ⟨as, has⟩ := hencode
  rw [Partition.reduceFromSubsetSum_correct, reduce, has, Partition.reduceToSubsetSum,
    bitDecode_bitEncode, Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  exact (robotBits_correct as).symm

/-- **SAT reduces to ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAXIMUM LATENESS
`F3;R1|p_ij=p;t_ik|L_max`.** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem satDec_polyManyOneRed_robotFlowShopThreeMachinesEqualLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesEqualLatenessDec := by
  obtain ⟨f, hf, he⟩ := Karp.subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP
  have hr : IsPolyTime reduce :=
    (Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyRobotBits
  exact ⟨reduce ∘ f, hf.comp hr, fun x => (he x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualLateness
