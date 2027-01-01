/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLatenessDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Order.Interval.Finset.Nat

/-!
# SAT reduces to two-machine open-shop maximum lateness

This module proves `satDec_polyManyOneRed_twoProcessorOpenShopMaximumLateness`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness

section Helpers

open TwoProcessorFlowShopMaximumLateness
  (TwoProcessorFlowShopMaximumLatenessInstance Job time₁ time₂ dueDate WellFormed)
open BitstringEncoding

-- The first job separates the windows. The second job forces its machine order.
private def gadget (as : List ℕ) (b : ℕ) : TwoProcessorFlowShopMaximumLatenessInstance :=
  ((1, b, b + 1) :: (0, b + 1, 2 * b + 1) :: as.map (fun a => (a, 0, 2 * b + 1)), (0, 0))

private theorem gadget_length (as : List ℕ) (b : ℕ) :
    (gadget as b).1.length = as.length + 2 := by
  simp [gadget]

private def separator {as : List ℕ} {b : ℕ} : Job (gadget as b) :=
  ⟨0, by rw [gadget_length]; omega⟩

private def blocker {as : List ℕ} {b : ℕ} : Job (gadget as b) :=
  ⟨1, by rw [gadget_length]; omega⟩

private def item {as : List ℕ} {b : ℕ} (j : Fin as.length) : Job (gadget as b) :=
  ⟨j.val + 1 + 1, by rw [gadget_length]; have := j.isLt; omega⟩

private theorem item_data (as : List ℕ) (b : ℕ) (j : Fin as.length) :
    time₁ (gadget as b) (item j) = as.get j ∧ time₂ (gadget as b) (item j) = 0 ∧
      dueDate (gadget as b) (item j) = 2 * b + 1 := by
  simp [time₁, time₂, dueDate, gadget, item]

private theorem job_cases (as : List ℕ) (b : ℕ) (j : Job (gadget as b)) :
    j = separator ∨ j = blocker ∨ ∃ k, j = item k := by
  by_cases h₀ : j.val = 0
  · exact Or.inl (Fin.ext h₀)
  by_cases h₁ : j.val = 1
  · exact Or.inr (Or.inl (Fin.ext h₁))
  have hj : j.val < as.length + 2 := gadget_length as b ▸ j.isLt
  refine Or.inr (Or.inr ⟨⟨j.val - 2, by omega⟩, Fin.ext ?_⟩)
  change j.val = j.val - 2 + 1 + 1
  omega

-- Disjoint half-open intervals contained in [lo, hi) have total length at most hi - lo.
private theorem capacity {idx : Finset ℕ} {t a : ℕ → ℕ} {lo hi : ℕ}
    (hlo : ∀ j ∈ idx, lo ≤ t j) (hhi : ∀ j ∈ idx, t j + a j ≤ hi)
    (hsep : ∀ j ∈ idx, ∀ k ∈ idx, j < k →
      t j + a j ≤ t k ∨ t k + a k ≤ t j) :
    idx.sum a ≤ hi - lo := by
  let slots (j : ℕ) := Finset.Ico (t j) (t j + a j)
  have hd : (idx : Set ℕ).PairwiseDisjoint slots := by
    intro j hj k hk hne
    have hsep' : t j + a j ≤ t k ∨ t k + a k ≤ t j := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsep j hj k hk hlt
      · exact (hsep k hk j hj hgt).symm
    apply Finset.disjoint_left.mpr
    intro z hz hzk
    have hz' := Finset.mem_Ico.mp hz
    have hzk' := Finset.mem_Ico.mp hzk
    omega
  have hsub : idx.biUnion slots ⊆ Finset.Ico lo hi := by
    intro z hz
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hz
    exact Finset.mem_Ico.mpr ⟨(hlo j hj).trans h₁, h₂.trans_le (hhi j hj)⟩
  simpa [Finset.card_biUnion hd, slots] using Finset.card_le_card hsub

private theorem map_range_getD (as : List ℕ) :
    (List.range as.length).map (fun j => as.getD j 0) = as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.getD_cons_zero,
      List.map_map, Function.comp_def, List.getD_cons_succ, ih]

private theorem sum_range_getD (as : List ℕ) :
    (Finset.range as.length).sum (fun j => as.getD j 0) = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero, List.sum_cons, ih, Nat.add_comm]


private theorem gadget_backward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : TwoProcessorOpenShopMaximumLatenessFeasible (gadget as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  by_cases hb : b = 0
  · exact ⟨[], List.nil_sublist _, hb.symm⟩
  obtain ⟨s₁, s₂, hm₁, hm₂, hj, hd⟩ := h
  have hsep : s₁ separator = b := by
    have hjob := hj separator
    have hfirst := hd separator
    have hsecond := (hd blocker).2
    have hmachine := hm₂ separator blocker (by
      intro h
      have he := congrArg Fin.val h
      change 0 = 1 at he
      omega)
    change s₁ separator + 1 ≤ s₂ separator ∨ s₂ separator + b ≤ s₁ separator at hjob
    change s₁ separator + 1 + 0 ≤ b + 1 + 0 ∧ s₂ separator + b + 0 ≤ b + 1 + 0 at hfirst
    change s₂ blocker + (b + 1) + 0 ≤ 2 * b + 1 + 0 at hsecond
    change s₂ separator + b ≤ s₂ blocker ∨ s₂ blocker + (b + 1) ≤ s₂ separator at hmachine
    omega
  let t (j : ℕ) := if hj : j < as.length then s₁ (item ⟨j, hj⟩) else 0
  let a (j : ℕ) := as.getD j 0
  have hsplit (j : ℕ) (hj : j < as.length) : t j + a j ≤ b ∨ b + 1 ≤ t j := by
    have hh := hm₁ separator (item ⟨j, hj⟩) (by
      intro he
      have := congrArg Fin.val he
      change 0 = j + 1 + 1 at this
      omega)
    rw [(item_data as b ⟨j, hj⟩).1] at hh
    change s₁ separator + 1 ≤ s₁ (item ⟨j, hj⟩) ∨
      s₁ (item ⟨j, hj⟩) + as.get ⟨j, hj⟩ ≤ s₁ separator at hh
    simpa [t, a, hj, hsep] using hh.symm
  have hdeadline (j : ℕ) (hj : j < as.length) : t j + a j ≤ 2 * b + 1 := by
    have hh := (hd (item ⟨j, hj⟩)).1
    obtain ⟨ht, _, hdate⟩ := item_data as b ⟨j, hj⟩
    rw [ht, hdate] at hh
    simpa [t, a, hj, gadget] using hh
  have hpair (j : ℕ) (hj : j < as.length) (k : ℕ) (hk : k < as.length) (hjk : j < k) :
      t j + a j ≤ t k ∨ t k + a k ≤ t j := by
    have hh := hm₁ (item ⟨j, hj⟩) (item ⟨k, hk⟩) (by
      intro he
      have := congrArg Fin.val he
      change j + 1 + 1 = k + 1 + 1 at this
      omega)
    rw [(item_data as b ⟨j, hj⟩).1, (item_data as b ⟨k, hk⟩).1] at hh
    simpa [t, a, hj, hk] using hh
  let before (j : ℕ) := t j + a j ≤ b
  let all := Finset.range as.length
  let left := all.filter before
  let right := all.filter (fun j => ¬before j)
  have hl j (hj : j ∈ left) : j < as.length ∧ before j := by
    simpa [left, all] using hj
  have hr j (hj : j ∈ right) : j < as.length ∧ ¬before j := by
    simpa [right, all] using hj
  have hls : left.sum a ≤ b := by
    simpa using capacity (idx := left) (lo := 0) (hi := b)
      (fun _ _ => Nat.zero_le _) (fun j hj => (hl j hj).2)
      (fun j hj k hk => hpair j (hl j hj).1 k (hl k hk).1)
  have hrs : right.sum a ≤ b := by
    have hcap := capacity (idx := right) (lo := b + 1) (hi := 2 * b + 1)
      (fun j hj => (hsplit j (hr j hj).1).resolve_left (hr j hj).2)
      (fun j hj => hdeadline j (hr j hj).1)
      (fun j hj k hk => hpair j (hr j hj).1 k (hr k hk).1)
    omega
  have he : left.sum a + right.sum a = 2 * b := by
    rw [Finset.sum_filter_add_sum_filter_not all before a]
    exact (sum_range_getD as).trans hsum
  let picked := (List.range as.length).filter (fun j => decide (before j))
  have hset : picked.toFinset = left := by
    ext j
    simp [picked, left, all]
  have hnodup : picked.Nodup := List.nodup_range.filter _
  have hsub := (List.filter_sublist (p := fun j => decide (before j))
    (l := List.range as.length)).map a
  rw [map_range_getD as] at hsub
  refine ⟨picked.map a, hsub, ?_⟩
  rw [← List.sum_toFinset a hnodup, hset]
  omega

private theorem placeSublist {s as : List ℕ} (hs : s.Sublist as) {l r b d : ℕ}
    (hr : b ≤ r) (hl : l + s.sum ≤ b) (hrest : r + (as.sum - s.sum) ≤ d) :
    ∃ t : List ℕ, t.length = as.length ∧
      (∀ j < as.length, (l ≤ t.getD j 0 ∧ t.getD j 0 + as.getD j 0 ≤ b) ∨
        (r ≤ t.getD j 0 ∧ t.getD j 0 + as.getD j 0 ≤ d)) ∧
      ∀ j < as.length, ∀ k < as.length, j < k →
        t.getD j 0 + as.getD j 0 ≤ t.getD k 0 ∨
          t.getD k 0 + as.getD k 0 ≤ t.getD j 0 := by
  induction hs generalizing l r with
  | slnil => exact ⟨[], rfl, by simp, by simp⟩
  | @cons s as a hs ih =>
    have hsmall := hs.sum_le_sum (fun _ _ => Nat.zero_le _)
    simp only [List.sum_cons] at hrest
    obtain ⟨t, ht, hwin, hpair⟩ :=
      ih (l := l) (r := r + a) (by omega) hl (by omega)
    refine ⟨r :: t, by simp [ht], ?_, ?_⟩
    · rintro (_ | j) hj
      · exact Or.inr ⟨le_rfl, by simpa using (show r + a ≤ d by omega)⟩
      · simp only [List.getD_cons_succ]
        rcases hwin j (by simpa using hj) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h.2⟩
    · rintro (_ | j) hj (_ | k) hk hjk
      · omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rcases hwin k (by simpa using hk) with h | h
        · exact Or.inr (h.2.trans hr)
        · exact Or.inl h.1
      · omega
      · simpa only [List.getD_cons_succ] using
          hpair j (by simpa using hj) k (by simpa using hk) (by omega)
  | @cons_cons s as a hs ih =>
    simp only [List.sum_cons] at hl hrest
    obtain ⟨t, ht, hwin, hpair⟩ :=
      ih (l := l + a) (r := r) hr (by omega) (by omega)
    refine ⟨l :: t, by simp [ht], ?_, ?_⟩
    · rintro (_ | j) hj
      · exact Or.inl ⟨le_rfl, by simpa using (show l + a ≤ b by omega)⟩
      · simp only [List.getD_cons_succ]
        rcases hwin j (by simpa using hj) with h | h
        · exact Or.inl ⟨by omega, h.2⟩
        · exact Or.inr h
    · rintro (_ | j) hj (_ | k) hk hjk
      · omega
      · simp only [List.getD_cons_zero, List.getD_cons_succ]
        rcases hwin k (by simpa using hk) with h | h
        · exact Or.inl h.1
        · exact Or.inl (by omega)
      · omega
      · simpa only [List.getD_cons_succ] using
          hpair j (by simpa using hj) k (by simpa using hk) (by omega)


private def starts (as : List ℕ) (b first second : ℕ) (tail : Fin as.length → ℕ)
    (j : Job (gadget as b)) : ℕ :=
  if h₀ : j.val = 0 then first else if h₁ : j.val = 1 then second else
    tail ⟨j.val - 2, by
      have h : j.val < as.length + 2 := gadget_length as b ▸ j.isLt
      omega⟩

private theorem gadget_forward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    TwoProcessorOpenShopMaximumLatenessFeasible (gadget as b) := by
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨t, _, hwin, hpair⟩ :=
    placeSublist hs (l := 0) (r := b + 1) (b := b) (d := 2 * b + 1)
      (by omega) (by omega) (by omega)
  let s₁ := starts as b b 0 (fun j => t.getD j 0)
  let s₂ := starts as b 0 b (fun _ => 2 * b + 1)
  have hwin' (j : Fin as.length) :
      s₁ (item j) + time₁ (gadget as b) (item j) ≤ b ∨ b + 1 ≤ s₁ (item j) := by
    rw [(item_data as b j).1]
    change t.getD j 0 + as.get j ≤ b ∨ b + 1 ≤ t.getD j 0
    rcases hwin j j.isLt with h | h
    · exact Or.inl (by simpa [j.isLt] using h.2)
    · exact Or.inr h.1
  have hd' (j : Fin as.length) :
      s₁ (item j) + time₁ (gadget as b) (item j) ≤ 2 * b + 1 := by
    rw [(item_data as b j).1]
    change t.getD j 0 + as.get j ≤ 2 * b + 1
    rcases hwin j j.isLt with h | h
    · have ht : t.getD j 0 + as.get j ≤ b := by simpa [j.isLt] using h.2
      omega
    · simpa [j.isLt] using h.2
  refine ⟨s₁, s₂, ?_, ?_, ?_, ?_⟩
  · intro j k hne
    rcases job_cases as b j with rfl | rfl | ⟨j, rfl⟩ <;>
      rcases job_cases as b k with rfl | rfl | ⟨k, rfl⟩
    · exact (hne rfl).elim
    · exact Or.inr (Nat.zero_le _)
    · exact (hwin' k).symm
    · exact Or.inl (Nat.zero_le _)
    · exact (hne rfl).elim
    · exact Or.inl (Nat.zero_le _)
    · exact hwin' j
    · exact Or.inr (Nat.zero_le _)
    · rw [(item_data as b j).1, (item_data as b k).1]
      change t.getD j 0 + as.get j ≤ t.getD k 0 ∨ t.getD k 0 + as.get k ≤ t.getD j 0
      rcases lt_or_gt_of_ne (fun he => hne (congrArg item (Fin.ext he))) with h | h
      · simpa [j.isLt, k.isLt] using hpair j j.isLt k k.isLt h
      · simpa [j.isLt, k.isLt] using (hpair k k.isLt j j.isLt h).symm
  · intro j k hne
    rcases job_cases as b j with rfl | rfl | ⟨j, rfl⟩ <;>
      rcases job_cases as b k with rfl | rfl | ⟨k, rfl⟩
    · exact (hne rfl).elim
    · exact Or.inl (by change 0 + b ≤ b; omega)
    · exact Or.inl (by change 0 + b ≤ 2 * b + 1; omega)
    · exact Or.inr (by change 0 + b ≤ b; omega)
    · exact (hne rfl).elim
    · exact Or.inl (by change b + (b + 1) ≤ 2 * b + 1; omega)
    · exact Or.inr (by change 0 + b ≤ 2 * b + 1; omega)
    · exact Or.inr (by change b + (b + 1) ≤ 2 * b + 1; omega)
    · rw [(item_data as b j).2.1]
      exact Or.inl (Nat.add_zero _ ▸ le_rfl)
  · intro j
    rcases job_cases as b j with rfl | rfl | ⟨j, rfl⟩
    · exact Or.inr (by change 0 + b ≤ b; omega)
    · exact Or.inl (Nat.zero_le _)
    · exact Or.inl (hd' j)
  · intro j
    rcases job_cases as b j with rfl | rfl | ⟨j, rfl⟩
    · change b + 1 + 0 ≤ b + 1 + 0 ∧ 0 + b + 0 ≤ b + 1 + 0
      omega
    · change 0 + 0 + 0 ≤ 2 * b + 1 + 0 ∧ b + (b + 1) + 0 ≤ 2 * b + 1 + 0
      omega
    · obtain ⟨_, hz, hdate⟩ := item_data as b j
      rw [hz, hdate]
      constructor
      · change s₁ (item j) + time₁ (gadget as b) (item j) + 0 ≤ 2 * b + 1 + 0
        exact hd' j
      · change 2 * b + 1 + 0 + 0 ≤ 2 * b + 1 + 0
        exact le_rfl

open Turing Function TM2Program
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Karp Computability

private def widen (p : List Bool) : List Bool := p.flatMap fun b => [true, b]

private theorem widen_append (x y : List Bool) : widen (x ++ y) = widen x ++ widen y :=
  List.flatMap_append

private theorem delimit_widen (p : List Bool) : delimit p = widen p ++ [false] :=
  Emit3.delimit_eq p

private def shift (p : List Bool) : List Bool := if p.isEmpty then [] else false :: p

private theorem shift_encode (a : ℕ) : shift (encodeNat a) = encodeNat (2 * a) := by
  by_cases ha : a = 0
  · subst a
    rfl
  · have hn : encodeNat a ≠ [] := fun h => ha (Emit3.encodeNat_eq_nil.mp h)
    rw [Emit3.encodeNat_bit0 _ (Nat.pos_of_ne_zero ha)]
    cases hp : encodeNat a with
    | nil => exact (hn hp).elim
    | cons b p => rfl

private inductive Phase | start | marker | payload
  deriving DecidableEq

-- The two framing layers surround the first field of a job in the job list.
private def itemChunk : Phase → Bool → List Bool
  | .start, true => widen [true, false, true]
  | .marker, true => widen [true]
  | .payload, b => widen [b]
  | _, false => widen [false] ++ [true, false]

private def nextPhase : Phase → Bool → Phase
  | .payload, _ => .marker
  | _, true => .payload
  | _, false => .start

private def closes : Phase → Bool → Bool
  | .payload, _ => false
  | _, b => !b

private def rows (d : List Bool) (q : Phase) : List Bool → List Bool
  | [] => []
  | b :: r =>
    itemChunk q b ++ (if closes q b then d ++ [false] else []) ++ rows d (nextPhase q b) r

private theorem rows_marker (d p r : List Bool) :
    rows d .marker (delimit p ++ r) =
      widen (delimit p) ++ [true, false] ++ d ++ [false] ++ rows d .start r := by
  induction p with
  | nil => simp [delimit, rows, itemChunk, closes, nextPhase, List.append_assoc]
  | cons b p ih =>
    simp only [delimit, List.cons_append, rows, itemChunk, closes, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, nextPhase, List.append_nil, ih]
    simp [widen, List.append_assoc]

private theorem rows_frame (d p r : List Bool) :
    rows d .start (delimit p ++ r) =
      widen (delimit (shift p)) ++ [true, false] ++ d ++ [false] ++ rows d .start r := by
  cases p with
  | nil => simp [delimit, rows, itemChunk, closes, nextPhase, shift, List.append_assoc]
  | cons b p =>
    simp only [delimit, List.cons_append, rows, itemChunk, closes, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, nextPhase, List.append_nil, rows_marker]
    simp [shift, delimit, widen, List.append_assoc]

private theorem encode_jobs_cons (p q d : ℕ) (jobs : List (ℕ × ℕ × ℕ)) :
    bitEncode ((p, q, d) :: jobs) =
      delimit (delimit (encodeNat p) ++ (delimit (encodeNat q) ++ encodeNat d)) ++
        bitEncode jobs := rfl

private theorem rows_encode (d : ℕ) (as : List ℕ) :
    rows (widen (encodeNat d)) .start (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (as.map fun a => (2 * a, 0, d)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, rows_frame, shift_encode, ih, List.map_cons, encode_jobs_cons]
    have he : delimit (encodeNat 0) = [false] := rfl
    rw [he, delimit_widen (delimit (encodeNat (2 * a)) ++ ([false] ++ encodeNat d)),
      widen_append, widen_append]
    simp [widen, List.append_assoc]

private inductive Stack | input | date | scratch | rev | out
  deriving DecidableEq

private inductive Label | read | scan (q : Phase) | copy | restore | close | reverse | done
  deriving DecidableEq

private def rowProg : Label → TM2.Stmt (fun _ : Stack => Bool) Label Bool
  | .read =>
    Cslib.Complexity.FramedCNF.Block.read .input .date some id .read (.scan .start) .done
  | .scan q =>
    let step (b : Bool) :=
      emit .rev (itemChunk q b) (if closes q b then .copy else .scan (nextPhase q b))
    .peek .input (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .reverse)
      (.pop .input (fun _ o => o.getD false) <| .branch id (step true) (step false))
  | .copy => moveB .date .scratch some id .copy .restore
  | .restore => splitB .scratch .date .rev some id id .restore .close
  | .close => emit .rev [false] (.scan .start)
  | .reverse => moveB .rev .out some id .reverse .done
  | .done => .halt

private def rowStacks (r d t v o : List Bool) : Stack → List Bool
  | .input => r
  | .date => d
  | .scratch => t
  | .rev => v
  | .out => o

@[simp] private theorem stacks_input (r d t v o x : List Bool) :
    update (rowStacks r d t v o) .input x = rowStacks x d t v o := by
  funext k
  cases k <;> rfl

@[simp] private theorem stacks_rev (r d t v o x : List Bool) :
    update (rowStacks r d t v o) .rev x = rowStacks r d t x o := by
  funext k
  cases k <;> rfl

private theorem copy_date (r d o : List Bool) (v : Bool) :
    Run rowProg (2 * d.length + 3) ⟨some .copy, v, rowStacks r d.reverse [] o []⟩
      ⟨some (.scan .start), false, rowStacks r d.reverse [] ((d ++ [false]).reverse ++ o) []⟩ := by
  obtain ⟨S, hr, hd, ht, ho, hk⟩ := copyB_run
    (M := rowProg) (a := Stack.date) (b := Stack.rev) (t := Stack.scratch)
    (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := Label.copy) (second := .restore) (next := .close)
    rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
    d.reverse [] v (rowStacks r d.reverse [] o []) (by simp [rowStacks]) rfl rfl
  have he : S = rowStacks r d.reverse [] (d.reverse ++ o) [] := by
    funext k
    cases k with
    | input => exact hk _ (by decide) (by decide) (by decide)
    | date => exact hd
    | scratch => exact ht
    | rev => simpa [rowStacks] using ho
    | out => exact hk _ (by decide) (by decide) (by decide)
  rw [he, List.length_reverse] at hr
  have hl : Run rowProg 1
      ⟨some .close, false, rowStacks r d.reverse [] (d.reverse ++ o) []⟩
      ⟨some (.scan .start), false, rowStacks r d.reverse [] ((d ++ [false]).reverse ++ o) []⟩ := by
    apply Run.single
    simp [rowProg, TM2.stepAux, emit, stepAux_pushList, List.reverse_append, rowStacks]
  exact (hr.trans hl).of_eq (by omega)

private theorem rows_run (d r : List Bool) (q : Phase) (o : List Bool) (v : Bool) :
    RunLe rowProg (r.length * (2 * d.length + 4) + 1)
      ⟨some (.scan q), v, rowStacks r d.reverse [] o []⟩
      ⟨some .reverse, true, rowStacks [] d.reverse [] ((rows d q r).reverse ++ o) []⟩ := by
  induction r generalizing q o v with
  | nil => exact (Run.single (by simp [rowProg, TM2.stepAux, rowStacks, rows])).le (by simp)
  | cons b r ih =>
    let o' := (itemChunk q b).reverse ++ o
    have hs : Run rowProg 1 ⟨some (.scan q), v, rowStacks (b :: r) d.reverse [] o []⟩
        ⟨some (if closes q b then .copy else .scan (nextPhase q b)), b,
          rowStacks r d.reverse [] o' []⟩ := by
      apply Run.single
      cases b <;> simp [rowProg, TM2.stepAux, rowStacks, emit, stepAux_pushList, o']
    cases hc : closes q b with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs
      have hi := ih (nextPhase q b) o' b
      simpa [rows, hc, o', List.reverse_append, List.append_assoc] using
        ((hs.le le_rfl).trans hi).mono (by simp only [Nat.succ_mul]; omega)
    | true =>
      have hn : nextPhase q b = .start := by cases q <;> cases b <;> simp_all [closes, nextPhase]
      simp only [hc, ↓reduceIte] at hs
      have hi := ih .start ((d ++ [false]).reverse ++ o') false
      simpa [rows, hc, hn, o', List.reverse_append, List.append_assoc] using
        (((hs.trans (copy_date r d o' b)).le le_rfl).trans hi).mono
          (by simp only [Nat.succ_mul]; omega)

private theorem length_rows (d r : List Bool) (q : Phase) :
    (rows d q r).length ≤ r.length * (d.length + 14) := by
  induction r generalizing q with
  | nil => simp [rows]
  | cons b r ih =>
    have hchunk : (itemChunk q b).length ≤ 12 := by cases q <;> cases b <;> decide
    have ht := ih (nextPhase q b)
    cases hc : closes q b <;>
      simp only [rows, hc, Bool.false_eq_true, ↓reduceIte, List.length_append,
        List.length_nil, List.length_cons, Nat.succ_mul] <;> omega

private def rawRows (x : List Bool) : List Bool :=
  match undelimit x with
  | none => []
  | some (d, r) => rows d .start r

private theorem bad_rows_run (x d : List Bool) (v : Bool) (hx : undelimit x = none) :
    ∃ v' S, RunLe rowProg (x.length + 1)
      ⟨some .read, v, rowStacks x d [] [] []⟩ ⟨some .done, v', S⟩ ∧ S .out = [] := by
  match x with
  | [] =>
    exact ⟨false, rowStacks [] d [] [] [], (Run.single (by
      simp [rowProg, FramedCNF.Block.read, TM2.stepAux, rowStacks, isBit])).le (by simp), rfl⟩
  | false :: x => simp [undelimit] at hx
  | [true] =>
    exact ⟨false, rowStacks [] d [] [] [], (Run.single (by
      simp [rowProg, FramedCNF.Block.read, TM2.stepAux, rowStacks, isBit, bitOf])).le
        (by simp), rfl⟩
  | true :: c :: x =>
    have hc : undelimit x = none := by simpa [undelimit] using hx
    obtain ⟨v', S, hr, ho⟩ := bad_rows_run x (c :: d) c hc
    have hs : Run rowProg 1 ⟨some .read, v, rowStacks (true :: c :: x) d [] [] []⟩
        ⟨some .read, c, rowStacks x (c :: d) [] [] []⟩ := by
      apply Run.single
      have hd : update (rowStacks x d [] [] []) .date (c :: d) = rowStacks x (c :: d) [] [] [] := by
        funext k
        cases k <;> rfl
      simp [rowProg, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, rowStacks, hd]
    exact ⟨v', S, ((hs.le le_rfl).trans hr).mono (by simp; omega), ho⟩
termination_by x.length

private theorem rawRows_run (x : List Bool) :
    ∃ v S, RunLe rowProg (30 * (x.length + 1) ^ 2)
      ⟨some .read, false, update (fun _ => []) .input x⟩
      ⟨some .done, v, S⟩ ∧ S .out = rawRows x := by
  let init : Stack → List Bool := update (fun _ => []) .input x
  have hinit : init = rowStacks x [] [] [] [] := by
    funext k
    cases k <;> rfl
  cases hx : undelimit x with
  | none =>
    obtain ⟨v, S, hr, hout⟩ := bad_rows_run x [] false hx
    exact ⟨v, S, (by rw [← hinit] at hr; exact hr.mono (by nlinarith)),
      by simpa [rawRows, hx] using hout⟩
  | some dr =>
    obtain ⟨d, r⟩ := dr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hx
    obtain ⟨S, hr, hi, hd, hk⟩ := Cslib.Complexity.FramedCNF.Block.run_delimit
      (M := rowProg) (a := Stack.input) (b := Stack.date) (d := some) (g := id)
      (self := Label.read) (good := .scan .start) (bad := .done) rfl (by decide) id
      (fun _ => rfl) d r false init (by simp [init, he])
    have hs : S = rowStacks r d.reverse [] [] [] := by
      funext k
      cases k with
      | input => exact hi
      | date => simpa [hinit, rowStacks] using hd
      | scratch => simpa [hinit, rowStacks] using hk Stack.scratch (by decide) (by decide)
      | rev => simpa [hinit, rowStacks] using hk Stack.rev (by decide) (by decide)
      | out => simpa [hinit, rowStacks] using hk Stack.out (by decide) (by decide)
    rw [hs] at hr
    let y := (rows d .start r).reverse
    have hy := rows_run d r .start [] false
    simp only [List.append_nil] at hy
    obtain ⟨v, T, ht, _, hout, _⟩ := moveB_run
      (M := rowProg) (self := Label.reverse) (next := .done) (a := Stack.rev)
      (b := Stack.out) (d := some) (g := id) rfl (by decide) y y [] true
      (rowStacks [] d.reverse [] y []) (by simp [rowStacks]) rfl rfl
    refine ⟨v, T, ((hr.le le_rfl |>.trans hy).trans (ht.le le_rfl)).mono ?_, ?_⟩
    · have hl := congrArg List.length he
      simp only [List.length_append, length_delimit] at hl
      have h₁ := Nat.mul_le_mul (show r.length ≤ x.length by omega)
        (show 2 * d.length + 4 ≤ 2 * x.length + 4 by omega)
      have h₂ := Nat.mul_le_mul (show r.length ≤ x.length by omega)
        (show d.length + 14 ≤ x.length + 14 by omega)
      have h₃ := length_rows d r .start
      simp only [y, List.length_reverse]
      nlinarith
    · simpa [y, rowStacks, rawRows, hx] using hout

private instance : Fintype Stack := Fintype.ofList [.input, .date, .scratch, .rev, .out]
  (by intro k; cases k <;> decide)

private instance : Fintype Label := Fintype.ofList
  [.read, .scan .start, .scan .marker, .scan .payload, .copy, .restore, .close, .reverse, .done]
  (by intro k; cases k with | scan q => cases q <;> decide | _ => decide)

private abbrev rowComp : Cslib.Complexity.Host.Comp where
  K := Stack
  Γ := fun _ => Bool
  L := Label
  prog := rowProg
  ks := [.input, .date, .scratch, .rev, .out]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

private theorem poly_rawRows : ComplexityTheory.IsPolyTime rawRows :=
  Cslib.Complexity.Host.isPolyTime_reduction
    (c := rowComp) (cX := .input) (cO := .out) (gX := id)
    (start := .read) (done := .done) (Equiv.refl Bool)
    rawRows (Polynomial.C 30 * (Polynomial.X + 1) ^ 2) rfl fun x => by
      simpa using rawRows_run x

open ComplexityTheory

private def date₁ (p : List Bool) : List Bool := true :: p

private def date₂ (p : List Bool) : List Bool := true :: shift p

private def fixedJobs (p : List Bool) : List Bool :=
  delimit (delimit [true] ++ delimit (shift p) ++ date₁ p) ++
    delimit ([false] ++ delimit (date₁ p) ++ date₂ p)

private def convert (x : List Bool) : List Bool :=
  let p := firstFrame x
  let r := afterFrame x
  if r.isEmpty && !p.isEmpty then []
  else delimit (fixedJobs p ++ rawRows (delimit (widen (date₂ p)) ++ r)) ++ [false]

private theorem poly_convert : IsPolyTime convert := by
  have hf := polyFirstFrame
  have hr := polyAfterFrame
  have h₁ : IsPolyTime (fun x => date₁ (firstFrame x)) := polyAppend (polyConst [true]) hf
  have hs : IsPolyTime (fun x => shift (firstFrame x)) :=
    polyIte (hf.comp polyIsEmpty) (polyConst []) (polyAppend (polyConst [false]) hf)
  have h₂ : IsPolyTime (fun x => date₂ (firstFrame x)) := polyAppend (polyConst [true]) hs
  have hw : IsPolyTime widen := by
    have he : widen = scan (fun (_ : Unit) b => ((), [true, b])) (fun _ => []) () := by
      funext p
      induction p with
      | nil => rfl
      | cons b p ih => exact congrArg (fun bs => true :: b :: bs) ih
    rw [he]
    exact polyScan _ _ _
  have hj₁ := polyPack (polyConst [true]) (polyPack hs h₁)
  have hj₂ := polyAppend (polyConst [false]) (polyPack h₁ h₂)
  have hjobs : IsPolyTime (fun x => fixedJobs (firstFrame x)) :=
    polyPack hj₁ (hj₂.comp polyDelimit)
  have hrows := (polyPack (h₂.comp hw) hr).comp poly_rawRows
  have hout := polyPack (polyAppend hjobs hrows) (polyConst [false])
  have hreject := IsPolyTime.combine Bool.and (hr.comp polyIsEmpty)
    (polyNotB (hf.comp polyIsEmpty))
  exact polyIte hreject (polyConst []) hout

private theorem convert_encode (as : List ℕ) (t : ℕ)
    (h : as ≠ [] ∨ t = 0) :
    convert (encodeSS as t) = bitEncode (gadget (as.map (2 * ·)) (2 * t)) := by
  rw [encodeSS]
  have h₀ : firstFrame (delimit (encodeNat t) ++ as.flatMap (fun a => delimit (encodeNat a))) =
      encodeNat t := firstFrame_delimit _ _
  have hrest : afterFrame (delimit (encodeNat t) ++ as.flatMap (fun a => delimit (encodeNat a))) =
      as.flatMap (fun a => delimit (encodeNat a)) := afterFrame_delimit _ _
  have hg : ((as.flatMap (fun a => delimit (encodeNat a))).isEmpty && !(encodeNat t).isEmpty) =
      false := by
    rcases h with h | rfl
    · cases as with
      | nil => contradiction
      | cons a as => simp [List.flatMap_cons, SSVerify.delimit_ne_nil]
    · simp [show encodeNat 0 = [] from rfl]
  have hdate₁ : date₁ (encodeNat t) = encodeNat (2 * t + 1) :=
    (Emit3.encodeNat_bit1 t).symm
  have hdate₂ : date₂ (encodeNat t) = encodeNat (2 * (2 * t) + 1) := by
    rw [date₂, shift_encode, Emit3.encodeNat_bit1]
  simp only [convert, h₀, hrest, hg, Bool.false_eq_true, ↓reduceIte, fixedJobs,
    shift_encode, hdate₁, hdate₂, rawRows, undelimit_delimit, rows_encode]
  unfold gadget
  have hbound (jobs : List (ℕ × ℕ × ℕ)) :
      bitEncode (jobs, ((0, 0) : ℕ × ℕ)) = delimit (bitEncode jobs) ++ [false] := rfl
  rw [hbound, encode_jobs_cons, encode_jobs_cons, List.map_map]
  simp only [Function.comp_def, List.append_assoc]
  rfl

private theorem convert_correct (x : List Bool) :
    Partition.partitionDec x = twoProcessorOpenShopMaximumLatenessDec
      (convert (Partition.reduceToSubsetSum x)) := by
  classical
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    simp only [Partition.partitionDec, Partition.reduceToSubsetSum, hd]
    have h : convert noSS = [] := by decide
    rw [h]
    rfl
  | some as =>
    let bs := as.map (· * 2)
    have hs : bs.sum = 2 * as.sum := by
      simpa [bs, Nat.mul_comm] using List.sum_map_mul_right as id 2
    have hs' : (bs.map (2 * ·)).sum = 2 * (2 * as.sum) := by
      rw [show (bs.map (2 * ·)).sum = 2 * bs.sum by
        simpa using List.sum_map_mul_left bs id 2, hs]
    have hg : bs ≠ [] ∨ as.sum = 0 := by
      cases as <;> simp [bs]
    simp only [Partition.reduceToSubsetSum, Partition.partitionDec, hd]
    change decide (Partition.PartitionFeasible as) =
      twoProcessorOpenShopMaximumLatenessDec (convert (encodeSS bs as.sum))
    rw [convert_encode bs as.sum hg]
    simp only [twoProcessorOpenShopMaximumLatenessDec, bitDecode_bitEncode]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, WellFormed, true_and, Partition.feasible_iff_doubled_sublist]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, he⟩
      apply gadget_forward hs'
      exact ⟨s.map (2 * ·), hs.map _, by simpa [he] using List.sum_map_mul_left s id 2⟩
    · intro h
      obtain ⟨s, hsub, hsum⟩ := gadget_backward hs' h
      obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.mp hsub
      have hm : (t.map (2 * ·)).sum = 2 * t.sum := by
        simpa using List.sum_map_mul_left t id 2
      exact ⟨t, ht, by omega⟩

end Helpers

/-- **SAT reduces to OPEN SHOP O2||Lmax.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Lawler, Lenstra, and Rinnooy Kan (1981; erratum 1982);
Brucker and Knust's classification (`O2||L_max`, strongly NP-hard). -/
public theorem satDec_polyManyOneRed_twoProcessorOpenShopMaximumLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorOpenShopMaximumLatenessDec
    := by
  obtain ⟨f, hf, h⟩ := Partition.partition_npComplete.2 Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  have hg := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_convert
  exact ⟨_, hf.comp hg, fun x => (h x).trans (convert_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMaximumLateness
