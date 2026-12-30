/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopChainsDefs
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.PartitionHardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SAT reduces to two-processor flow-shop scheduling with chains

`satDec_polyManyOneRed_twoProcessorFlowShopChains` uses one precedence arc. For
a positive partition target `b`, the arc forces the zero-length operation at time `b`, halfway to
the deadline `2 * b`. For `b = 0` the empty sublist suffices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains

section Helpers

open BitstringEncoding Cslib.Complexity.Karp Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan

private def jobs (as : List ℕ) (b : ℕ) :=
  [b, 0] :: [b, 0] :: as.map (fun a => [0, a])

private def gadget (as : List ℕ) (b : ℕ) : TwoProcessorFlowShopChainsInstance :=
  ((2, jobs as b, max 1 (2 * b)), [(0, 1)])

private theorem valid (as : List ℕ) (b : ℕ) : WellFormed (gadget as b) := by
  have inc {j k : Fin (jobs as b).length} (h : Arc (gadget as b) j k) : j.val < k.val := by
    simp [Arc, gadget] at h
    omega
  have acyclic (j k : Fin (jobs as b).length)
      (h : Relation.TransGen (Arc (gadget as b)) j k) : j.val < k.val := by
    induction h with
    | single h => exact inc h
    | tail _ h ih => exact lt_trans ih (inc h)
  refine ⟨?_, rfl, ?_, ?_, ?_, fun j h => (lt_irrefl _ (acyclic j j h))⟩ <;>
    simp [FlowShopScheduling.WellFormed, gadget, jobs]

-- Interval counting and sublist placement adapted from ATLAS Karp.FlowShop.Hardness
-- (Meta Platforms, Inc. and affiliates, Apache 2.0).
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

private theorem pack_backward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (t : ℕ → ℕ)
    (hsplit : ∀ j < as.length, t j + as.getD j 0 ≤ b ∨ b ≤ t j)
    (hdeadline : ∀ j < as.length, t j + as.getD j 0 ≤ 2 * b)
    (hsep : ∀ j < as.length, ∀ k < as.length, j < k →
      t j + as.getD j 0 ≤ t k ∨ t k + as.getD k 0 ≤ t j) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  let a (j : ℕ) := as.getD j 0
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
      (fun j hj k hk => hsep j (hl j hj).1 k (hl k hk).1)
  have hrs : right.sum a ≤ b := by
    have hcap := capacity (a := a) (idx := right) (lo := b) (hi := 2 * b)
      (fun j hj => (hsplit j (hr j hj).1).resolve_left (hr j hj).2)
      (fun j hj => hdeadline j (hr j hj).1)
      (fun j hj k hk => hsep j (hr j hj).1 k (hr k hk).1)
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

private theorem backward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : TwoProcessorFlowShopChainsFeasible (gadget as b)) :
    ∃ s : List ℕ, s.Sublist as ∧ s.sum = b := by
  by_cases hb : b = 0
  · exact ⟨[], List.nil_sublist _, hb.symm⟩
  unfold gadget at h
  obtain ⟨σ, hd, hm, ho, hc⟩ := h
  let u : Fin (jobs as b).length := ⟨0, by simp [jobs]⟩
  let v : Fin (jobs as b).length := ⟨1, by simp [jobs]⟩
  have endV : σ 0 v + b ≤ max 1 (2 * b) := hd 0 v
  have chain : σ 1 u + 0 ≤ σ 0 v := hc u v (by simp [Arc, u, v]) 1 0 rfl rfl
  have startU : σ 0 u + b ≤ σ 1 u := ho 0 (by change 1 < 2; decide) u
  have mid : σ 1 u = b := by omega
  let idx (j : ℕ) (hj : j < as.length) : Fin (jobs as b).length :=
    ⟨j + 2, by simpa [jobs] using hj⟩
  let t (j : ℕ) := if hj : j < as.length then σ 1 (idx j hj) else 0
  have len (j : ℕ) (hj : j < as.length) :
      FlowShopScheduling.len (2, jobs as b, max 1 (2 * b)) 1 (idx j hj) = as.getD j 0 := by
    change ((jobs as b).getD (j + 2) []).getD 1 0 = _
    simp [jobs, hj]
  apply pack_backward hsum t
  · intro j hj
    have hs := hm 1 u (idx j hj) (by intro he; have := congrArg Fin.val he; simp [u, idx] at this)
    rw [len j hj, mid] at hs
    change b + 0 ≤ σ 1 (idx j hj) ∨ _ at hs
    simpa [t, hj] using hs.symm
  · intro j hj
    have he := hd 1 (idx j hj)
    rw [len j hj] at he
    change _ ≤ max 1 (2 * b) at he
    simp only [t, dite_eq_left hj]
    omega
  · intro j hj k hk hjk
    have hs := hm 1 (idx j hj) (idx k hk) (by
      intro he
      have := congrArg Fin.val he
      simp [idx] at this
      omega)
    rw [len j hj, len k hk] at hs
    simpa only [t, dite_eq_left hj, dite_eq_left hk] using hs

private def start (b : ℕ) (t : List ℕ) : ℕ → ℕ → ℕ
  | 0, 1 => b
  | 0, _ => 0
  | _, 0 => b
  | _, 1 => 2 * b
  | _, j + 2 => t.getD j 0

private theorem forward {as : List ℕ} {b : ℕ} (hsum : as.sum = 2 * b)
    (h : ∃ s : List ℕ, s.Sublist as ∧ s.sum = b) :
    TwoProcessorFlowShopChainsFeasible (gadget as b) := by
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨t, _, hw, hp⟩ := placeSublist hs (l := 0) (r := b) (b := b) (d := 2 * b)
    le_rfl (by omega) (by omega)
  let a (p j : ℕ) := ((jobs as b).getD j []).getD p 0
  have row (j : ℕ) (hj : j < as.length) :
      (jobs as b).getD (j + 2) [] = [0, as.getD j 0] := by simp [jobs, hj]
  have bounds (j : ℕ) (hj : j < (jobs as b).length) :
      start b t 0 j + a 0 j ≤ start b t 1 j ∧ start b t 1 j + a 1 j ≤ 2 * b := by
    simp only [jobs, List.length_cons, List.length_map] at hj
    match j with
    | 0 => change 0 + b ≤ b ∧ b + 0 ≤ 2 * b; omega
    | 1 => change b + b ≤ 2 * b ∧ 2 * b + 0 ≤ 2 * b; omega
    | j + 2 =>
      have hj' : j < as.length := by omega
      simp only [a, row j hj', start, List.getD_cons_zero, List.getD_cons_succ]
      rcases hw j hj' with h | h <;> omega
  have sep (p : ℕ) (hpl : p < 2) (j k : ℕ) (hjk : j < k) (hk : k < (jobs as b).length) :
      start b t p j + a p j ≤ start b t p k ∨ start b t p k + a p k ≤ start b t p j := by
    simp only [jobs, List.length_cons, List.length_map] at hk
    have rows (n : ℕ) (hn : n < as.length) : a 0 (n + 2) = 0 ∧ a 1 (n + 2) = as.getD n 0 := by
      simp only [a, row n hn, List.getD_cons_zero, List.getD_cons_succ, and_self]
    match j, k with
    | _, 0 => omega
    | 0, 1 =>
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact Or.inl (show 0 + b ≤ b by omega)
      · exact Or.inl (show b + 0 ≤ 2 * b by omega)
    | _ + 1, 1 => omega
    | 0, k + 2 | 1, k + 2 =>
      have hk' : k < as.length := by omega
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
        simp only [start, (rows k hk').1, (rows k hk').2, show a 1 0 = 0 from rfl,
          show a 1 1 = 0 from rfl] <;>
        rcases hw k hk' with h | h <;> omega
    | j + 2, k + 2 =>
      have hj' : j < as.length := by omega
      have hk' : k < as.length := by omega
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · simp [start, (rows j hj').1]
      · rw [(rows j hj').2, (rows k hk').2]
        exact hp j hj' k hk' (by omega)
  refine ⟨fun p j => start b t p.val j.val, ?_, ?_, ?_, ?_⟩
  · intro p j
    change start b t p.val j.val + a p.val j.val ≤ max 1 (2 * b)
    have h := bounds j.val j.isLt
    have hlt : p.val < 2 := p.isLt
    rcases (show p.val = 0 ∨ p.val = 1 by omega) with he | he <;> rw [he] <;> omega
  · intro p j k hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact sep p.val p.isLt _ _ h k.isLt
    · exact (sep p.val p.isLt _ _ h j.isLt).symm
  · intro p h j
    change p.val + 1 < 2 at h
    change start b t p.val j.val + a p.val j.val ≤ start b t (p.val + 1) j.val
    rw [show p.val = 0 by omega]
    exact (bounds _ j.isLt).1
  · intro j k h p q hp hq
    change p.val + 1 = 2 at hp
    simp only [Arc, gadget, List.mem_singleton, Prod.mk.injEq] at h
    change start b t p.val j.val + a p.val j.val ≤ start b t q.val k.val
    rw [show p.val = 1 by omega, hq, h.1, h.2]
    exact le_rfl

private theorem polyConst (w : List Bool) :
    ComplexityTheory.IsPolyTime (fun _ : List Bool => w) := by
  let step (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [])
  have he : scan step (fun _ => w) () = fun _ => w := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => exact ih
  exact he ▸ polyScan step (fun _ => w) ()

-- A doubled positive binary number starts with a low zero bit.
-- An empty payload instead produces the minimum legal deadline.
private def tick (first b : Bool) : Bool × List Bool :=
  (false, if first then [false, b] else [b])

private def finish (first : Bool) : List Bool := if first then [true] else []

private theorem deadline (n : ℕ) :
    scan tick finish true (encodeNat n) = encodeNat (max 1 (2 * n)) := by
  have tail (xs : List Bool) : scan tick finish false xs = xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [scan, tick, ih]
  by_cases hn : n = 0
  · subst n
    rfl
  rw [max_eq_right (by omega : 1 ≤ 2 * n)]
  have he : encodeNat (2 * n) = false :: encodeNat n := by
    rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * n ≠ 0)]
    simp
  rw [he]
  cases hx : encodeNat n with
  | nil =>
    have h := decode_encodeNat n
    rw [hx] at h
    exact (hn h.symm).elim
  | cons b xs => simp [scan, tick, tail]

private def payload (b : Bool) := [true, true, true, b]

private def rows := blocks [true, false] payload (fun _ => [true, false, false])

private theorem payload_eq (p : List Bool) :
    p.flatMap payload ++ [true, false, false] = delimit (delimit p) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    simp only [List.flatMap_cons, List.append_assoc, ih]
    rfl

private theorem rows_eq (as : List ℕ) :
    rows (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (as.map fun a => [0, a]) := by
  unfold rows
  induction as with
  | nil => rw [List.flatMap_nil, blocks_nil]; rfl
  | cons a as ih =>
    rw [List.flatMap_cons, blocks_frame, ih, List.append_assoc [true, false], payload_eq]
    change _ = delimit (bitEncode ([0, a] : List ℕ)) ++ bitEncode (as.map fun a => [0, a])
    have he : bitEncode ([0, a] : List ℕ) = false :: delimit (encodeNat a) := by
      change false :: (delimit (encodeNat a) ++ []) = _
      rw [List.append_nil]
    rw [he]
    rfl

private def barrier (x : List Bool) := delimit (delimit (field true false x) ++ [false])

private def render (x : List Bool) :=
  delimit (delimit (encodeNat 2) ++
    (delimit (barrier x ++ (barrier x ++ rows (field false true x))) ++
      scan tick finish true (field true false x))) ++ bitEncode ([(0, 1)] : List (ℕ × ℕ))

private theorem polyRender : ComplexityTheory.IsPolyTime render := by
  have hb : ComplexityTheory.IsPolyTime barrier :=
    (polyAppend ((polyField true false).comp polyDelimit) (polyConst [false])).comp polyDelimit
  have hr : ComplexityTheory.IsPolyTime (rows ∘ field false true) :=
    (polyField false true).comp (polyBlocks _ _ _)
  exact polyAppend ((polyAppend (polyConst (delimit (encodeNat 2)))
    (polyAppend ((polyAppend hb (polyAppend hb hr)).comp polyDelimit)
      ((polyField true false).comp (polyScan tick finish true)))).comp polyDelimit)
    (polyConst _)

private theorem render_eq (as : List ℕ) (b : ℕ) :
    render (encodeSS as b) = bitEncode (gadget as b) := by
  simp only [render, barrier, encodeSS, field_delimit, ↓reduceIte, Bool.false_eq_true,
    List.nil_append, List.append_nil, rows_eq, deadline]
  have he : bitEncode ([b, 0] : List ℕ) = delimit (encodeNat b) ++ [false] := rfl
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (c : β) :
      bitEncode (a, c) = delimit (bitEncode a) ++ bitEncode c := rfl
  have cons (r : List ℕ) (rs : List (List ℕ)) :
      bitEncode (r :: rs) = delimit (bitEncode r) ++ bitEncode rs := rfl
  simp only [gadget, jobs, pair, cons, he, BinaryNatEncoding.bitEncode_nat]

private theorem correct (x : List Bool) :
    subsetSumDec x = twoProcessorFlowShopChainsDec
      (render (Partition.reduceToSubsetSum (Partition.reduceFromSubsetSum x))) := by
  rw [Partition.reduceFromSubsetSum_correct]
  obtain ⟨as, ha⟩ : ∃ as : List ℕ, Partition.reduceFromSubsetSum x = bitEncode as := by
    unfold Partition.reduceFromSubsetSum
    cases SSVerify.decodeSS x with
    | none => exact ⟨_, rfl⟩
    | some p => exact ⟨_, rfl⟩
  rw [ha, Bool.eq_iff_iff]
  simp only [Partition.reduceToSubsetSum, Partition.partitionDec, bitDecode_bitEncode,
    render_eq, twoProcessorFlowShopChainsDec, decide_eq_true_eq, valid, true_and,
    Partition.feasible_iff_doubled_sublist]
  have hsum : (as.map (· * 2)).sum = 2 * as.sum := by
    simpa [Nat.mul_comm] using List.sum_map_mul_right as id 2
  exact ⟨forward hsum, backward hsum⟩

end Helpers

/-- **SAT reduces to TWO-PROCESSOR FLOW-SHOP SCHEDULING WITH CHAIN PRECEDENCE CONSTRAINTS.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lenstra, Rinnooy Kan, and Brucker (1977), Theorem 4(h);
Brucker and Knust's classification (`F2|chains|Cmax`). -/
public theorem satDec_polyManyOneRed_twoProcessorFlowShopChains :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorFlowShopChainsDec
    := by
  obtain ⟨f, hf, he⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨_, ((hf.comp Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyRender,
    fun x => (he x).trans (correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains
