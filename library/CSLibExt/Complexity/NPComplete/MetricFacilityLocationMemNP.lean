/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricFacilityLocationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Subperm

/-!
# NP membership for metric facility location

The assignment determines which facilities to open: discard all unused ones. The certificate
also lists the indices of the locations, the fees charged in candidate order (zero for unused
facilities), and the demand-weighted service costs in location order. The verifier checks the
lists pointwise and obtains their sums from the PARTITION reduction. All loops run over framed
lists, never up to an unchecked binary bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw Bits)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

-- An explicit index list avoids iterating up to the value of a malformed binary dimension.
private theorem range_iff (r : List ℕ) (n : ℕ) :
    (r.length = n ∧ r.getD 0 0 = 0 ∧
      ∀ v ∈ r, v + 1 < n → r.getD (v + 1) 0 = v + 1) ↔ r = List.range n := by
  constructor
  · rintro ⟨hl, h0, hs⟩
    have hi (j : ℕ) (hj : j < r.length) : r[j] = j := by
      induction j with
      | zero => rwa [List.getD_eq_getElem _ _ hj] at h0
      | succ j ih =>
        have hm := List.getElem_mem (l := r) (n := j) (by omega)
        rw [ih (by omega)] at hm
        simpa only [List.getD_eq_getElem _ _ hj] using hs j hm (by omega)
    exact List.ext_getElem (by simpa using hl) fun i h _ => by simp [hi i h]
  · rintro rfl
    refine ⟨List.length_range, ?_, fun v _ hv => ?_⟩
    · cases n <;> simp [List.getD]
    · rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_range]

private def Unique (s : List (ℕ × ℕ)) (r : List ℕ) (n : ℕ) : Prop :=
  ¬ n < s.length ∧ ∀ u ∈ r, ∀ v ∈ r, u < s.length → v < s.length →
    (s.getD u (0, 0)).1 = (s.getD v (0, 0)).1 → u = v

private theorem unique_iff (s : List (ℕ × ℕ)) (n : ℕ) (hb : ∀ p ∈ s, p.1 < n) :
    Unique s (List.range n) n ↔ (s.map Prod.fst).Nodup := by
  constructor
  · rintro ⟨hl, hi⟩
    rw [List.nodup_iff_injective_getElem]
    intro u v he
    have hu : u.val < s.length := by simpa using u.isLt
    have hv : v.val < s.length := by simpa using v.isLt
    apply Fin.ext
    apply hi _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) hu hv
    simpa only [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv,
      List.getElem_map] using he
  · intro h
    have hsub : s.map Prod.fst ⊆ List.range n := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact List.mem_range.mpr (hb p hp)
    refine ⟨not_lt.mpr (by simpa using (h.subperm hsub).length_le), ?_⟩
    intro u _ v _ hu hv he
    have hu' : u < (s.map Prod.fst).length := by simpa using hu
    have hv' : v < (s.map Prod.fst).length := by simpa using hv
    apply (h.getElem_inj_iff (hi := hu') (hj := hv')).mp
    simpa only [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv,
      List.getElem_map] using he

private def Geometry (i : MetricFacilityLocationInstance) (r : List ℕ) : Prop :=
  (∀ u ∈ r, ∀ v ∈ r, cost i u v = 0 ↔ u = v) ∧
  (∀ u ∈ r, ∀ v ∈ r, cost i u v = cost i v u) ∧
  (∀ u ∈ r, ∀ v ∈ r, ∀ w ∈ r, cost i u w ≤ cost i u v + cost i v w)

private def Shape (i : MetricFacilityLocationInstance) (r : List ℕ) : Prop :=
  i.2.1.length = i.1 ∧ (∀ row ∈ i.2.1, row.length = i.1) ∧ Geometry i r ∧
    (∀ p ∈ i.2.2.1, p.1 < i.1) ∧ Unique i.2.2.1 r i.1 ∧
    i.2.2.2.1.length = i.1 ∧ 0 < i.2.2.2.2

private theorem shape_iff (i : MetricFacilityLocationInstance) :
    Shape i (List.range i.1) ↔ WellFormed i := by
  simp only [Shape, Geometry, List.mem_range, WellFormed]
  have h := unique_iff i.2.2.1 i.1
  tauto

/-! ### Accounting for exactly the facilities used -/

private def fee (a : List ℕ) (p : ℕ × ℕ) : ℕ := if p.1 ∈ a then p.2 else 0

private def service (i : MetricFacilityLocationInstance) (a : List ℕ) (v : ℕ) : ℕ :=
  i.2.2.2.1.getD v 0 * cost i (a.getD v 0) v

private def Valid (i : MetricFacilityLocationInstance)
    (c : List ℕ × List ℕ × List ℕ × List ℕ) : Prop :=
  c.1 = List.range i.1 ∧ Shape i c.1 ∧ c.2.1.length = i.1 ∧
    (∀ u ∈ c.2.1, ∃ p ∈ i.2.2.1, p.1 = u) ∧
    c.2.2.1 = i.2.2.1.map (fee c.2.1) ∧ c.2.2.2 = c.1.map (service i c.2.1) ∧
    c.2.2.1.sum + c.2.2.2.sum ≤ i.2.2.2.2

private def usedSites (s : List (ℕ × ℕ)) (a : List ℕ) := s.filter fun p => decide (p.1 ∈ a)

private theorem fees_eq (s : List (ℕ × ℕ)) (a : List ℕ) :
    (s.map (fee a)).sum = ((usedSites s a).map Prod.snd).sum := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    unfold usedSites at *
    by_cases h : p.1 ∈ a <;> simp [fee, h, ← ih]

-- Since locations do not repeat, every used candidate is the very pair in the feasible sublist.
private theorem fees_le {s t : List (ℕ × ℕ)} {a : List ℕ} (hd : (s.map Prod.fst).Nodup)
    (ht : t.Sublist s) (ha : a ⊆ t.map Prod.fst) :
    (s.map (fee a)).sum ≤ (t.map Prod.snd).sum := by
  rw [fees_eq]
  have hs : usedSites s a ⊆ t := by
    intro p hp
    obtain ⟨hps, hu⟩ := List.mem_filter.mp hp
    obtain ⟨q, hq, he⟩ := List.mem_map.mp (ha (of_decide_eq_true hu))
    exact List.inj_on_of_nodup_map hd (ht.subset hq) hps he ▸ hq
  have nd : (usedSites s a).Nodup := (List.Nodup.of_map _ hd).filter _
  obtain ⟨l, hl, hsub⟩ := List.subperm_iff.mp (nd.subperm hs)
  rw [← (hl.map Prod.snd).sum_eq]
  exact (hsub.map Prod.snd).sum_le_sum fun _ _ => Nat.zero_le _

private theorem sound {i : MetricFacilityLocationInstance}
    {c : List ℕ × List ℕ × List ℕ × List ℕ} (h : Valid i c) :
    WellFormed i ∧ MetricFacilityLocationFeasible i := by
  obtain ⟨r, a, b, d⟩ := c
  simp only [Valid] at h
  obtain ⟨rfl, hw, hl, ha, rfl, rfl, hk⟩ := h
  refine ⟨(shape_iff i).mp hw, usedSites i.2.2.1 a, List.filter_sublist, a, hl, ?_, ?_⟩
  · intro v hv
    have hm : a.getD v 0 ∈ a := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    obtain ⟨p, hp, he⟩ := ha _ hm
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (he.symm ▸ hm)⟩, he⟩
  · rw [fees_eq] at hk
    exact hk

private theorem complete {i : MetricFacilityLocationInstance}
    (hw : WellFormed i) (hf : MetricFacilityLocationFeasible i) :
    ∃ c, Valid i c := by
  obtain ⟨t, ht, a, hl, ha, hk⟩ := hf
  have hs : a ⊆ t.map Prod.fst := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hu
    simpa only [List.getD_eq_getElem _ _ hv] using ha v (by omega)
  have hd := hw.2.2.2.2.2.1
  refine ⟨(List.range i.1, a, i.2.2.1.map (fee a), (List.range i.1).map (service i a)),
    rfl, (shape_iff i).mpr hw, hl, ?_, rfl, rfl, ?_⟩
  · intro u hu
    exact List.mem_map.mp ((ht.map Prod.fst).subset (hs hu))
  · exact (Nat.add_le_add_right (fees_le hd ht hs) _).trans hk

/-! ### Certificate size and the verifier on bit strings -/

-- A successful check bounds each individual charge by the budget. Only the size of the
-- budget, not its value, enters the bound on the two charge lists.
private theorem short {x : Bits} {i : MetricFacilityLocationInstance} (hx : bitDecode x = some i)
    {c : List ℕ × List ℕ × List ℕ × List ℕ}
    (h : Valid i c) : (bitEncode c).length ≤ 21 * (x.length + 1) ^ 2 := by
  obtain ⟨r, a, b, d⟩ := c
  simp only [Valid] at h
  obtain ⟨hr, hw, hl, ha, hb, hd, hk⟩ := h
  have hn : i.1 ≤ x.length := hw.1 ▸ decoded_middle_list_length_le hx
  have hrlen : r.length = i.1 := by rw [hr, List.length_range]
  have hs : i.2.2.1.length ≤ i.1 := le_of_not_gt hw.2.2.2.2.1.1
  have hv : ∀ u ∈ a, u < x.length := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := ha u hu
    exact (hw.2.2.2.1 p hp).trans_le hn
  have h₁ := bounded_nat_list_encode_length_le r x.length (hrlen.trans_le hn)
    (by rw [hr]; exact fun _ h => (List.mem_range.mp h).trans_le hn)
  have h₂ := bounded_nat_list_encode_length_le a x.length (hl.trans_le hn) hv
  let k := afterFrame (afterFrame (afterFrame (afterFrame x)))
  have he : decodeNat k = i.2.2.2.2 := Option.some.inj
    (decode_pair_fields (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2).2
  have hsize : i.2.2.2.2.size ≤ x.length + 1 := by
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    apply (Cslib.Complexity.FramedCNF.length_normalizeNat_le k).trans
    exact Nat.add_le_add_right ((length_afterFrame_le _).trans ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le x)))) 1
  have charges (l : List ℕ) (hlen : l.length ≤ i.1) (ht : l.sum ≤ i.2.2.2.2) :
      (bitEncode l).length ≤ x.length * (2 * (x.length + 1) + 1) := by
    refine (list_nat_encode_length_le l (x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hlen.trans hn))
    exact fun _ hm => (Nat.size_le_size ((List.le_sum_of_mem hm).trans ht)).trans hsize
  have h₃ := charges b (by rw [hb, List.length_map]; exact hs) (by omega)
  have h₄ := charges d (by rw [hd, List.length_map, hrlen]) (by omega)
  change (delimit (bitEncode r) ++ (delimit (bitEncode a) ++
    (delimit (bitEncode b) ++ bitEncode d))).length ≤ _
  simp only [List.length_append, length_delimit]
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

open ClosureCertificatesRaw (natMemRaw natMemRaw_eq polyNatMemRaw fstEqRaw anyF_fstEqRaw_eq
  polyFstEqRaw)

/-! ### Reading the index list and checking the metric on raw frames -/

-- The same argument reads a demand, a matrix row, or the location part of a candidate.
-- For an invalid index `frameAt` gives an empty payload, not necessarily a valid pair.
private theorem inspectFrame {α β : Type} [BitstringEncoding α] {raw : Bits} {xs : List α}
    (hx : bitDecode raw = some xs) (d : α) (read : Bits → β) (value : α → β)
    (h0 : read [] = value d) (ok : ∀ b a, bitDecode b = some a → read b = value a) (j : Bits) :
    read (frameAt j raw) = value (xs.getD (decodeNat j) d) := by
  by_cases h : decodeNat j < xs.length
  · rw [List.getD_eq_getElem _ _ h]
    exact ok _ _ (frameAt_decode hx h)
  · rw [List.getD_eq_default _ _ (le_of_not_gt h)]
    change (undelimitBlocks raw).bind (List.mapM bitDecode) = some xs at hx
    obtain ⟨bs, he, hm⟩ := Option.bind_eq_some_iff.mp hx
    have hl := length_eq_of_mapM_eq_some _ hm
    simpa only [frameAt, he, List.getD_eq_default _ _ (show bs.length ≤ decodeNat j by omega)]
      using h0

private theorem inspectCost {m : Bits} {i : MetricFacilityLocationInstance}
    (hm : bitDecode m = some i.2.1) (u v : Bits) :
    decodeNat (frameAt v (frameAt u m)) = cost i (decodeNat u) (decodeNat v) :=
  inspectFrame hm [] (fun row => decodeNat (frameAt v row))
    (fun row => row.getD (decodeNat v) 0) rfl (fun _ _ h =>
      inspectFrame h 0 decodeNat id rfl (fun _ _ e => Option.some.inj e) v) u

-- All three loops use the supplied index frames; only their decoded values matter.
private theorem onIndices {r : Bits} {vs : List ℕ} (hr : bitDecode r = some vs)
    {test : Bits → Bits → Bool} {ctx : Bits} (P : ℕ → Prop)
    (h : ∀ u, test ctx u = true ↔ P (decodeNat u)) :
    allF test ctx r = true ↔ ∀ v ∈ vs, P v := by
  classical
  rw [allF_decode hr (Q := fun v => decide (P v))]
  · simp
  intro u v hv
  rw [Bool.eq_iff_iff, decide_eq_true_eq, h, show decodeNat u = v from Option.some.inj hv]

private def nextIndex (q v : Bits) : Bool :=
  let j := encodeNat (decodeNat v + 1)
  !(decide (decodeNat j < decodeNat (firstFrame q))) ||
    decide (decodeNat (frameAt j (afterFrame q)) = decodeNat j)

private def indexCheck (n r : Bits) : Bool :=
  frameCountEq n r && decide (decodeNat (frameAt [] r) = 0) &&
    allF nextIndex (delimit n ++ r) r

private theorem indexCheck_iff {r : Bits} {vs : List ℕ} (hr : bitDecode r = some vs)
    (n : Bits) : indexCheck n r = true ↔ vs = List.range (decodeNat n) := by
  have index := inspectFrame hr 0 decodeNat id rfl (fun _ _ h => Option.some.inj h)
  rw [indexCheck, Bool.and_eq_true, Bool.and_eq_true, frameCountEq_decode hr,
    decide_eq_true_eq, decide_eq_true_eq, index, and_assoc, ← range_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => onIndices hr _ ?_
  intro v
  simp [nextIndex, index, imp_iff_not_or]

-- Check the path from u to w via v; the context holds u, v and the matrix.
private def viaCheck (q w : Bits) : Bool :=
  let u := firstFrame q
  let v := firstFrame (afterFrame q)
  let m := afterFrame (afterFrame q)
  !(decide (decodeNat (encodeNat (decodeNat (frameAt v (frameAt u m)) +
    decodeNat (frameAt w (frameAt v m)))) < decodeNat (frameAt w (frameAt u m))))

-- The outer context consists of the index list, the matrix and the candidate list.
private def pairCheck (q v : Bits) : Bool :=
  let u := firstFrame q
  let r := firstFrame (afterFrame q)
  let m := firstFrame (afterFrame (afterFrame q))
  let s := afterFrame (afterFrame (afterFrame q))
  let same := decide (decodeNat u = decodeNat v)
  let dist := frameAt v (frameAt u m)
  (decide (decodeNat dist = 0) == same) &&
    decide (decodeNat dist = decodeNat (frameAt u (frameAt v m))) &&
    allF viaCheck (delimit u ++ (delimit v ++ m)) r &&
    (!(frameLt u s && frameLt v s && decide (decodeNat (firstFrame (frameAt u s)) =
      decodeNat (firstFrame (frameAt v s)))) || same)

private def siteCheck (q u : Bits) : Bool := allF pairCheck (delimit u ++ q) (firstFrame q)

private theorem sites_iff {i : MetricFacilityLocationInstance} {vs : List ℕ} {r m s : Bits}
    (hr : bitDecode r = some vs) (hm : bitDecode m = some i.2.1)
    (hs : bitDecode s = some i.2.2.1) (hn : ¬ i.1 < i.2.2.1.length) :
    allF siteCheck (delimit r ++ (delimit m ++ s)) r = true ↔
      Geometry i vs ∧ Unique i.2.2.1 vs i.1 := by
  have loc (j : Bits) : decodeNat (firstFrame (frameAt j s)) =
      (i.2.2.1.getD (decodeNat j) (0, 0)).1 :=
    inspectFrame hs (0, 0) (fun b => decodeNat (firstFrame b)) Prod.fst rfl
      (fun _ _ h => Option.some.inj (decode_pair_fields h).1) j
  let P := fun u v : ℕ => ((cost i u v = 0 ↔ u = v) ∧ cost i u v = cost i v u) ∧
    (∀ w ∈ vs, cost i u w ≤ cost i u v + cost i v w)
  let D := fun u v : ℕ => u < i.2.2.1.length → v < i.2.2.1.length →
    (i.2.2.1.getD u (0, 0)).1 = (i.2.2.1.getD v (0, 0)).1 → u = v
  refine Iff.trans (onIndices hr (fun u => ∀ v ∈ vs, P u v ∧ D u v) ?_) ?_
  · intro u
    rw [siteCheck, firstFrame_delimit]
    apply onIndices hr
    intro v
    simp only [pairCheck, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      inspectCost (i := i) hm, frameLt_decode hs, loc, P, D]
    refine and_congr (and_congr ?_ ?_) ?_
    · rw [beq_iff_eq, Bool.eq_iff_iff]
      simp
    · apply onIndices hr
      intro w
      simp [viaCheck, inspectCost (i := i) hm]
    · simp [imp_iff_not_or, or_assoc]
  · simp only [P, D, forall_and, Geometry, Unique, hn, not_false_eq_true, true_and, and_assoc]

/-! ### Checking the two columns of charges -/

-- Align the supplied bill with its source frames, comparing the decoded cost of each entry.
private theorem bill_iff {α : Type} [BitstringEncoding α] {src dst ctx : Bits}
    {xs : List α} {ys : List ℕ} {test : Bits → Bits → Bits → Bool}
    (hx : bitDecode src = some xs) (hy : bitDecode dst = some ys) (f : α → ℕ)
    (ok : ∀ b a, bitDecode b = some a → ∀ y, test ctx b y = decide (decodeNat y = f a)) :
    all2 test ctx src dst = true ↔ ys = xs.map f := by
  rw [all2_decode hx hy (Q := fun a y => decide (y = f a))]
  · clear hx hy
    induction xs generalizing ys with
    | nil => cases ys <;> simp
    | cons b xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
        specialize @ih ys
        simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
          List.map_cons, List.cons.injEq, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
        exact ⟨fun h => ⟨h.2.1, ih.mp ⟨h.1, h.2.2⟩⟩, fun h =>
          ⟨(ih.mpr h.2).1, h.1, (ih.mpr h.2).2⟩⟩
  intro x y b n hb hn
  rw [ok x b hb, show decodeNat y = n from Option.some.inj hn]

private def buildingCharge (a p y : Bits) : Bool :=
  decide (decodeNat y = decodeNat (if natMemRaw a (firstFrame p) then afterFrame p else []))

private def demandCharge (q v y : Bits) : Bool :=
  let a := firstFrame q
  let d := firstFrame (afterFrame q)
  let m := afterFrame (afterFrame q)
  decide (decodeNat y = decodeNat (encodeNat (decodeNat (frameAt v d) *
    decodeNat (frameAt v (frameAt (frameAt v a) m)))))

private def checkBill (n m s d k r a b t : Bits) : Bool :=
  indexCheck n r && frameCountEq n m &&
    allF (fun n row => frameCountEq n row) n m &&
    allF (fun n p => decide (decodeNat (firstFrame p) < decodeNat n)) n s &&
    !frameLt n s && allF siteCheck (delimit r ++ (delimit m ++ s)) r &&
    frameCountEq n d && decide (0 < decodeNat k) && frameCountEq n a &&
    allF (fun s u => anyF fstEqRaw u s) s a && all2 buildingCharge a s b &&
    all2 demandCharge (delimit a ++ (delimit d ++ m)) r t &&
    !(decide (decodeNat k < decodeNat (encodeNat
      (decodeNat (firstFrame (Partition.reduceToSubsetSum b)) +
       decodeNat (firstFrame (Partition.reduceToSubsetSum t))))))

private theorem checkBill_iff {n m s d k r a b t : Bits} {i : MetricFacilityLocationInstance}
    {vs as bs ts : List ℕ} (hn : decodeNat n = i.1) (hm : bitDecode m = some i.2.1)
    (hs : bitDecode s = some i.2.2.1) (hd : bitDecode d = some i.2.2.2.1)
    (hk : decodeNat k = i.2.2.2.2) (hr : bitDecode r = some vs) (ha : bitDecode a = some as)
    (hb : bitDecode b = some bs) (ht : bitDecode t = some ts) :
    checkBill n m s d k r a b t = true ↔ Valid i (vs, as, bs, ts) := by
  have rows : allF (fun n row => frameCountEq n row) n m = true ↔
      ∀ row ∈ i.2.1, row.length = i.1 := by
    rw [allF_decode hm (Q := fun row => decide (row.length = i.1))]
    · simp
    intro w row hw
    rw [frameCountEq_decode hw, hn]
  have candidates : allF (fun n p => decide (decodeNat (firstFrame p) < decodeNat n)) n s =
      true ↔ ∀ p ∈ i.2.2.1, p.1 < i.1 := by
    rw [allF_decode hs (Q := fun p => decide (p.1 < i.1))]
    · simp
    intro w p hw
    rw [hn, show decodeNat (firstFrame w) = p.1 from Option.some.inj (decode_pair_fields hw).1]
  have assigned : allF (fun s u => anyF fstEqRaw u s) s a = true ↔
      ∀ u ∈ as, ∃ p ∈ i.2.2.1, p.1 = u := by
    apply onIndices ha
    intro u
    simp [anyF_fstEqRaw_eq u hs]
  have fees : all2 buildingCharge a s b = true ↔ bs = i.2.2.1.map (fee as) := by
    apply bill_iff hs hb
    intro w p hw y
    have e : decodeNat (firstFrame w) = p.1 := Option.some.inj (decode_pair_fields hw).1
    have f : decodeNat (afterFrame w) = p.2 := Option.some.inj (decode_pair_fields hw).2
    by_cases h : p.1 ∈ as <;>
      simp [buildingCharge, natMemRaw_eq ha, e, f, h, fee, show decodeNat [] = 0 from rfl]
  have charges : all2 demandCharge (delimit a ++ (delimit d ++ m)) r t = true ↔
      ts = vs.map (service i as) := by
    apply bill_iff hr ht
    intro w v hw y
    simp [demandCharge, inspectCost (i := i) hm,
      inspectFrame hd 0 decodeNat id rfl (fun _ _ h => Option.some.inj h),
      inspectFrame ha 0 decodeNat id rfl (fun _ _ h => Option.some.inj h),
      show decodeNat w = v from Option.some.inj hw, service]
  have total (w : Bits) (l : List ℕ) (h : bitDecode w = some l) :
      decodeNat (firstFrame (Partition.reduceToSubsetSum w)) = l.sum := by
    simp [Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]
  simp only [checkBill, Bool.and_eq_true, indexCheck_iff hr, frameCountEq_decode hm,
    frameCountEq_decode hd, frameCountEq_decode ha, frameLt_decode hs, rows, candidates,
    assigned, fees, charges, total b bs hb, total t ts ht, hn, hk, Valid, Shape,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, decode_encodeNat,
    not_lt]
  by_cases h : i.2.2.1.length ≤ i.1
  · rw [sites_iff (i := i) hr hm hs (not_lt.mpr h)]
    simp only [h, and_true, and_assoc]
    tauto
  · simp [Unique, h]

/-! ### Running time of the frame checks -/

private theorem polySiteCheck : IsPolyTime fun z => siteCheck (firstFrame z) (afterFrame z) := by
  have u := polyFirstFrame.comp polyFirstFrame
  have v := polyAfterFrame
  have q := polyFirstFrame.comp polyAfterFrame
  have r := q.comp polyFirstFrame
  have rest := q.comp polyAfterFrame
  have m := rest.comp polyFirstFrame
  have s := rest.comp polyAfterFrame
  have equal := polyNatEq u v
  have dist := polyFrameAt v (polyFrameAt u m)
  have ht : IsPolyTime fun z => viaCheck (firstFrame z) (afterFrame z) := by
    have j := q.comp polyFirstFrame
    have row := polyFrameAt u rest
    exact polyNotB (polyNatLt (polyEncodeAdd (polyFrameAt j row)
      (polyFrameAt v (polyFrameAt j rest))) (polyFrameAt v row))
  have hp : IsPolyTime fun z => pairCheck (firstFrame z) (afterFrame z) := by
    have diag := combine (fun a b => a == b) (polyNatEq dist (polyConst [])) equal
    have sym := polyNatEq dist (polyFrameAt u (polyFrameAt v m))
    have tri := polyAllF (P := viaCheck) ht (polyPack u (polyPack v m)) r
    have both := combine Bool.and (polyFrameLt u s) (polyFrameLt v s)
    have sameLoc := polyNatEq ((polyFrameAt u s).comp polyFirstFrame)
      ((polyFrameAt v s).comp polyFirstFrame)
    exact combine Bool.and (combine Bool.and (combine Bool.and diag sym) tri)
      (combine Bool.or (polyNotB (combine Bool.and both sameLoc)) equal)
  exact polyAllF (P := pairCheck) hp (polyPack v polyFirstFrame) u

private theorem polyCheckBill {n m s d k r a b t : Bits → Bits} (hn : IsPolyTime n)
    (hm : IsPolyTime m) (hs : IsPolyTime s) (hd : IsPolyTime d) (hk : IsPolyTime k)
    (hr : IsPolyTime r) (ha : IsPolyTime a) (hb : IsPolyTime b) (ht : IsPolyTime t) :
    IsPolyTime fun z => checkBill (n z) (m z) (s z) (d z) (k z) (r z) (a z) (b z) (t z) := by
  have p := polyFirstFrame.comp polyFirstFrame
  have q := polyFirstFrame.comp polyAfterFrame
  have u := polyAfterFrame.comp polyFirstFrame
  have v := polyAfterFrame.comp polyAfterFrame
  have zero := polyConst []
  have step : IsPolyTime fun z => nextIndex (firstFrame z) (afterFrame z) := by
    have j := polyEncodeAdd polyAfterFrame (polyConst (encodeNat 1))
    exact combine Bool.or (polyNotB (polyNatLt j p)) (polyNatEq (polyFrameAt j q) j)
  have indices := combine Bool.and (combine Bool.and (polyFrameCountEq hn hr)
    (polyNatEq (polyFrameAt zero hr) zero)) (polyAllF (P := nextIndex) step (polyPack hn hr) hr)
  have rows := polyAllF (P := fun n row => frameCountEq n row)
    (polyFrameCountEq polyFirstFrame polyAfterFrame) hn hm
  have locs := polyAllF (P := fun n w => decide (decodeNat (firstFrame w) < decodeNat n))
    (polyNatLt u polyFirstFrame) hn hs
  have pairs := polyAllF (P := siteCheck) polySiteCheck (polyPack hr (polyPack hm hs)) hr
  have assigned := polyAllF (P := fun s u => anyF fstEqRaw u s)
    (polyAnyF (P := fstEqRaw) (polyFstEqRaw polyFirstFrame polyAfterFrame)
      polyAfterFrame polyFirstFrame) hs ha
  have fees := polyAll2 (P := buildingCharge) (polyNatEq v
    (polyIte (polyNatMemRaw polyFirstFrame (u.comp polyFirstFrame)) (u.comp polyAfterFrame) zero))
    ha hs hb
  have travel := polyFrameAt u (polyFrameAt (polyFrameAt u p) (q.comp polyAfterFrame))
  have charges := polyAll2 (P := demandCharge)
    (polyNatEq v (polyEncodeMul (polyFrameAt u (q.comp polyFirstFrame)) travel))
    (polyPack ha (polyPack hd hm)) hr ht
  have sum := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame
  have budget := polyNotB (polyNatLt hk (polyEncodeAdd (hb.comp sum) (ht.comp sum)))
  have matrix := combine Bool.and (combine Bool.and indices (polyFrameCountEq hn hm)) rows
  have sites := combine Bool.and (combine Bool.and (combine Bool.and matrix locs)
    (polyNotB (polyFrameLt hn hs))) pairs
  have instanceOk := combine Bool.and (combine Bool.and sites (polyFrameCountEq hn hd))
    (polyNatLt zero hk)
  have assignment :=
    combine Bool.and (combine Bool.and instanceOk (polyFrameCountEq hn ha)) assigned
  exact combine Bool.and (combine Bool.and (combine Bool.and assignment fees) charges) budget

private def rawVerifier (x w : Bits) : Bool :=
  let m := afterFrame x
  let s := afterFrame m
  let d := afterFrame s
  let a := afterFrame w
  let b := afterFrame a
  (bitDecode (α := MetricFacilityLocationInstance) x).isSome &&
    (bitDecode (α := List ℕ × List ℕ × List ℕ × List ℕ) w).isSome &&
    checkBill (firstFrame x) (firstFrame m) (firstFrame s) (firstFrame d) (afterFrame d)
      (firstFrame w) (firstFrame a) (firstFrame b) (afterFrame b)

private theorem rawVerifier_spec :
    IsPolyTime (fun q : Bits × Bits => rawVerifier q.1 q.2) ∧
      ∀ x w, rawVerifier x w = true ↔
        ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Valid i c := by
  have l := polyDecodable_list polyDecodable_nat
  have hi : PolyDecodable MetricFacilityLocationInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list l)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)) (polyDecodable_prod l polyDecodable_nat)))
  have hc := polyDecodable_prod l (polyDecodable_prod l (polyDecodable_prod l l))
  constructor
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp hu
    have w := polyAfterFrame.comp hu
    have m := x.comp polyAfterFrame
    have s := m.comp polyAfterFrame
    have d := s.comp polyAfterFrame
    have a := w.comp polyAfterFrame
    have b := a.comp polyAfterFrame
    have bill := polyCheckBill (x.comp polyFirstFrame) (m.comp polyFirstFrame)
      (s.comp polyFirstFrame) (d.comp polyFirstFrame) (d.comp polyAfterFrame)
      (w.comp polyFirstFrame) (a.comp polyFirstFrame) (b.comp polyFirstFrame)
      (b.comp polyAfterFrame)
    apply polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) bill)
    intro q
    rw [show bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 from rfl]
    simp [Function.comp_apply, unframeBits_encode, rawVerifier]
  · intro x w
    cases hx : bitDecode (α := MetricFacilityLocationInstance) x with
    | none => simp [rawVerifier, hx]
    | some i =>
      cases hw : bitDecode (α := List ℕ × List ℕ × List ℕ × List ℕ) w with
      | none => simp [rawVerifier, hw]
      | some c =>
        obtain ⟨hn, hm⟩ := decode_pair_fields hx
        obtain ⟨hm, hs⟩ := decode_pair_fields hm
        obtain ⟨hs, hd⟩ := decode_pair_fields hs
        obtain ⟨hd, hk⟩ := decode_pair_fields hd
        obtain ⟨hr, ha⟩ := decode_pair_fields hw
        obtain ⟨ha, hb⟩ := decode_pair_fields ha
        obtain ⟨hb, ht⟩ := decode_pair_fields hb
        simpa [rawVerifier, hx, hw] using checkBill_iff (i := i) (n := firstFrame x)
          (k := afterFrame (afterFrame (afterFrame (afterFrame x))))
          (Option.some.inj hn) hm hs hd (Option.some.inj hk) hr ha hb ht

/-- **METRIC FACILITY LOCATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricFacilityLocation_mem_NP :
    metricFacilityLocationDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨hv, he⟩ := rawVerifier_spec
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, fun q => rawVerifier q.1 q.2, hv, fun x => ?_⟩
  cases hx : bitDecode (α := MetricFacilityLocationInstance) x with
  | none => simp [metricFacilityLocationDec, hx, he]
  | some i =>
    simp only [metricFacilityLocationDec, hx, decide_eq_true_eq, he]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc⟩ := complete hw hf
      exact ⟨bitEncode c, by simpa using short hx hc, i, c, rfl, bitDecode_bitEncode c, hc⟩
    · rintro ⟨w, _, j, c, hj, _, hc⟩
      obtain rfl := Option.some.inj hj
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MetricFacilityLocation
