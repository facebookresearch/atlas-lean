/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionPatternDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Pairing

/-!
# INTERSECTION PATTERN belongs to NP

A certificate lists binary multiplicities and one bit mask per set. The entry at `(i, j)` is
checked by SUBSET-SUM using the conjunction of masks `i` and `j`. In particular the verifier
never expands a multiplicity into that many elements.

To bound the number of multiplicities, keep a smallest subset of the original ground set on
which natural weights still realise the given intersections. Distinct subsets of this support
have different vectors of unweighted intersection counts: a collision would let us transfer
weight until a support point disappears. Each coordinate is bounded by the corresponding input
entry, so counting these vectors gives a polynomial bound on the support size.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionPattern

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Compressing the ground set -/

-- Move the same number of copies from each point of `p` to each point of `q`.
-- The weight of every set meeting `p` and `q` equally often is unchanged.
private theorem transfer {s p q : Finset ℕ} (hp : p ⊆ s) (hq : q ⊆ s) (hne : ¬p ⊆ q)
    (w : ℕ → ℕ) : ∃ a ∈ s, ∃ v : ℕ → ℕ, ∀ e : Finset ℕ, (p ∩ e).card = (q ∩ e).card →
      ∑ x ∈ s.erase a ∩ e, v x = ∑ x ∈ s ∩ e, w x := by
  have hdiff : (p \ q).Nonempty := Finset.sdiff_nonempty.mpr hne
  obtain ⟨a, ha, hmin⟩ := (p \ q).exists_min_image w hdiff
  obtain ⟨hap, haq⟩ := Finset.mem_sdiff.mp ha
  let v := fun x => w x + (if x ∈ q then w a else 0) - (if x ∈ p then w a else 0)
  have hv : v a = 0 := by simp [v, hap, haq]
  refine ⟨a, hp hap, v, fun e he => ?_⟩
  have herase : ∑ x ∈ s.erase a ∩ e, v x = ∑ x ∈ s ∩ e, v x := by
    refine Finset.sum_subset (Finset.inter_subset_inter (Finset.erase_subset _ _) le_rfl) ?_
    intro x hx hnot
    by_cases h : x = a
    · exact h ▸ hv
    · exact False.elim (hnot (Finset.mem_inter.mpr
        ⟨Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hx).1⟩, (Finset.mem_inter.mp hx).2⟩))
  have count (r : Finset ℕ) (hr : r ⊆ s) :
      (∑ x ∈ s ∩ e, if x ∈ r then w a else 0) = (r ∩ e).card * w a := by
    have h : s ∩ e ∩ r = r ∩ e := by
      ext x
      simp only [Finset.mem_inter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr h.1, h.2⟩, h.1⟩⟩
    rw [Finset.sum_ite_mem, h, Finset.sum_const, smul_eq_mul]
  rw [herase]
  apply Nat.add_right_cancel (m := (p ∩ e).card * w a)
  calc
    _ = ∑ x ∈ s ∩ e, (v x + if x ∈ p then w a else 0) := by
      rw [Finset.sum_add_distrib, count p hp]
    _ = ∑ x ∈ s ∩ e, (w x + if x ∈ q then w a else 0) := by
      refine Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel ?_
      by_cases hxp : x ∈ p
      · by_cases hxq : x ∈ q
        · simp [hxp, hxq]
        · simpa [hxp, hxq] using hmin x (Finset.mem_sdiff.mpr ⟨hxp, hxq⟩)
      · simp [hxp]
    _ = _ := by rw [Finset.sum_add_distrib, count q hq, he]

private theorem sparse {n b : ℕ} (C : Fin n → Finset ℕ)
    (bound : ∀ i j, (C i ∩ C j).card < 2 ^ b) :
    ∃ (s : Finset ℕ) (w : ℕ → ℕ), s.card ≤ b * (n * n) ∧ (∀ a ∈ s, (w a).size ≤ b) ∧
      ∀ i j, ∑ a ∈ s ∩ (C i ∩ C j), w a = (C i ∩ C j).card := by
  classical
  let U := Finset.univ.biUnion C
  let good := fun s : Finset ℕ => ∃ w : ℕ → ℕ,
    ∀ i j, ∑ a ∈ s ∩ (C i ∩ C j), w a = (C i ∩ C j).card
  have hU : good U := by
    refine ⟨fun _ => 1, fun i j => ?_⟩
    have hs : C i ∩ C j ⊆ U := fun a ha =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_inter.mp ha).1⟩
    simp [Finset.inter_eq_right.mpr hs]
  have hn : (U.powerset.filter good).Nonempty :=
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hU⟩⟩
  obtain ⟨s, hs, hmin⟩ := (U.powerset.filter good).exists_min_image Finset.card hn
  obtain ⟨hsU, w, hw⟩ := Finset.mem_filter.mp hs
  have hsub := Finset.mem_powerset.mp hsU
  refine ⟨s, w, ?_, ?_, hw⟩
  · let f : ↥s.powerset → Fin n × Fin n → Fin (2 ^ b) := fun p ij =>
      ⟨(p.val ∩ (C ij.1 ∩ C ij.2)).card,
        lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) (bound _ _)⟩
    have sub (p q : ↥s.powerset) (he : f p = f q) : p.val ⊆ q.val := by
      by_contra h
      obtain ⟨a, ha, v, hv⟩ := transfer (Finset.mem_powerset.mp p.property)
        (Finset.mem_powerset.mp q.property) h w
      have hg : good (s.erase a) := by
        refine ⟨v, fun i j => (hv _ ?_).trans (hw i j)⟩
        exact congrArg Fin.val (congrFun he (i, j))
      exact (Finset.card_erase_lt_of_mem ha).not_ge (hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a s).trans hsub), hg⟩))
    have inj : Function.Injective f := fun p q he =>
      Subtype.ext (Finset.Subset.antisymm (sub p q he) (sub q p he.symm))
    have hc := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_coe, Finset.card_powerset, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← pow_mul] at hc
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  · intro a ha
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (hsub ha)
    apply Nat.size_le.mpr
    apply lt_of_le_of_lt _ (bound i i)
    rw [← hw]
    exact Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_inter.mpr ⟨ha, Finset.mem_inter.mpr ⟨hi, hi⟩⟩)

/-! ### Weighted intersections -/

private abbrev Bits := List Bool

private def overlap (weights : List ℕ) (u v : Bits) : ℕ :=
  (pick weights (List.zipWith Bool.and u v)).sum

-- One disjoint block of points per position, shared by all masks selecting that position.
private theorem realise (weights : List ℕ) :
    ∃ F : Bits → Finset ℕ, ∀ u v, (F u ∩ F v).card = overlap weights u v := by
  induction weights with
  | nil => exact ⟨fun _ => ∅, fun u v => by simp [overlap, pick]⟩
  | cons w ws ih =>
    obtain ⟨F, hF⟩ := ih
    let join := fun s t : Finset ℕ =>
      (({0} ×ˢ s) ∪ ({1} ×ˢ t) : Finset (ℕ × ℕ)).map Nat.pairEquiv.toEmbedding
    have hj (s t a b : Finset ℕ) :
        (join s t ∩ join a b).card = (s ∩ a).card + (t ∩ b).card := by
      have eq : (({0} ×ˢ s) ∪ ({1} ×ˢ t) : Finset (ℕ × ℕ)) ∩
          (({0} ×ˢ a) ∪ ({1} ×ˢ b)) = ({0} ×ˢ (s ∩ a)) ∪ ({1} ×ˢ (t ∩ b)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
        by_cases h : i = 0 <;> simp [h]
        grind
      have hd : Disjoint ({0} ×ˢ (s ∩ a) : Finset (ℕ × ℕ)) ({1} ×ˢ (t ∩ b)) := by
        simp [Finset.disjoint_left]
        grind
      unfold join
      rw [← Finset.map_inter, Finset.card_map, eq, Finset.card_union_of_disjoint hd]
      simp
    refine ⟨fun u => join (if u.headD false then Finset.range w else ∅) (F u.tail),
      fun u v => ?_⟩
    rw [hj, hF, overlap, overlap, sum_pick_cons]
    cases u with
    | nil => cases v <;> simp
    | cons x u =>
      cases v with
      | nil => simp
      | cons y v => cases x <;> cases y <;> simp

private theorem overlap_masks (s : Finset ℕ) (w : ℕ → ℕ) (p q : Finset ℕ) :
    overlap (s.toList.map w) (s.toList.map fun a => decide (a ∈ p))
      (s.toList.map fun a => decide (a ∈ q)) = ∑ a ∈ s ∩ (p ∩ q), w a := by
  rw [← Finset.sum_ite_mem]
  have aux (l : List ℕ) : overlap (l.map w) (l.map fun a => decide (a ∈ p))
      (l.map fun a => decide (a ∈ q)) = (l.map fun a => if a ∈ p ∩ q then w a else 0).sum := by
    unfold overlap
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, sum_pick_cons]
      simpa using ih
  rw [aux, ← List.sum_toFinset _ s.nodup_toList, Finset.toList_toFinset]

/-! ### The raw verifier -/

-- Interleave two masks by exclusive or on alternate positions, then conjoin adjacent bits.
private def spread (left : Bool) : Bits → Bits :=
  scan (fun (_ : Unit) x => ((), if left then [x, false] else [false, x])) (fun _ => []) ()

private def pairAnd : Bits → Bits :=
  scan (fun (q : Option Bool) x => match q with
    | none => (some x, [])
    | some y => (none, [y && x])) (fun _ => []) none

private theorem polyAnd {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun x => List.zipWith Bool.and (u x) (v x) := by
  have eq (a b : Bits) : pairAnd (List.zipWith xor (spread true a) (spread false b)) =
      List.zipWith Bool.and a b := by
    induction a generalizing b with
    | nil => rfl
    | cons x a ih =>
      cases b with
      | nil => rfl
      | cons y b =>
        change ((x ^^ false) && (false ^^ y)) ::
          pairAnd (List.zipWith xor (spread true a) (spread false b)) = _
        rw [ih]
        simp
  have hs (l) : IsPolyTime (spread l) := polyScan _ _ _
  have h := ((polyPair (hu.comp (hs true)) (hv.comp (hs false))).comp
    ZipXor.isPolyTime_zipWith_xor).comp (show IsPolyTime pairAnd from polyScan _ _ _)
  simpa only [Function.comp_def, eq] using h

-- The certificate consists of one frame holding a canonical stream of weights, followed by a
-- frame for each raw mask. A zero-target check with the empty mask validates the weight stream.
private def weightsCode (weights : List ℕ) : Bits :=
  weights.flatMap fun w => delimit (encodeNat w)

private def cellRaw (ctx target v : Bits) : Bool :=
  ssCheck (delimit (normalizeNat target) ++ firstFrame ctx)
    (List.zipWith Bool.and (afterFrame ctx) v)

private def rowRaw (ctx row u : Bits) : Bool :=
  all2 cellRaw (delimit (firstFrame ctx) ++ u) row (afterFrame ctx)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := IntersectionPatternInstance) q.1).isSome &&
    ssCheck (delimit (encodeNat 0) ++ firstFrame q.2) [] &&
    all2 rowRaw (delimit (firstFrame q.2) ++ afterFrame q.2) q.1 (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hCell : IsPolyTime fun s => cellRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    (polyPair (polyPack ((hA.comp hF).comp
      Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat) (hF.comp hF))
      (polyAnd (hF.comp hA) (hA.comp hA))).comp isPolyTime_ssCheck
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hCell (polyPack (hF.comp hF) (hA.comp hA)) (hA.comp hF) (hF.comp hA)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hd _ hx)
    ((polyPair (polyPack (hc (encodeNat 0)) (hw.comp hF)) (hc [])).comp isPolyTime_ssCheck))
    (polyAll2 hRow (polyPack (hw.comp hF) (hw.comp hA)) hx (hw.comp hA))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Reading the checks by position -/

-- The left argument decodes as a list; the right one consists of raw frames.
private theorem all2_masks {α : Type} [BitstringEncoding α] {x y c : Bits} {as : List α}
    {ms : List Bits} {P : Bits → Bits → Bits → Bool} (d : α) (Q : α → Bits → Prop)
    (hx : bitDecode x = some as) (hy : undelimitBlocks y = some ms)
    (h : ∀ r a u, bitDecode r = some a → (P c r u = true ↔ Q a u)) :
    all2 P c x y = true ↔ as.length = ms.length ∧
      ∀ k < as.length, Q (as.getD k d) (ms.getD k []) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨rs, hr, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [all2, hr, hy, Bool.and_eq_true, decide_eq_true_eq, hf.length_eq, List.all_eq_true]
  refine and_congr_right fun hl => ⟨?_, ?_⟩
  · intro hall k hk
    have hk' : k < rs.length := hf.length_eq.symm ▸ hk
    have hkm : k < ms.length := hl ▸ hk
    have hz : k < (rs.zip ms).length := by simp [hk', hkm]
    have hp := hall _ (List.getElem_mem hz)
    rw [List.getElem_zip] at hp
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hkm]
    exact (h _ _ _ (hf.get hk' hk)).mp hp
  · intro hq p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    have hk' : k < rs.length := by simp only [List.length_zip] at hk; omega
    have hka : k < as.length := hf.length_eq ▸ hk'
    have hkm : k < ms.length := hl ▸ hka
    have hv := hq k hka
    rw [List.getD_eq_getElem _ _ hka, List.getD_eq_getElem _ _ hkm] at hv
    rw [List.getElem_zip]
    exact (h _ _ _ (hf.get hk' hka)).mpr hv

private theorem weights_valid (W : Bits) :
    ssCheck (delimit (encodeNat 0) ++ W) [] = true ↔ ∃ ws, W = weightsCode ws := by
  constructor
  · intro h
    unfold ssCheck at h
    split at h
    · rename_i ws t ht
      have he := decodeSS_eq_some.mp ht
      unfold encodeSS at he
      have hr := congrArg afterFrame he
      rw [afterFrame_delimit, afterFrame_delimit] at hr
      exact ⟨ws, hr.symm⟩
    · contradiction
  · rintro ⟨ws, rfl⟩
    change ssCheck (encodeSS ws 0) [] = true
    rw [ssCheck_encode]
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [sum_pick_cons]; simpa using ih

private def Matches (A : IntersectionPatternInstance) (ws : List ℕ) (ms : List Bits) : Prop :=
  A.length = ms.length ∧ ∀ i < A.length, (A.getD i []).length = ms.length ∧
    ∀ j < (A.getD i []).length,
      overlap ws (ms.getD i []) (ms.getD j []) = (A.getD i []).getD j 0

private theorem rows_iff {x M : Bits} {A : IntersectionPatternInstance} {ms : List Bits}
    (hx : bitDecode x = some A) (hm : undelimitBlocks M = some ms) (ws : List ℕ) :
    all2 rowRaw (delimit (weightsCode ws) ++ M) x M = true ↔ Matches A ws ms := by
  unfold Matches
  refine all2_masks [] (fun row u => row.length = ms.length ∧ ∀ j < row.length,
    overlap ws u (ms.getD j []) = row.getD j 0) hx hm ?_
  intro r row u hr
  rw [rowRaw, firstFrame_delimit, afterFrame_delimit]
  refine all2_masks 0 (fun t v => overlap ws u v = t) hr hm ?_
  intro p t v hp
  rw [cellRaw, firstFrame_delimit, afterFrame_delimit, normalizeNat_eq_encode_decode,
    show decodeNat p = t from Option.some.inj hp]
  exact ssCheck_encode ws t _

private theorem sound {x w : Bits} {A : IntersectionPatternInstance}
    (hx : bitDecode x = some A) (hv : verify (x, w) = true) :
    WellFormed A ∧ IntersectionPatternFeasible A := by
  simp only [verify, Bool.and_eq_true, weights_valid] at hv
  obtain ⟨⟨-, ws, hw⟩, hrows⟩ := hv
  rw [hw] at hrows
  cases hm : undelimitBlocks (afterFrame w) with
  | none => simp [all2, hm] at hrows
  | some ms =>
    obtain ⟨hlen, h⟩ := (rows_iff hx hm ws).mp hrows
    obtain ⟨F, hF⟩ := realise ws
    constructor
    · intro row hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have he := (h i hi).1.trans hlen.symm
      rwa [List.getD_eq_getElem _ _ hi] at he
    · refine ⟨fun i => F (ms.getD i []), fun i j => ?_⟩
      rw [hF]
      exact (h i i.isLt).2 j (by rw [(h i i.isLt).1, ← hlen]; exact j.isLt)

/-! ### A short accepting certificate -/

private def certificate (ws : List ℕ) (ms : List Bits) : Bits :=
  delimit (weightsCode ws) ++ (ms.map delimit).flatten

private theorem certificate_length {ws : List ℕ} {ms : List Bits} {n : ℕ}
    (hn : ms.length ≤ n) (hw : ws.length ≤ (n + 1) ^ 3)
    (hb : ∀ w ∈ ws, w.size ≤ n + 1) (hm : ∀ m ∈ ms, m.length = ws.length) :
    (certificate ws ms).length ≤ 10 * (n + 1) ^ 4 := by
  have hwc : (weightsCode ws).length ≤ ws.length * (2 * (n + 1) + 1) := by
    apply le_trans _ (list_nat_encode_length_le ws (n + 1) hb)
    apply le_of_eq
    clear hw hb hm
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      change (delimit (encodeNat w) ++ weightsCode ws).length =
        (delimit (encodeNat w) ++ bitEncode ws).length
      rw [List.length_append, List.length_append, ih]
  have hmc : (ms.map delimit).flatten.length = ms.length * (2 * ws.length + 1) := by
    clear hn
    induction ms with
    | nil => simp
    | cons m ms ih =>
      rw [List.map_cons, List.flatten_cons, List.length_append, length_delimit, hm m (by simp),
        ih fun a ha => hm a (by simp [ha]), List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm]
  rw [certificate, List.length_append, length_delimit, hmc]
  calc
    _ ≤ 2 * ((n + 1) ^ 3 * (2 * (n + 1) + 1)) + 1 + n * (2 * (n + 1) ^ 3 + 1) := by
      have := hwc.trans (Nat.mul_le_mul_right _ hw)
      gcongr
    _ ≤ _ := by ring_nf; omega

private theorem complete {x : Bits} {A : IntersectionPatternInstance}
    (hx : bitDecode x = some A) (hA : WellFormed A) (hf : IntersectionPatternFeasible A) :
    ∃ w : Bits, w.length ≤ 10 * (x.length + 1) ^ 4 ∧ verify (x, w) = true := by
  obtain ⟨C, hC⟩ := hf
  have hn := decoded_list_length_le hx
  have row (i : Fin A.length) : A.getD i [] ∈ A := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_mem _
  have bound (i j : Fin A.length) : (C i ∩ C j).card < 2 ^ (x.length + 1) := by
    rw [hC, Nat.size_le.symm]
    refine KFacilityLocation.size_entry_le hx (row i) ?_
    have hj : j.val < (A.getD i []).length := by rw [hA _ (row i)]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  obtain ⟨s, w, hs, hw, hsum⟩ := sparse C bound
  let ws := s.toList.map w
  let mask := fun i : Fin A.length => s.toList.map fun a => decide (a ∈ C i)
  let ms := List.ofFn mask
  have hm : ms.length = A.length := List.length_ofFn
  have get (i : Fin A.length) : ms.getD i [] = mask i := by
    rw [List.getD_eq_getElem _ _ (by rw [hm]; exact i.isLt)]
    exact List.getElem_ofFn _
  refine ⟨certificate ws ms, ?_, ?_⟩
  · refine certificate_length (hm.le.trans hn) ?_ ?_ ?_
    · simp only [ws, List.length_map, Finset.length_toList]
      apply hs.trans
      rw [show (x.length + 1) ^ 3 = (x.length + 1) * ((x.length + 1) * (x.length + 1)) by ring]
      gcongr <;> omega
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact hw a (Finset.mem_toList.mp ha)
    · intro m h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      simp [mask, ws]
  · simp only [verify, certificate, hx, Option.isSome_some, firstFrame_delimit,
      afterFrame_delimit, Bool.and_eq_true, weights_valid]
    refine ⟨⟨trivial, ws, rfl⟩, (rows_iff hx (undelimitBlocks_flatten_delimit ms) ws).mpr ?_⟩
    refine ⟨hm.symm, fun i hi => ?_⟩
    have hl : (A.getD i []).length = A.length := hA _ (row ⟨i, hi⟩)
    refine ⟨hl.trans hm.symm, fun j hj => ?_⟩
    rw [get ⟨i, hi⟩, get ⟨j, hl ▸ hj⟩, overlap_masks, hsum, hC]

/-- **INTERSECTION PATTERN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem intersectionPattern_mem_NP :
    intersectionPatternDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := IntersectionPatternInstance) x with
  | none => simp [intersectionPatternDec, verify, hx]
  | some A =>
    simp only [intersectionPatternDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hA, hf⟩
      simpa using complete hx hA hf
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.IntersectionPattern
