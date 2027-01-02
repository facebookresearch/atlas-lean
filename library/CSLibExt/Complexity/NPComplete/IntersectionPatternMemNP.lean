/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionPatternDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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
open Cslib.Complexity.Karp (isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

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

/-! ### Checking the decoded weights and masks -/

private abbrev Certificate := List ℕ × List Bits

private def Matches (A : IntersectionPatternInstance) (ws : List ℕ) (ms : List Bits) : Prop :=
  A.length = ms.length ∧ ∀ i < A.length, (A.getD i []).length = ms.length ∧
    ∀ j < (A.getD i []).length,
      overlap ws (ms.getD i []) (ms.getD j []) = (A.getD i []).getD j 0

-- Conjoin the two masks pointwise and run SUBSET-SUM with the entry as target.
private theorem checkOverlap {α : Type} [BitstringEncoding α] {ws : α → List ℕ}
    {u v : α → Bits} {t : α → ℕ} (hw : Reads ws) (hu : Reads u) (hv : Reads v) (ht : Reads t) :
    Checks (fun x => overlap (ws x) (u x) (v x) = t x) := by
  have hand : PolyRaw (fun p : Bits × Bits => List.zipWith Bool.and p.1 p.2) := by
    simp only [← List.map_uncurry_zip_eq_zipWith]
    exact PolyRaw.listMap (f := fun _ => Function.uncurry Bool.and) PolyRaw.zip
      (PolyRaw.boolOp Bool.and (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd))
  have hc := polyCanonical_list polyCanonical_bool
  have hd := polyDecodable_list polyDecodable_bool
  have hp := hand.decodeElim (polyCanonical_prod hc hc) (polyDecodable_prod hd hd) []
  obtain ⟨W, hW, eW⟩ := BusRouting.Reads.cons ht hw
  obtain ⟨M, hM, eM⟩ := hu.pair hv
  obtain ⟨C, hC, eC⟩ := polyCanonical_list polyCanonical_nat
  refine ⟨_, (polyPair (hW.comp hC) (hM.comp hp)).comp isPolyTime_ssCheck, ?_⟩
  intro s x h
  simp only [Function.comp_apply, eC _ _ (eW s x h), bitEncode_cons_eq_encodeSS, eM h,
    Option.elim_some, ssCheck_encode, overlap]

private theorem checkPoly : Checks (fun z : IntersectionPatternInstance × Certificate =>
    Matches z.1 z.2.1 z.2.2) := by
  -- Both the outer traversal of rows and the inner traversal of entries zip with the masks.
  have byIndex {α : Type} (d : α) (l : List α) (ms : List Bits) (P : α → Bits → Prop) :
      List.Forall₂ P l ms ↔ l.length = ms.length ∧
        ∀ i < l.length, P (l.getD i d) (ms.getD i []) := by
    rw [List.forall₂_iff_get]
    refine and_congr_right fun hl => ⟨fun h i hi => ?_, fun h i hi hj => ?_⟩
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hl ▸ hi)]
      exact h i hi (hl ▸ hi)
    · have hi' := h i hi
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hi'
      exact hi'
  have h : Reads (fun z : IntersectionPatternInstance × Certificate => z) := Reads.self
  have hp : Checks (fun z : IntersectionPatternInstance × Certificate =>
      List.Forall₂ (fun row u => List.Forall₂ (fun t v => overlap z.2.1 u v = t) row z.2.2)
        z.1 z.2.2) := by
    apply BusRouting.Reads.zip h.fst h.snd.snd
    apply BusRouting.Reads.zip Reads.self.snd.fst h.snd.snd.lift
    exact checkOverlap h.snd.fst.lift.lift Reads.self.fst.snd.snd Reads.self.snd.snd
      Reads.self.snd.fst
  simpa only [byIndex ([] : List ℕ), byIndex (0 : ℕ), Matches] using hp

private theorem sound {A : IntersectionPatternInstance} {ws : List ℕ} {ms : List Bits}
    (hv : Matches A ws ms) : WellFormed A ∧ IntersectionPatternFeasible A := by
  obtain ⟨hlen, h⟩ := hv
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

private theorem certificate_length {ws : List ℕ} {ms : List Bits} {n : ℕ}
    (hn : ms.length ≤ n) (hw : ws.length ≤ (n + 1) ^ 3)
    (hb : ∀ w ∈ ws, w.size ≤ n + 1) (hm : ∀ m ∈ ms, m.length = ws.length) :
    (bitEncode (ws, ms)).length ≤ 10 * (n + 1) ^ 4 := by
  have hwc := list_nat_encode_length_le ws (n + 1) hb
  have hmc := length_bitEncode_list_le (l := ms) (m := 3 * ws.length) fun m h => by
    rw [length_bitEncode_bits, hm m h]
  rw [length_bitEncode_prod]
  calc
    _ ≤ 2 * ((n + 1) ^ 3 * (2 * (n + 1) + 1)) + 1 + n * (2 * (3 * (n + 1) ^ 3) + 1) := by
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (hwc.trans (Nat.mul_le_mul_right _ hw))) _) (hmc.trans (by gcongr))
    _ ≤ _ := by ring_nf; omega

private theorem complete {x : Bits} {A : IntersectionPatternInstance}
    (hx : bitDecode x = some A) (hA : WellFormed A) (hf : IntersectionPatternFeasible A) :
    ∃ c : Certificate, Matches A c.1 c.2 ∧ (bitEncode c).length ≤ 10 * (x.length + 1) ^ 4 := by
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
  refine ⟨(ws, ms), ?_, ?_⟩
  · refine ⟨hm.symm, fun i hi => ?_⟩
    have hl : (A.getD i []).length = A.length := hA _ (row ⟨i, hi⟩)
    refine ⟨hl.trans hm.symm, fun j hj => ?_⟩
    rw [get ⟨i, hi⟩, get ⟨j, hl ▸ hj⟩, overlap_masks, hsum, hC]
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

/-- **INTERSECTION PATTERN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem intersectionPattern_mem_NP :
    intersectionPatternDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_list polyDecodable_nat
  have hm := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  refine mem_NP_of_checks (good := fun A => WellFormed A ∧ IntersectionPatternFeasible A)
    (check := fun A c => Matches A c.1 c.2) (polyDecodable_list hn) (polyDecodable_prod hn hm)
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 4) (fun x => ?_) checkPoly (fun _ _ => sound) ?_
  · cases hx : bitDecode (α := IntersectionPatternInstance) x <;> simp [intersectionPatternDec, hx]
  · rintro x A hx ⟨hA, hf⟩
    simpa using complete hx hA hf

end MetaMathlibExt.Complexity.NPComplete.IntersectionPattern
