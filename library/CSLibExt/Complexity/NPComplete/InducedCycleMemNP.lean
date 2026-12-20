/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedCycleDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# INDUCED CYCLE belongs to NP

The certificate gives a length `m` and a table of `(position, vertex)` pairs. The verifier
checks that position zero occurs and every non-final position has its successor in the table.
It compares every two rows for equality and adjacency in both directions, including the edge
from the last position back to zero. It never enumerates a binary bound: the loops range over
explicit rows and edges. Every cycle vertex occurs among the endpoints of the input edges,
so even a graph with many isolated vertices needs only a short table.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedCycle

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open InducedPath (InducedPathInstance)
open GraphColoring.Verification
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)

private abbrev Table := List (ℕ × ℕ)

/-- The two positions are consecutive in the cyclic order on `m` positions. -/
private def Consecutive (m i j : ℕ) : Prop :=
  i + 1 = j ∨ j + 1 = i ∨ (i + 1 = m ∧ j = 0) ∨ (j + 1 = m ∧ i = 0)

private theorem consecutive_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    Consecutive m i j ↔ (SimpleGraph.cycleGraph m).Adj i j := by
  rw [SimpleGraph.cycleGraph_adj', Consecutive]
  have h := Fin.coe_int_sub_eq_ite i j
  have h' := Fin.coe_int_sub_eq_ite j i
  split_ifs at h h' <;> omega

/-- The table covers the positions and identifies exactly the edges of the cycle. -/
private def CycleTable (n : ℕ) (E : List (ℕ × ℕ)) (m : ℕ) (R : Table) : Prop :=
  (∃ a ∈ R, a.1 = 0) ∧ ∀ a ∈ R, a.1 < m ∧ a.2 < n ∧
    (a.1 + 1 = m ∨ ∃ b ∈ R, a.1 + 1 = b.1) ∧ ∀ b ∈ R,
      (a.2 = b.2 ↔ a.1 = b.1) ∧
      (a.2 ≠ b.2 ∧ ((a.2, b.2) ∈ E ∨ (b.2, a.2) ∈ E) ↔ Consecutive m a.1 b.1)

private theorem table_sound {i : InducedPathInstance} {m : ℕ} {R : Table}
    (hk : i.2.2 ≤ m) (hm : 3 ≤ m) (h : CycleTable i.1 i.2.1 m R) : InducedCycleFeasible i := by
  have cover (j : ℕ) (hj : j < m) : ∃ v, (j, v) ∈ R := by
    induction j with
    | zero =>
      obtain ⟨⟨_, v⟩, hv, rfl⟩ := h.1
      exact ⟨v, hv⟩
    | succ j ih =>
      obtain ⟨v, hv⟩ := ih (by omega)
      obtain ⟨⟨k, w⟩, hw, he⟩ := ((h.2 _ hv).2.2.1).resolve_left (Nat.ne_of_lt hj)
      exact ⟨w, by simpa only [show j + 1 = k from he] using hw⟩
  choose v hv using fun j : Fin m => cover j j.isLt
  let f : Fin m → Fin i.1 := fun j => ⟨v j, (h.2 _ (hv j)).2.1⟩
  have hp (j k : Fin m) := (h.2 _ (hv j)).2.2.2 _ (hv k)
  refine ⟨m, hk, hm, ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩⟩
  · exact fun j k he => Fin.ext ((hp j k).1.mp (congrArg Fin.val he))
  · intro j k
    change f j ≠ f k ∧ ((v j, v k) ∈ i.2.1 ∨ (v k, v j) ∈ i.2.1) ↔ _
    rw [Ne, Fin.ext_iff]
    exact (hp j k).2.trans (consecutive_iff hm j k)

private theorem table_complete {i : InducedPathInstance} {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.cycleGraph m ↪g InducedPath.Graph i) :
    CycleTable i.1 i.2.1 m ((List.finRange m).map fun j => (j.val, (f j).val)) := by
  have mem (j : Fin m) : (j.val, (f j).val) ∈
      (List.finRange m).map (fun j => (j.val, (f j).val)) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  refine ⟨⟨_, mem ⟨0, by omega⟩, rfl⟩, ?_⟩
  simp only [List.forall_mem_map, List.mem_finRange, forall_const]
  refine fun j => ⟨j.isLt, (f j).isLt, ?_, fun k => ⟨?_, ?_⟩⟩
  · by_cases h : j.val + 1 = m
    · exact Or.inl h
    · exact Or.inr ⟨_, mem ⟨j.val + 1, by omega⟩, rfl⟩
  · rw [← Fin.ext_iff, ← Fin.ext_iff, f.injective.eq_iff]
  · rw [consecutive_iff hm, ← f.map_rel_iff, Ne, ← Fin.ext_iff]
    rfl

/-- All images are edge endpoints, regardless of the number of isolated vertices. -/
private theorem cycle_length_le {i : InducedPathInstance} {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.cycleGraph m ↪g InducedPath.Graph i) : m ≤ 2 * i.2.1.length := by
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  have mem (j : Fin m) : (f j).val ∈ ends := by
    obtain ⟨k, hk⟩ : ∃ k : Fin m, Consecutive m j k := by
      by_cases h : j.val + 1 < m
      · exact ⟨⟨j.val + 1, h⟩, Or.inl rfl⟩
      · exact ⟨⟨0, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))⟩
    have hadj := f.map_rel_iff.mpr ((consecutive_iff hm j k).mp hk)
    change f j ≠ f k ∧ (((f j).val, (f k).val) ∈ i.2.1 ∨
      ((f k).val, (f j).val) ∈ i.2.1) at hadj
    rcases hadj.2 with he | he
    · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)
    · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)
  have hcard := Fintype.card_le_of_injective (fun j => (⟨(f j).val,
    List.mem_toFinset.mpr (mem j)⟩ : ends.toFinset)) (by
      intro j k he
      exact f.injective (Fin.ext (congrArg Subtype.val he)))
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  simpa [ends, two_mul] using hcard.trans (List.toFinset_card_le _)

private theorem certificate_length {x : List Bool} {i : InducedPathInstance}
    (hx : bitDecode x = some i) {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.cycleGraph m ↪g InducedPath.Graph i) :
    (bitEncode (m, (List.finRange m).map fun j => (j.val, (f j).val))).length ≤
      20 * (x.length + 1) ^ 2 := by
  have hmn := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hmn
  have hmx := (cycle_length_le hm f).trans
    (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
  have hn : i.1.size ≤ x.length + 1 := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← show decodeNat p = i.1 from Option.some.inj hp]
    simp only [List.length_append, length_delimit]
    exact (size_decodeNat_le p).trans (by omega)
  let R := (List.finRange m).map fun j => (j.val, (f j).val)
  have hR : (bitEncode R).length ≤ m * (6 * i.1.size + 3) := by
    rw [encoded_pairs_length]
    have h := List.sum_le_length_nsmul (R.map fun p => 4 * p.1.size + 2 * p.2.size + 3)
      (6 * i.1.size + 3) (by
        simp only [R, List.forall_mem_map]
        intro j _
        have := Nat.size_le_size (j.isLt.le.trans hmn)
        have := Nat.size_le_size (f j).isLt.le
        omega)
    simpa [R] using h
  change (delimit (bitEncode m) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hs := Nat.size_le_size hmn
  have hb := Nat.mul_le_mul hmx (show 6 * i.1.size + 3 ≤ 6 * (x.length + 1) + 3 by omega)
  nlinarith

/-! ### Checks on raw frames and their specifications -/

private theorem allRows_iff {P : List Bool → List Bool → Bool} {Q : ℕ × ℕ → Prop}
    {c r : List Bool} {R : Table} (hr : bitDecode r = some R)
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    allF P c r = true ↔ ∀ a ∈ R, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hr (fun p a hp =>
    Bool.eq_iff_iff.mpr ((h p a hp).trans decide_eq_true_iff.symm))]
  simp [List.all_eq_true]

private theorem someRow_iff {P : List Bool → List Bool → Bool} {Q : ℕ × ℕ → Prop}
    {c r : List Bool} {R : Table} (hr : bitDecode r = some R)
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    anyF P c r = true ↔ ∃ a ∈ R, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hr (fun p a hp =>
    Bool.eq_iff_iff.mpr ((h p a hp).trans decide_eq_true_iff.symm))]
  simp [List.any_eq_true]

/-- An edge has the given endpoints in either orientation. -/
private def matchesEnds (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame c) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame e))) ||
  (decide (decodeNat (firstFrame c) = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame c) = decodeNat (firstFrame e)))

private theorem matchesEnds_iff {e : List Bool} {E : Table} (he : bitDecode e = some E)
    (u v : List Bool) : anyF matchesEnds (delimit u ++ v) e = true ↔
      (decodeNat u, decodeNat v) ∈ E ∨ (decodeNat v, decodeNat u) ∈ E := by
  have h := someRow_iff (P := matchesEnds) (c := delimit u ++ v)
    (Q := fun p => (decodeNat u, decodeNat v) = p ∨ (decodeNat v, decodeNat u) = p) he (by
      intro p a hp
      obtain ⟨ha, hb⟩ := decode_pair_fields hp
      simp only [matchesEnds, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
        Option.some.inj hb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
      tauto)
  rw [h]
  simp [and_or_left, exists_or]

/-- Equality and adjacency agree for the two rows `a`, `b`. -/
private def pairCheck (e m a b : List Bool) : Bool :=
  let i := decodeNat (firstFrame a)
  let j := decodeNat (firstFrame b)
  let u := afterFrame a
  let v := afterFrame b
  (decide (decodeNat u = decodeNat v) == decide (i = j)) &&
    ((!decide (decodeNat u = decodeNat v) && anyF matchesEnds (delimit u ++ v) e) ==
      (decide (i + 1 = j) || (decide (j + 1 = i) ||
        ((decide (i + 1 = decodeNat m) && decide (j = 0)) ||
         (decide (j + 1 = decodeNat m) && decide (i = 0))))))

/-- Check one row, including coverage of its successor and comparison with every row. -/
private def rowCheck (n e m r a : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) < decodeNat m) &&
    (decide (decodeNat (afterFrame a) < decodeNat n) &&
    ((decide (decodeNat (firstFrame a) + 1 = decodeNat m) ||
      anyF (fun i b => decide (decodeNat i + 1 = decodeNat (firstFrame b))) (firstFrame a) r) &&
    allF (fun c b => pairCheck (firstFrame c) (firstFrame (afterFrame c))
      (afterFrame (afterFrame c)) b) (delimit e ++ (delimit m ++ a)) r))

/-- Check the graph with the identity colouring and the cycle with the supplied table. -/
private def fields (n e k m r : List Bool) : Bool :=
  gcCheck (delimit n ++ (delimit e ++ n)) e &&
    ((decide (0 < decodeNat k) && !decide (decodeNat n < decodeNat k)) &&
    (!decide (decodeNat m < decodeNat k) && (decide (2 < decodeNat m) &&
    (anyF (fun _ a => decide (decodeNat (firstFrame a) = 0)) [] r &&
      allF (fun c a => rowCheck (firstFrame c) (firstFrame (afterFrame c))
        (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c))) a)
        (delimit n ++ (delimit e ++ (delimit m ++ r))) r))))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := InducedPathInstance) q.1).isSome && (bitDecode (α := ℕ × Table) q.2).isSome &&
    fields (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem identity_colouring {n : ℕ} {E : Table} :
    ok n n E E = true ↔ GraphColoring.WellFormed (n, E, n) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, he⟩
  have hr := recs_map E id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map, id_eq]
  refine ⟨⟨⟨trivial, em _⟩, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := he p hp
    exact ⟨h₁, h₂, h₁, h₂, h₃, h₃⟩
  · refine hnd.imp_of_mem fun {a b} ha hb hab => ?_
    rw [pairOk_iff]
    exact ⟨fun h => hab (Prod.ext h.1 h.2), fun h => (he b hb).2.2.2
      ((Prod.ext h.1 h.2 : a = (b.2, b.1)) ▸ ha), id, id, id, id⟩

private theorem verify_iff {x w : List Bool} {i : InducedPathInstance} {m : ℕ} {R : Table}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (m, R)) :
    verify (x, w) = true ↔ InducedPath.WellFormed i ∧ i.2.2 ≤ m ∧ 3 ≤ m ∧
      CycleTable i.1 i.2.1 m R := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hrest
  obtain ⟨hm, hr⟩ := decode_pair_fields hw
  have hg : gcCheck (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) (firstFrame (afterFrame x)) =
      ok i.1 i.1 i.2.1 i.2.1 := by
    simp only [gcCheck, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, hg,
    Bool.and_eq_true, identity_colouring, Option.some.inj hn, Option.some.inj hk,
    Option.some.inj hm, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, InducedPath.WellFormed, GraphColoring.WellFormed, CycleTable, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine and_congr (someRow_iff hr ?_) (allRows_iff hr ?_)
  · intro p a hp
    simp only [Option.some.inj (decode_pair_fields hp).1, decide_eq_true_eq]
  · intro p a hp
    obtain ⟨hi, hu⟩ := decode_pair_fields hp
    simp only [firstFrame_delimit, afterFrame_delimit, rowCheck, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Option.some.inj hi, Option.some.inj hu,
      Option.some.inj hm, Option.some.inj hn]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (or_congr_right (someRow_iff hr ?_)) (allRows_iff hr ?_)
    · intro q b hq
      simp only [Option.some.inj hi, Option.some.inj (decode_pair_fields hq).1, decide_eq_true_eq]
    · intro q b hq
      obtain ⟨hj, hv⟩ := decode_pair_fields hq
      have beq (s t : Bool) : (s == t) = true ↔ (s = true ↔ t = true) :=
        beq_iff_eq.trans Bool.eq_iff_iff
      simp only [firstFrame_delimit, afterFrame_delimit, pairCheck, Bool.and_eq_true,
        beq, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, matchesEnds_iff he, Option.some.inj hi, Option.some.inj hu,
        Option.some.inj hj, Option.some.inj hv, Option.some.inj hm, Consecutive, ne_eq]

/-! ### Polynomial running time -/

private theorem polyPairCheck {e m a b : List Bool → List Bool} (he : IsPolyTime e)
    (hm : IsPolyTime m) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => pairCheck (e s) (m s) (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hi := ha.comp hF
  have hj := hb.comp hF
  have hu := ha.comp hA
  have hv := hb.comp hA
  have h0 := polyConst []
  have h1 := polyConst [true]
  have hedge : IsPolyTime fun s => matchesEnds (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hA) (hA.comp hA)))
      (combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hA)) (polyNatEq (hF.comp hA) (hA.comp hF)))
  have hsame := polyNatEq hu hv
  have hadj := combine Bool.and (polyNotB hsame) (polyAnyF hedge (polyPack hu hv) he)
  have hcyc := combine Bool.or (polyNatAdd hi h1 hj) (combine Bool.or (polyNatAdd hj h1 hi)
    (combine Bool.or (combine Bool.and (polyNatAdd hi h1 hm) (polyNatEq hj h0))
      (combine Bool.and (polyNatAdd hj h1 hm) (polyNatEq hi h0))))
  exact combine Bool.and (combine (· == ·) hsame (polyNatEq hi hj)) (combine (· == ·) hadj hcyc)

private theorem polyRowCheck {n e m r a : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime e) (hm : IsPolyTime m) (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime fun s => rowCheck (n s) (e s) (m s) (r s) (a s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hi := ha.comp hF
  have h1 := polyConst [true]
  have hnext := polyAnyF (P := fun i b => decide (decodeNat i + 1 = decodeNat (firstFrame b)))
    (polyNatAdd hF h1 (hA.comp hF)) hi hr
  have hpairs := polyAllF (P := fun c b => pairCheck (firstFrame c) (firstFrame (afterFrame c))
      (afterFrame (afterFrame c)) b)
    (polyPairCheck (hF.comp hF) ((hF.comp hA).comp hF) ((hF.comp hA).comp hA) hA)
    (polyPack he (polyPack hm ha)) hr
  exact combine Bool.and (polyNatLt hi hm) (combine Bool.and (polyNatLt (ha.comp hA) hn)
    (combine Bool.and (combine Bool.or (polyNatAdd hi h1 hm) hnext) hpairs))

private theorem polyFields {n e k m r : List Bool → List Bool} (hn : IsPolyTime n)
    (he : IsPolyTime e) (hk : IsPolyTime k) (hm : IsPolyTime m) (hr : IsPolyTime r) :
    IsPolyTime fun s => fields (n s) (e s) (k s) (m s) (r s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hg := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck
  have h0 := polyConst []
  have hstart := polyAnyF (P := fun _ a => decide (decodeNat (firstFrame a) = 0))
    (polyNatEq (hA.comp hF) h0) h0 hr
  have ht := (hF.comp hA).comp hA
  have hrows := polyAllF (P := fun c a => rowCheck (firstFrame c) (firstFrame (afterFrame c))
      (firstFrame (afterFrame (afterFrame c))) (afterFrame (afterFrame (afterFrame c))) a)
    (polyRowCheck (hF.comp hF) ((hF.comp hA).comp hF) (ht.comp hF) (ht.comp hA) hA)
    (polyPack hn (polyPack he (polyPack hm hr))) hr
  exact combine Bool.and hg (combine Bool.and
    (combine Bool.and (polyNatLt h0 hk) (polyNotB (polyNatLt hn hk)))
    (combine Bool.and (polyNotB (polyNatLt hm hk))
      (combine Bool.and (polyNatLt (polyConst [false, true]) hm) (combine Bool.and hstart hrows))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hrows : PolyDecodable Table := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have hin := polyDecodable_prod polyDecodable_nat (polyDecodable_prod hrows polyDecodable_nat)
  have hcert := polyDecodable_prod polyDecodable_nat hrows
  have hr := hx.comp polyAfterFrame
  have hc := polyFields (hx.comp polyFirstFrame) (hr.comp polyFirstFrame) (hr.comp polyAfterFrame)
    (hw.comp polyFirstFrame) (hw.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hin _ hx) (hcert _ hw)) hc) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **INDUCED CYCLE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem inducedCycle_mem_NP :
    inducedCycleDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := InducedPathInstance) x with
  | none => simp [inducedCycleDec, hx, verify]
  | some i =>
    simp only [inducedCycleDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, m, hk, hm, ⟨f⟩⟩
      let R := (List.finRange m).map fun j => (j.val, (f j).val)
      refine ⟨bitEncode (m, R), ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr
        ⟨hi, hk, hm, table_complete hm f⟩⟩
      simpa [R] using certificate_length hx hm f
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := ℕ × Table) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨hi, hk, hm, h⟩ := (verify_iff hx hw).mp hv
        exact ⟨hi, table_sound hk hm h⟩

end MetaMathlibExt.Complexity.NPComplete.InducedCycle
