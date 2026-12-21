/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to Condorcet constructive control by adding voters

`satDec_polyManyOneRed_condorcetConstructiveControlByAddingVoters` uses vertex cover.
One opponent forces all available budget to be spent. Another forces a designated extra
voter, so even a cover of size zero gives a positive budget. The remaining opponents
represent edges, each of which needs support from at least one selected endpoint.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters

section Helpers

open MathlibExt.GameTheory.SocialChoice.CondorcetCycle
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open CliqueCorrect BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Bits := List Bool
private abbrev Votes := List (List ℕ)

private def ballot (c : ℕ) (p : ℕ → Bool) :=
  (List.range c).filter (fun j => !p j) ++ c :: (List.range c).filter p

private theorem valid (c : ℕ) (p : ℕ → Bool) :
    (ballot c p).Perm (List.range (c + 1)) := by
  rw [List.range_succ]
  have h := List.perm_append_comm.trans (List.filter_append_perm p (List.range c))
  exact List.perm_middle.trans ((h.cons c).trans (List.perm_append_comm (l₁ := [c])))

private def likes (c j : ℕ) (v : List ℕ) : Bool :=
  decide (v.idxOf c < v.idxOf j ∨ (v.idxOf c = v.idxOf j ∧ c < j))

private theorem likes_ballot {c j : ℕ} (hj : j < c) (p : ℕ → Bool) :
    likes c j (ballot c p) = p j := by
  let l := (List.range c).filter (fun i => !p i)
  have hc : c ∉ l := by simp [l]
  unfold likes ballot
  rw [List.idxOf_append_of_notMem hc]
  by_cases h : p j = true
  · have hn : j ∉ l := by simp [l, h]
    rw [List.idxOf_append_of_notMem hn]
    simp [h, hj.ne']
  · have hm : j ∈ l := by simp [l, hj, h]
    rw [List.idxOf_append_of_mem hm]
    have ht := List.idxOf_lt_length_of_mem hm
    have hf : p j = false := by simpa using h
    change (decide (l.length + (c :: _).idxOf c < l.idxOf j ∨ _)) = _
    simp [hf, hj.not_gt, ht.not_gt]

private theorem majority {m : ℕ} (E : Votes) (a d : Fin m) :
    MajorityPrefers (profile m E) a d ↔
      E.length < 2 * (E.filter (likes a.val d.val)).length := by
  classical
  rw [MajorityPrefers, Fintype.card_fin, supporters, Finset.card_filter]
  have aux (vs : Votes) :
      (vs.map (fun v => if likes a.val d.val v then 1 else 0)).sum =
        (vs.filter (likes a.val d.val)).length := by
    induction vs with
    | nil => rfl
    | cons v vs ih => cases h : likes a.val d.val v <;> simp [h, ih, Nat.add_comm]
  rw [← aux]
  have he := Fin.sum_ofFn (fun i : Fin E.length => if likes a.val d.val (E.get i) then 1 else 0)
  rw [show (fun i : Fin E.length => if likes a.val d.val (E.get i) then 1 else 0) =
    (fun v => if likes a.val d.val v then 1 else 0) ∘ E.get from rfl,
    ← List.map_ofFn, List.ofFn_get] at he
  rw [he]
  simp [profile, voteOrder, likes, List.get_eq_getElem]

-- Candidate m + 2 loses to m + 1 on every registered ballot. After adding k + 1 voters,
-- a majority is k + 1, so each other opponent needs just one new supporting ballot.
private def election (k n m : ℕ) (hit : ℕ → ℕ → Bool) :
    CondorcetConstructiveControlByAddingVotersInstance :=
  (m + 3, List.replicate k (ballot (m + 2) (fun j => decide (j ≠ m + 1))),
    (List.range (n + 1)).map (fun i => ballot (m + 2) (hit i)), m + 2, k + 1)

private theorem win_iff (k m : ℕ) (hit : ℕ → ℕ → Bool)
    (gate : ∀ i, hit i (m + 1) = true) (s : List ℕ) (hb : s.length ≤ k + 1) :
    IsCondorcetWinner (m + 3)
      (List.replicate k (ballot (m + 2) (fun j => decide (j ≠ m + 1))) ++
        s.map (fun i => ballot (m + 2) (hit i))) (m + 2) ↔
      s.length = k + 1 ∧ ∀ j ≤ m, ∃ i ∈ s, hit i j = true := by
  let E := List.replicate k (ballot (m + 2) (fun j => decide (j ≠ m + 1))) ++
    s.map (fun i => ballot (m + 2) (hit i))
  have calcVote (a d : Fin (m + 3)) (ha : a.val = m + 2) (hd : d.val < m + 2) :
      MajorityPrefers (profile (m + 3) E) a d ↔
        if d.val = m + 1 then s.length = k + 1
        else k + s.length < 2 * (k + (s.filter (fun i => hit i d.val)).length) := by
    rw [majority, ha]
    have ef : (likes (m + 2) d.val ∘ fun i => ballot (m + 2) (hit i)) =
        fun i => hit i d.val := funext fun i => likes_ballot hd _
    simp only [E, List.length_append, List.length_replicate, List.length_map,
      List.filter_append, List.filter_map, ef, List.filter_replicate, likes_ballot hd]
    split_ifs <;> simp_all
    omega
  constructor
  · intro h
    let a : Fin (m + 3) := ⟨m + 2, by omega⟩
    have test (j : ℕ) (hj : j < m + 2) := (calcVote a ⟨j, by omega⟩ rfl hj).mp
      (h a _ rfl (by simp [a]; omega))
    have hs : s.length = k + 1 := by simpa using test (m + 1) (by omega)
    refine ⟨hs, fun j hj => ?_⟩
    have ht := test j (by omega)
    simp only [show j ≠ m + 1 by omega, ↓reduceIte] at ht
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
      (show 0 < (s.filter (fun i => hit i j)).length by omega))
    exact ⟨i, List.mem_filter.mp hi⟩
  · rintro ⟨hs, hh⟩ a d ha hd
    have hn := Fin.val_ne_of_ne hd
    rw [calcVote a d ha (by omega)]
    split
    · exact hs
    · obtain ⟨i, hi, he⟩ := hh d.val (by omega)
      have hp : 0 < (s.filter (fun i => hit i d.val)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hi, he⟩ : i ∈ s.filter (fun t => hit t d.val))
      omega

private def touch (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  if j = es.length + 1 then true
  else if j = es.length then decide (i = n)
  else decide (i = (es.getD j (0, 0)).1 ∨ i = (es.getD j (0, 0)).2)

private theorem graph_iff {k n : ℕ} {bs : Bits} (h : bs.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bs).IsVertexCover (s : Set (Fin n))) ↔
    ∃ t : Finset ℕ, t ⊆ Finset.range n ∧ t.card = k ∧
      ∀ e ∈ edgesOfBits n bs, e.1 ∈ t ∨ e.2 ∈ t := by
  have equiv (s : Finset (Fin n)) (t : Finset ℕ) (ht : ∀ i : Fin n, i ∈ s ↔ i.val ∈ t) :
      (toGraph n bs).IsVertexCover (s : Set (Fin n)) ↔
        ∀ e ∈ edgesOfBits n bs, e.1 ∈ t ∨ e.2 ∈ t := by
    rw [isVertexCover_toGraph_iff h ht]
    constructor
    · intro hc e he
      obtain ⟨⟨p, b⟩, hp, hb⟩ := List.mem_filterMap.mp he
      cases b with
      | false => simp at hb
      | true =>
        obtain rfl : p = e := Option.some.inj hb
        obtain ⟨q, hq, eq⟩ := List.mem_iff_getElem.mp hp
        rw [List.getElem_zip, Prod.mk.injEq] at eq
        rw [← eq.1]
        exact hc q _ (by rw [List.getD_eq_getElem bs false (by simpa [h] using hq), eq.2])
    · intro hc q hq hb
      rw [List.getD_eq_getElem bs false (by omega)] at hb
      exact hc _ (List.mem_filterMap.mpr ⟨((pairs n)[q], true),
        List.mem_iff_getElem.mpr ⟨q, by simpa [h] using hq, by rw [List.getElem_zip, hb]⟩, rfl⟩)
  constructor
  · rintro ⟨s, hs, hc⟩
    refine ⟨s.image Fin.val, ?_, (Finset.card_image_of_injective _ Fin.val_injective).trans hs,
      (equiv _ _ (by intro i; simp [Fin.val_inj])).mp hc⟩
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr i.isLt
  · rintro ⟨t, ht, hk, hc⟩
    let s := Finset.univ.filter fun i : Fin n => i.val ∈ t
    have he : s.image Fin.val = t := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      · intro hv
        exact Finset.mem_image.mpr ⟨⟨v, Finset.mem_range.mp (ht hv)⟩, by simp [s, hv], rfl⟩
    refine ⟨s, ?_, (equiv s t (by simp [s])).mpr hc⟩
    rw [← Finset.card_image_of_injective s Fin.val_injective, he, hk]

private theorem correct_election {k n : ℕ} {bs : Bits} (h : bs.length = (pairs n).length) :
    let es := edgesOfBits n bs
    let a := election k n es.length (touch n es)
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bs).IsVertexCover (s : Set (Fin n))) ↔
      WellFormed a ∧ CondorcetConstructiveControlByAddingVotersFeasible a := by
  intro es a
  rw [graph_iff h]
  have gate : ∀ i, touch n es i (es.length + 1) = true := by simp [touch]
  have hit (i j : ℕ) (hj : j < es.length) :
      touch n es i j = true ↔ i = es[j].1 ∨ i = es[j].2 := by
    simp [touch, hj.ne, show j ≠ es.length + 1 by omega, hj]
  constructor
  · rintro ⟨t, ht, hk, hc⟩
    have hn : n ∉ t := fun hv => by simpa using ht hv
    let s := (List.range (n + 1)).filter fun i => decide (i ∈ insert n t)
    have mem (v : ℕ) : v ∈ s ↔ v = n ∨ v ∈ t := by
      simp only [s, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_insert]
      exact and_iff_right_of_imp fun h' => h'.elim (by omega)
        fun hv => Nat.lt_succ_of_lt (Finset.mem_range.mp (ht hv))
    have len : s.length = k + 1 := by
      have eq : s.toFinset = insert n t := by ext; simp [mem]
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _ : s.Nodup),
        eq, Finset.card_insert_of_notMem hn, hk]
    have sub : s.Sublist (List.range (n + 1)) := List.filter_sublist
    refine ⟨⟨?_, ?_, by simp [a, election], Nat.succ_pos _, ?_⟩,
      ⟨_, sub.map (fun i => ballot (es.length + 2) (touch n es i)), by simp [a, election, len],
        (win_iff k _ _ gate s len.le).mpr ⟨len, ?_⟩⟩⟩
    · intro v hv
      obtain rfl := (List.mem_replicate.mp hv).2
      exact valid _ _
    · intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact valid _ _
    · simpa [a, election, len] using sub.length_le
    · intro j hj
      rcases hj.eq_or_lt with rfl | hj
      · exact ⟨n, (mem n).mpr (.inl rfl), by simp [touch]⟩
      · rcases hc _ (List.getElem_mem (l := es) hj) with hv | hv
        · exact ⟨_, (mem _).mpr (.inr hv), (hit _ _ hj).mpr (.inl rfl)⟩
        · exact ⟨_, (mem _).mpr (.inr hv), (hit _ _ hj).mpr (.inr rfl)⟩
  · rintro ⟨_, w, hw, hb, hwinner⟩
    change w.Sublist ((List.range (n + 1)).map
      (fun i => ballot (es.length + 2) (touch n es i))) at hw
    obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.mp hw
    obtain ⟨len, cover⟩ := (win_iff k _ _ gate s (by simpa [a, election] using hb)).mp hwinner
    obtain ⟨i, hi, hi'⟩ := cover es.length le_rfl
    have hn : n ∈ s := by simpa [show i = n by simpa [touch] using hi'] using hi
    refine ⟨s.toFinset.erase n, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
      have := List.mem_range.mp (hs.subset (List.mem_toFinset.mp hm))
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hn),
        List.toFinset_card_of_nodup (List.nodup_range.sublist hs), len, Nat.add_sub_cancel]
    · intro e he
      obtain ⟨hl, hr⟩ := edge_increasing he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (show e ∈ es from he)
      obtain ⟨v, hv, hh⟩ := cover j hj.le
      rcases (hit _ _ hj).mp hh with rfl | rfl
      · exact .inl (Finset.mem_erase.mpr ⟨(hl.trans hr).ne, List.mem_toFinset.mpr hv⟩)
      · exact .inr (Finset.mem_erase.mpr ⟨hr.ne, List.mem_toFinset.mpr hv⟩)


/-! ### Computing the ballots on bit strings -/

private theorem binary {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun x => encodeNat (u x).length := by
  have strip (b : Bits) : firstFrame (delimit b) = b := by
    simpa using firstFrame_delimit b []
  simpa only [Function.comp_def, strip] using
    (hu.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

private theorem same {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun x => decide ((u x).length = (v x).length) := by
  simpa only [decode_encodeNat] using polyNatEq (binary hu) (binary hv)

private theorem pad {u : Bits → Bits} (hu : IsPolyTime u) (d : ℕ) :
    IsPolyTime fun x => List.replicate ((u x).length + d) false := by
  let step (_ : Unit) (_ : Bool) := ((), [false])
  let finish (_ : Unit) := List.replicate d false
  have eq (l : Bits) : scan step finish () l = List.replicate (l.length + d) false := by
    induction l with
    | nil => simp [scan, finish]
    | cons b l ih => rw [List.length_cons, Nat.succ_add, List.replicate_succ, scan]; simp [step, ih]
  simpa only [Function.comp_def, eq] using hu.comp (polyScan step finish ())

private theorem enumerate {u : Bits → Bits} (hu : IsPolyTime u)
    (f : Bits → ℕ → Bits)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (u x).length).flatMap (f x) := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  simpa only [List.length_replicate] using
    polyTabulate hu hid (f := fun i x => f x i.length) hf

private theorem filtered {u : Bits → Bits} (hu : IsPolyTime u) (p : Bits → ℕ → Bool)
    (hp : IsPolyTime fun s => p (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => bitEncode ((List.range (u x).length).filter (p x)) := by
  have h := enumerate hu (fun x j => if p x j then delimit (encodeNat j) else [])
    (polyIte hp (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength) (polyConst []))
  convert h using 2 with x
  simp only [bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
  generalize List.range _ = l
  induction l with
  | nil => rfl
  | cons j l ih => cases he : p x j <;> simp [he, ih]

private theorem polyBallot {u : Bits → Bits} (hu : IsPolyTime u) (p : Bits → ℕ → Bool)
    (hp : IsPolyTime fun s => p (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => bitEncode (ballot (u x).length (p x)) := by
  have h := polyAppend (filtered hu (fun x j => !p x j) (polyNotB hp))
    (polyPack (binary hu) (filtered hu p hp))
  convert h using 2 with x
  simp only [ballot, bitEncode_eq_flatMap, List.flatMap_append, List.flatMap_cons,
    BinaryNatEncoding.bitEncode_nat]

-- Read either of the two unary fields of a graph header.
private def fieldStep (second : Bool) (q : Option Bool) (b : Bool) : Option Bool × Bits :=
  if b then (q, if q = some second then [false] else [])
  else (if q = some false then some true else none, [])

private def header (second : Bool) := scan (fieldStep second) (fun _ => []) (some false)

private theorem readHeader (second : Bool) (k n : ℕ) (bs : Bits) :
    (header second (encodeKG k n bs)).length = if second then n else k := by
  have stop (l : Bits) : scan (fieldStep second) (fun _ => []) none l = [] := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [scan, fieldStep, ih]
  have nextField :
      (scan (fieldStep second) (fun _ => []) (some true)
        (List.replicate n true ++ false :: bs)).length = if second then n else 0 := by
    induction n with
    | zero => simp [scan, fieldStep, stop]
    | succ n ih => cases second <;> simp_all [List.replicate_succ, scan, fieldStep]
  unfold header encodeKG
  induction k with
  | zero => simp [scan, fieldStep, nextField]
  | succ k ih => cases second <;> simp_all [List.replicate_succ, scan, fieldStep]

-- Reuse the validated graph converter and extract its second field, the edge list.
private def edges (x : Bits) := firstFrame (afterFrame (cliqueToDensest x))

private def count (x : Bits) := marks [false] (edges x)

private theorem polyEdges : IsPolyTime edges :=
  (CliqueReduction.isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame

private theorem polyCount : IsPolyTime count :=
  polyEdges.comp (polyBlocks _ _ _)

private def incident (x : Bits) (i j : ℕ) : Bool :=
  let e := frameAt (encodeNat j) (edges x)
  (decide (i = decodeNat (firstFrame e)) || decide (i = decodeNat (afterFrame e)))

private def support (x : Bits) (i j : ℕ) : Bool :=
  if j = (count x).length + 1 then true
  else if j = (count x).length then decide (i = (header true x).length)
  else incident x i j

private theorem polySupport {x i j : Bits → Bits}
    (hx : IsPolyTime x) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime fun s => support (x s) (i s).length (j s).length := by
  have hm := hx.comp polyCount
  have hg := same hj (pad hm 1)
  have ht := same hj hm
  have he := polyFrameAt (binary hj) (hx.comp polyEdges)
  have hf := IsPolyTime.combine Bool.or (polyNatEq (binary hi) (he.comp polyFirstFrame))
    (polyNatEq (binary hi) (he.comp polyAfterFrame))
  have h := IsPolyTime.combine Bool.or hg
    (polyIteB ht (same hi (hx.comp (show IsPolyTime (header true) from polyScan _ _ _))) hf)
  convert h using 2 with s
  simp only [support, incident, Function.comp_apply, List.length_replicate, decode_encodeNat,
    decide_eq_true_eq]
  split_ifs <;> simp_all


private theorem writeVotes {u : Bits → Bits} (hu : IsPolyTime u) (v : Bits → ℕ → List ℕ)
    (hv : IsPolyTime fun s => bitEncode (v (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun x => bitEncode ((List.range (u x).length).map (v x)) := by
  convert enumerate hu (fun x i => delimit (bitEncode (v x i))) (hv.comp polyDelimit)
    using 2 with x
  rw [bitEncode_eq_flatMap, List.flatMap_map]

private def output (x : Bits) :=
  bitEncode (election (header false x).length (header true x).length (count x).length (support x))

private theorem polyOutput : IsPolyTime output := by
  have hk : IsPolyTime (header false) := polyScan _ _ _
  have hn : IsPolyTime (header true) := polyScan _ _ _
  have hc := pad polyCount 2
  have hreg : IsPolyTime fun x => bitEncode
      (List.replicate (header false x).length
        (ballot ((count x).length + 2) (fun j => decide (j ≠ (count x).length + 1)))) := by
    have hp := polyNotB (same polyFirstFrame (polyAfterFrame.comp (pad polyCount 1)))
    have hb := polyBallot hc (fun x j => decide (j ≠ (count x).length + 1))
      (by simpa [Function.comp_def] using hp)
    have hw := writeVotes hk (fun x _ => ballot (List.replicate ((count x).length + 2) false).length
      (fun j => decide (j ≠ (count x).length + 1))) (polyAfterFrame.comp hb)
    simpa only [List.map_const', List.length_range, List.length_replicate] using hw
  have hv := polyBallot (polyAfterFrame.comp hc)
    (fun s => support (afterFrame s) (firstFrame s).length)
    (polySupport (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)
      polyFirstFrame)
  have hw := writeVotes (pad hn 1) (fun x i =>
    ballot (List.replicate ((count x).length + 2) false).length (support x i)) hv
  have h := polyPack (binary (pad polyCount 3)) (polyPack hreg
    (polyPack hw (polyPack (binary hc) (binary (pad hk 1)))))
  simp only [List.length_replicate] at h
  exact h

private def convertGraph (x : Bits) : Bits :=
  if (cliqueToDensest x).isEmpty then [] else output x

private theorem polyConvert : IsPolyTime convertGraph :=
  polyIte (CliqueReduction.isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst []) polyOutput

private theorem support_eq {x : Bits} {es : List (ℕ × ℕ)} {n : ℕ}
    (he : edges x = bitEncode es) (hn : (header true x).length = n)
    (hm : (count x).length = es.length) : support x = touch n es := by
  funext i j
  have pair (e : ℕ × ℕ) : bitEncode e = delimit (encodeNat e.1) ++ encodeNat e.2 := rfl
  have hf : incident x i j = decide (i = (es.getD j (0, 0)).1 ∨ i = (es.getD j (0, 0)).2) := by
    rw [incident, he]
    have frames : undelimitBlocks (bitEncode es) = some (es.map bitEncode) :=
      undelimitBlocks_flatten_delimit _
    simp only [frameAt, frames, decode_encodeNat]
    by_cases hj : j < es.length
    · simp [hj, pair, decode_encodeNat]
    · have hg : es.length ≤ j := by omega
      have empty : (es.map bitEncode).getD j [] = [] := by simp [hj]
      rw [empty, List.getD_eq_default _ _ hg]
      change (decide (i = 0) || decide (i = 0)) = decide (i = 0 ∨ i = 0)
      simp
  simp only [support, touch, hm, hn, hf]

private theorem convert_correct (x : Bits) :
    vertexCoverDec x = condorcetConstructiveControlByAddingVotersDec (convertGraph x) := by
  have bad : condorcetConstructiveControlByAddingVotersDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hx]
    simp [convertGraph, cliqueToDensest, hx, bad]
  | some q =>
    obtain ⟨k, n, bs⟩ := q
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases h : bs.length = (pairs n).length
    · let es := edgesOfBits n bs
      let z := encodeKG k n bs
      have hd : cliqueToDensest z = delimit (encodeNat n) ++
          (delimit (bitEncode es) ++ bitEncode (k, k.choose 2)) := by
        simp only [z, cliqueToDensest, decodeKG_encodeKG, h, ↓reduceIte]
        rfl
      have he : edges z = bitEncode es := by simp [edges, hd]
      have hm : (count z).length = es.length := by
        rw [count, he]
        change (marks [false] (((es.map bitEncode).map delimit).flatten)).length = _
        rw [marks_frames, List.length_map]
        simp
      have hn : (header true z).length = n := readHeader true k n bs
      have hk : (header false z).length = k := readHeader false k n bs
      have good : (cliqueToDensest z).isEmpty = false := by
        rw [hd]
        cases encodeNat n <;> rfl
      rw [and_iff_right h, convertGraph, good, ite_eq_right Bool.false_ne_true, output,
        support_eq he hn hm, hn, hk, hm]
      simp only [condorcetConstructiveControlByAddingVotersDec, bitDecode_bitEncode,
        decide_eq_true_eq]
      exact correct_election h
    · simp [convertGraph, cliqueToDensest, h, bad]

end Helpers

/-- **SAT reduces to CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bartholdi, Tovey, and Trick (1992). -/
public theorem satDec_polyManyOneRed_condorcetConstructiveControlByAddingVoters :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec condorcetConstructiveControlByAddingVotersDec
    := by
  open Cslib.Complexity.Karp in
    exact ((satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
      indSetDec_polyManyOneRed_vertexCoverDec).trans ⟨convertGraph, polyConvert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters
