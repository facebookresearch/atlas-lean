/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidatesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction

/-!
# Plurality constructive control by adding candidates is NP-complete

The theorem `pluralityConstructiveControlAddingCandidates_npComplete` proves membership in NP
and polynomial-time many-one hardness for the canonical bitstring decision problem.
It handles invalid encodings and malformed elections as no-instances.

The certificate lists the added candidates. Its verifier checks rankings, the budget, and strict
plurality scores. With voters present, their rankings bound the number of candidates by the input
length; without voters, the empty certificate suffices whenever control is possible.

For hardness, VERTEX-COVER supplies a rival and one spoiler per vertex. Each edge contributes a
vote that stays with the rival unless one of its endpoint spoilers is added. Fixed votes ensure
that the distinguished candidate wins exactly when the selected vertices cover all edges.

Source: J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "How hard is it to control an election?",
Mathematical and Computer Modelling 16 (1992), 27–40; P. Faliszewski, E. Hemaspaandra,
L. A. Hemaspaandra and J. Rothe, "Llull and Copeland voting computationally resist bribery and
constructive control", Journal of Artificial Intelligence Research 35 (2009), 275–341,
Section 2.2 and Table 1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates

open MetaMathlibExt BitstringEncoding ComplexityTheory
open PluralityConstructiveControlDeletingCandidates (IsUniquePluralityWinner pluralityScore)
open Cslib.Complexity.PolynomialEncoding

private theorem polyFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw p) :
    PolyRaw fun x => (l x).filter (fun b => p (x, b)) := by
  apply (PolyRaw.listFlatMap (f := fun x b => if p (x, b) then [b] else []) hl (PolyRaw.ite hp
    (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr
  intro x
  induction l x with
  | nil => rfl
  | cons a t ih => cases h : p (x, a) <;> simp [h, ih]

private theorem polyAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw p) :
    PolyRaw fun x => (l x).all (fun b => p (x, b)) := by
  have hn := PolyRaw.boolOp (fun a _ => !a) hp (PolyRaw.const false)
  have h := ((polyFilter hl hn).comp PolyRaw.length).pair (PolyRaw.const 0)
  apply (h.comp PolyRaw.natEq).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.filter_eq_nil_iff]

private theorem polyMem : PolyRaw fun x : List ℕ × ℕ => decide (x.2 ∈ x.1) := by
  have h := polyAll (l := fun x : List ℕ × ℕ => x.1)
    (p := fun q => !decide (q.1.2 = q.2)) PolyRaw.fst
    (PolyRaw.boolOp (fun a _ => !a)
      (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp PolyRaw.natEq)
      (PolyRaw.const false))
  apply (PolyRaw.boolOp (fun a _ => !a) h (PolyRaw.const false)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.all_eq_false, decide_eq_false_iff_not, not_not,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, h⟩
    simpa only [h] using ha
  · intro h
    exact ⟨x.2, h, rfl⟩

private theorem polyNodup : PolyRaw fun l : List ℕ => decide l.Nodup := by
  have hcount : PolyRaw fun x : List ℕ × ℕ =>
      ((x.1.filter fun a => decide (x.2 = a)).length) :=
    (polyFilter PolyRaw.fst
      (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp PolyRaw.natEq)).comp
      PolyRaw.length
  have h := polyAll PolyRaw.id ((hcount.pair (PolyRaw.const 1)).comp PolyRaw.natEq)
  apply h.congr
  intro l
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  rw [List.nodup_iff_count_eq_one]
  simp [List.count_eq_countP, List.countP_eq_length_filter, beq_eq_decide, eq_comm]

private def ballotFirst (S l : List ℕ) (a : ℕ) : Bool :=
  ((l.filter fun b => decide (b ∈ S)).take 1).any fun b => decide (b = a)

private theorem ballotFirst_eq (S l : List ℕ) (a : ℕ) :
    ballotFirst S l a = decide (l.find? (fun b => b ∈ S.toFinset) = some a) := by
  induction l with
  | nil => simp [ballotFirst]
  | cons b l ih =>
    by_cases hb : b ∈ S
    · simp [ballotFirst, List.find?, hb]
    · simpa [ballotFirst, List.find?, hb] using ih

private def score (V : List (List ℕ)) (S : List ℕ) (a : ℕ) : ℕ :=
  (V.filter fun l => ballotFirst S l a).length

private theorem score_eq (V : List (List ℕ)) (S : List ℕ) (a : ℕ) :
    score V S a = pluralityScore V S.toFinset a := by
  simp only [score, pluralityScore, ballotFirst_eq]

private def ranking (m : ℕ) (l : List ℕ) : Bool :=
  decide l.Nodup && decide (l.length = m) && l.all fun a => decide (a < m)

private theorem ranking_eq (m : ℕ) (l : List ℕ) :
    ranking m l = true ↔ l.Perm (List.range m) := by
  simp only [ranking, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hnd, hlen⟩, hlt⟩
    have hs : l ⊆ List.range m := fun a ha => List.mem_range.mpr (hlt a ha)
    exact (hnd.subperm hs).perm_of_length_le (by simpa using hlen.ge)
  · intro h
    exact ⟨⟨h.nodup_iff.mpr List.nodup_range, by simpa using h.length_eq⟩,
      fun a ha => List.mem_range.mp (h.subset ha)⟩

private def check (i : PluralityConstructiveControlAddingCandidatesInstance) (E : List ℕ) : Bool :=
  (i.2.1.all fun c => decide (c < i.1)) && decide (i.2.2.1 ∈ i.2.1) &&
    i.2.2.2.1.all (ranking i.1) && decide E.Nodup &&
    (E.all fun c => decide (c < i.1) && !decide (c ∈ i.2.1)) &&
    decide (E.length ≤ i.2.2.2.2) &&
    (i.2.1 ++ E).all fun a => decide (a = i.2.2.1) ||
      decide (score i.2.2.2.1 (i.2.1 ++ E) a <
        score i.2.2.2.1 (i.2.1 ++ E) i.2.2.1)

private theorem check_iff (i : PluralityConstructiveControlAddingCandidatesInstance)
    (E : List ℕ) : check i E = true ↔
      WellFormed i ∧ E.Nodup ∧ E.toFinset ⊆ Finset.range i.1 \ i.2.1.toFinset ∧
        E.length ≤ i.2.2.2.2 ∧
        IsUniquePluralityWinner i.2.2.2.1 (i.2.1.toFinset ∪ E.toFinset) i.2.2.1 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, ranking_eq, score_eq,
    List.toFinset_append, WellFormed, IsUniquePluralityWinner]
  simp only [Finset.subset_iff, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset,
    Finset.mem_union, List.mem_append]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hc, hp⟩, hv⟩, hn⟩, he⟩, hk⟩, hw⟩
    exact ⟨⟨hc, hp, hv⟩, hn, he, hk, Or.inl hp,
      fun a ha hne => (hw a ha).resolve_left hne⟩
  · rintro ⟨⟨hc, hp, hv⟩, hn, he, hk, _, hw⟩
    exact ⟨⟨⟨⟨⟨⟨hc, hp⟩, hv⟩, hn⟩, he⟩, hk⟩,
      fun a ha => or_iff_not_imp_left.mpr (hw a ha)⟩

private theorem polyAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw p) :
    PolyRaw fun x => (l x).any (fun b => p (x, b)) := by
  have h := polyAll hl (PolyRaw.boolOp (fun a _ => !a) hp (PolyRaw.const false))
  apply (PolyRaw.boolOp (fun a _ => !a) h (PolyRaw.const false)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_false, List.any_eq_true]

private theorem polyBallotFirst : PolyRaw fun x : List ℕ × List ℕ × ℕ =>
    ballotFirst x.1 x.2.1 x.2.2 := by
  have hf : PolyRaw fun x : List ℕ × List ℕ × ℕ =>
      x.2.1.filter (fun b => decide (b ∈ x.1)) :=
    polyFilter (PolyRaw.snd.comp PolyRaw.fst)
      (((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp polyMem)
  have ht := (hf.pair (PolyRaw.const 0)).comp PolyRaw.dropTakeOne
  exact polyAny ht ((PolyRaw.snd.pair
    (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))).comp PolyRaw.natEq)

private theorem polyScore : PolyRaw fun x : List (List ℕ) × List ℕ × ℕ =>
    score x.1 x.2.1 x.2.2 := by
  exact (polyFilter PolyRaw.fst
    (((PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)).pair
      (PolyRaw.snd.pair (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)))).comp
        polyBallotFirst)).comp PolyRaw.length

private theorem polyRanking : PolyRaw fun x : ℕ × List ℕ => ranking x.1 x.2 := by
  exact PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.snd.comp polyNodup)
      (((PolyRaw.snd.comp PolyRaw.length).pair PolyRaw.fst).comp PolyRaw.natEq))
    (polyAll PolyRaw.snd ((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.fst)).comp
      PolyRaw.natLt))

private theorem polyCheck : PolyRaw fun q :
    PluralityConstructiveControlAddingCandidatesInstance × List ℕ => check q.1 q.2 := by
  let I := PluralityConstructiveControlAddingCandidatesInstance
  have hm : PolyRaw fun q : I × List ℕ => q.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have hC : PolyRaw fun q : I × List ℕ => q.1.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hp : PolyRaw fun q : I × List ℕ => q.1.2.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hV : PolyRaw fun q : I × List ℕ => q.1.2.2.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
  have hk : PolyRaw fun q : I × List ℕ => q.1.2.2.2.2 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)))
  have hE : PolyRaw fun q : I × List ℕ => q.2 := PolyRaw.snd
  have hS := hC.append hE
  have hc := polyAll hC ((PolyRaw.snd.pair (PolyRaw.fst.comp hm)).comp PolyRaw.natLt)
  have hreg := (hC.pair hp).comp polyMem
  have hv := polyAll hV (((PolyRaw.fst.comp hm).pair PolyRaw.snd).comp polyRanking)
  have hn := hE.comp polyNodup
  have he := polyAll hE (PolyRaw.boolOp Bool.and
    ((PolyRaw.snd.pair (PolyRaw.fst.comp hm)).comp PolyRaw.natLt)
    (PolyRaw.boolOp (fun a _ => !a)
      (((PolyRaw.fst.comp hC).pair PolyRaw.snd).comp polyMem) (PolyRaw.const false)))
  have hbound : PolyRaw fun q : I × List ℕ => decide (q.2.length ≤ q.1.2.2.2.2) := by
    apply (PolyRaw.boolOp (fun a _ => !a)
      ((hk.pair (hE.comp PolyRaw.length)).comp PolyRaw.natLt) (PolyRaw.const false)).congr
    intro q
    apply Bool.eq_iff_iff.mpr
    simp
  have hw := polyAll hS (PolyRaw.boolOp Bool.or
    ((PolyRaw.snd.pair (PolyRaw.fst.comp hp)).comp PolyRaw.natEq)
    (((((PolyRaw.fst.comp hV).pair ((PolyRaw.fst.comp hS).pair PolyRaw.snd)).comp
      polyScore).pair
        (PolyRaw.fst.comp ((hV.pair (hS.pair hp)).comp polyScore))).comp PolyRaw.natLt))
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hc hreg) hv)
      hn) he) hbound) hw

private theorem check_sound {i : PluralityConstructiveControlAddingCandidatesInstance}
    {E : List ℕ} (h : check i E = true) :
    WellFormed i ∧ PluralityConstructiveControlAddingCandidatesFeasible i := by
  obtain ⟨hw, hn, he, hk, hp⟩ := (check_iff i E).mp h
  exact ⟨hw, E.toFinset, he, by simpa [List.toFinset_card_of_nodup hn] using hk, hp⟩

private theorem check_complete {i : PluralityConstructiveControlAddingCandidatesInstance}
    (hw : WellFormed i) {E : Finset ℕ}
    (he : E ⊆ Finset.range i.1 \ i.2.1.toFinset) (hk : E.card ≤ i.2.2.2.2)
    (hp : IsUniquePluralityWinner i.2.2.2.1 (i.2.1.toFinset ∪ E) i.2.2.1) :
    check i E.toList = true := by
  apply (check_iff i E.toList).mpr
  simpa using And.intro hw (And.intro E.nodup_toList (And.intro he (And.intro hk hp)))

private theorem empty_voters {i : PluralityConstructiveControlAddingCandidatesInstance}
    (hv : i.2.2.2.1 = []) (h : WellFormed i ∧
      PluralityConstructiveControlAddingCandidatesFeasible i) : check i [] = true := by
  obtain ⟨hw, E, _, _, hp⟩ := h
  apply (check_iff i []).mpr
  refine ⟨hw, by simp, by simp, by simp, ?_⟩
  simp only [List.toFinset_nil, Finset.union_empty, IsUniquePluralityWinner]
  refine ⟨List.mem_toFinset.mpr hw.2.1, fun a ha hne => ?_⟩
  have hh := hp.2 a (Finset.mem_union_left E ha) hne
  simp [hv, pluralityScore] at hh

private theorem short_certificate {x : List Bool}
    {i : PluralityConstructiveControlAddingCandidatesInstance}
    (hx : bitDecode x = some i)
    (hi : WellFormed i ∧ PluralityConstructiveControlAddingCandidatesFeasible i) :
    ∃ E : List ℕ, check i E = true ∧
      (bitEncode E).length ≤ 3 * (x.length + 1) ^ 2 := by
  by_cases hv : i.2.2.2.1 = []
  · exact ⟨[], empty_voters hv hi, by simp [PolyRaw.encode_nil]⟩
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hv
  have hm : i.1 ≤ x.length := by
    obtain ⟨a, b, hab, _, hb⟩ := decoded_pair_parts hx
    obtain ⟨c, d, hcd, _, hd⟩ := decoded_pair_parts hb
    obtain ⟨e, f, hef, _, hf⟩ := decoded_pair_parts hd
    obtain ⟨v, k, hvk, hV, _⟩ := decoded_pair_parts hf
    have hsum := FrameLoop.sum_le_of_decode List.length
      (fun _ _ h => decoded_list_length_le h) hV
    have hm' := (hi.1.2.2 l hl).length_eq
    have hmem : l.length ≤ (i.2.2.2.1.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hl)
    simp only [List.length_range] at hm'
    have hmV : i.1 ≤ v.length := by
      rw [← hm']
      exact hmem.trans hsum
    rw [hab, hcd, hef, hvk]
    simp only [List.length_append, length_delimit]
    omega
  obtain ⟨hw, E, he, hk, hp⟩ := hi
  refine ⟨E.toList, check_complete hw he hk hp, ?_⟩
  have hsub : E ⊆ Finset.range i.1 := he.trans Finset.sdiff_subset
  have hcard := Finset.card_le_card hsub
  have henc := bounded_nat_list_encode_length_le E.toList x.length
    (by simpa using hcard.trans (by simpa using hm)) (by
      intro a ha
      exact (Finset.mem_range.mp (hsub (Finset.mem_toList.mp ha))).trans_le hm)
  exact henc.trans (by nlinarith)

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PluralityConstructiveControlAddingCandidatesInstance) q.1).elim false
    fun i => (bitDecode (α := List ℕ) q.2).elim false (check i)

private theorem decode_pair_raw {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x y : List Bool) : bitDecode (α := α × β) (delimit x ++ y) =
      (bitDecode (α := α) x).bind fun a => (bitDecode (α := β) y).map fun b => (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := α) u, bitDecode (α := β) v with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases bitDecode (α := α) x <;> cases bitDecode (α := β) y <;> rfl

private theorem polyVerify : IsPolyTime verify := by
  have hcn := polyCanonical_nat
  have hcl := polyCanonical_list hcn
  have hci := polyCanonical_prod hcn (polyCanonical_prod hcl
    (polyCanonical_prod hcn (polyCanonical_prod (polyCanonical_list hcl) hcn)))
  have hdn := FrameLoop.polyDecodable_nat
  have hdl := FrameLoop.polyDecodable_list hdn
  have hdi := FrameLoop.polyDecodable_prod hdn (FrameLoop.polyDecodable_prod hdl
    (FrameLoop.polyDecodable_prod hdn
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list hdl) hdn)))
  have hd := PolyRaw.decodeElim (polyCanonical_prod hci hcl)
    (FrameLoop.polyDecodable_prod hdi hdl) polyCheck false
  have he : IsPolyTime fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    ((PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit)).append PolyRaw.snd).isPolyTime
  convert he.comp hd using 1
  funext q
  symm
  dsimp only [Function.comp_apply]
  rw [decode_pair_raw]
  unfold verify
  cases bitDecode (α := PluralityConstructiveControlAddingCandidatesInstance) q.1 <;>
    cases bitDecode (α := List ℕ) q.2 <;> rfl

private theorem membership : pluralityConstructiveControlAddingCandidatesDec ∈ NP := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PluralityConstructiveControlAddingCandidatesInstance) x with
  | none => simp [pluralityConstructiveControlAddingCandidatesDec, hx, verify]
  | some i =>
    simp only [pluralityConstructiveControlAddingCandidatesDec, hx, decide_eq_true_eq]
    constructor
    · intro hi
      obtain ⟨E, he, hlen⟩ := short_certificate hx hi
      exact ⟨bitEncode E, by simpa using hlen, by simp [verify, hx, he]⟩
    · rintro ⟨w, _, hw⟩
      cases hd : bitDecode (α := List ℕ) w with
      | none => simp [verify, hx, hd] at hw
      | some E => exact check_sound (by simpa [verify, hx, hd] using hw)

private def ballot (m : ℕ) (front : List ℕ) : List ℕ :=
  front ++ (List.range m).filter fun a => decide (a ∉ front)

private def votes (m : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (ballot m [0] :: es.map (fun _ => ballot m [0])) ++
    es.map (fun _ => ballot m [1]) ++
      es.map (fun e => ballot m [e.1 + 2, e.2 + 2, 1])

private def election (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    PluralityConstructiveControlAddingCandidatesInstance :=
  (n + 2, [0, 1], 0, votes (n + 2) es, k)

private theorem ballot_perm {m : ℕ} {front : List ℕ} (hn : front.Nodup)
    (hb : ∀ a ∈ front, a < m) : (ballot m front).Perm (List.range m) := by
  have hd : (ballot m front).Nodup := by
    rw [ballot, List.nodup_append]
    refine ⟨hn, List.nodup_range.filter _, ?_⟩
    intro a ha b hb' heq
    subst b
    exact (of_decide_eq_true (List.mem_filter.mp hb').2) ha
  apply (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr
  intro a
  simp only [ballot, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.elim (hb a) And.left, fun h => by tauto⟩

private theorem election_wellFormed {n : ℕ} {es : List (ℕ × ℕ)} (k : ℕ)
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (election n es k) := by
  refine ⟨by simp [election], by simp [election], ?_⟩
  intro l hl
  simp only [election, votes, List.mem_append, List.mem_cons, List.mem_map] at hl
  rcases hl with ((rfl | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, he', rfl⟩
  · exact ballot_perm (by simp) (by simp)
  · exact ballot_perm (by simp) (by simp)
  · exact ballot_perm (by simp) (by simp)
  · obtain ⟨huv, hv⟩ := he e he'
    apply ballot_perm
    · simp [show e.1 ≠ e.2 by omega]
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> omega

private def edgeFirst (S : Finset ℕ) (e : ℕ × ℕ) : ℕ :=
  if e.1 + 2 ∈ S then e.1 + 2 else if e.2 + 2 ∈ S then e.2 + 2 else 1

private theorem votes_score (m : ℕ) (es : List (ℕ × ℕ)) (S : Finset ℕ)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (a : ℕ) :
    pluralityScore (votes m es) S a =
      (if a = 0 then es.length + 1 else 0) + (if a = 1 then es.length else 0) +
        (es.filter fun e => decide (edgeFirst S e = a)).length := by
  have hsingle (b : ℕ) (hb : b ∈ S) :
      (ballot m [b]).find? (fun c => c ∈ S) = some b := by
    simp [ballot, hb]
  have hedge (e : ℕ × ℕ) :
      (ballot m [e.1 + 2, e.2 + 2, 1]).find? (fun c => c ∈ S) =
        some (edgeFirst S e) := by
    by_cases hu : e.1 + 2 ∈ S <;> by_cases hv : e.2 + 2 ∈ S <;>
      simp [ballot, edgeFirst, hu, hv, h1]
  simp only [pluralityScore, votes, List.filter_append, List.length_append,
    List.filter_cons, List.filter_map, Function.comp_def, hsingle 0 h0, hsingle 1 h1,
    hedge, Option.some.injEq, List.length_map]
  by_cases ha0 : a = 0
  · subst a
    simp
  · by_cases ha1 : a = 1
    · subst a
      simp
    · simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1]

private theorem winning_iff (m : ℕ) (es : List (ℕ × ℕ)) (S : Finset ℕ)
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    IsUniquePluralityWinner (votes m es) S 0 ↔
      ∀ e ∈ es, e.1 + 2 ∈ S ∨ e.2 + 2 ∈ S := by
  have hp : pluralityScore (votes m es) S 0 = es.length + 1 := by
    rw [votes_score m es S h0 h1]
    have hn (e : ℕ × ℕ) : edgeFirst S e ≠ 0 := by unfold edgeFirst; split_ifs <;> omega
    simp [hn]
  have hr : pluralityScore (votes m es) S 1 = es.length +
      (es.filter fun e => decide (e.1 + 2 ∉ S ∧ e.2 + 2 ∉ S)).length := by
    rw [votes_score m es S h0 h1]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.zero_add]
    congr 2
    apply List.filter_congr
    intro e _
    unfold edgeFirst
    split_ifs <;> simp_all
  constructor
  · intro h
    have hlt := h.2 1 h1 (by decide)
    rw [hp, hr] at hlt
    have hz : (es.filter fun e => decide (e.1 + 2 ∉ S ∧ e.2 + 2 ∉ S)) = [] :=
      List.length_eq_zero_iff.mp (by omega)
    intro e he
    by_contra hne
    have hm : e ∈ es.filter (fun e => decide (e.1 + 2 ∉ S ∧ e.2 + 2 ∉ S)) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨he, not_or.mp hne⟩
    rw [hz] at hm
    exact List.not_mem_nil hm
  · intro h
    refine ⟨h0, fun a _ ha => ?_⟩
    rw [hp]
    by_cases ha1 : a = 1
    · subst a
      rw [hr]
      have hz : (es.filter fun e => decide (e.1 + 2 ∉ S ∧ e.2 + 2 ∉ S)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        exact fun hn => (not_or.mpr (of_decide_eq_true hn)) (h e he)
      rw [hz]
      simp
    · rw [votes_score m es S h0 h1]
      simp only [ha, ha1, ↓reduceIte, Nat.zero_add]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem election_feasible_iff {n : ℕ} {es : List (ℕ × ℕ)} (k : ℕ)
    (_he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    PluralityConstructiveControlAddingCandidatesFeasible (election n es k) ↔
      ∃ T : Finset ℕ, T ⊆ Finset.range n ∧ T.card ≤ k ∧
        ∀ e ∈ es, e.1 ∈ T ∨ e.2 ∈ T := by
  constructor
  · rintro ⟨E, hE, hk, hp⟩
    let T := (Finset.range n).filter fun a => a + 2 ∈ E
    have ht (a : ℕ) : a ∈ T ↔ a + 2 ∈ E := by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact And.right
      · intro ha
        have hlt := (Finset.mem_sdiff.mp (hE ha)).1
        simp only [election, Finset.mem_range] at hlt
        exact ⟨by omega, ha⟩
    refine ⟨T, Finset.filter_subset _ _, ?_, ?_⟩
    · have hcard : T.card ≤ E.card := Finset.card_le_card_of_injOn (fun a => a + 2)
        (fun a ha => (ht a).mp ha) (fun a _ b _ hab => by simpa using hab)
      exact hcard.trans hk
    · have hw := (winning_iff (n + 2) es ({0, 1} ∪ E) (by simp) (by simp)).mp hp
      intro e he'
      have h := hw e he'
      simpa [ht] using h
  · rintro ⟨T, ht, hk, hc⟩
    let E := T.image (fun a => a + 2)
    have hE (a : ℕ) : a + 2 ∈ E ↔ a ∈ T := by simp [E]
    refine ⟨E, ?_, (Finset.card_image_le).trans hk, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      have hb' := Finset.mem_range.mp (ht hb)
      simpa [election] using hb'
    · apply (winning_iff (n + 2) es ({0, 1} ∪ E) (by simp) (by simp)).mpr
      intro e he'
      simpa [hE] using hc e he'

private theorem polyElection : PolyRaw fun q : List Bool × List (ℕ × ℕ) × ℕ =>
    election q.1.length q.2.1 q.2.2 := by
  let A := List Bool × List (ℕ × ℕ) × ℕ
  have hn : PolyRaw fun q : A => q.1.length := PolyRaw.fst.comp PolyRaw.length
  have hm : PolyRaw fun q : A => q.1.length + 2 := (hn.comp PolyRaw.succ).comp PolyRaw.succ
  have hu : PolyRaw fun q : A => List.range (q.1.length + 2) :=
    PolyRaw.range hm (Polynomial.X + 2) fun q => by
      have h := PolyRaw.length_le_encode_list q.1
      change q.1.length + 2 ≤ (Polynomial.X + 2 : Polynomial ℕ).eval
        (delimit (bitEncode q.1) ++ bitEncode q.2).length
      simp only [List.length_append, length_delimit, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
  have hb : PolyRaw fun r : A × List ℕ => ballot (r.1.1.length + 2) r.2 :=
    PolyRaw.snd.append (polyFilter (PolyRaw.fst.comp hu)
      (PolyRaw.boolOp (fun a _ => !a)
        (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp polyMem)
        (PolyRaw.const false)))
  have hp0 : PolyRaw fun q : A => ballot (q.1.length + 2) [0] :=
    (PolyRaw.id.pair (PolyRaw.const [0])).comp hb
  have hp1 : PolyRaw fun q : A => ballot (q.1.length + 2) [1] :=
    (PolyRaw.id.pair (PolyRaw.const [1])).comp hb
  have hes : PolyRaw fun q : A => q.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have he0 : PolyRaw fun r : A × (ℕ × ℕ) => r.2.1 + 2 :=
    ((PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.succ).comp PolyRaw.succ
  have he1 : PolyRaw fun r : A × (ℕ × ℕ) => r.2.2 + 2 :=
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.succ).comp PolyRaw.succ
  have hedge : PolyRaw fun r : A × (ℕ × ℕ) =>
      ballot (r.1.1.length + 2) [r.2.1 + 2, r.2.2 + 2, 1] :=
    (PolyRaw.fst.pair (he0.cons (he1.cons (PolyRaw.const [1])))).comp hb
  have hv : PolyRaw fun q : A => votes (q.1.length + 2) q.2.1 :=
    ((hp0.cons (PolyRaw.listMap hes (PolyRaw.fst.comp hp0))).append
      (PolyRaw.listMap hes (PolyRaw.fst.comp hp1))).append (PolyRaw.listMap hes hedge)
  exact hm.pair ((PolyRaw.const [0, 1]).pair ((PolyRaw.const 0).pair
    (hv.pair (PolyRaw.snd.comp PolyRaw.snd))))

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction

private theorem cover_iff {n N k : ℕ} {bits : List Bool}
    (hN : n ≤ N) (hk : k ≤ n) (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      ∃ T : Finset ℕ, T ⊆ Finset.range N ∧ T.card ≤ k ∧
        ∀ e ∈ edgesOfBits n bits, e.1 ∈ T ∨ e.2 ∈ T := by
  classical
  have hadj (u v : Fin n) : (toGraph n bits).Adj u v ↔
      (u.val, v.val) ∈ edgesOfBits n bits ∨ (v.val, u.val) ∈ edgesOfBits n bits := by
    constructor
    · rintro ⟨hne, ha⟩
      have hn : u.val ≠ v.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hn with h | h
      · exact Or.inl ((mem_edges hb h v.isLt).mpr ha)
      · apply Or.inr
        apply (mem_edges hb h u.isLt).mpr
        simpa [adjBits, min_comm, max_comm] using ha
    · rintro (he | he)
      · obtain ⟨hlt, _⟩ := edge_increasing he
        exact ⟨fun h => by cases h; omega, (mem_edges hb hlt v.isLt).mp he⟩
      · obtain ⟨hlt, _⟩ := edge_increasing he
        refine ⟨fun h => by cases h; omega, ?_⟩
        simpa [adjBits, min_comm, max_comm] using (mem_edges hb hlt u.isLt).mp he
  constructor
  · rintro ⟨s, hs, hc⟩
    refine ⟨s.image Fin.val, ?_, (Finset.card_image_le).trans hs.le, ?_⟩
    · intro a ha
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (v.isLt.trans_le hN)
    · intro e he
      obtain ⟨hlt, hbnd⟩ := edge_increasing he
      have h := hc (hadj ⟨e.1, hlt.trans hbnd⟩ ⟨e.2, hbnd⟩ |>.mpr (Or.inl he))
      exact h.imp (fun h => Finset.mem_image.mpr ⟨_, h, rfl⟩)
        (fun h => Finset.mem_image.mpr ⟨_, h, rfl⟩)
  · rintro ⟨T, _, ht, hc⟩
    let s : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ T
    have hs : s.card ≤ k := (Finset.card_le_card_of_injOn Fin.val
      (fun v hv => (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h => Fin.ext h)).trans ht
    obtain ⟨t, hst, ht⟩ := Finset.exists_superset_card_eq hs (by simpa using hk)
    refine ⟨t, ht, ?_⟩
    intro u v huv
    have h : u.val ∈ T ∨ v.val ∈ T := by
      rcases (hadj u v).mp huv with he | he
      · exact hc _ he
      · exact (hc _ he).symm
    exact h.imp (fun h => hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (fun h => hst (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

private abbrev GraphData := ℕ × List (ℕ × ℕ) × ℕ × ℕ

private def rejection : PluralityConstructiveControlAddingCandidatesInstance := (0, [], 0, [], 0)

private def fromData (q : List Bool × GraphData) :
    PluralityConstructiveControlAddingCandidatesInstance :=
  if q.2.2.2.1 ≤ q.2.1 then election q.1.length q.2.2.1 q.2.2.2.1 else rejection

private def reduction (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List Bool × GraphData)
    (delimit (bitEncode x) ++ cliqueToDensest x)).elim rejection fromData)

private theorem polyReduction : IsPolyTime reduction := by
  have hc := polyCanonical_nat
  have hd := FrameLoop.polyDecodable_nat
  have hcg := polyCanonical_prod hc (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod hc hc)) (polyCanonical_prod hc hc))
  have hdg := FrameLoop.polyDecodable_prod hd (FrameLoop.polyDecodable_prod
    (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod hd hd))
    (FrameLoop.polyDecodable_prod hd hd))
  have hn : PolyRaw fun q : List Bool × GraphData => q.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have he : PolyRaw fun q : List Bool × GraphData => q.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hk : PolyRaw fun q : List Bool × GraphData => q.2.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have ht := PolyRaw.boolOp (fun b _ => !b) ((hn.pair hk).comp PolyRaw.natLt)
    (PolyRaw.const false)
  have hg : PolyRaw fromData := by
    apply (PolyRaw.ite ht ((PolyRaw.fst.pair (he.pair hk)).comp polyElection)
      (PolyRaw.const rejection)).congr
    intro q
    simp [fromData]
  have hdec := PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool) hcg)
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool) hdg)
    hg rejection
  have hi : IsPolyTime fun x : List Bool => delimit (bitEncode x) ++ cliqueToDensest x :=
    StreamScan.polyAppend
      (KeyTheorems.PHCollapse.polyEncode.comp StreamScan.polyDelimit) isPolyTime_cliqueToDensest
  exact (hi.comp hdec).comp KeyTheorems.PHCollapse.polyEncode

private theorem rejection_false : pluralityConstructiveControlAddingCandidatesDec
    (bitEncode rejection) = false := by
  simp [pluralityConstructiveControlAddingCandidatesDec, rejection, WellFormed]

private theorem reduction_correct (x : List Bool) :
    vertexCoverDec x = pluralityConstructiveControlAddingCandidatesDec (reduction x) := by
  classical
  cases hx : decodeKG x with
  | none =>
    rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hx]
    simp only [reduction, cliqueToDensest, hx, decode_pair_raw, bitDecode_bitEncode]
    exact rejection_false.symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hex := decodeKG_eq_some_iff.mp hx
    subst x
    have hn : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
    by_cases hb : bits.length = (pairs n).length
    · simp only [reduction, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte,
        decode_pair_raw, bitDecode_bitEncode, Option.bind_some, Option.map_some,
        Option.elim_some]
      by_cases hk : k ≤ n
      · simp only [fromData, hk, ↓reduceIte]
        rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
        simp only [hb, true_and, pluralityConstructiveControlAddingCandidatesDec,
          bitDecode_bitEncode, decide_eq_true_eq]
        have he (e : ℕ × ℕ) (he : e ∈ edgesOfBits n bits) :
            e.1 < e.2 ∧ e.2 < (encodeKG k n bits).length :=
          ⟨(edge_increasing he).1, (edge_increasing he).2.trans_le hn⟩
        rw [and_iff_right (election_wellFormed k he), election_feasible_iff k he]
        exact cover_iff hn hk hb
      · simp only [fromData, hk, ↓reduceIte, rejection_false]
        rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
        rintro ⟨_, s, hs, _⟩
        have hcard := Finset.card_le_univ s
        simp only [Fintype.card_fin, hs] at hcard
        exact hk hcard
    · have hr : reduction (encodeKG k n bits) = bitEncode rejection := by
        simp only [reduction, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte,
          decode_pair_raw, bitDecode_bitEncode]
        rfl
      rw [hr, rejection_false, Bool.eq_false_iff, ne_eq, vertexCoverDec,
        kgDec_encodeKG_eq_true]
      exact fun h => hb h.1

/-- **PLURALITY CONSTRUCTIVE CONTROL BY ADDING CANDIDATES is NP-complete.** Source: Bartholdi,
Tovey and Trick (1992); Faliszewski, Hemaspaandra, Hemaspaandra and Rothe (2009), Table 1. -/
public theorem pluralityConstructiveControlAddingCandidates_npComplete :
    pluralityConstructiveControlAddingCandidatesDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pluralityConstructiveControlAddingCandidatesDec
    := by
  refine ⟨membership, fun L hL => ?_⟩
  exact (vertexCoverDec_npHard L hL).trans ⟨reduction, polyReduction, reduction_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PluralityConstructiveControlAddingCandidates
