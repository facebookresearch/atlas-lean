/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PluralityDestructiveControlAddingCandidatesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Finset.Preimage

/-!
# Plurality destructive control by adding candidates is NP-complete

`pluralityDestructiveControlAddingCandidates_npComplete` proves NP membership using a
certificate that lists a challenger and the added candidates. Keeping the challenger and the
first remaining choice on every ballot preserves all plurality scores and bounds the certificate
length.

For NP-hardness, each vertex of a vertex cover instance becomes a spoiler. Each of the two
registered candidates receives one fixed vote more than the number of edges. Each edge supplies
one further ballot that votes for an added endpoint if possible and for the distinguished
candidate otherwise. The registered candidates tie exactly when the added vertices cover every
edge, and no spoiler can match their fixed votes.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PluralityDestructiveControlAddingCandidates

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PluralityConstructiveControlDeletingCandidates (IsUniquePluralityWinner pluralityScore)
open PluralityConstructiveControlAddingCandidates
  (PluralityConstructiveControlAddingCandidatesInstance WellFormed)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open Cslib.Complexity.Karp
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private abbrev Election := PluralityConstructiveControlAddingCandidatesInstance
private abbrev Witness := ℕ × List ℕ

private theorem polyFilter {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).filter fun b => p (a, b)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p (a, b) then [b] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p (a, b) <;> simp [h, ih]

private theorem polyNegate {α : Type} [BitstringEncoding α] {p : α → Bool} (hp : PolyRaw p) :
    PolyRaw (fun a => !p a) :=
  (PolyRaw.ite hp (PolyRaw.const false) (PolyRaw.const true)).congr
    fun a => by cases p a <;> rfl

private theorem polyEvery {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).all fun b => p (a, b)) := by
  refine (((polyFilter hl (polyNegate hp)).comp PolyRaw.length).pair
    (PolyRaw.const 0) |>.comp PolyRaw.natEq).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff]

private theorem polyMember :
    PolyRaw (fun q : List ℕ × ℕ => q.1.contains q.2) := by
  have h := polyFilter (α := List ℕ × ℕ) (p := fun p => decide (p.2 = p.1.2))
    PolyRaw.fst ((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq)
  refine (polyNegate ((h.comp PolyRaw.length).pair (PolyRaw.const 0) |>.comp PolyRaw.natEq)).congr
    fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff]

private theorem polyLE {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => decide (f a ≤ g a)) := by
  refine (polyNegate ((hg.pair hf).comp PolyRaw.natLt)).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp

private def ballotOK (m : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = m) &&
    l.all fun a => decide (a < m) && decide ((l.filter (· == a)).length = 1)

private theorem ballotOK_iff {m : ℕ} {l : List ℕ} :
    ballotOK m l = true ↔ l.Perm (List.range m) := by
  simp only [ballotOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    have hn : l.Nodup := List.nodup_iff_count_eq_one.mpr fun a ha => by
      rw [List.count_eq_length_filter]
      exact (h a ha).2
    have sub : l.toFinset ⊆ Finset.range m := by
      intro a ha
      exact Finset.mem_range.mpr (h a (List.mem_toFinset.mp ha)).1
    have he := Finset.eq_of_subset_of_card_le sub (by
      simp [List.toFinset_card_of_nodup hn, hl])
    apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
    intro a
    simpa using (Finset.ext_iff.mp he a)
  · intro h
    refine ⟨h.length_eq.trans List.length_range, fun a ha => ⟨?_, ?_⟩⟩
    · exact List.mem_range.mp (h.mem_iff.mp ha)
    · rw [← List.count_eq_length_filter]
      exact List.nodup_iff_count_eq_one.mp (h.nodup_iff.mpr List.nodup_range) a ha

private theorem polyBallotOK : PolyRaw (fun p : ℕ × List ℕ => ballotOK p.1 p.2) := by
  have hl : PolyRaw (fun p : ℕ × List ℕ => decide (p.2.length = p.1)) :=
    (PolyRaw.snd.comp PolyRaw.length).pair PolyRaw.fst |>.comp PolyRaw.natEq
  have hb : PolyRaw (fun p : (ℕ × List ℕ) × ℕ => decide (p.2 < p.1.1)) :=
    (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.fst)).comp PolyRaw.natLt
  have hc := polyFilter (α := (ℕ × List ℕ) × ℕ)
    (p := fun p => p.2 == p.1.2) (PolyRaw.fst.comp PolyRaw.snd)
    (((PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq).congr
      fun p => Bool.eq_iff_iff.mpr (by simp))
  have hu := (hc.comp PolyRaw.length).pair (PolyRaw.const 1) |>.comp PolyRaw.natEq
  exact PolyRaw.boolOp Bool.and hl (polyEvery PolyRaw.snd (PolyRaw.boolOp Bool.and hb hu))

private def firstPlace (S l : List ℕ) (a : ℕ) : Bool :=
  ((l.filter S.contains).take 1).contains a

private theorem firstPlace_eq (S l : List ℕ) (a : ℕ) :
    firstPlace S l a = decide (l.find? (· ∈ S.toFinset) = some a) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b ∈ S
    · have h := List.contains_iff_mem.mpr hb
      simp [firstPlace, List.filter_cons_of_pos h, hb, eq_comm]
    · have h : ¬ S.contains b := fun h => hb (List.contains_iff_mem.mp h)
      simpa [firstPlace, List.filter_cons_of_neg h, List.find?_cons, hb] using ih

private theorem polyFirstPlace :
    PolyRaw (fun p : (List ℕ × ℕ) × List ℕ => firstPlace p.1.1 p.2 p.1.2) := by
  have hf := polyFilter (α := (List ℕ × ℕ) × List ℕ)
    (p := fun p => p.1.1.1.contains p.2) PolyRaw.snd
    (((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.fst).pair PolyRaw.snd |>.comp polyMember)
  have ht := ((hf.pair (PolyRaw.const 0)).comp PolyRaw.dropTakeOne).congr
    (g := fun p => (p.2.filter p.1.1.contains).take 1) fun _ => rfl
  exact (ht.pair (PolyRaw.fst.comp PolyRaw.snd)).comp polyMember

private def score (S : List ℕ) (a : ℕ) (V : List (List ℕ)) : ℕ :=
  (V.filter fun l => firstPlace S l a).length

private theorem score_eq (S : List ℕ) (a : ℕ) (V : List (List ℕ)) :
    score S a V = pluralityScore V S.toFinset a := by
  simp [score, firstPlace_eq, pluralityScore]

private theorem polyScore :
    PolyRaw (fun p : (List ℕ × ℕ) × List (List ℕ) => score p.1.1 p.1.2 p.2) :=
  (polyFilter PolyRaw.snd
    ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd |>.comp polyFirstPlace)).comp PolyRaw.length

private def check (q : Election × Witness) : Bool :=
  let m := q.1.1
  let C := q.1.2.1
  let p := q.1.2.2.1
  let V := q.1.2.2.2.1
  let k := q.1.2.2.2.2
  let a := q.2.1
  let E := q.2.2
  let S := C ++ E
  C.all (fun c => decide (c < m)) && C.contains p && V.all (ballotOK m) &&
    E.all (fun c => decide (c < m) && !C.contains c) && decide (E.length ≤ k) &&
    S.contains a && !decide (a = p) && decide (score S p V ≤ score S a V)

private theorem polyCheck : PolyRaw check := by
  let i : Election × Witness → Election := Prod.fst
  let m := fun q => (i q).1
  let C := fun q => (i q).2.1
  let p := fun q => (i q).2.2.1
  let V := fun q => (i q).2.2.2.1
  let k := fun q => (i q).2.2.2.2
  let a : Election × Witness → ℕ := fun q => q.2.1
  let E : Election × Witness → List ℕ := fun q => q.2.2
  have hm : PolyRaw m := PolyRaw.fst.comp PolyRaw.fst
  have hC : PolyRaw C := (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst
  have hp : PolyRaw p := ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hV : PolyRaw V :=
    (((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw k :=
    (((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd
  have ha : PolyRaw a := PolyRaw.snd.comp PolyRaw.fst
  have hE : PolyRaw E := PolyRaw.snd.comp PolyRaw.snd
  have hS := hC.append hE
  have hb := (PolyRaw.snd.pair (PolyRaw.fst.comp hm)).comp PolyRaw.natLt
  have hreg := polyEvery hC hb
  have hpreg := (hC.pair hp).comp polyMember
  have hballots := polyEvery hV (((PolyRaw.fst.comp hm).pair PolyRaw.snd).comp polyBallotOK)
  have hadd := polyEvery hE (PolyRaw.boolOp Bool.and hb
    (polyNegate (((PolyRaw.fst.comp hC).pair PolyRaw.snd).comp polyMember)))
  have hbudget := polyLE (hE.comp PolyRaw.length) hk
  have hchall := (hS.pair ha).comp polyMember
  have hdiff := polyNegate ((ha.pair hp).comp PolyRaw.natEq)
  have hs := polyLE (((hS.pair hp).pair hV).comp polyScore)
    (((hS.pair ha).pair hV).comp polyScore)
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hreg hpreg) hballots) hadd) hbudget)
      hchall) hdiff) hs

private theorem check_iff (i : Election) (a : ℕ) (E : List ℕ) :
    check (i, a, E) = true ↔
      WellFormed i ∧ E.toFinset ⊆ Finset.range i.1 \ i.2.1.toFinset ∧ E.length ≤ i.2.2.2.2 ∧
      a ∈ i.2.1.toFinset ∪ E.toFinset ∧ a ≠ i.2.2.1 ∧
      pluralityScore i.2.2.2.1 (i.2.1.toFinset ∪ E.toFinset) i.2.2.1 ≤
        pluralityScore i.2.2.2.1 (i.2.1.toFinset ∪ E.toFinset) a := by
  obtain ⟨m, C, p, V, k⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
    ballotOK_iff, Bool.not_eq_true', ne_eq, score_eq,
    List.toFinset_append, WellFormed, Finset.subset_iff, List.mem_toFinset, Finset.mem_sdiff,
    Finset.mem_range, Finset.mem_union, ← Bool.not_eq_true, List.mem_append]
  tauto

private theorem find_subset {S T : Finset ℕ} (h : S ⊆ T) {l : List ℕ} {a : ℕ}
    (ha : l.find? (· ∈ T) = some a) (hs : a ∈ S) : l.find? (· ∈ S) = some a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases hb : b ∈ T
    · have : b = a := by simpa [List.find?_cons, hb] using ha
      subst b
      simp [hs]
    · have hbs : b ∉ S := fun hh => hb (h hh)
      simpa [List.find?_cons, hbs] using ih (by simpa [List.find?_cons, hb] using ha)

private theorem sparseWitness {i : Election} (hw : WellFormed i)
    (hf : PluralityDestructiveControlAddingCandidatesFeasible i) :
    ∃ a E, check (i, a, E) = true ∧ (a :: E).length ≤ i.2.2.2.1.length + 2 ∧
      ∀ b ∈ a :: E, b < i.1 := by
  classical
  obtain ⟨D, hD, hk, hn⟩ := hf
  let S := i.2.1.toFinset ∪ D
  have hp : i.2.2.1 ∈ S := Finset.mem_union_left _ (List.mem_toFinset.mpr hw.2.1)
  have hc : ∃ a ∈ S, a ≠ i.2.2.1 ∧
      pluralityScore i.2.2.2.1 S i.2.2.1 ≤ pluralityScore i.2.2.2.1 S a := by
    by_contra h
    apply hn
    refine ⟨hp, fun a ha hne => Nat.lt_of_not_ge fun he => h ⟨a, ha, hne, he⟩⟩
  obtain ⟨a, ha, hne, hscore⟩ := hc
  let tops := i.2.2.2.1.filterMap (fun l => l.find? (· ∈ S))
  let E := D ∩ (a :: tops).toFinset
  have sub : E ⊆ D := Finset.inter_subset_left
  let T := i.2.1.toFinset ∪ E
  have hTS : T ⊆ S := Finset.union_subset_union_right sub
  have keep {b : ℕ} (hb : b ∈ S) (ht : b ∈ a :: tops) : b ∈ T := by
    rcases Finset.mem_union.mp hb with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, List.mem_toFinset.mpr ht⟩)
  have scores (b : ℕ) : pluralityScore i.2.2.2.1 T b = pluralityScore i.2.2.2.1 S b := by
    unfold pluralityScore
    congr 1
    apply List.filter_congr
    intro l hl
    have ex : ∃ c, l.find? (· ∈ S) = some c := by
      have hmem := (hw.2.2 l hl).mem_iff.mpr (List.mem_range.mpr (hw.1 _ hw.2.1))
      cases e : l.find? (· ∈ S) with
      | some c => exact ⟨c, rfl⟩
      | none => exact False.elim (by
          have h := List.find?_eq_none.mp e _ hmem
          simp [hp] at h)
    obtain ⟨c, hc⟩ := ex
    have hcs : c ∈ S := by simpa using List.find?_some hc
    have hcm : c ∈ tops := List.mem_filterMap.mpr ⟨l, hl, hc⟩
    rw [find_subset hTS hc (keep hcs (List.mem_cons_of_mem _ hcm)), hc]
  refine ⟨a, E.toList, (check_iff _ _ _).mpr ?_, ?_, ?_⟩
  · simp only [Finset.toList_toFinset, Finset.length_toList]
    refine ⟨hw, sub.trans hD, (Finset.card_le_card sub).trans hk,
      keep ha List.mem_cons_self, hne, ?_⟩
    change pluralityScore _ T _ ≤ pluralityScore _ T _
    simpa only [scores] using hscore
  · have hsub : E ⊆ (a :: tops).toFinset := Finset.inter_subset_right
    have hE := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    have ht : tops.length ≤ i.2.2.2.1.length := List.length_filterMap_le _ _
    simp only [List.length_cons, Finset.length_toList] at hE ⊢
    omega
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases Finset.mem_union.mp ha with hc | hd
      · exact hw.1 _ (List.mem_toFinset.mp hc)
      · exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hD hd)).1
    · exact Finset.mem_range.mp (Finset.mem_sdiff.mp (hD (sub (Finset.mem_toList.mp hb)))).1

private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Election × Witness) (delimit q.1 ++ q.2)).elim false check

private theorem verifier_eq (x w : List Bool) :
    verifier (x, w) =
      match bitDecode (α := Election) x, bitDecode (α := Witness) w with
      | some i, some t => check (i, t)
      | _, _ => false := by
  rw [verifier, bitDecode_prod_eq, undelimit_delimit, Option.bind_some]
  cases bitDecode (α := Election) x <;> cases bitDecode (α := Witness) w <;> rfl

private theorem polyVerifier : IsPolyTime verifier := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  have hc : PolyCanonical (Election × Witness) := polyCanonical_prod
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list hn)
      (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_list hn)) hn))))
    (polyCanonical_prod hn (polyCanonical_list hn))
  have hdec : PolyDecodable (Election × Witness) := polyDecodable_prod
    (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list (polyDecodable_list hd)) hd))))
    (polyDecodable_prod hd (polyDecodable_list hd))
  have hb : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := (polyPack (polyFirstFrame.comp hb) (polyAfterFrame.comp hb)).comp
    (PolyRaw.decodeElim hc hdec polyCheck false)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  simp [PolyRaw.encode_pair, unframeBits_encode, verifier]

private theorem witnessLength {x : List Bool} {i : Election} (hx : bitDecode x = some i)
    {a : ℕ} {E : List ℕ} (hl : (a :: E).length ≤ i.2.2.2.1.length + 2)
    (hb : ∀ b ∈ a :: E, b < i.1) :
    (bitEncode (a, E)).length ≤ (x.length + 2) * (2 * x.length + 3) := by
  obtain ⟨m, C, p, V, k⟩ := i
  obtain ⟨hm, hrest⟩ := decode_pair_fields hx
  obtain ⟨_, hrest⟩ := decode_pair_fields hrest
  obtain ⟨_, hrest⟩ := decode_pair_fields hrest
  obtain ⟨hv, _⟩ := decode_pair_fields hrest
  change (a :: E).length ≤ V.length + 2 at hl
  have hV : V.length ≤ x.length := by
    have h₁ := decoded_list_length_le hv
    have h₂ := length_frames (afterFrame (afterFrame (afterFrame x)))
    have h₃ := length_afterFrame_le (afterFrame (afterFrame x))
    have h₄ := length_afterFrame_le (afterFrame x)
    have h₅ := length_afterFrame_le x
    omega
  have hsize : m.size ≤ x.length + 1 := by
    have hdecode : decodeNat (firstFrame x) = m := Option.some.inj hm
    rw [← hdecode, ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    exact (length_normalizeNat_le _).trans (by
      have := length_frames x
      omega)
  change (bitEncode (a :: E)).length ≤ _
  exact (list_nat_encode_length_le _ (x.length + 1) fun b hm =>
    (Nat.size_le_size (hb b hm).le).trans hsize).trans (Nat.mul_le_mul (by omega) (by omega))

private theorem memNP : pluralityDestructiveControlAddingCandidatesDec ∈ NP := by
  classical
  refine ⟨(Polynomial.X + 2) * (2 * Polynomial.X + 3), verifier, polyVerifier, fun x => ?_⟩
  cases hx : bitDecode (α := Election) x with
  | none => simp [pluralityDestructiveControlAddingCandidatesDec, hx, verifier_eq]
  | some i =>
    simp only [pluralityDestructiveControlAddingCandidatesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨a, E, hh, hl, hb⟩ := sparseWitness hw hf
      refine ⟨bitEncode (a, E), ?_, ?_⟩
      · simpa using witnessLength hx hl hb
      · simp [verifier_eq, hx, bitDecode_bitEncode, hh]
    · rintro ⟨w, -, hh⟩
      cases hw : bitDecode (α := Witness) w with
      | none => simp [verifier_eq, hx, hw] at hh
      | some t =>
        obtain ⟨a, E⟩ := t
        have hc : check (i, a, E) = true := by simpa [verifier_eq, hx, hw] using hh
        obtain ⟨hf, hsub, hk, ha, hne, hs⟩ := (check_iff i a E).mp hc
        exact ⟨hf, E.toFinset, hsub, (List.toFinset_card_le _).trans hk,
          fun h => (Nat.not_lt_of_ge hs) (h.2 a ha hne)⟩

private def edgeBallot (n : ℕ) (vertices : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  e.1 :: e.2 :: n :: (n + 1) :: vertices.filter (fun a => !(a == e.1) && !(a == e.2))

private def baseline (l : List ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  l :: es.map (fun _ => l)

private def election (n k : ℕ) (vertices : List ℕ) (es : List (ℕ × ℕ)) : Election :=
  (n + 2, [n, n + 1], n, (baseline (n :: (n + 1) :: vertices) es ++
    baseline ((n + 1) :: n :: vertices) es) ++ es.map (edgeBallot n vertices), k)

private theorem edgeBallot_perm {n u v : ℕ} (huv : u < v) (hv : v < n) :
    (edgeBallot n (List.range n) (u, v)).Perm (List.range (n + 2)) := by
  have hu := huv.trans hv
  have hn : (edgeBallot n (List.range n) (u, v)).Nodup := by
    unfold edgeBallot
    simp only [List.nodup_cons, List.mem_cons, List.mem_filter, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨by omega, by omega, by omega, by omega, List.nodup_range.filter _⟩
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro a
  simp only [edgeBallot, List.mem_cons, List.mem_filter, List.mem_range,
    Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
  omega

private theorem election_formed {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) : WellFormed (election n k (List.range n) es) := by
  have hp : (n :: (n + 1) :: List.range n).Perm (List.range (n + 2)) := by
    rw [List.range_succ, List.range_succ, List.append_assoc]
    exact List.perm_append_comm (l₁ := [n, n + 1]) (l₂ := List.range n)
  have hq : ((n + 1) :: n :: List.range n).Perm (List.range (n + 2)) :=
    (List.Perm.swap _ _ _).trans hp
  refine ⟨by simp [election], by simp [election], ?_⟩
  intro l hl
  simp only [election, baseline, List.mem_append, List.mem_cons, List.mem_map] at hl
  rcases hl with ((rfl | ⟨_, _, rfl⟩) | (rfl | ⟨_, _, rfl⟩)) | ⟨⟨u, v⟩, h, rfl⟩
  · exact hp
  · exact hp
  · exact hq
  · exact hq
  · exact edgeBallot_perm (he _ h).1 (he _ h).2

private theorem baseline_score (l : List ℕ) (es : List (ℕ × ℕ)) (S : Finset ℕ) (a : ℕ) :
    pluralityScore (baseline l es) S a =
      if l.find? (· ∈ S) = some a then es.length + 1 else 0 := by
  by_cases h : l.find? (· ∈ S) = some a <;>
    simp [pluralityScore, baseline, h]

private theorem edgeBallot_top {n : ℕ} {S : Finset ℕ} (hn : n ∈ S)
    (vs : List ℕ) (e : ℕ × ℕ) :
    (edgeBallot n vs e).find? (· ∈ S) =
      some (if e.1 ∈ S then e.1 else if e.2 ∈ S then e.2 else n) := by
  by_cases h₁ : e.1 ∈ S <;> by_cases h₂ : e.2 ∈ S <;>
    simp [edgeBallot, hn, h₁, h₂]

private theorem spoilers (n : ℕ) :
    Finset.range (n + 2) \ ([n, n + 1] : List ℕ).toFinset = Finset.range n := by
  ext a
  simp
  omega

private theorem election_feasible {n k : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    PluralityDestructiveControlAddingCandidatesFeasible (election n k (List.range n) es) ↔
      ∃ E ⊆ Finset.range n, E.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ E ∨ e.2 ∈ E := by
  unfold PluralityDestructiveControlAddingCandidatesFeasible
  change (∃ E, E ⊆ Finset.range (n + 2) \ ([n, n + 1] : List ℕ).toFinset ∧
    E.card ≤ k ∧ ¬IsUniquePluralityWinner _ (([n, n + 1] : List ℕ).toFinset ∪ E) n) ↔ _
  rw [spoilers]
  refine exists_congr fun E => and_congr_right fun hE => and_congr_right fun _ => ?_
  let S := ([n, n + 1] : List ℕ).toFinset ∪ E
  let V := (election n k (List.range n) es).2.2.2.1
  let edgeVotes := es.map (edgeBallot n (List.range n))
  have hp : n ∈ S := by simp [S]
  have hq : n + 1 ∈ S := by simp [S]
  have hlo {a : ℕ} (ha : a < n) : a ∈ S ↔ a ∈ E := by
    simp [S, ne_of_lt ha, show a ≠ n + 1 by omega]
  have hqEdge : pluralityScore edgeVotes S (n + 1) = 0 := by
    unfold pluralityScore
    have hnil : edgeVotes.filter
        (fun l => decide (l.find? (· ∈ S) = some (n + 1))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro l hl
      obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hl
      have hh := he e hm
      rw [edgeBallot_top hp]
      split_ifs <;> simp <;> omega
    rw [hnil]
    rfl
  have hbase (a : ℕ) : pluralityScore V S a =
      (if n = a then es.length + 1 else 0) +
        (if n + 1 = a then es.length + 1 else 0) + pluralityScore edgeVotes S a := by
    simp only [V, election, pluralityScore, List.filter_append, List.length_append]
    change pluralityScore (baseline _ es) S a + pluralityScore (baseline _ es) S a + _ = _
    rw [baseline_score, baseline_score]
    simp [hp, hq, edgeVotes]
  have hpScore : pluralityScore V S n = es.length + 1 + pluralityScore edgeVotes S n := by
    simp [hbase]
  have hqScore : pluralityScore V S (n + 1) = es.length + 1 := by
    simp [hbase, hqEdge]
  have hpEdge : pluralityScore edgeVotes S n = 0 ↔ ∀ e ∈ es, e.1 ∈ E ∨ e.2 ∈ E := by
    simp only [pluralityScore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    constructor
    · intro h e he'
      have hr := he e he'
      have h' := h (edgeBallot n (List.range n) e) (List.mem_map_of_mem he')
      simp only [edgeBallot_top hp, hlo (hr.1.trans hr.2), hlo hr.2] at h'
      by_cases h₁ : e.1 ∈ E
      · exact Or.inl h₁
      · by_cases h₂ : e.2 ∈ E
        · exact Or.inr h₂
        · simp [h₁, h₂] at h'
    · intro h l hl
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp hl
      have hr := he e he'
      simp only [edgeBallot_top hp, hlo (hr.1.trans hr.2), hlo hr.2]
      rcases h e he' with h₁ | h₂
      · simp [h₁, ne_of_lt (hr.1.trans hr.2)]
      · by_cases h₁ : e.1 ∈ E
        · simp [h₁, ne_of_lt (hr.1.trans hr.2)]
        · simp [h₁, h₂, ne_of_lt hr.2]
  change ¬IsUniquePluralityWinner V S n ↔ _
  rw [← hpEdge]
  constructor
  · intro h
    by_contra hz
    apply h
    refine ⟨hp, fun a _ ha => ?_⟩
    by_cases h : n + 1 = a
    · subst a
      rw [hqScore, hpScore]
      omega
    · have hle : pluralityScore edgeVotes S a ≤ es.length := by
        unfold pluralityScore
        exact (List.length_filter_le _ _).trans (List.length_map _).le
      rw [hbase, hpScore]
      simp [ha.symm, h]
      omega
  · intro h hu
    have hh := hu.2 (n + 1) hq (by omega)
    rw [hqScore, hpScore, h, Nat.add_zero] at hh
    exact (Nat.lt_irrefl _) hh

private theorem cover_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hk : k ≤ n) :
    (∃ E ⊆ Finset.range n, E.card ≤ k ∧ ∀ e ∈ edgesOfBits n bits, e.1 ∈ E ∨ e.2 ∈ E) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  constructor
  · rintro ⟨E, _, hE, hits⟩
    let T : Finset (Fin n) := E.preimage Fin.val Fin.val_injective.injOn
    have hT : T.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hE
    obtain ⟨s, hsub, _, hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hT
      (by simpa using hk)
    refine ⟨s, hs, ?_⟩
    have ordered (u v : Fin n) (h : u < v) (ha : (toGraph n bits).Adj u v) :
        u ∈ s ∨ v ∈ s := by
      have he' := (mem_edges hb h v.isLt).mpr ha.2
      exact (hits _ he').imp (fun h => hsub (Finset.mem_preimage.mpr h))
        (fun h => hsub (Finset.mem_preimage.mpr h))
    intro u v ha
    rcases lt_or_gt_of_ne ha.ne with h | h
    · exact ordered u v h ha
    · exact (ordered v u h ha.symm).symm
  · rintro ⟨s, rfl, cov⟩
    refine ⟨s.image Fin.val, ?_, Finset.card_image_le, ?_⟩
    · intro a ha
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr v.isLt
    · rintro ⟨u, v⟩ he'
      obtain ⟨huv, hv⟩ := edge_increasing he'
      let a : Fin n := ⟨u, huv.trans hv⟩
      let b : Fin n := ⟨v, hv⟩
      have ha : (toGraph n bits).Adj a b :=
        ⟨fun h => huv.ne (congrArg Fin.val h), (mem_edges hb huv hv).mp he'⟩
      exact (cov ha).imp (Finset.mem_image_of_mem Fin.val) (Finset.mem_image_of_mem Fin.val)

private abbrev GraphData := ℕ × List (ℕ × ℕ) × ℕ × ℕ

private def invalidElection : Election := (0, [], 0, [], 0)

private def render (q : List Bool × GraphData) : Election :=
  let n := q.2.1
  let es := q.2.2.1
  let k := q.2.2.2.1
  if k ≤ n then election n k (List.range (min n q.1.length)) es else invalidElection

private theorem polyEdgeBallot :
    PolyRaw (fun q : (ℕ × List ℕ) × (ℕ × ℕ) => edgeBallot q.1.1 q.1.2 q.2) := by
  have n : PolyRaw (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => p.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  have hv : PolyRaw (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => p.1.2) :=
    PolyRaw.fst.comp PolyRaw.snd
  have hu : PolyRaw (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => p.2.1) :=
    PolyRaw.snd.comp PolyRaw.fst
  have hw : PolyRaw (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => p.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have hb {f : ((ℕ × List ℕ) × (ℕ × ℕ)) → ℕ} (hf : PolyRaw f) :
      PolyRaw (fun p : ((ℕ × List ℕ) × (ℕ × ℕ)) × ℕ => !(p.2 == f p.1)) :=
    (polyNegate ((PolyRaw.snd.pair (PolyRaw.fst.comp hf)).comp PolyRaw.natEq)).congr
      fun p => by
        by_cases h : p.2 = f p.1 <;> simp [h]
  exact PolyRaw.cons hu (PolyRaw.cons hw (PolyRaw.cons n (PolyRaw.cons (n.comp PolyRaw.succ)
    (polyFilter hv (PolyRaw.boolOp Bool.and (hb hu) (hb hw))))))

private theorem polyRender : PolyRaw render := by
  let m : List Bool × GraphData → ℕ := fun p => p.2.1
  let k : List Bool × GraphData → ℕ := fun p => p.2.2.2.1
  let es : List Bool × GraphData → List (ℕ × ℕ) := fun p => p.2.2.1
  have hm : PolyRaw m := PolyRaw.snd.comp PolyRaw.fst
  have hk : PolyRaw k := PolyRaw.snd.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have he : PolyRaw es := PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hl : PolyRaw (fun p : List Bool × GraphData => p.1.length) :=
    PolyRaw.fst.comp PolyRaw.length
  have hmin : PolyRaw (fun p : List Bool × GraphData => min p.2.1 p.1.length) :=
    (PolyRaw.ite (polyLE hm hl) hm hl).congr fun p => by
      simp [Nat.min_def, m]
  have hvertices := PolyRaw.range hmin Polynomial.X fun p => by
    simpa only [Polynomial.eval_X, PolyRaw.encode_prod, List.length_append, length_delimit,
      length_bitEncode_bits] using
      (Nat.min_le_right p.2.1 p.1.length).trans (by omega :
        p.1.length ≤ 2 * (3 * p.1.length) + 1 + (bitEncode p.2).length)
  have hsucc := hm.comp PolyRaw.succ
  have hp := PolyRaw.cons hm (PolyRaw.cons hsucc hvertices)
  have hq := PolyRaw.cons hsucc (PolyRaw.cons hm hvertices)
  have hbase {l : List Bool × GraphData → List ℕ} (h : PolyRaw l) :
      PolyRaw (fun p => baseline (l p) (es p)) :=
    PolyRaw.cons h (PolyRaw.listMap (f := fun p _ => l p) he (PolyRaw.fst.comp h))
  have hvotes := (hbase hp).append (hbase hq) |>.append
    (PolyRaw.listMap (f := fun p => edgeBallot (m p) (List.range (min (m p) p.1.length)))
      he (((PolyRaw.fst.comp (hm.pair hvertices)).pair PolyRaw.snd).comp polyEdgeBallot))
  have hreg := PolyRaw.cons hm (PolyRaw.singleton hsucc)
  have hout := (hsucc.comp PolyRaw.succ).pair (hreg.pair (hm.pair (hvotes.pair hk)))
  exact (PolyRaw.ite (polyLE hk hm) hout (PolyRaw.const invalidElection)).congr fun p => by
    simp [render, election, m, k, es, Nat.add_assoc, List.append_assoc]

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := List Bool × GraphData) (delimit (bitEncode x) ++
    cliqueToDensest x)).elim invalidElection render)

private theorem polyReduce : IsPolyTime reduce := by
  have hn := polyCanonical_nat
  have hcn : PolyCanonical GraphData := polyCanonical_prod hn
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) (polyCanonical_prod hn hn))
  have hd := polyDecodable_nat
  have hdn : PolyDecodable GraphData := polyDecodable_prod hd
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) (polyDecodable_prod hd hd))
  have h := PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list polyCanonical_bool) hcn)
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool) hdn) polyRender invalidElection
  exact (polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest).comp
    (h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode)

private theorem dec_encoded (i : Election) :
    pluralityDestructiveControlAddingCandidatesDec (bitEncode i) = true ↔
      WellFormed i ∧ PluralityDestructiveControlAddingCandidatesFeasible i := by
  simp [pluralityDestructiveControlAddingCandidatesDec, bitDecode_bitEncode]

private theorem invalid_reject :
    pluralityDestructiveControlAddingCandidatesDec (bitEncode invalidElection) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_encoded]
  simp [WellFormed, invalidElection]

private theorem reduction_correct (x : List Bool) :
    vertexCoverDec x = pluralityDestructiveControlAddingCandidatesDec (reduce x) := by
  have forward (q : GraphData) (h : cliqueToDensest x = bitEncode q) :
      reduce x = bitEncode (render (x, q)) := by
    simp only [reduce, h, ← PolyRaw.encode_pair, bitDecode_bitEncode, Option.elim_some]
  have reject (h : cliqueToDensest x = []) :
      pluralityDestructiveControlAddingCandidatesDec (reduce x) = false := by
    have hd : bitDecode (α := List Bool × GraphData) (delimit (bitEncode x) ++ []) = none := by
      rw [bitDecode_prod_eq, undelimit_delimit, Option.bind_some, bitDecode_bitEncode,
        Option.bind_some, bitDecode_prod_eq]
      rfl
    simpa only [reduce, h, hd, Option.elim_none] using invalid_reject
  cases hx : decodeKG x with
  | none =>
    have h := kgDec_of_decodeKG_eq_none
      (P := fun n k G => ∃ s : Finset (Fin n), s.card = k ∧ G.IsVertexCover (s : Set (Fin n))) hx
    exact h.trans (reject (by simp [cliqueToDensest, hx])).symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hx' := decodeKG_eq_some_iff.mp hx
    have hn : n ≤ x.length := by simp [hx', encodeKG]; omega
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, hx', kgDec_encodeKG_eq_true]
    rw [← hx']
    by_cases hb : bits.length = (pairs n).length
    · rw [forward (n, edgesOfBits n bits, k, k.choose 2) (by simp [cliqueToDensest, hx, hb]),
        dec_encoded]
      by_cases hk : k ≤ n
      · have he : ∀ e ∈ edgesOfBits n bits, e.1 < e.2 ∧ e.2 < n := fun _ => edge_increasing
        simp only [hb, true_and, render, hk, ite_true, Nat.min_eq_left hn]
        exact (cover_iff hb hk).symm.trans
          ((election_feasible he).symm.trans (and_iff_right (election_formed he)).symm)
      · simp only [render, hk, ite_false, invalidElection, WellFormed, List.not_mem_nil, false_and,
          and_false, iff_false, hb, true_and]
        rintro ⟨s, rfl, _⟩
        exact hk (by simpa using s.card_le_univ)
    · simp [hb, reject (by simp [cliqueToDensest, hx, hb])]

/-- **PLURALITY DESTRUCTIVE CONTROL BY ADDING CANDIDATES is NP-complete.** Source: Hemaspaandra,
Hemaspaandra and Rothe (2007); Faliszewski, Hemaspaandra, Hemaspaandra and Rothe (2009),
Table 1. -/
public theorem pluralityDestructiveControlAddingCandidates_npComplete :
    pluralityDestructiveControlAddingCandidatesDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pluralityDestructiveControlAddingCandidatesDec
    := by
  exact ⟨memNP, Cslib.Complexity.NPHard.of_polyManyOneRed vertexCoverDec_npHard
    ⟨reduce, polyReduce, reduction_correct⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PluralityDestructiveControlAddingCandidates
