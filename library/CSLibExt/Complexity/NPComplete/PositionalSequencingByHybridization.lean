/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PositionalSequencingByHybridizationDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSatHardness

/-!
# Positional sequencing by hybridization

The theorem `positionalSequencingByHybridization_npComplete` establishes NP-completeness.
A verifier checks the spectrum, its allowed positions and a proposed sequence in polynomial
time. A nonempty spectrum bounds the sequence length by the sum of the read length and the
number of reads, and an empty spectrum admits the empty sequence.

The hardness reduction starts from bounded-occurrence 3-SAT. It assigns each job a distinct
marker word, using the allowed positions to restrict where the full word can occur.
The two endpoint letters rule out adjacent scheduled jobs. The variable jobs select the
blocked polarity, the implication jobs synchronize variable copies, and the clause jobs
select occurrences of true literals.

## Reference

A. Ben-Dor, I. Pe'er, R. Shamir and R. Sharan, "On the complexity of positional sequencing by
hybridization", Journal of Computational Biology 8 (2001), 361-371.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PositionalSequencingByHybridization

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyBlocks polyEncoded unframeBits
  unframeBits_encode polyField field_delimit polyAppend polyDelimit)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (PolyDecodable polyDecodable_nat
  polyDecodable_list polyDecodable_prod polyFirstFrame)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Polynomial (X)

private abbrev Entry := (List ℕ) × List ℕ
private abbrev Instance := PositionalSequencingByHybridizationInstance

section EncodedComputations

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyAnd {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x && g x) :=
  PolyRaw.boolOp Bool.and hf hg

private theorem polyImplies {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => !f x || g x) :=
  PolyRaw.boolOp (fun a b => !a || b) hf hg

private theorem polyNatEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem polyNatLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem polyCount {xs : α → List β} {p : α × β → Bool}
    (hxs : PolyRaw xs) (hp : PolyRaw p) :
    PolyRaw (fun a => (xs a).countP (fun b => p (a, b))) := by
  have h' := PolyRaw.listFlatMap (h := xs)
    (f := fun a b => if p (a, b) then [false] else []) hxs
    (PolyRaw.ite hp (PolyRaw.const [false]) PolyRaw.nil)
  apply (h'.comp PolyRaw.length).congr
  intro a
  generalize xs a = l
  induction l with
  | nil => rfl
  | cons b l ih => cases he : p (a, b) <;> simp [ih, he]

private theorem polyAll {xs : α → List β} {p : α × β → Bool}
    (hxs : PolyRaw xs) (hp : PolyRaw p) :
    PolyRaw (fun a => (xs a).all fun b => p (a, b)) := by
  apply (polyNatEq (polyCount hxs (PolyRaw.boolOp (fun b _ => !b) hp hp))
    (PolyRaw.const 0)).congr
  intro a
  apply Bool.eq_iff_iff.mpr
  simp [List.countP_eq_zero, List.all_eq_true]

end EncodedComputations

private theorem polyWordEq : PolyRaw (fun q : (List ℕ) × (List ℕ) => decide (q.1 = q.2)) := by
  have he (l r : (List ℕ)) : (l.length = r.length ∧
      (l.zip r).all (fun q => decide (q.1 = q.2)) = true) ↔ l = r := by
    induction l generalizing r with
    | nil => cases r <;> simp
    | cons a l ih =>
      cases r with
      | nil => simp
      | cons b r =>
        simp only [List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
          List.all_cons, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq]
        have h := ih r
        tauto
  exact (polyAnd (polyNatEq (PolyRaw.fst.comp PolyRaw.length) (PolyRaw.snd.comp PolyRaw.length))
    (polyAll PolyRaw.zip (PolyRaw.snd.comp PolyRaw.natEq))).congr fun ⟨l, r⟩ =>
      Bool.eq_iff_iff.mpr (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using he l r)

private theorem polySlice {α : Type} [BitstringEncoding α] :
    PolyRaw (fun (q : List α × ℕ × ℕ) => (q.1.drop q.2.1).take q.2.2) := by
  let Q := List α × ℕ × ℕ
  let R := Q × (α × ℕ)
  have sj : PolyRaw (fun q : R => q.1.2.1) := PolyRaw.fst.comp PolyRaw.snd_fst
  have sp : PolyRaw (fun q : R => q.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have k : PolyRaw (fun q : R => q.2.2) := PolyRaw.snd_snd
  have test : PolyRaw (fun q : R => !decide (q.2.2 < q.1.2.1) &&
      decide (q.2.2 < q.1.2.1 + q.1.2.2)) :=
    polyAnd (PolyRaw.boolOp (fun b _ => !b) (polyNatLt k sj) (PolyRaw.const false))
      (polyNatLt k (sj.natAdd sp))
  refine (PolyRaw.listFlatMapIdx (h := Prod.fst)
    (f := fun (q : Q) (a, z) =>
      if !decide (z < q.2.1) && decide (z < q.2.1 + q.2.2) then [a] else [])
    PolyRaw.fst (PolyRaw.ite test (PolyRaw.singleton PolyRaw.snd_fst) PolyRaw.nil)).congr ?_
  have slice (l : List α) (o j p : ℕ) :
      (l.zipIdx o).flatMap (fun (a, z) =>
        if !decide (z < o + j) && decide (z < o + j + p) then [a] else []) =
      (l.drop j).take p := by
    induction l generalizing o j p with
    | nil => simp
    | cons a l ih =>
      cases j with
      | zero =>
        cases p with
        | zero => simp
        | succ p =>
          have h₁ : o < o + (p + 1) := by omega
          simp only [List.zipIdx_cons, List.flatMap_cons, Nat.add_zero, Nat.lt_irrefl,
            decide_false, Bool.not_false, h₁, decide_true, Bool.and_self, ite_true,
            List.singleton_append, List.drop_zero, List.take_succ_cons]
          congr 1
          have hi := ih (o + 1) 0 p
          rw [List.drop_zero] at hi
          refine Eq.trans (List.flatMap_congr ?_) hi
          rintro ⟨b, z⟩ hz
          have hz' := List.le_snd_of_mem_zipIdx hz
          have h₁ : ¬ z < o := by omega
          have h₂ : ¬ z < o + 1 := by omega
          have h₃ : o + (p + 1) = o + 1 + p := by omega
          simp [h₁, h₂, h₃]
      | succ j =>
        have h : o + (j + 1) = o + 1 + j := by omega
        have hlt : o < o + 1 + j := by omega
        simpa [List.zipIdx_cons, h, hlt, Nat.not_le.mpr hlt] using ih (o + 1) j p
  rintro ⟨l, j, p⟩
  simpa using slice l 0 j p

private theorem polyKmers : PolyRaw (fun q : ℕ × (List ℕ) => kmers q.1 q.2) := by
  have n : PolyRaw (fun q : ℕ × (List ℕ) => q.2.length + 1 - q.1) :=
    (PolyRaw.snd.comp (PolyRaw.length.comp PolyRaw.succ)).natSub PolyRaw.fst
  have r : PolyRaw (fun q : ℕ × (List ℕ) => List.range (q.2.length + 1 - q.1)) := by
    refine PolyRaw.range n (X + 1) fun ⟨p, l⟩ => ?_
    have h := PolyRaw.length_le_encode_list l
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, PolyRaw.encode_pair,
      List.length_append]
    omega
  exact PolyRaw.listMap (h := fun q : ℕ × (List ℕ) => List.range (q.2.length + 1 - q.1)) r
    (((PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.fst))).comp
      polySlice)

private def lettersCheck (s : (List ℕ)) : Bool := s.all (fun c => decide (c < 4))

private theorem polyLettersCheck : PolyRaw lettersCheck :=
  polyAll PolyRaw.id (polyNatLt PolyRaw.snd (PolyRaw.const 4))

private def wellFormedCheck (i : Instance) : Bool :=
  decide (0 < i.1) && i.2.all (fun e =>
    decide (e.1.length = i.1) && lettersCheck e.1 &&
    e.2.all (fun j => decide (j < i.2.length)) &&
    i.2.all (fun f => !decide (e.1 = f.1) ||
      e.2.all (fun j => f.2.any (fun k => decide (j = k)))))

private theorem polyAny {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).any fun b => p (a, b)) :=
  (polyNatLt (PolyRaw.const 0) (polyCount hl hp)).congr fun a =>
    Bool.eq_iff_iff.mpr (by simp [List.countP_pos_iff, List.any_eq_true])

private theorem polyContains {α : Type} [BitstringEncoding α]
    {l : α → List ℕ} {n : α → ℕ} (hl : PolyRaw l) (hn : PolyRaw n) :
    PolyRaw (fun a => (l a).any fun k => decide (n a = k)) :=
  polyAny hl (polyNatEq (PolyRaw.fst.comp hn) PolyRaw.snd)

private theorem polyWellFormedCheck : PolyRaw wellFormedCheck := by
  let Q := Instance × Entry
  let R := Q × Entry
  have pos : PolyRaw (fun q : Q => q.2.2.all (fun j => decide (j < q.1.2.length))) :=
    polyAll PolyRaw.snd_snd (polyNatLt PolyRaw.snd
      (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.length))))
  have sub : PolyRaw (fun q : R => q.1.2.2.all (fun j => q.2.2.any
      (fun k => decide (j = k)))) :=
    polyAll (PolyRaw.fst.comp PolyRaw.snd_snd)
      (polyContains (PolyRaw.fst.comp PolyRaw.snd_snd) PolyRaw.snd)
  have eq : PolyRaw (fun q : R => decide (q.1.2.1 = q.2.1)) :=
    ((PolyRaw.fst.comp PolyRaw.snd_fst).pair PolyRaw.snd_fst).comp polyWordEq
  exact polyAnd (polyNatLt (.const 0) PolyRaw.fst) (polyAll PolyRaw.snd
    (polyAnd (polyAnd (polyAnd (polyNatEq (PolyRaw.snd_fst.comp PolyRaw.length)
      (PolyRaw.fst.comp PolyRaw.fst)) (PolyRaw.snd_fst.comp polyLettersCheck)) pos)
      (polyAll (PolyRaw.fst.comp PolyRaw.snd) (polyImplies eq sub))))

private def spectrumCheck (l r : List (List ℕ)) : Bool :=
  (l ++ r).all (fun w => decide (l.count w = r.count w))

private theorem spectrumCheck_iff (l r : List (List ℕ)) : spectrumCheck l r = true ↔ l.Perm r := by
  rw [List.perm_iff_count, spectrumCheck, List.all_eq_true]
  simp only [decide_eq_true_eq]
  refine ⟨fun h w => ?_, fun h w _ => h w⟩
  by_cases hw : w ∈ l ++ r
  · exact h w hw
  · rw [List.count_eq_zero_of_not_mem (fun hl => hw (List.mem_append_left r hl)),
      List.count_eq_zero_of_not_mem (fun hr => hw (List.mem_append_right l hr))]

private theorem polySpectrumCheck : PolyRaw (fun q : List (List ℕ) × List (List ℕ) =>
    spectrumCheck q.1 q.2) := by
  have eq : PolyRaw (fun q : ((List (List ℕ) × List (List ℕ)) × (List ℕ)) × (List ℕ) =>
      decide (q.2 = q.1.2)) :=
    (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp polyWordEq
  refine (polyAll (PolyRaw.fst.append PolyRaw.snd)
    (polyNatEq (polyCount (PolyRaw.fst.comp PolyRaw.fst) eq)
      (polyCount (PolyRaw.fst.comp PolyRaw.snd) eq))).congr ?_
  rintro ⟨l, r⟩
  have eqb (a b : (List ℕ)) : (a == b) = decide (a = b) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [spectrumCheck, List.count_eq_countP, eqb]

private def positionCheck (es : List Entry) (ws : List (List ℕ)) : Bool :=
  ws.zipIdx.all (fun (w, j) => es.all fun e => !decide (e.1 = w) ||
    e.2.any (fun k => decide (j = k)))

private theorem positionCheck_iff (i : Instance) (s : (List ℕ)) :
    positionCheck i.2 (kmers i.1 s) = true ↔
      ∀ j < s.length + 1 - i.1, ∀ e ∈ i.2, e.1 = (s.drop j).take i.1 → j ∈ e.2 := by
  have h (w : (List ℕ)) (j : ℕ) :
      (w, j) ∈ (kmers i.1 s).zipIdx ↔
        j < s.length + 1 - i.1 ∧ (s.drop j).take i.1 = w := by
    simp only [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, kmers,
      List.length_map, List.length_range, List.getElem_map, List.getElem_range, exists_prop]
  simp only [positionCheck, List.all_eq_true]
  constructor
  · intro hpos j hj e he hwin
    have he' := hpos (e.1, j) ((h _ _).mpr ⟨hj, hwin.symm⟩) e he
    simpa using he'
  · intro hpos q hq e he
    obtain ⟨hj, hw⟩ := (h q.1 q.2).mp hq
    by_cases heq : e.1 = q.1
    · have hm := hpos q.2 hj e he (heq.trans hw.symm)
      simp [heq, List.any_eq_true, hm]
    · simp [heq]

private theorem polyPositionCheck :
    PolyRaw (fun q : List Entry × List (List ℕ) => positionCheck q.1 q.2) := by
  let R := ((List Entry × List (List ℕ)) × ((List ℕ) × ℕ)) × Entry
  have eq : PolyRaw (fun q : R => decide (q.2.1 = q.1.2.1)) :=
    (PolyRaw.snd_fst.pair (PolyRaw.fst.comp PolyRaw.snd_fst)).comp polyWordEq
  have mem : PolyRaw (fun q : R => q.2.2.any (fun k => decide (q.1.2.2 = k))) :=
    polyContains PolyRaw.snd_snd (PolyRaw.fst.comp PolyRaw.snd_snd)
  exact polyAll (PolyRaw.snd.comp PolyRaw.zipIdx)
    (polyAll (PolyRaw.fst.comp PolyRaw.fst) (polyImplies eq mem))

private def check (q : Instance × (List ℕ)) : Bool :=
  let ws := kmers q.1.1 q.2
  wellFormedCheck q.1 && lettersCheck q.2 &&
    spectrumCheck ws (q.1.2.map Prod.fst) && positionCheck q.1.2 ws

private theorem check_iff (i : Instance) (s : (List ℕ)) : check (i, s) = true ↔
    WellFormed i ∧ (∀ c ∈ s, c < 4) ∧ (kmers i.1 s).Perm (i.2.map Prod.fst) ∧
    ∀ j < s.length + 1 - i.1, ∀ e ∈ i.2, e.1 = (s.drop j).take i.1 → j ∈ e.2 := by
  have hwf : wellFormedCheck i = true ↔ WellFormed i := by
    rw [wellFormedCheck, WellFormed]
    simp only [lettersCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, fun e he => ⟨(h e he).1.1.1, (h e he).1.1.2, (h e he).1.2⟩, ?_⟩
      intro e he f hf hsf j hj
      rcases (h e he).2 f hf with hn | ha
      · exact False.elim (hn hsf)
      · obtain ⟨k, hk, rfl⟩ := ha j hj
        exact hk
    · rintro ⟨hp, h, hc⟩
      refine ⟨hp, fun e he => ⟨⟨⟨(h e he).1, (h e he).2.1⟩, (h e he).2.2⟩, ?_⟩⟩
      intro f hf
      by_cases eq : e.1 = f.1
      · exact Or.inr fun j hj => ⟨j, hc e he f hf eq j hj, rfl⟩
      · exact Or.inl eq
  simp only [check, lettersCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    hwf, spectrumCheck_iff, positionCheck_iff, and_assoc]

private theorem polyCheck : PolyRaw check := by
  have es : PolyRaw (fun q : Instance × (List ℕ) => q.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have ws : PolyRaw (fun q : Instance × (List ℕ) => kmers q.1.1 q.2) :=
    ((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp polyKmers
  have words := PolyRaw.listMap (f := fun (_ : Instance × (List ℕ)) (e : Entry) => e.1)
    es PolyRaw.snd_fst
  exact polyAnd (polyAnd (polyAnd (PolyRaw.fst.comp polyWellFormedCheck)
    (PolyRaw.snd.comp polyLettersCheck)) ((ws.pair words).comp polySpectrumCheck))
    ((es.pair ws).comp polyPositionCheck)

private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Instance × (List ℕ)) (delimit q.1 ++ q.2)).elim false check

private theorem polyVerifier : IsPolyTime verifier := by
  have cw := polyCanonical_list polyCanonical_nat
  have ci := polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_prod cw cw))
  have dw := polyDecodable_list polyDecodable_nat
  have di := polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod dw dw))
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have pack : IsPolyTime (fun (q : List Bool × List Bool) => delimit q.1 ++ q.2) := by
    have left := ((polyField true false).comp unpack).comp polyDelimit
    have right := (polyField false true).comp unpack
    refine polyEncoded ((polyAppend left right).comp polyEncode) ?_
    rintro ⟨x, w⟩
    simp [PolyRaw.encode_pair, unframeBits_encode, field_delimit]
  exact pack.comp (PolyRaw.decodeElim (polyCanonical_prod ci cw) (polyDecodable_prod di dw)
    polyCheck false)

private theorem verifier_iff (x w : List Bool) : verifier (x, w) = true ↔
    ∃ i : Instance, bitDecode x = some i ∧
      ∃ s : (List ℕ), bitDecode w = some s ∧ check (i, s) = true := by
  rw [verifier, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
  cases hx : bitDecode (α := Instance) x <;> cases hw : bitDecode (α := (List ℕ)) w <;>
    simp [hx, hw]

private theorem certificate {x : List Bool} {i : Instance} (hi : bitDecode x = some i)
    (hw : WellFormed i) (hf : PositionalSequencingByHybridizationFeasible i) :
    ∃ s : (List ℕ), check (i, s) = true ∧ (bitEncode s).length ≤ 10 * x.length := by
  obtain ⟨s, hc, hspec, hp⟩ := hf
  cases he : i.2 with
  | nil =>
    refine ⟨[], (check_iff i []).mpr ⟨hw, by simp, ?_, by simp [he]⟩, by simp [PolyRaw.encode_nil]⟩
    have h := hw.1
    have hz : 1 - i.1 = 0 := by omega
    simp [he, kmers, hz]
  | cons e es =>
    refine ⟨s, (check_iff i s).mpr ⟨hw, hc, hspec, hp⟩, ?_⟩
    obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts (α := ℕ) (β := List Entry) hi
    have he' : e ∈ i.2 := by simp [he]
    obtain ⟨f, hf, hfe⟩ : ∃ f : List Bool, f.length ≤ r.length ∧
        bitDecode f = some e := by
      change (undelimitBlocks r).bind (List.mapM bitDecode) = some i.2 at hr
      rw [he] at hr
      obtain ⟨rs, hrs, hm⟩ := Option.bind_eq_some_iff.mp hr
      have hf₂ := List.mapM_eq_some_iff_forall₂.mp hm
      cases rs with
      | nil => cases hf₂
      | cons f fs =>
        cases hf₂ with
        | cons hfe _ =>
          refine ⟨f, ?_, hfe⟩
          rw [blocks_decode_sound hrs]
          simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
          omega
    have np : i.1 ≤ (delimit p ++ r).length := by
      have h := decoded_fst_list_length_le hfe
      have heq := (hw.2.1 e he').1
      simp only [List.length_append]
      omega
    have nr := decoded_snd_list_length_le hi
    have hs := hspec.length_eq
    simp only [kmers, List.length_map, List.length_range] at hs
    have hpos : 0 < i.2.length := by simp [he]
    have hlen : s.length ≤ 2 * (delimit p ++ r).length := by omega
    have henc := list_nat_encode_length_le s 2 fun a ha =>
      Nat.size_le.mpr (by simpa using hc a ha)
    omega

private theorem membership : positionalSequencingByHybridizationDec ∈ NP := by
  refine ⟨10 * X, verifier, polyVerifier, fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  cases hx : bitDecode (α := Instance) x with
  | none => simp [positionalSequencingByHybridizationDec, hx, verifier_iff]
  | some i =>
    simp only [positionalSequencingByHybridizationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨s, hc, hl⟩ := certificate hx hw hf
      exact ⟨bitEncode s, hl, (verifier_iff _ _).mpr ⟨i, hx, s, bitDecode_bitEncode s, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', hi', s, -, hs⟩ := (verifier_iff _ _).mp hv
      have h : i' = i := Option.some.inj (hi'.symm.trans hx)
      subst i'
      obtain ⟨hw, hf⟩ := (check_iff i s).mp hs
      exact ⟨hw, s, hf⟩

section SeparatedPositions


private def width (J : (List (List ℕ))) : ℕ := J.length + 2

private def span (p : ℕ) : ℕ := 2 * p - 1

private def windowCount (J : (List (List ℕ))) (H : ℕ) : ℕ :=
  J.length * span (width J) + width J * (H + 1)

private def blank (p : ℕ) : (List ℕ) := List.replicate p 0

private def digit (p i k : ℕ) : ℕ :=
  if k = 0 then 2 else if k + 1 = p then 3 else if k = i + 1 then 1 else 0

private def paddedDigit (p i t : ℕ) : ℕ :=
  if p - 1 ≤ t ∧ t < span p then digit p i (t - (p - 1)) else 0

private def fragment (p i o : ℕ) : (List ℕ) :=
  (List.range p).map fun k => paddedDigit p i (o + k)

private theorem paddedDigit_lt (p i t : ℕ) : paddedDigit p i t < 4 := by
  unfold paddedDigit digit
  split_ifs <;> decide

private theorem paddedDigit_two {p i t : ℕ} (hp : 2 ≤ p) :
    paddedDigit p i t = 2 ↔ t = p - 1 := by
  have hspan : p - 1 < span p := by unfold span; omega
  by_cases hb : p - 1 ≤ t ∧ t < span p
  · rw [paddedDigit, ite_eq_left hb, digit]
    split_ifs <;> simp_all <;> omega
  · rw [paddedDigit, ite_eq_right hb]
    constructor
    · intro h
      omega
    · intro he
      exact False.elim (hb ⟨he.ge, by simpa [he] using hspan⟩)
private theorem paddedDigit_three {p i t : ℕ} (hp : 2 ≤ p) :
    paddedDigit p i t = 3 ↔ t = 2 * p - 2 := by
  have hspan : p - 1 ≤ 2 * p - 2 ∧ 2 * p - 2 < span p := by unfold span; omega
  by_cases hb : p - 1 ≤ t ∧ t < span p
  · rw [paddedDigit, ite_eq_left hb, digit]
    split_ifs <;> simp_all <;> omega
  · rw [paddedDigit, ite_eq_right hb]
    constructor
    · intro h
      omega
    · intro he
      exact False.elim (hb (he.symm ▸ hspan))

private theorem fragment_length (p i o : ℕ) : (fragment p i o).length = p := by
  simp [fragment]

private theorem fragment_get (p i o k : ℕ) (hk : k < p) :
    (fragment p i o)[k]'(by rwa [fragment_length]) = paddedDigit p i (o + k) := by
  simp [fragment]

private theorem fragment_head_inj {p i i' o : ℕ}
    (hi : i + 2 < p) (_hi' : i' + 2 < p)
    (h : fragment p i (p - 1) = fragment p i' o) : o = p - 1 ∧ i = i' := by
  have hp : 2 ≤ p := by omega
  have eqAt (k : ℕ) (hk : k < p) :
      paddedDigit p i (p - 1 + k) = paddedDigit p i' (o + k) := by
    have he := List.getElem_of_eq h (i := k) (by rwa [fragment_length])
    rw [fragment_get _ _ _ _ hk, fragment_get _ _ _ _ hk] at he
    exact he
  have hzero := eqAt 0 (by omega)
  simp only [Nat.add_zero] at hzero
  have ho := (paddedDigit_two hp).mp (hzero.symm.trans ((paddedDigit_two hp).mpr rfl))
  subst o
  refine ⟨rfl, ?_⟩
  have hmid := eqAt (i + 1) (by omega)
  have hb : p - 1 ≤ p - 1 + (i + 1) ∧ p - 1 + (i + 1) < span p := by
    unfold span
    omega
  simp only [paddedDigit, ite_eq_left hb, Nat.add_sub_cancel_left, digit,
    ite_eq_right (by omega : i + 1 ≠ 0), ite_eq_right (by omega : i + 1 + 1 ≠ p),
    ↓reduceIte] at hmid
  split at hmid <;> omega

private theorem fragment_has_endpoint {p i o : ℕ} (hp : 2 ≤ p) (ho : o < span p) :
    ∃ (k : ℕ) (hk : k < p), (fragment p i o)[k]'(by rwa [fragment_length]) = 2 ∨
      (fragment p i o)[k]'(by rwa [fragment_length]) = 3 := by
  by_cases h : o ≤ p - 1
  · exact ⟨p - 1 - o, by omega, Or.inl
      ((fragment_get _ _ _ _ (by omega)).trans ((paddedDigit_two hp).mpr (by omega)))⟩
  · unfold span at ho
    exact ⟨2 * p - 2 - o, by omega, Or.inr
      ((fragment_get _ _ _ _ (by omega)).trans ((paddedDigit_three hp).mpr (by omega)))⟩

private theorem fragment_ne_blank {p i o : ℕ} (hp : 2 ≤ p) (ho : o < span p) :
    fragment p i o ≠ blank p := by
  intro he
  obtain ⟨k, hk, h⟩ := fragment_has_endpoint (i := i) hp ho
  have e := List.getElem_of_eq he (i := k) (by rwa [fragment_length])
  simp only [blank, List.getElem_replicate] at e
  omega

private def readRows (J : (List (List ℕ))) (H : ℕ) : List Entry :=
  J.zipIdx.flatMap fun (times, id) =>
    (List.range (span (width J))).map fun o =>
      (fragment (width J) id o,
        if o = width J - 1 then times.map (width J * ·) else List.range (windowCount J H))

private def scheduledInstance (J : (List (List ℕ))) (H : ℕ) : Instance :=
  (width J, readRows J H ++ List.replicate (width J * (H + 1))
    (blank (width J), List.range (windowCount J H)))

private theorem mem_readRows {J : (List (List ℕ))} {H : ℕ} {e : Entry} :
    e ∈ readRows J H ↔ ∃ (i : ℕ) (times : List ℕ) (o : ℕ),
      J[i]? = some times ∧ o < span (width J) ∧
      e = (fragment (width J) i o,
        if o = width J - 1 then times.map (width J * ·) else List.range (windowCount J H)) := by
  simp only [readRows, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨times, i⟩, hi, o, ho, rfl⟩
    exact ⟨i, times, o, hi, ho, rfl⟩
  · rintro ⟨i, times, o, hi, ho, rfl⟩
    exact ⟨(times, i), hi, o, ho, rfl⟩

private theorem length_readRows (J : (List (List ℕ))) (H : ℕ) :
    (readRows J H).length = J.length * span (width J) := by
  rw [readRows, List.length_flatMap]
  simp [List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem length_scheduled (J : (List (List ℕ))) (H : ℕ) :
    (scheduledInstance J H).2.length = windowCount J H := by
  simp [scheduledInstance, length_readRows, windowCount]

private def ValidTimes (J : (List (List ℕ))) (H : ℕ) : Prop :=
  ∀ times ∈ J, ∀ t ∈ times, 0 < t ∧ t < H

private theorem scheduled_wellFormed {J : (List (List ℕ))} {H : ℕ} (hv : ValidTimes J H) :
    WellFormed (scheduledInstance J H) := by
  let p := width J
  let N := windowCount J H
  have hp : 2 ≤ p := by dsimp [p, width]; omega
  have time_lt {i : ℕ} {ts : List ℕ} (hi : J[i]? = some ts) {t : ℕ} (ht : t ∈ ts) :
      p * t < N := by
    have h := (hv ts (List.mem_of_getElem? hi) t ht).2
    have hm := Nat.mul_lt_mul_of_pos_left (show t < H + 1 by omega) (show 0 < p by omega)
    exact hm.trans_le (Nat.le_add_left _ _)
  refine ⟨by change 0 < p; omega, ?_, ?_⟩
  · intro e he
    rw [length_scheduled]
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i, ts, o, hi, ho, rfl⟩ := mem_readRows.mp he
      refine ⟨fragment_length _ _ _, ?_, ?_⟩
      · intro c hc
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
        exact paddedDigit_lt _ _ _
      · intro j hj
        split at hj
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hj
          exact time_lt hi ht
        · exact List.mem_range.mp hj
    · have he' : e = (blank p, List.range N) := List.eq_of_mem_replicate he
      subst e
      exact ⟨by change (blank p).length = p; simp [blank], fun c hc => by
        have := List.eq_of_mem_replicate hc
        omega, fun _ hj => List.mem_range.mp hj⟩
  · intro e he e' he' heq j hj
    rcases List.mem_append.mp he' with hr | hr
    · obtain ⟨i, ts, o, hi, ho, rfl⟩ := mem_readRows.mp hr
      split
      next hc =>
        have hh : e.1 = fragment p i o := heq
        rcases List.mem_append.mp he with he | he
        · obtain ⟨i', ts', o', hi', ho', rfl⟩ := mem_readRows.mp he
          rw [hc] at hh
          have il := (List.getElem?_eq_some_iff.mp hi).1
          have il' := (List.getElem?_eq_some_iff.mp hi').1
          obtain ⟨rfl, rfl⟩ := fragment_head_inj
            (by change i + 2 < J.length + 2; omega)
            (by change i' + 2 < J.length + 2; omega) hh.symm
          have : ts' = ts := Option.some.inj (hi'.symm.trans hi)
          simpa [p, this] using hj
        · have hb : e = (blank p, List.range N) := List.eq_of_mem_replicate he
          rw [hb] at hh
          exact False.elim (fragment_ne_blank hp ho hh.symm)
      next hc =>
        have := (show ∀ e ∈ (scheduledInstance J H).2, ∀ j ∈ e.2, j < N from by
          intro a ha k hk
          rcases List.mem_append.mp ha with ha | ha
          · obtain ⟨l, us, v, hl, _, rfl⟩ := mem_readRows.mp ha
            split at hk
            · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
              exact time_lt hl ht
            · exact List.mem_range.mp hk
          · have ha' : a = (blank p, List.range N) := List.eq_of_mem_replicate ha
            subst a
            exact List.mem_range.mp hk) e he j hj
        exact List.mem_range.mpr this
    · have hr' : e' = (blank p, List.range N) := List.eq_of_mem_replicate hr
      subst e'
      apply List.mem_range.mpr
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i, ts, o, _, ho, rfl⟩ := mem_readRows.mp he
        exact False.elim (fragment_ne_blank hp ho heq)
      · have he' : e = (blank p, List.range N) := List.eq_of_mem_replicate he
        subst e
        exact List.mem_range.mp hj

private def HasSchedule (J : (List (List ℕ))) : Prop :=
  ∃ t : ℕ → ℕ, (∀ i times, J[i]? = some times → t i ∈ times) ∧
    ∀ i j, i < J.length → j < J.length → i ≠ j → t i + 2 ≤ t j ∨ t j + 2 ≤ t i

private theorem window_get {s : (List ℕ)} {p j k : ℕ} (hj : j + p ≤ s.length) (hk : k < p) :
    ((s.drop j).take p)[k]'(by simp [List.length_take, List.length_drop]; omega) =
      s[j + k]'(by omega) := by
  simp

private theorem window_mem {s : (List ℕ)} {p j : ℕ} (hj : j < s.length + 1 - p) :
    (s.drop j).take p ∈ kmers p s :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

private theorem no_reversed_endpoints {J : (List (List ℕ))} {H : ℕ} {w : (List ℕ)}
    (hw : w ∈ (scheduledInstance J H).2.map Prod.fst)
    {a b : ℕ} (ha : a < w.length) (hb : b < w.length) (hab : a < b) :
    ¬ (w[a] = 3 ∧ w[b] = 2) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  have hp : 2 ≤ width J := by dsimp [width]; omega
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, ts, o, hi, ho, rfl⟩ := mem_readRows.mp he
    intro ⟨h3, h2⟩
    have h₁ := (paddedDigit_three hp).mp
      ((fragment_get _ _ _ _ (by simpa [fragment_length] using ha)).symm.trans h3)
    have h₂ := (paddedDigit_two hp).mp
      ((fragment_get _ _ _ _ (by simpa [fragment_length] using hb)).symm.trans h2)
    omega
  · have he' : e = (blank (width J), List.range (windowCount J H)) :=
      List.eq_of_mem_replicate he
    subst e
    simp [blank]

private theorem schedule_of_feasible {J : (List (List ℕ))} {H : ℕ}
    (hf : PositionalSequencingByHybridizationFeasible (scheduledInstance J H)) :
    HasSchedule J := by
  classical
  let p := width J
  have hp : 2 ≤ p := by dsimp [p, width]; omega
  obtain ⟨s, -, hs, hpos⟩ := hf
  have place (i : Fin J.length) :
      ∃ u ∈ J[i], p * u < s.length + 1 - p ∧
        (s.drop (p * u)).take p = fragment p i (p - 1) := by
    let e : Entry := (fragment p i (p - 1), J[i].map (p * ·))
    have he : e ∈ (scheduledInstance J H).2 := by
      apply List.mem_append_left
      apply mem_readRows.mpr
      exact ⟨i, J[i], p - 1, List.getElem?_eq_getElem i.isLt,
        by unfold span; omega, by simp [e, p]⟩
    obtain ⟨j, hj, hwin⟩ := List.mem_map.mp
      (hs.mem_iff.mpr (List.mem_map_of_mem (f := Prod.fst) he))
    have hj' := List.mem_range.mp hj
    have hm := hpos j hj' e he hwin.symm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact ⟨u, hu, hj', hwin⟩
  choose T hT hBound hWin using place
  refine ⟨fun i => if hi : i < J.length then T ⟨i, hi⟩ else 0, ?_, ?_⟩
  · intro i times hi
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    simpa [hi'] using hT ⟨i, hi'⟩
  · intro i j hi hj hij
    simp only [hi, hj, dite_true]
    let u := T ⟨i, hi⟩
    let v := T ⟨j, hj⟩
    change u + 2 ≤ v ∨ v + 2 ≤ u
    have hu : p * u + p ≤ s.length := by
      have h := hBound ⟨i, hi⟩
      change p * u < s.length + 1 - p at h
      omega
    have hv : p * v + p ≤ s.length := by
      have h := hBound ⟨j, hj⟩
      change p * v < s.length + 1 - p at h
      omega
    have hwu : (s.drop (p * u)).take p = fragment p i (p - 1) := hWin ⟨i, hi⟩
    have hwv : (s.drop (p * v)).take p = fragment p j (p - 1) := hWin ⟨j, hj⟩
    have step {a b i j : ℕ}
        (ha : p * a + p ≤ s.length) (hb : p * b + p ≤ s.length)
        (hwa : (s.drop (p * a)).take p = fragment p i (p - 1))
        (hwb : (s.drop (p * b)).take p = fragment p j (p - 1))
        (hab : a < b) : a + 2 ≤ b := by
      by_contra hn
      have he : b = a + 1 := by omega
      have hstart : p * b = p * a + p := by rw [he, Nat.mul_succ]
      let k := p * a + p - 1
      have hk : k + p ≤ s.length := by dsimp [k]; omega
      have h₁ := List.getElem_of_eq hwa (i := p - 1) (by simp; omega)
      have h₂ := List.getElem_of_eq hwb (i := 0) (by simp; omega)
      rw [window_get ha (by omega), fragment_get _ _ _ _ (by omega)] at h₁
      rw [window_get hb (by omega), fragment_get _ _ _ _ (by omega)] at h₂
      have h₃ : paddedDigit p i (p - 1 + (p - 1)) = 3 :=
        (paddedDigit_three hp).mpr (by omega)
      have h₄ : paddedDigit p j (p - 1) = 2 := (paddedDigit_two hp).mpr (by omega)
      have hm := hs.mem_iff.mp (window_mem (s := s) (p := p) (j := k) (by omega))
      apply no_reversed_endpoints hm (a := 0) (b := 1)
        (by simp; omega) (by simp; omega) (by decide)
      rw [window_get hk (by omega), window_get hk (by omega)]
      constructor
      · simpa [k, show p * a + (p - 1) = p * a + p - 1 by omega, h₃] using h₁
      · simpa [show k + 1 = p * b + 0 by dsimp [k]; omega, h₄] using h₂
    rcases lt_trichotomy u v with huv | huv | huv
    · exact Or.inl (step hu hv hwu hwv huv)
    · have he : fragment p i (p - 1) = fragment p j (p - 1) := by
        rw [huv] at hwu
        exact hwu.symm.trans hwv
      exact False.elim (hij (fragment_head_inj
        (by change i + 2 < J.length + 2; omega)
        (by change j + 2 < J.length + 2; omega) he).2)
    · exact Or.inr (step hv hu hwv hwu huv)

private theorem readRows_words (J : (List (List ℕ))) (H : ℕ) :
    (readRows J H).map Prod.fst = (List.range J.length).flatMap
      (fun i => (List.range (span (width J))).map (fragment (width J) i)) := by
  simp only [readRows, List.map_flatMap, List.map_map]
  have h : J.zipIdx.map Prod.snd = List.range J.length := by
    simp [List.zipIdx_map_snd, List.range_eq_range']
  rw [← h, List.flatMap_map]
  rfl

private theorem feasible_of_schedule {J : (List (List ℕ))} {H : ℕ} (hv : ValidTimes J H)
    (hf : HasSchedule J) :
    PositionalSequencingByHybridizationFeasible (scheduledInstance J H) := by
  classical
  obtain ⟨t, ht, hsep⟩ := hf
  let p := width J
  let N := windowCount J H
  let start (i : ℕ) := p * t i - (p - 1)
  have hp : 2 ≤ p := by dsimp [p, width]; omega
  have member {i : ℕ} (hi : i < J.length) : t i ∈ J[i] :=
    ht i J[i] (List.getElem?_eq_getElem hi)
  have bounds {i : ℕ} (hi : i < J.length) : 0 < t i ∧ t i < H :=
    hv _ (List.getElem_mem hi) _ (member hi)
  have start_eq {i : ℕ} (hi : i < J.length) : start i + (p - 1) = p * t i := by
    have hm := Nat.mul_le_mul_left p (bounds hi).1
    dsimp [start]
    omega
  have before {i j : ℕ} (hi : i < J.length) (hj : j < J.length)
      (hij : t i + 2 ≤ t j) : start i + span p ≤ start j := by
    have hm := Nat.mul_le_mul_left p hij
    rw [Nat.mul_add, Nat.mul_two] at hm
    have h₁ := start_eq hi
    have h₂ := start_eq hj
    unfold span
    omega
  have sep {i j : ℕ} (hi : i < J.length) (hj : j < J.length) (hij : i ≠ j) :
      start i + span p ≤ start j ∨ start j + span p ≤ start i :=
    (hsep i j hi hj hij).imp (before hi hj) (before hj hi)
  have finish {i : ℕ} (hi : i < J.length) : start i + span p ≤ N := by
    have hm := Nat.mul_le_mul_left p (show t i + 1 ≤ H + 1 by have := (bounds hi).2; omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    have h := start_eq hi
    have hN : p * (H + 1) ≤ N := Nat.le_add_left _ _
    unfold span
    omega
  let covers (i j : ℕ) := i < J.length ∧ start i ≤ j ∧ j < start i + span p
  let body (i k : ℕ) := i < J.length ∧ start i + (p - 1) ≤ k ∧ k < start i + span p
  let paint (k : ℕ) := if h : ∃ i, body i k then
    paddedDigit p (Classical.choose h) (k - start (Classical.choose h)) else 0
  let s : (List ℕ) := List.ofFn fun k : Fin (N + p - 1) => paint k
  have hslen : s.length = N + p - 1 := List.length_ofFn
  have read (j : ℕ) (hj : j < N) (w : (List ℕ)) (hw : w.length = p)
      (h : ∀ k (hk : k < p), paint (j + k) = w[k]'(by omega)) :
      (s.drop j).take p = w := by
    have hj' : j + p ≤ s.length := by omega
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]
      omega
    · intro k hk hk'
      rw [window_get hj' (by omega)]
      simpa only [s, List.getElem_ofFn] using h k (by omega)
  have paint_none {j k : ℕ} (hk : k < p) (h : ¬ ∃ i, covers i j) :
      paint (j + k) = 0 := by
    apply dite_eq_right
    rintro ⟨i, hi, hl, hr⟩
    apply h
    exact ⟨i, hi, by omega, by omega⟩
  have read_blank {j : ℕ} (hj : j < N) (h : ¬ ∃ i, covers i j) :
      (s.drop j).take p = blank p :=
    read j hj _ (by simp [blank]) fun _ hk => by
      simpa only [blank, List.getElem_replicate] using paint_none hk h
  have read_fragment {i o : ℕ} (hi : i < J.length) (ho : o < span p) :
      (s.drop (start i + o)).take p = fragment p i o := by
    apply read _ (by have := finish hi; omega) _ (fragment_length _ _ _)
    intro k hk
    rw [fragment_get _ _ _ _ hk]
    let z := start i + o + k
    have hz : z - start i = o + k := by dsimp [z]; omega
    have unique {j : ℕ} (hj : body j z) : j = i := by
      by_contra hn
      rcases sep hi hj.1 (Ne.symm hn) with hl | hr
      · have := hj.2.1
        dsimp [z] at this
        omega
      · have := hj.2.2
        dsimp [z] at this
        omega
    change paint z = _
    by_cases hb : ∃ j, body j z
    · have he := unique (Classical.choose_spec hb)
      simp only [paint, dite_eq_left hb, he, hz]
    · have he : ¬ (p - 1 ≤ o + k ∧ o + k < span p) := by
        rintro ⟨h₁, h₂⟩
        exact hb ⟨i, hi, by dsimp [z]; omega, by dsimp [z]; omega⟩
      simp only [paint, dite_eq_right hb, paddedDigit, ite_eq_right he]
  let points (i : ℕ) := (List.range (span p)).map (start i + ·)
  let hits := (List.range J.length).flatMap points
  let misses := (List.range N).filter (fun j => decide (j ∉ hits))
  have mem_points {i j : ℕ} : j ∈ points i ↔ start i ≤ j ∧ j < start i + span p := by
    simp only [points, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨o, ho, rfl⟩
      omega
    · intro h
      exact ⟨j - start i, by omega, by omega⟩
  have mem_hits {j : ℕ} : j ∈ hits ↔ ∃ i, covers i j := by
    simp only [hits, List.mem_flatMap, List.mem_range, mem_points, covers]
  have hits_lt {j : ℕ} (hj : j ∈ hits) : j < N := by
    obtain ⟨i, hi, _, hj⟩ := mem_hits.mp hj
    have := finish hi
    omega
  have hits_nodup : hits.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => List.Nodup.map (by
      intro a b h
      change start i + a = start i + b at h
      omega) List.nodup_range, ?_⟩
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro i j hi hj hij a ha hb
    have hs := sep (List.mem_range.mp hi) (List.mem_range.mp hj) (Nat.ne_of_lt hij)
    have h₁ := mem_points.mp ha
    have h₂ := mem_points.mp hb
    omega
  have partition : (List.range N).Perm (hits ++ misses) := by
    refine (List.perm_ext_iff_of_nodup List.nodup_range
      (List.nodup_append.mpr ⟨hits_nodup, List.nodup_range.filter _, ?_⟩)).mpr ?_
    · intro a ha b hb he
      subst b
      exact (of_decide_eq_true (List.mem_filter.mp hb).2) ha
    · intro j
      simp only [List.mem_range, List.mem_append, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun hj => (em (j ∈ hits)).imp_right (fun h => ⟨hj, h⟩),
        fun h => h.elim hits_lt And.left⟩
  have hits_len : hits.length = J.length * span p := by
    rw [List.length_flatMap]
    simp [points, List.map_const', List.sum_replicate]
  have misses_len : misses.length = p * (H + 1) := by
    have h := partition.length_eq
    simp only [List.length_range, List.length_append, hits_len] at h
    change J.length * span p + p * (H + 1) = _ at h
    omega
  have num : s.length + 1 - p = N := by omega
  let win (j : ℕ) := (s.drop j).take p
  have hit_words : hits.map win = (readRows J H).map Prod.fst := by
    rw [readRows_words]
    simp only [hits, List.map_flatMap, points, List.map_map]
    apply List.flatMap_congr
    intro i hi
    apply List.map_congr_left
    intro o ho
    exact read_fragment (List.mem_range.mp hi) (List.mem_range.mp ho)
  have miss_words : misses.map win = List.replicate (p * (H + 1)) (blank p) := by
    calc
      misses.map win = misses.map (fun _ => blank p) := by
        apply List.map_congr_left
        intro j hj
        obtain ⟨hj', hno⟩ := List.mem_filter.mp hj
        exact read_blank (List.mem_range.mp hj') (fun h => (of_decide_eq_true hno) (mem_hits.mpr h))
      _ = _ := by simp [List.map_const', misses_len]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
    dsimp [paint]
    split
    · exact paddedDigit_lt _ _ _
    · decide
  · change (kmers p s).Perm _
    rw [kmers, num]
    have h := partition.map win
    rw [List.map_append, hit_words, miss_words] at h
    simpa [scheduledInstance, p] using h
  · intro j hj e he hw
    change j < s.length + 1 - p at hj
    rw [num] at hj
    rcases List.mem_append.mp he with hr | hr
    · obtain ⟨i, times, o, hi, ho, rfl⟩ := mem_readRows.mp hr
      split
      next hc =>
        change fragment p i o = win j at hw
        change o = p - 1 at hc
        have hcentral : fragment p i (p - 1) = win j := hc ▸ hw
        by_cases hhit : j ∈ hits
        · obtain ⟨k, hk, hlow, hhigh⟩ := mem_hits.mp hhit
          let u := j - start k
          have heq : start k + u = j := by dsimp [u]; omega
          have hread := read_fragment hk (o := u) (by dsimp [u]; omega)
          rw [heq] at hread
          have il := (List.getElem?_eq_some_iff.mp hi).1
          obtain ⟨hu, rfl⟩ := fragment_head_inj
            (by change i + 2 < J.length + 2; omega)
            (by change k + 2 < J.length + 2; omega) (hcentral.trans hread)
          have e : j = p * t i := by rw [← start_eq il, ← hu, heq]
          rw [e]
          have hm : t i ∈ times := ht i times hi
          exact List.mem_map_of_mem (f := (p * ·)) hm
        · have hb := read_blank hj (fun h => hhit (mem_hits.mpr h))
          exact False.elim (fragment_ne_blank hp (by unfold span; omega) (hcentral.trans hb))
      next _ => exact List.mem_range.mpr hj
    · have he' : e = (blank p, List.range N) := List.eq_of_mem_replicate hr
      subst e
      exact List.mem_range.mpr hj

end SeparatedPositions

section BoundedOccurrences

open Cslib.Logic.LegacyPL

private abbrev Formula := BoundedOccurrenceThreeSat.BoundedOccurrenceThreeSatInstance

private def site (u : ℕ) (s : Bool) (k : ℕ) : ℕ :=
  10 * u + (if s then 5 else 0) + k

private def nextClone (u : ℕ) : ℕ := 4 * (u / 4) + (u + 1) % 4

private theorem nextClone_lt {u n : ℕ} (h : u < 4 * n) : nextClone u < 4 * n := by
  unfold nextClone
  omega

private theorem nextClone_injective : Function.Injective nextClone := by
  intro u v h
  unfold nextClone at h
  omega

private theorem site_separated {u v k l : ℕ} {b c : Bool}
    (hk : 1 ≤ k ∧ k ≤ 3) (hl : 1 ≤ l ∧ l ≤ 3)
    (h : u ≠ v ∨ b ≠ c ∨ k + 2 ≤ l ∨ l + 2 ≤ k) :
    site u b k + 2 ≤ site v c l ∨ site v c l + 2 ≤ site u b k := by
  cases b <;> cases c <;> simp [site] at h ⊢ <;> omega

private theorem site_conflict (u : ℕ) (b : Bool) {k : ℕ} (hk : k = 1 ∨ k = 3) :
    ¬ (site u b 2 + 2 ≤ site u b k ∨ site u b k + 2 ≤ site u b 2) := by
  unfold site
  omega

private def blocker (u : ℕ) : List ℕ := [site u false 2, site u true 2]

private def implication (u : ℕ) : List ℕ := [site u false 1, site (nextClone u) true 1]

private def leader (f : CNF) (v : ℕ) : ℕ :=
  (f.flatten.map Prod.fst).idxOf v

private def clone (f : CNF) (j v : ℕ) : ℕ :=
  4 * leader f v + (f.flatten.take j).countP (fun l => decide (l.1 = v))

private def clauseSites (f : CNF) (q : CNFClause × ℕ) : List ℕ :=
  q.1.zipIdx.map fun (l, k) => site (clone f (3 * q.2 + k) l.1) l.2 3

private def clauseJobs (f : CNF) : (List (List ℕ)) :=
  let is := List.range (4 * f.flatten.length)
  (is.map blocker ++ is.map implication) ++ f.zipIdx.map (clauseSites f)

private def scheduleLimit (J : (List (List ℕ))) : ℕ := 10 * J.length + 1

private theorem clause_flat_index {f : CNF} (h : ∀ c ∈ f, c.length = 3)
    {j k : ℕ} {c : CNFClause} {l : ℕ × Bool}
    (hc : f[j]? = some c) (hl : c[k]? = some l) :
    f.flatten[3 * j + k]? = some l := by
  induction f generalizing j with
  | nil => simp at hc
  | cons d f ih =>
    have hd := h d (by simp)
    cases j with
    | zero =>
      have hdc : d = c := by simpa using hc
      subst c
      have hk := (List.getElem?_eq_some_iff.mp hl).1
      simpa [List.getElem?_append_left hk]
    | succ j =>
      have hc' : f[j]? = some c := by simpa using hc
      have he := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) hc'
      have hge : d.length ≤ 3 * (j + 1) + k := by omega
      rw [List.flatten_cons, List.getElem?_append_right hge]
      rwa [show 3 * (j + 1) + k - d.length = 3 * j + k by omega]

private theorem clone_bounds {a : Formula} (hw : BoundedOccurrenceThreeSat.WellFormed a)
    {j : ℕ} {c : CNFClause} {k : ℕ} {l : ℕ × Bool}
    (hc : a.2[j]? = some c) (hl : c[k]? = some l) :
    let u := clone a.2 (3 * j + k) l.1
    u / 4 = leader a.2 l.1 ∧ u < 4 * a.2.flatten.length := by
  have hm : l ∈ a.2.flatten := List.mem_flatten.mpr
    ⟨c, List.mem_of_getElem? hc, List.mem_of_getElem? hl⟩
  have hvar : l.1 < a.1 := (hw.1 c (List.mem_of_getElem? hc)).2 l (List.mem_of_getElem? hl)
  have hd : leader a.2 l.1 < a.2.flatten.length := by
    unfold leader
    rw [← List.length_map (f := Prod.fst)]
    exact List.idxOf_lt_length_iff.mpr (List.mem_map_of_mem hm)
  let xs := a.2.flatten
  let n := 3 * j + k
  let P (r : ℕ × Bool) := decide (r.1 = l.1)
  have hfull := hw.2 l.1 hvar
  have hn : xs[n]? = some l :=
    clause_flat_index (fun c hc => (hw.1 c hc).1) hc hl
  obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hn
  have htake : (xs.take (n + 1)).countP P = (xs.take n).countP P + 1 := by
    rw [List.take_succ_eq_append_getElem hb, List.countP_append, he]
    simp [P]
  have hle : (xs.take (n + 1)).countP P ≤ xs.countP P :=
    (List.take_sublist _ _).countP_le
  have hr : (xs.take n).countP P < 4 := by
    have hfull' : xs.countP P ≤ 4 := by
      rwa [List.countP_eq_length_filter, show P = (fun r => r.1 == l.1) from
        funext (fun _ => Bool.eq_iff_iff.mpr (by simp [P]))]
    omega
  change (4 * leader a.2 l.1 + (xs.take n).countP P) / 4 = leader a.2 l.1 ∧
    4 * leader a.2 l.1 + (xs.take n).countP P < 4 * xs.length
  change leader a.2 l.1 < xs.length at hd
  omega

private theorem different_clones {a : Formula} (hw : BoundedOccurrenceThreeSat.WellFormed a)
    {j j' k k' : ℕ} {c c' : CNFClause} {l l' : ℕ × Bool}
    (hj : a.2[j]? = some c) (hj' : a.2[j']? = some c')
    (hk : c[k]? = some l) (hk' : c'[k']? = some l') (hjj : j ≠ j') :
    clone a.2 (3 * j + k) l.1 ≠ clone a.2 (3 * j' + k') l'.1 := by
  intro he
  have h₁ := clone_bounds hw hj hk
  have h₂ := clone_bounds hw hj' hk'
  dsimp only at h₁ h₂
  have hd : leader a.2 l.1 = leader a.2 l'.1 :=
    h₁.1.symm.trans ((congrArg (· / 4) he).trans h₂.1)
  have hm : l ∈ a.2.flatten := List.mem_flatten.mpr
    ⟨c, List.mem_of_getElem? hj, List.mem_of_getElem? hk⟩
  have hm' : l' ∈ a.2.flatten := List.mem_flatten.mpr
    ⟨c', List.mem_of_getElem? hj', List.mem_of_getElem? hk'⟩
  have hv : l.1 = l'.1 := by
    let vs := a.2.flatten.map Prod.fst
    have hmem : l.1 ∈ vs := List.mem_map_of_mem hm
    have hmem' : l'.1 ∈ vs := List.mem_map_of_mem hm'
    have e := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)
    have e' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem')
    change vs.idxOf l.1 = vs.idxOf l'.1 at hd
    have hv := congrArg (fun k => vs[k]?) hd
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hmem),
      List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hmem'), e, e'] at hv
    exact Option.some.inj hv
  let xs := a.2.flatten
  let n := 3 * j + k
  let n' := 3 * j' + k'
  let P (r : ℕ × Bool) := decide (r.1 = l.1)
  have hn : xs[n]? = some l :=
    clause_flat_index (fun c hc => (hw.1 c hc).1) hj hk
  have hn' : xs[n']? = some l' :=
    clause_flat_index (fun c hc => (hw.1 c hc).1) hj' hk'
  have hlen := (hw.1 c (List.mem_of_getElem? hj)).1
  have hlen' := (hw.1 c' (List.mem_of_getElem? hj')).1
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  have hkl' := (List.getElem?_eq_some_iff.mp hk').1
  have hne : n ≠ n' := by dsimp [n, n']; omega
  have inc {m m' : ℕ} {r : ℕ × Bool} (hr : xs[m]? = some r) (hv : r.1 = l.1)
      (hlt : m < m') : (xs.take m).countP P < (xs.take m').countP P := by
    obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hr
    have htake : (xs.take (m + 1)).countP P = (xs.take m).countP P + 1 := by
      rw [List.take_succ_eq_append_getElem hb, List.countP_append, he]
      simp [P, hv]
    have hle : (xs.take (m + 1)).countP P ≤ (xs.take m').countP P :=
      (List.take_prefix_take_left (show m + 1 ≤ m' by omega)).sublist.countP_le
    omega
  change 4 * leader a.2 l.1 + (xs.take n).countP P =
    4 * leader a.2 l'.1 + (xs.take n').countP (fun r => decide (r.1 = l'.1)) at he
  rw [← hv] at he
  change _ = 4 * leader a.2 l.1 + (xs.take n').countP P at he
  rcases lt_or_gt_of_ne hne with hh | hh
  · have := inc hn rfl hh
    omega
  · have := inc hn' hv.symm hh
    omega

private theorem job_indices (f : CNF) :
    let m := 4 * f.flatten.length
    let J := clauseJobs f
    (∀ u < m, J[u]? = some (blocker u)) ∧
    (∀ u < m, J[m + u]? = some (implication u)) ∧
    (∀ j c, f[j]? = some c → J[2 * m + j]? = some (clauseSites f (c, j))) ∧
    J.length = 2 * m + f.length := by
  dsimp only
  generalize hm : 4 * f.flatten.length = m
  let R := List.range m
  have hr : R.length = m := List.length_range
  unfold clauseJobs
  rw [hm]
  change (∀ u < m, ((R.map blocker ++ R.map implication) ++
    f.zipIdx.map (clauseSites f))[u]? = some (blocker u)) ∧ _ ∧ _ ∧ _
  have h₁ : (R.map blocker).length = m := by simp [hr]
  have h₂ : (R.map implication).length = m := by simp [hr]
  have h₁₂ : (R.map blocker ++ R.map implication).length = 2 * m := by
    simp [h₁, h₂, Nat.two_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [List.getElem?_append_left (by rw [h₁₂]; omega),
      List.getElem?_append_left (by rwa [h₁])]
    simp [R, hu]
  · intro u hu
    rw [List.getElem?_append_left (by rw [h₁₂]; omega),
      List.getElem?_append_right (by rw [h₁]; omega), h₁]
    simp [hu]
  · intro j c hj
    rw [List.getElem?_append_right (by rw [h₁₂]; omega), h₁₂]
    simp [List.getElem?_zipIdx, hj]
  · rw [List.length_append, h₁₂]
    simp

private theorem jobs_valid {a : Formula} (hw : BoundedOccurrenceThreeSat.WellFormed a) :
    ValidTimes (clauseJobs a.2) (scheduleLimit (clauseJobs a.2)) := by
  let f := a.2
  let m := 4 * f.flatten.length
  let J := clauseJobs f
  have hlen : m ≤ J.length := by
    have he : J.length = 2 * m + f.length := (job_indices f).2.2.2
    omega
  have hsite {u r : ℕ} (hu : u < m) (hr : 1 ≤ r ∧ r ≤ 3) (b : Bool) :
      0 < site u b r ∧ site u b r < scheduleLimit J := by
    cases b <;> simp [scheduleLimit, site] <;> omega
  intro ts hts t ht
  simp only [clauseJobs, List.mem_append, List.mem_map, List.mem_range] at hts
  rcases hts with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨⟨c, j⟩, hj, rfl⟩
  · simp only [blocker, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact hsite hu (by decide) _
  · simp only [implication, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact hsite hu (by decide) _
    · exact hsite (nextClone_lt hu) (by decide) _
  · obtain ⟨⟨l, k⟩, hk, rfl⟩ := List.mem_map.mp ht
    exact hsite (clone_bounds hw (List.mk_mem_zipIdx_iff_getElem?.mp hj)
      (List.mk_mem_zipIdx_iff_getElem?.mp hk)).2 (by decide) _

private theorem boolCycle {a b c d : Bool} (hab : a = true → b = true)
    (hbc : b = true → c = true) (hcd : c = true → d = true) (hda : d = true → a = true) :
    b = a ∧ c = a ∧ d = a := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem sat_of_schedule {a : Formula} (hw : BoundedOccurrenceThreeSat.WellFormed a)
    (hs : HasSchedule (clauseJobs a.2)) :
    BoundedOccurrenceThreeSat.BoundedOccurrenceThreeSatFeasible a := by
  obtain ⟨t, ht, hsep⟩ := hs
  let f := a.2
  let m := 4 * f.flatten.length
  let J := clauseJobs f
  obtain ⟨hblock, himpl, hclause, hlen⟩ := job_indices f
  change J.length = 2 * m + f.length at hlen
  let b (u : ℕ) := decide (t u = site u false 2)
  have hblock' {u : ℕ} (hu : u < m) : t u = site u (!(b u)) 2 := by
    have h := ht u (blocker u) (hblock u hu)
    simp only [blocker, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · simp [b, h]
    · have he : site u true 2 ≠ site u false 2 := by simp [site]
      simp [b, h, he]
  have allowed {i u k : ℕ} {sg : Bool} (hi : i < J.length) (hu : u < m) (hne : i ≠ u)
      (hk : k = 1 ∨ k = 3) (he : t i = site u sg k) : b u = sg := by
    have hu' : u < J.length := by omega
    have h := hsep u i hu' hi hne.symm
    rw [hblock' hu, he] at h
    have hn : (!(b u)) ≠ sg := by
      intro heq
      rw [heq] at h
      exact site_conflict u sg hk h
    cases hb : b u <;> cases sg <;> simp_all
  have link (u : ℕ) (hu : u < m) : b u = true → b (nextClone u) = true := by
    intro hb
    have h := ht (m + u) (implication u) (himpl u hu)
    have hi : m + u < J.length := by omega
    simp only [implication, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · have hl := allowed hi hu (by omega) (Or.inl rfl) h
      simp [hb] at hl
    · exact allowed hi (nextClone_lt hu) (by have := nextClone_lt hu; omega) (Or.inl rfl) h
  have clones_eq {u : ℕ} (hu : u < m) : b u = b (4 * (u / 4)) := by
    let z := 4 * (u / 4)
    have z0 : z < m := by dsimp [z, m] at *; omega
    have z1 : z + 1 < m := by dsimp [z, m] at *; omega
    have z2 : z + 2 < m := by dsimp [z, m] at *; omega
    have z3 : z + 3 < m := by dsimp [z, m] at *; omega
    have h0 := link z z0
    have h1 := link (z + 1) z1
    have h2 := link (z + 2) z2
    have h3 := link (z + 3) z3
    have e0 : nextClone z = z + 1 := by dsimp [nextClone, z]; omega
    have e1 : nextClone (z + 1) = z + 2 := by dsimp [nextClone, z]; omega
    have e2 : nextClone (z + 2) = z + 3 := by dsimp [nextClone, z]; omega
    have e3 : nextClone (z + 3) = z := by dsimp [nextClone, z]; omega
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    have he : u = z ∨ u = z + 1 ∨ u = z + 2 ∨ u = z + 3 := by dsimp [z]; omega
    change b u = b z
    obtain ⟨e1, e2, e3⟩ := boolCycle h0 h1 h2 h3
    rcases he with he | he | he | he
    · rw [he]
    · rw [he, e1]
    · rw [he, e2]
    · rw [he, e3]
  let val (v : ℕ) := b (4 * leader f v)
  let ass := (List.range a.1).map val
  refine ⟨ass, by simp [ass], ?_⟩
  intro c hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
  have hji : j < f.length := (List.getElem?_eq_some_iff.mp hj).1
  have h := ht (2 * m + j) (clauseSites f (c, j)) (hclause j c hj)
  obtain ⟨⟨l, k⟩, hk, he⟩ := List.mem_map.mp h
  have hk' := List.mk_mem_zipIdx_iff_getElem?.mp hk
  let u := clone f (3 * j + k) l.1
  have hu : u < m := (clone_bounds hw hj hk').2
  have hi : 2 * m + j < J.length := by omega
  have he' : t (2 * m + j) = site u l.2 3 := he.symm
  have hb := allowed hi hu (by omega) (Or.inr rfl) he'
  have hq := (clone_bounds hw hj hk').1
  have hl := List.mem_of_getElem? hk'
  have hv := (hw.1 c hc).2 l hl
  refine ⟨l, hl, ?_⟩
  change ass.getD l.1 false = l.2
  have hv' : l.1 < ass.length := by simpa [ass] using hv
  rw [List.getD_eq_getElem _ _ hv']
  simp only [ass, List.getElem_map, List.getElem_range, val]
  exact ((clones_eq hu).trans (congrArg (fun v => b (4 * v)) hq)).symm.trans hb

private theorem schedule_of_sat {a : Formula} (hw : BoundedOccurrenceThreeSat.WellFormed a)
    (hs : BoundedOccurrenceThreeSat.BoundedOccurrenceThreeSatFeasible a) :
    HasSchedule (clauseJobs a.2) := by
  classical
  obtain ⟨as, -, hsat⟩ := hs
  let f := a.2
  let m := 4 * f.flatten.length
  let J := clauseJobs f
  obtain ⟨hblock, himpl, hclause, hlen⟩ := job_indices f
  change J.length = 2 * m + f.length at hlen
  let B (u : ℕ) := as.getD ((f.flatten.map Prod.fst).getD (u / 4) 0) false
  have nextB (u : ℕ) : B (nextClone u) = B u := by
    have h : nextClone u / 4 = u / 4 := by unfold nextClone; omega
    simp [B, h]
  have picks (j : Fin f.length) :
      ∃ (l : ℕ × Bool) (k : ℕ), f[j][k]? = some l ∧ as.getD l.1 false = l.2 := by
    obtain ⟨l, hl, he⟩ := hsat f[j] (List.getElem_mem j.isLt)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
    exact ⟨l, k, hk, he⟩
  choose L K hK hsign using picks
  let C (j : Fin f.length) := clone f (3 * j.val + K j) (L j).1
  have hcB (j : Fin f.length) : B (C j) = (L j).2 := by
    have he := (clone_bounds hw (List.getElem?_eq_getElem j.isLt) (hK j)).1
    have hm : L j ∈ f.flatten := List.mem_flatten.mpr
      ⟨f[j], List.getElem_mem j.isLt, List.mem_of_getElem? (hK j)⟩
    let vs := f.flatten.map Prod.fst
    have hm' : (L j).1 ∈ vs := List.mem_map_of_mem hm
    have hlt := List.idxOf_lt_length_iff.mpr hm'
    have hp : C j / 4 = vs.idxOf (L j).1 := he
    change as.getD (vs.getD (C j / 4) 0) false = _
    rw [hp, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
    exact hsign j
  have cinj : Function.Injective C := by
    intro j k he
    apply Fin.ext
    by_contra hne
    exact different_clones hw (List.getElem?_eq_getElem j.isLt)
      (List.getElem?_eq_getElem k.isLt) (hK j) (hK k) hne he
  let slot (i : ℕ) : ℕ × Bool × ℕ :=
    if i < m then (i, !(B i), 2)
    else if i < 2 * m then
      let q := i - m
      if B q then (nextClone q, true, 1) else (q, false, 1)
    else if hj : i - 2 * m < f.length then
      let j : Fin f.length := ⟨i - 2 * m, hj⟩
      (C j, (L j).2, 3)
    else (0, false, 1)
  let t (i : ℕ) := site (slot i).1 (slot i).2.1 (slot i).2.2
  have block_slot {i : ℕ} (hi : i < m) : slot i = (i, !(B i), 2) := by
    simp [slot, hi]
  have impl_slot {i : ℕ} (hi : m ≤ i) (hj : i < 2 * m) :
      slot i = if B (i - m) then (nextClone (i - m), true, 1) else (i - m, false, 1) := by
    simp [slot, Nat.not_lt.mpr hi, hj]
  have clause_slot {i : ℕ} (hi : 2 * m ≤ i) (hj : i < J.length) :
      slot i = (C ⟨i - 2 * m, by omega⟩, (L ⟨i - 2 * m, by omega⟩).2, 3) := by
    have h : i - 2 * m < f.length := by omega
    simp [slot, Nat.not_lt.mpr (show m ≤ i by omega), Nat.not_lt.mpr hi, h]
  refine ⟨t, ?_, ?_⟩
  · intro i ts hi
    have hil : i < J.length := (List.getElem?_eq_some_iff.mp hi).1
    change site (slot i).1 (slot i).2.1 (slot i).2.2 ∈ ts
    by_cases hb : i < m
    · have he := Option.some.inj (hi.symm.trans (hblock i hb))
      rw [he, block_slot hb]
      cases B i <;> simp [blocker]
    · by_cases hm : i < 2 * m
      · have hq : i - m < m := by omega
        have he := himpl (i - m) hq
        rw [show m + (i - m) = i by omega] at he
        rw [Option.some.inj (hi.symm.trans he), impl_slot (by omega) hm]
        cases B (i - m) <;> simp [implication]
      · let j : Fin f.length := ⟨i - 2 * m, by omega⟩
        have he := hclause j f[j] (List.getElem?_eq_getElem j.isLt)
        have hidx : 2 * m + j.val = i := by dsimp [j]; omega
        rw [hidx] at he
        rw [Option.some.inj (hi.symm.trans he), clause_slot (by omega) hil]
        exact List.mem_map.mpr ⟨(L j, K j), List.mk_mem_zipIdx_iff_getElem?.mpr (hK j), rfl⟩
  · have sz {i : ℕ} (hi : i < J.length) : 1 ≤ (slot i).2.2 ∧ (slot i).2.2 ≤ 3 := by
      by_cases hb : i < m
      · rw [block_slot hb]
        change 1 ≤ 2 ∧ 2 ≤ (3 : ℕ)
        decide
      · by_cases hm : i < 2 * m
        · rw [impl_slot (by omega) hm]
          split <;> change 1 ≤ 1 ∧ 1 ≤ (3 : ℕ) <;> decide
        · rw [clause_slot (by omega) hi]
          change 1 ≤ 3 ∧ 3 ≤ (3 : ℕ)
          decide
    have row {i : ℕ} (hi : m ≤ i) (hj : i < J.length) :
        B (slot i).1 = (slot i).2.1 := by
      by_cases hm : i < 2 * m
      · rw [impl_slot hi hm]
        split
        · simpa only [nextB] using ‹B (i - m) = true›
        · simpa only [Bool.not_eq_true] using ‹¬ B (i - m) = true›
      · rw [clause_slot (by omega) hj]
        exact hcB _
    have same_impl {i j : ℕ} (hi : m ≤ i) (hj : m ≤ j) (hi' : i < 2 * m)
        (hj' : j < 2 * m) (hne : i ≠ j) :
        (slot i).1 ≠ (slot j).1 ∨ (slot i).2.1 ≠ (slot j).2.1 := by
      rw [impl_slot hi hi', impl_slot hj hj']
      cases B (i - m) <;> cases B (j - m)
      · exact Or.inl (by change i - m ≠ j - m; omega)
      · exact Or.inr (by change false ≠ true; decide)
      · exact Or.inr (by change true ≠ false; decide)
      · refine Or.inl fun he => hne ?_
        have h := nextClone_injective he
        omega
    have same_clause {i j : ℕ} (hi : 2 * m ≤ i) (hj : 2 * m ≤ j)
        (hi' : i < J.length) (hj' : j < J.length) (hne : i ≠ j) :
        (slot i).1 ≠ (slot j).1 := by
      rw [clause_slot hi hi', clause_slot hj hj']
      intro he
      have hh := congrArg Fin.val (cinj he)
      exact hne (by change i - 2 * m = j - 2 * m at hh; omega)
    have ordered {i j : ℕ} (hi : i < J.length) (hj : j < J.length) (hij : i < j) :
        t i + 2 ≤ t j ∨ t j + 2 ≤ t i := by
      apply site_separated (sz hi) (sz hj)
      by_cases hb : i < m
      · rw [block_slot hb]
        by_cases hb' : j < m
        · rw [block_slot hb']
          exact Or.inl (Nat.ne_of_lt hij)
        · have hr := row (i := j) (by omega) hj
          by_cases hq : i = (slot j).1
          · refine Or.inr (Or.inl ?_)
            rw [← hr, ← hq]
            change (!(B i)) ≠ B i
            cases B i <;> decide
          · exact Or.inl hq
      · by_cases hm : i < 2 * m
        · by_cases hm' : j < 2 * m
          · exact (same_impl (by omega) (by omega) hm hm' (Nat.ne_of_lt hij)).imp_right Or.inl
          · rw [impl_slot (by omega) hm, clause_slot (by omega) hj]
            split <;> exact Or.inr (Or.inr (Or.inl (by change 1 + 2 ≤ (3 : ℕ); decide)))
        · exact Or.inl (same_clause (by omega) (by omega) hi hj (Nat.ne_of_lt hij))
    intro i j hi hj hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact ordered hi hj h
    · exact (ordered hj hi h).symm

private theorem polyHeadNat : PolyRaw (fun l : List ℕ => l.headD 0) := by
  refine ⟨FrameLoop.firstFrame, polyFirstFrame, ?_⟩
  intro l
  cases l with
  | nil => rfl
  | cons n l => simp [PolyRaw.encode_cons, FrameLoop.firstFrame_delimit]

private theorem polyIndex :
    PolyRaw (fun q : List ℕ × ℕ => q.1.idxOf q.2) := by
  let Q := List ℕ × ℕ
  let R := Q × (ℕ × ℕ)
  have matchVar : PolyRaw (fun q : R => decide (q.2.1 = q.1.2)) :=
    polyNatEq PolyRaw.snd_fst (PolyRaw.fst.comp PolyRaw.snd)
  have ids := PolyRaw.listFlatMapIdx (h := (Prod.fst : Q → List ℕ))
    (f := fun (q : Q) (v, i) => if decide (v = q.2) then [i] else [])
    PolyRaw.fst (PolyRaw.ite matchVar (PolyRaw.singleton PolyRaw.snd_snd) PolyRaw.nil)
  refine ((ids.append (PolyRaw.singleton (PolyRaw.fst.comp PolyRaw.length))).comp
    polyHeadNat).congr ?_
  rintro ⟨l, v⟩
  have spec (ls : List ℕ) (n : ℕ) :
      ((ls.zipIdx n).flatMap (fun (x, i) => if x = v then [i] else []) ++
        [n + ls.length]).headD 0 = n + ls.idxOf v := by
    induction ls generalizing n with
    | nil => simp
    | cons x ls ih =>
      by_cases he : x = v
      · subst x
        simp [List.zipIdx_cons]
      · simpa [List.zipIdx_cons, he, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          ih (n + 1)
  simpa using spec l 0

private theorem polyClone : PolyRaw (fun q : CNF × ℕ × ℕ => clone q.1 q.2.1 q.2.2) := by
  let Q := CNF × ℕ × ℕ
  have flat : PolyRaw (fun q : Q => q.1.flatten) := PolyRaw.fst.comp PolyRaw.flatten
  have vs := PolyRaw.listMap (f := fun (_ : Q) (l : ℕ × Bool) => l.1) flat PolyRaw.snd_fst
  have lead := (vs.pair PolyRaw.snd_snd).comp polyIndex
  have small := (flat.pair ((PolyRaw.const 0).pair PolyRaw.snd_fst)).comp polySlice
  have count := polyCount small (polyNatEq PolyRaw.snd_fst (PolyRaw.fst.comp PolyRaw.snd_snd))
  exact ((PolyRaw.const 4).natMul lead).natAdd count

private theorem polySite : PolyRaw (fun q : ℕ × Bool × ℕ => site q.1 q.2.1 q.2.2) :=
  (((PolyRaw.const 10).natMul PolyRaw.fst).natAdd
    (PolyRaw.ite PolyRaw.snd_fst (.const 5) (.const 0))).natAdd PolyRaw.snd_snd

private theorem polyBlocker : PolyRaw blocker :=
  PolyRaw.cons ((PolyRaw.id.pair (.const (false, 2))).comp polySite)
    (PolyRaw.singleton ((PolyRaw.id.pair (.const (true, 2))).comp polySite))

private theorem polyImplication : PolyRaw implication := by
  have hmod : PolyRaw (fun q : ℕ × ℕ => q.1 % q.2) := BinaryNatArith.natMod_raw
  have hnext : PolyRaw nextClone :=
    ((PolyRaw.const 4).natMul (PolyRaw.id.natDiv (.const 4))).natAdd
      ((PolyRaw.succ.pair (.const 4)).comp hmod)
  exact PolyRaw.cons ((PolyRaw.id.pair (.const (false, 1))).comp polySite)
    (PolyRaw.singleton ((hnext.pair (.const (true, 1))).comp polySite))

private theorem polyClauseSites :
    PolyRaw (fun q : CNF × (CNFClause × ℕ) => clauseSites q.1 q.2) := by
  let Q := CNF × (CNFClause × ℕ)
  let R := Q × ((ℕ × Bool) × ℕ)
  have f : PolyRaw (fun q : R => q.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have j : PolyRaw (fun q : R => q.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have k : PolyRaw (fun q : R => q.2.2) := PolyRaw.snd_snd
  have v : PolyRaw (fun q : R => q.2.1.1) := PolyRaw.snd_fst.comp PolyRaw.fst
  have b : PolyRaw (fun q : R => q.2.1.2) := PolyRaw.snd_fst.comp PolyRaw.snd
  have c := (f.pair ((((PolyRaw.const 3).natMul j).natAdd k).pair v)).comp polyClone
  exact PolyRaw.listMapIdx (h := fun q : Q => q.2.1)
    (f := fun q (l, k) => site (clone q.1 (3 * q.2.2 + k) l.1) l.2 3)
    PolyRaw.snd_fst ((c.pair (b.pair (.const 3))).comp polySite)

private theorem polyClauseJobs : PolyRaw clauseJobs := by
  have ids : PolyRaw (fun f : CNF => List.range (4 * f.flatten.length)) := by
    refine PolyRaw.range ((PolyRaw.const 4).natMul (PolyRaw.flatten.comp PolyRaw.length))
      (4 * X) fun f => ?_
    have encodeFlatten (f : CNF) : (bitEncode f.flatten).length ≤ (bitEncode f).length := by
      induction f with
      | nil => rfl
      | cons c f ih =>
        change (bitEncode (c ++ f.flatten)).length ≤ (bitEncode (c :: f)).length
        rw [PolyRaw.encode_append, PolyRaw.encode_cons]
        simp only [List.length_append, length_delimit]
        omega
    have h : f.flatten.length ≤ (bitEncode f).length :=
      (PolyRaw.length_le_encode_list f.flatten).trans (encodeFlatten f)
    simpa using Nat.mul_le_mul_left 4 h
  exact ((PolyRaw.listMap (f := fun (_ : CNF) u => blocker u) ids
      (PolyRaw.snd.comp polyBlocker)).append
    (PolyRaw.listMap (f := fun (_ : CNF) u => implication u) ids
      (PolyRaw.snd.comp polyImplication))).append
    (PolyRaw.listMapIdx (h := (id : CNF → CNF)) PolyRaw.id polyClauseSites)

private def formulaCheck (a : Formula) : Bool :=
  a.2.all (fun c => decide (c.length = 3) &&
      c.all (fun l => decide (l.1 < a.1))) &&
    a.2.flatten.all fun l =>
      decide ((a.2.flatten.countP fun r => decide (r.1 = l.1)) < 5)

private theorem formulaCheck_iff (a : Formula) :
    formulaCheck a = true ↔ BoundedOccurrenceThreeSat.WellFormed a := by
  simp only [formulaCheck, BoundedOccurrenceThreeSat.WellFormed, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  have cnt (v : ℕ) : (a.2.flatten.countP fun r => decide (r.1 = v)) =
      (a.2.flatten.filter fun r => r.1 == v).length := by
    rw [List.countP_eq_length_filter]
    congr 1
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨h, fun v hv => ?_⟩
    by_cases he : ∃ l ∈ a.2.flatten, l.1 = v
    · obtain ⟨l, hl, rfl⟩ := he
      have hs' := hs l hl
      rw [cnt] at hs'
      omega
    · have hnil : (a.2.flatten.filter fun l => l.1 == v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro l hl
        simpa using fun hv => he ⟨l, hl, hv⟩
      simp [hnil]
  · rintro ⟨h, hs⟩
    refine ⟨h, fun l hl => ?_⟩
    obtain ⟨c, hc, hl⟩ := List.mem_flatten.mp hl
    have hlt := hs l.1 ((h c hc).2 l hl)
    rw [cnt]
    omega

private theorem polyFormulaCheck : PolyRaw formulaCheck := by
  let Q := Formula × CNFClause
  let R := Formula × (ℕ × Bool)
  let S := R × (ℕ × Bool)
  have flats : PolyRaw (fun a : Formula => a.2.flatten) := PolyRaw.snd.comp PolyRaw.flatten
  have lits : PolyRaw (fun q : Q => q.2.all (fun l => decide (l.1 < q.1.1))) :=
    polyAll PolyRaw.snd (polyNatLt PolyRaw.snd_fst
      (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)))
  have eq : PolyRaw (fun q : S => decide (q.2.1 = q.1.2.1)) :=
    polyNatEq PolyRaw.snd_fst (PolyRaw.fst.comp PolyRaw.snd_fst)
  exact polyAnd (polyAll PolyRaw.snd
    (polyAnd (polyNatEq (PolyRaw.snd.comp PolyRaw.length) (.const 3)) lits))
    (polyAll flats (polyNatLt (polyCount (PolyRaw.fst.comp flats) eq) (.const 5)))

end BoundedOccurrences

private theorem polyScheduled :
    PolyRaw (fun J => scheduledInstance J (scheduleLimit J)) := by
  let Jlen : (List (List ℕ)) → ℕ := List.length
  let P : (List (List ℕ)) → ℕ := width
  let S : (List (List ℕ)) → ℕ := fun J => span (P J)
  let F : (List (List ℕ)) → ℕ := fun J => P J * (scheduleLimit J + 1)
  let N : (List (List ℕ)) → ℕ := fun J => windowCount J (scheduleLimit J)
  have len : PolyRaw Jlen := PolyRaw.length
  have p : PolyRaw P := len.natAdd (.const 2)
  have sp : PolyRaw S := ((PolyRaw.const 2).natMul p).natSub (.const 1)
  have fuel : PolyRaw F := p.natMul (((PolyRaw.const 10).natMul len).natAdd (.const 2))
  have all : PolyRaw N := (len.natMul sp).natAdd fuel
  have bounds (J : (List (List ℕ))) : J.length ≤ (bitEncode J).length :=
    PolyRaw.length_le_encode_list J
  have rP : PolyRaw (fun J => List.range (P J)) := by
    refine PolyRaw.range p (X + 2) fun J => ?_
    simpa [P, width] using Nat.add_le_add_right (bounds J) 2
  have rS : PolyRaw (fun J => List.range (S J)) := by
    refine PolyRaw.range sp (2 * (X + 2)) fun J => ?_
    simp only [S, P, width, span, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    have := bounds J
    omega
  have rF : PolyRaw (fun J => List.range (F J)) := by
    refine PolyRaw.range fuel ((X + 2) * (10 * X + 2)) fun J => ?_
    simp only [F, P, width, scheduleLimit, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have h := bounds J
    exact Nat.mul_le_mul (by omega) (by omega)
  have rN : PolyRaw (fun J => List.range (N J)) := by
    refine PolyRaw.range all (X * (2 * (X + 2)) + (X + 2) * (10 * X + 2)) fun J => ?_
    simp only [N, windowCount, span, width, scheduleLimit, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    have h := bounds J
    exact Nat.add_le_add (Nat.mul_le_mul h (by omega)) (Nat.mul_le_mul (by omega) (by omega))
  let Row := ((List (List ℕ)) × (List ℕ × ℕ)) × ℕ
  let Cell := Row × ℕ
  have jp : PolyRaw (fun q : Row => P q.1.1) := PolyRaw.fst.comp (PolyRaw.fst.comp p)
  have jr : PolyRaw (fun q : Row => q.2) := PolyRaw.snd
  have ji : PolyRaw (fun q : Row => q.1.2.2) := PolyRaw.fst.comp PolyRaw.snd_snd
  have pp : PolyRaw (fun q : Cell => P q.1.1.1) := PolyRaw.fst.comp jp
  have t := (PolyRaw.fst.comp jr).natAdd (PolyRaw.snd (α := Row) (β := ℕ))
  have pred := pp.natSub (.const 1)
  have k := t.natSub pred
  have ok := polyAnd (polyImplies (polyNatLt t pred) (.const false))
    (polyNatLt t (PolyRaw.fst.comp (PolyRaw.fst.comp (PolyRaw.fst.comp sp))))
  have val := PolyRaw.ite (polyNatEq k (.const 0)) (.const 2)
    (PolyRaw.ite (polyNatEq (k.comp PolyRaw.succ) pp) (.const 3)
      (PolyRaw.ite (polyNatEq k ((PolyRaw.fst.comp ji).comp PolyRaw.succ)) (.const 1) (.const 0)))
  have word : PolyRaw (fun q : Row => fragment (P q.1.1) q.1.2.2 q.2) :=
    have digitPoly : PolyRaw (fun q : Cell => paddedDigit (P q.1.1.1) q.1.1.2.2
        (q.1.2 + q.2)) :=
      (PolyRaw.ite ok val (.const 0)).congr fun q => by
        simp [paddedDigit, digit, S]
    PolyRaw.listMap (h := fun q : Row => List.range (P q.1.1))
      (f := fun q k => paddedDigit (P q.1.1) q.1.2.2 (q.2 + k))
      (PolyRaw.fst.comp (PolyRaw.fst.comp rP)) digitPoly
  have chosen : PolyRaw (fun q : Row => q.1.2.1.map (P q.1.1 * ·)) :=
    PolyRaw.listMap (f := fun (q : Row) a => P q.1.1 * a)
      (PolyRaw.fst.comp PolyRaw.snd_fst) ((PolyRaw.fst.comp jp).natMul PolyRaw.snd)
  have row : PolyRaw (fun q : Row => (fragment (P q.1.1) q.1.2.2 q.2,
      if q.2 = P q.1.1 - 1 then q.1.2.1.map (P q.1.1 * ·) else List.range (N q.1.1))) :=
    (word.pair (PolyRaw.ite (polyNatEq jr (jp.natSub (.const 1))) chosen
      (PolyRaw.fst.comp (PolyRaw.fst.comp rN)))).congr fun _ => by simp
  have reads : PolyRaw (fun J => readRows J (scheduleLimit J)) :=
    PolyRaw.listFlatMapIdx (h := (id : (List (List ℕ)) → (List (List ℕ)))) PolyRaw.id
      (PolyRaw.listMap (h := fun q : (List (List ℕ)) × (List ℕ × ℕ) => List.range (S q.1))
        (PolyRaw.fst.comp rS) row)
  have zeros : PolyRaw (fun J => blank (P J)) :=
    (PolyRaw.listMap (f := fun (_ : (List (List ℕ))) (_ : ℕ) => 0) rP (.const 0)).congr
      fun J => by simp [blank, List.map_const']
  have blanks : PolyRaw (fun J => List.replicate (F J) (blank (P J), List.range (N J))) :=
    (PolyRaw.listMap (f := fun (J : (List (List ℕ))) (_ : ℕ) => (blank (P J), List.range (N J))) rF
      (PolyRaw.fst.comp (zeros.pair rN))).congr fun J => by simp [List.map_const']
  exact p.pair (reads.append blanks)

private def reduction (a : Formula) : Instance :=
  if formulaCheck a then
    let J := clauseJobs a.2
    scheduledInstance J (scheduleLimit J)
  else (0, [])

private theorem polyReduction : PolyRaw reduction :=
  PolyRaw.ite polyFormulaCheck ((PolyRaw.snd.comp polyClauseJobs).comp polyScheduled)
    (.const (0, []))

private theorem hardReduction : Cslib.CookLevin.PolyManyOneRed
    BoundedOccurrenceThreeSat.boundedOccurrenceThreeSatDec positionalSequencingByHybridizationDec :=
  by
    let f (x : List Bool) := (bitDecode (α := Formula) x).elim (0, []) reduction
    have litC := polyCanonical_prod polyCanonical_nat polyCanonical_bool
    have litD := polyDecodable_prod polyDecodable_nat FrameLoop.polyDecodable_bool
    have hf := PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list litC)))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list litD)))
      polyReduction (0, [])
    refine ⟨fun x => bitEncode (f x), hf.comp polyEncode, fun x => ?_⟩
    cases hx : bitDecode (α := Formula) x with
    | none =>
      simp [BoundedOccurrenceThreeSat.boundedOccurrenceThreeSatDec,
        positionalSequencingByHybridizationDec, f, hx, bitDecode_bitEncode, WellFormed]
    | some a =>
      simp only [BoundedOccurrenceThreeSat.boundedOccurrenceThreeSatDec,
        positionalSequencingByHybridizationDec, f, hx, Option.elim_some, bitDecode_bitEncode]
      apply decide_eq_decide.mpr
      by_cases hw : BoundedOccurrenceThreeSat.WellFormed a
      · have h := (formulaCheck_iff a).mpr hw
        have hv := jobs_valid hw
        simp only [reduction, h, ↓reduceIte, hw, true_and, scheduled_wellFormed hv]
        exact ⟨fun hs => feasible_of_schedule hv (schedule_of_sat hw hs),
          fun hs => sat_of_schedule hw (schedule_of_feasible hs)⟩
      · have h : formulaCheck a = false := Bool.eq_false_iff.mpr fun h =>
          hw ((formulaCheck_iff a).mp h)
        simp [reduction, h, hw, WellFormed]

/-- **POSITIONAL SEQUENCING BY HYBRIDIZATION is NP-complete.** Source: Ben-Dor, Pe'er, Shamir and
Sharan (2001). -/
public theorem positionalSequencingByHybridization_npComplete :
    positionalSequencingByHybridizationDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L positionalSequencingByHybridizationDec
    := by
  refine ⟨membership, fun L hL => ?_⟩
  exact Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.PolyManyOneRed.trans (Cslib.Complexity.Karp.sat3Dec_npHard L hL)
      BoundedOccurrenceThreeSat.sat3Dec_polyManyOneRed_boundedOccurrenceThreeSat)
    hardReduction

end MetaMathlibExt.Complexity.NPComplete.PositionalSequencingByHybridization
