/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ProteinThreadingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Infix

/-!
# NP-completeness of PROTEIN THREADING

A core segment lists the labels of its vertices in order. The vertex at offset `j` of segment `i`
is named by `(i, j)` and receives the character at position `tᵢ + j` of the sequence. Segments,
offsets and sequence positions are numbered from zero. Edges are directed; an edge score uses
the character at the head before the one at the tail. The gaps before, between and after segments
are loop regions, including gaps of length zero.

Scores and the budget are differences of binary natural numbers. Tables use distinct keys, with
zero as the score for a missing key. The decision problem asks for an ordered, nonoverlapping
placement with total score at most the budget. It rejects malformed encodings and ill-formed
instances.

Source:
R. H. Lathrop, "The protein threading problem with sequence amino acid interaction preferences
is NP-complete", Protein Engineering 7 (1994), 1059-1068, doi:10.1093/protein/7.9.1059,
Appendix (PRO-THREAD), equations (1)-(4).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ProteinThreading

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyFromRaw polyEncode polyDecode)
open CardinalitySubsetSum (polyFramedLength)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

/-! ### Reading the input -/

-- Decodability alone does not give a polynomial-time map to the decoded value. We need the
-- latter as well, since equality on table keys must ignore noncanonical binary representations.
private class Readable (A : Type) [BitstringEncoding A] : Prop where
  valid : PolyDecodable A
  reader : ∃ r : Bits → A, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → r s = a

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private noncomputable def readCode (A : Type) [BitstringEncoding A] [Readable A] : Bits → A :=
  (Readable.reader (A := A)).choose

private theorem ptRead (A : Type) [BitstringEncoding A] [Readable A] : IsPolyTime (readCode A) :=
  (Readable.reader (A := A)).choose_spec.1

private theorem read_eq [Readable A] {s : Bits} {a : A} (h : bitDecode s = some a) :
    readCode A s = a := (Readable.reader (A := A)).choose_spec.2 s a h

@[simp] private theorem read_encode [Readable A] (a : A) : readCode A (bitEncode a) = a :=
  read_eq (bitDecode_bitEncode a)

private theorem ptSelf : IsPolyTime (fun a : A => a) := ⟨Turing.idComputableInPolyTime _⟩

private instance readableNat : Readable ℕ where
  valid := polyDecodable_nat
  reader := by
    refine ⟨decodeNat, polyDecode ?_, fun s a h => Option.some.inj h⟩
    simpa only [BinaryNatEncoding.bitEncode_nat,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode] using
      (show IsPolyTime (fun s => Cslib.Complexity.FramedCNF.normalizeNat s) from
        Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)

private instance readableBool : Readable Bool where
  valid := polyDecodable_bool
  reader := ⟨_, polyHead ptSelf, fun _ _ h => by rw [bool_eq_of_decode h]; rfl⟩

private theorem ptRawPair {f : Bits → A} {g : Bits → B} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => (f s, g s) :=
  polyDecode (polyPack (hf.comp polyEncode) (hg.comp polyEncode))

private instance readableProd [Readable A] [Readable B] : Readable (A × B) where
  valid := polyDecodable_prod Readable.valid Readable.valid
  reader := by
    refine ⟨_, ptRawPair (polyFirstFrame.comp (ptRead A)) (polyAfterFrame.comp (ptRead B)), ?_⟩
    rintro s ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    exact Prod.ext (read_eq ha) (read_eq hb)

private def ticks := marks [false]

private theorem ptTicks : IsPolyTime ticks := polyBlocks _ _ _

private theorem ticks_length {s : Bits} {l : List A} (h : bitDecode s = some l) :
    (ticks s).length = l.length := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hl⟩ := Option.bind_eq_some_iff.mp h
  rw [ticks, blocks_decode_sound hb, marks_frames, List.flatten_replicate_singleton,
    List.length_replicate, length_eq_of_mapM_eq_some bitDecode hl]

-- Tabulation uses a unary counter; frameAt needs its binary encoding.
private theorem ptCounter : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  convert polyFramedLength.comp polyFirstFrame using 2 with s
  simpa [Function.comp_def] using (firstFrame_delimit (encodeNat s.length) []).symm

private theorem ptConcat {n : Bits → Bits} (hn : IsPolyTime n) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (n s).length).flatMap (f s) := by
  simpa only [List.length_replicate] using
    (polyTabulate hn ptSelf (f := fun i s => f s i.length) hf)

omit [BitstringEncoding A] [BitstringEncoding B] in
private theorem range_flatMap {l : List A} {f : ℕ → List B} {g : A → List B}
    (h : ∀ i (hi : i < l.length), f i = g l[i]) :
    (List.range l.length).flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range]
  exact h i (by simpa using hj)

private instance readableList [Readable A] : Readable (List A) where
  valid := polyDecodable_list Readable.valid
  reader := by
    let item (s : Bits) (i : ℕ) := readCode A (frameAt (encodeNat i) s)
    refine ⟨fun s => (List.range (ticks s).length).map (item s), polyDecode ?_, ?_⟩
    · have h := ptConcat ptTicks (f := fun s i => delimit (bitEncode (item s i)))
        (((polyFrameAt (polyFirstFrame.comp ptCounter) polyAfterFrame).comp
          (ptRead A)).comp polyEncode |>.comp polyDelimit)
      simpa only [bitEncode_eq_flatMap, List.flatMap_map] using h
    · intro s l hl
      dsimp only
      rw [ticks_length hl]
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp only [List.getElem_map, List.getElem_range, item]
      apply read_eq
      simpa only [decode_encodeNat] using
        (frameAt_decode hl (j := encodeNat i) (by simpa using hj))

/-! ### Operations on typed inputs -/

private theorem fixed (b : B) : IsPolyTime (fun _ : A => b) :=
  polyEncoded (polyConst (bitEncode b)) (fun _ => rfl)

private theorem left [Readable B] {f : A → B × C} (hf : IsPolyTime f) :
    IsPolyTime fun x => (f x).1 := by
  have h : IsPolyTime (Prod.fst : B × C → B) := by
    apply polyFromRaw (polyFirstFrame.comp (ptRead B))
    rintro ⟨b, c⟩
    change readCode B (firstFrame (delimit (bitEncode b) ++ bitEncode c)) = b
    simp
  exact hf.comp h

private theorem right [Readable C] {f : A → B × C} (hf : IsPolyTime f) :
    IsPolyTime fun x => (f x).2 := by
  have h : IsPolyTime (Prod.snd : B × C → C) := by
    apply polyFromRaw (polyAfterFrame.comp (ptRead C))
    rintro ⟨b, c⟩
    change readCode C (afterFrame (delimit (bitEncode b) ++ bitEncode c)) = c
    simp
  exact hf.comp h

variable [Readable A]

private theorem pair {f : A → B} {g : A → C} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => (f a, g a) := by
  apply polyFromRaw (ptRawPair ((ptRead A).comp hf) ((ptRead A).comp hg))
  simp

private theorem plus {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a + g a := by
  apply polyEncoded (polyEncodeAdd (((ptRead A).comp hf).comp polyEncode)
    (((ptRead A).comp hg).comp polyEncode))
  simp [Function.comp_def, BinaryNatEncoding.bitEncode_nat]

open Classical in
private def Checks (P : A → Prop) : Prop := IsPolyTime (fun a => decide (P a))

omit [Readable A] in
private theorem checkOfRaw {P : A → Prop} {f : Bits → Bool} (hf : IsPolyTime f)
    (h : ∀ a, f (bitEncode a) = true ↔ P a) : Checks P := by
  unfold Checks
  apply polyFromRaw hf
  intro a
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h a)

variable {P Q : A → Prop}

private theorem Checks.both (hp : Checks P) (hq : Checks Q) : Checks fun a => P a ∧ Q a := by
  unfold Checks at hp hq
  apply checkOfRaw (IsPolyTime.combine Bool.and ((ptRead A).comp hp) ((ptRead A).comp hq))
  simp

private theorem Checks.neg (hp : Checks P) : Checks fun a => ¬P a := by
  unfold Checks at hp
  apply checkOfRaw (polyNotB ((ptRead A).comp hp))
  simp

omit [Readable A] in
private theorem Checks.congr (hp : Checks P) (h : ∀ a, P a ↔ Q a) : Checks Q :=
  (funext fun a => propext (h a) : P = Q) ▸ hp

private theorem Checks.implies (hp : Checks P) (hq : Checks Q) : Checks fun a => P a → Q a :=
  (hp.both hq.neg).neg.congr (by simp)

private theorem branch [DecidablePred P] {f g : A → B} (hp : Checks P)
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun a => if P a then f a else g a := by
  unfold Checks at hp
  apply polyEncoded (polyIte ((ptRead A).comp hp) (((ptRead A).comp hf).comp polyEncode)
    (((ptRead A).comp hg).comp polyEncode))
  intro a
  simp [Function.comp_def, apply_ite bitEncode]

private theorem lt {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    Checks fun a => f a < g a := by
  apply checkOfRaw (polyNatLt (((ptRead A).comp hf).comp polyEncode)
    (((ptRead A).comp hg).comp polyEncode))
  simp [Function.comp_def, BinaryNatEncoding.bitEncode_nat]

private theorem le {f g : A → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    Checks fun a => f a ≤ g a := (lt hg hf).neg.congr (fun _ => not_lt)

-- A final high one makes the binary decoder injective on arbitrary bitstrings.
private theorem same {f g : A → B} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    Checks fun a => f a = g a := by
  apply checkOfRaw (polyNatEq
    (polyAppend (((ptRead A).comp hf).comp polyEncode) (polyConst [true]))
    (polyAppend (((ptRead A).comp hg).comp polyEncode) (polyConst [true])))
  intro a
  simp only [Function.comp_apply, read_encode, decide_eq_true_eq]
  constructor
  · intro h
    have he : bitEncode (f a) = bitEncode (g a) := by
      simpa [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        Cslib.Complexity.FramedCNF.normalizeNat] using congrArg encodeNat h
    simpa using congrArg (bitDecode (α := B)) he
  · intro h; rw [h]

private theorem size {l : A → List B} (hl : IsPolyTime l) : IsPolyTime fun a => (l a).length := by
  apply polyEncoded (((((ptRead A).comp hl).comp polyEncode).comp ptTicks).comp ptCounter)
  intro a
  simp only [Function.comp_apply, read_encode, ticks_length (bitDecode_bitEncode (l a)),
    BinaryNatEncoding.bitEncode_nat]

private theorem indices {l : A → List B} (hl : IsPolyTime l) :
    IsPolyTime fun a => List.range (l a).length := by
  apply polyEncoded (ptConcat ((((ptRead A).comp hl).comp polyEncode).comp ptTicks)
    (f := fun _ i => delimit (encodeNat i)) (polyFirstFrame.comp polyFramedLength))
  intro a
  simp only [Function.comp_apply, read_encode, ticks_length (bitDecode_bitEncode (l a))]
  rw [bitEncode_eq_flatMap (List.range _)]
  simp only [BinaryNatEncoding.bitEncode_nat]

private theorem get [Readable B] {l : A → List B} {i : A → ℕ} (hl : IsPolyTime l)
    (hi : IsPolyTime i) (d : B) : IsPolyTime fun a => (l a).getD (i a) d := by
  have hj := ((ptRead A).comp hi).comp polyEncode
  have hb := ((ptRead A).comp hl).comp polyEncode
  have item : IsPolyTime fun a => readCode B (frameAt (bitEncode (i a)) (bitEncode (l a))) := by
    apply polyFromRaw ((polyFrameAt hj hb).comp (ptRead B))
    simp
  convert branch (lt hi (size hl)) item (fixed d) using 2 with a
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ h, BinaryNatEncoding.bitEncode_nat]
    have e := frameAt_decode (bitDecode_bitEncode (l a)) (j := encodeNat (i a)) (by simpa using h)
    simp [read_eq e]
  · rename_i h
    exact List.getD_eq_default _ _ (not_lt.mp h)

private theorem cons {b : A → B} {l : A → List B} (hb : IsPolyTime b) (hl : IsPolyTime l) :
    IsPolyTime fun a => b a :: l a := by
  apply polyEncoded (polyPack (((ptRead A).comp hb).comp polyEncode)
    (((ptRead A).comp hl).comp polyEncode))
  intro a
  simp only [Function.comp_apply, read_encode]
  rfl

private theorem concat [Readable B] {l : A → List B} {f : A × B → List C}
    (hl : IsPolyTime l) (hf : IsPolyTime f) :
    IsPolyTime fun a => (l a).flatMap fun b => f (a, b) := by
  let xs (s : Bits) := bitEncode (l (readCode A s))
  let item (s : Bits) (i : ℕ) := readCode B (frameAt (encodeNat i) (xs s))
  have hx : IsPolyTime xs := ((ptRead A).comp hl).comp polyEncode
  have hi := (polyFrameAt (polyFirstFrame.comp ptCounter) (polyAfterFrame.comp hx)).comp (ptRead B)
  apply polyEncoded (ptConcat (hx.comp ptTicks)
    (f := fun s i => bitEncode (f (readCode A s, item s i)))
    (((ptRawPair (polyAfterFrame.comp (ptRead A)) hi).comp hf).comp polyEncode))
  intro a
  have he : xs (bitEncode a) = bitEncode (l a) := by simp [xs]
  simp only [Function.comp_apply, he, read_encode, ticks_length (bitDecode_bitEncode (l a))]
  rw [bitEncode_eq_flatMap ((l a).flatMap _), List.flatMap_assoc]
  apply range_flatMap
  intro i h
  have hd := frameAt_decode (bitDecode_bitEncode (l a)) (j := encodeNat i) (by simpa using h)
  simp only [item, he, read_eq hd, decode_encodeNat]
  exact bitEncode_eq_flatMap _

private theorem each [Readable B] {l : A → List B} {f : A × B → C}
    (hl : IsPolyTime l) (hf : IsPolyTime f) :
    IsPolyTime fun a => (l a).map fun b => f (a, b) := by
  simp only [List.map_eq_flatMap]
  exact concat hl (cons hf (fixed []))

private theorem every [Readable B] {l : A → List B} {p : A × B → Prop}
    (hl : IsPolyTime l) (hp : Checks p) : Checks fun a => ∀ b ∈ l a, p (a, b) := by
  classical
  unfold Checks at hp
  let q := fun s t => decide (p (readCode A s, readCode B t))
  apply checkOfRaw (polyAllF (P := q)
    ((ptRawPair (polyFirstFrame.comp (ptRead A)) (polyAfterFrame.comp (ptRead B))).comp hp)
    ptSelf (((ptRead A).comp hl).comp polyEncode))
  intro a
  simp only [Function.comp_apply, read_encode]
  rw [allF_decode (Q := fun b => decide (p (a, b))) (bitDecode_bitEncode (l a))
    (fun s b h => by simp [q, read_eq h])]
  simp

private theorem someEntry [Readable B] {l : A → List B} {p : A × B → Prop}
    (hl : IsPolyTime l) (hp : Checks p) : Checks fun a => ∃ b ∈ l a, p (a, b) :=
  (every hl hp.neg).neg.congr (by simp)

private theorem outer (C : Type) [BitstringEncoding C] {f : A → B} (hf : IsPolyTime f) :
    IsPolyTime fun p : A × C => f p.1 := (left ptSelf).comp hf

omit [Readable A] in
private theorem inner [Readable B] : IsPolyTime fun p : A × B => p.2 := right ptSelf

private theorem total {f : A → List ℕ} (hf : IsPolyTime f) :
    IsPolyTime fun a => (f a).sum := by
  -- The target field of the reduction to SUBSET SUM holds the sum, in binary.
  apply polyEncoded ((((ptRead A).comp hf).comp polyEncode).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame))
  simp [Function.comp_def, Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS,
    BinaryNatEncoding.bitEncode_nat]

/-! ### Contiguous subsequences and tables -/

private theorem cut_eq (xs : List ℕ) (x : ℕ) :
    ((List.range xs.length).flatMap fun i => if i < x then [xs.getD i 0] else []) = xs.take x ∧
    ((List.range xs.length).flatMap fun i => if x ≤ i then [xs.getD i 0] else []) = xs.drop x := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, Nat.add_comm xs.length, List.range_add]
    cases x with
    | zero =>
      simp only [List.range_one, List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
        Nat.not_lt_zero, ↓reduceIte, List.nil_append, Nat.zero_le, List.getD_cons_zero,
        Nat.add_comm 1, List.getD_cons_succ, List.take_zero, List.drop_zero]
      simpa using ih 0
    | succ x =>
      simpa [List.range_one, List.flatMap_map, Nat.add_comm 1] using ih x

private theorem cuts {l : A → List ℕ} {i : A → ℕ} (hl : IsPolyTime l) (hi : IsPolyTime i) :
    (IsPolyTime fun a => (l a).take (i a)) ∧ (IsPolyTime fun a => (l a).drop (i a)) := by
  have h := cons (get (outer ℕ hl) inner 0) (fixed [])
  constructor
  · simp_rw [← fun a => (cut_eq (l a) (i a)).1]
    exact concat (indices hl) (branch (lt inner (outer ℕ hi)) h (fixed []))
  · simp_rw [← fun a => (cut_eq (l a) (i a)).2]
    exact concat (indices hl) (branch (le (outer ℕ hi) inner) h (fixed []))

private theorem ptSegment {l : A → List ℕ} {i j : A → ℕ} (hl : IsPolyTime l)
    (hi : IsPolyTime i) (hj : IsPolyTime j) : IsPolyTime fun a => segment (l a) (i a) (j a) := by
  simpa only [List.drop_take, segment] using (cuts (cuts hl hj).1 hi).2

private theorem infix_iff (k l : List ℕ) :
    k <:+: l ↔ ∃ i ∈ List.range (l.length + 1), (l.drop i).take k.length = k := by
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨u.length, List.mem_range.mpr (by simp), ?_⟩
    rw [List.append_assoc, List.drop_left, List.take_left]
  · rintro ⟨i, -, h⟩
    exact ⟨l.take i, (l.drop i).drop k.length, by
      have split := List.take_append_drop k.length (l.drop i)
      rw [h] at split
      rw [List.append_assoc, split, List.take_append_drop]⟩

private theorem moreIndices {l : A → List B} (hl : IsPolyTime l) (d : B) :
    IsPolyTime fun a => List.range ((l a).length + 1) := indices (cons (fixed d) hl)

private theorem infixTest {k l : A → List ℕ} (hk : IsPolyTime k) (hl : IsPolyTime l) :
    Checks fun a => k a <:+: l a := by
  have h := (cuts (outer ℕ hl) inner).2
  exact (someEntry (moreIndices hl 0)
    (same (cuts h (size (outer ℕ hk))).1 (outer ℕ hk))).congr fun a => (infix_iff (k a) (l a)).symm

private theorem unique [Readable B] {l : A → List B} (hl : IsPolyTime l) :
    Checks fun a => (l a).Nodup := by
  classical
  have h := concat (outer B hl) (branch (same inner (outer B inner))
    (fixed [(0 : ℕ)]) (fixed []))
  refine (every hl (same (size h) (fixed 1))).congr fun a => ?_
  rw [List.nodup_iff_count_eq_one]
  apply forall_congr'
  intro b
  have he (xs : List B) :
      (xs.flatMap fun z => if z = b then [(0 : ℕ)] else []).length = xs.count b := by
    induction xs with
    | nil => rfl
    | cons z zs ih => by_cases e : z = b <;> simp [e, ih]
  simp only [he]

private theorem vertex {s : A → List (List ℕ)} {v : A → ℕ × ℕ}
    (hs : IsPolyTime s) (hv : IsPolyTime v) : Checks fun a => IsVertex (s a) (v a) :=
  (lt (left hv) (size hs)).both (lt (right hv) (size (get hs (left hv) [])))

private abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

private theorem goodEdges {s : A → List (List ℕ)} {es : A → List Edge}
    (hs : IsPolyTime s) (he : IsPolyTime es) : Checks fun a =>
    (∀ e ∈ es a, IsVertex (s a) e.1 ∧ IsVertex (s a) e.2.1 ∧ e.1 ≠ e.2.1) ∧
    ((es a).map fun e => (e.1, e.2.1)).Nodup := by
  have tail := left (inner (A := A) (B := Edge))
  have head := left (right (inner (A := A) (B := Edge)))
  have segs := outer Edge hs
  exact (every he ((vertex segs tail).both
    ((vertex segs head).both (same tail head).neg))).both (unique (each he (pair tail head)))

private theorem uniqueKeys [Readable B] {t : A → List (B × IntCode)}
    (ht : IsPolyTime t) : Checks fun a => ((t a).map Prod.fst).Nodup :=
  unique (each ht (left inner))

private theorem wellFormedTest : Checks WellFormed := by
  have i := ptSelf (A := ProteinThreadingInstance)
  have s := left i
  have es := left (right i)
  have a := left (right (right i))
  have v := left (right (right (right i)))
  have e := left (right (right (right (right i))))
  have l := left (right (right (right (right (right i)))))
  have hs := (same s (fixed [])).neg.both (every s (same inner (fixed [])).neg)
  have ha := every a (lt inner (fixed 20))
  have hv := (uniqueKeys v).both (every v (lt (left (left inner)) (fixed 20)))
  have he := (uniqueKeys e).both (every e ((lt (left (left inner)) (fixed 20)).both
    (lt (left (right (left inner))) (fixed 20))))
  have hl := (uniqueKeys l).both (every l (infixTest (left inner) (outer _ a)))
  refine (hs.both ((goodEdges s es).both (ha.both (hv.both (he.both hl))))).congr ?_
  rintro ⟨s, es, a, v, e, l, k⟩
  simp only [WellFormed, and_assoc]

/-! ### Signed scores -/

-- A pair of binary nonnegative totals need not be normalised to represent its difference.
private def Costs (f : A → ℤ) : Prop :=
  ∃ z : A → IntCode, IsPolyTime z ∧ ∀ a, (z a).val = f a

private theorem Costs.add {f g : A → ℤ} (hf : Costs f) (hg : Costs g) :
    Costs fun a => f a + g a := by
  obtain ⟨z, hz, ez⟩ := hf
  obtain ⟨w, hw, ew⟩ := hg
  refine ⟨_, pair (plus (left hz) (left hw)) (plus (right hz) (right hw)), fun a => ?_⟩
  simp only [← ez, ← ew, IntCode.val]
  omega

private theorem Costs.sum [Readable B] {l : A → List B} {f : A × B → ℤ} (hl : IsPolyTime l)
    (hf : Costs f) : Costs fun a => ((l a).map fun b => f (a, b)).sum := by
  obtain ⟨z, hz, ez⟩ := hf
  refine ⟨_, pair (total (each hl (left hz))) (total (each hl (right hz))), fun a => ?_⟩
  simp only [IntCode.val]
  induction l a with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, ← ez (a, b), IntCode.val]
    omega

private theorem Costs.within {f : A → ℤ} {k : A → IntCode} (hf : Costs f) (hk : IsPolyTime k) :
    Checks fun a => f a ≤ (k a).val := by
  obtain ⟨z, hz, ez⟩ := hf
  refine (le (plus (left hz) (right hk)) (plus (left hk) (right hz))).congr fun a => ?_
  simp only [← ez, IntCode.val]
  omega

-- Keep the matching entries in order and read only the first. This implements lookup even
-- before the separate test for distinct keys has been made.
omit [BitstringEncoding B] in
private theorem lookup_cost [DecidableEq B] (t : List (B × IntCode)) (k : B) :
    IntCode.val ((t.flatMap fun row => if k = row.1 then [row.2] else []).getD 0 (0, 0)) =
      tableScore t k := by
  induction t with
  | nil => rfl
  | cons row t ih =>
    obtain ⟨b, z⟩ := row
    by_cases h : k = b
    · subst b; simp [tableScore]
    · have hb : (k == b) = false := by simpa using h
      simpa [tableScore, List.lookup_cons, h, hb] using ih

private theorem table [Readable B] [DecidableEq B] {t : A → List (B × IntCode)} {k : A → B}
    (ht : IsPolyTime t) (hk : IsPolyTime k) : Costs fun a => tableScore (t a) (k a) := by
  have hs := concat ht (branch (same (outer _ hk) (left inner))
    (cons (right inner) (fixed [])) (fixed []))
  exact ⟨_, get hs (fixed 0) (0, 0), fun a => lookup_cost (t a) (k a)⟩

private theorem letter {a t : A → List ℕ} {v : A → ℕ × ℕ}
    (ha : IsPolyTime a) (ht : IsPolyTime t) (hv : IsPolyTime v) :
    IsPolyTime fun x => threaded (a x) (t x) (v x) :=
  get ha (plus (get ht (left hv) 0) (right hv)) 0

private abbrev Input := ProteinThreadingInstance × List ℕ

private theorem vertexCosts {s : A → List (List ℕ)} {a t : A → List ℕ}
    {v : A → List ((ℕ × ℕ) × IntCode)} (hs : IsPolyTime s)
    (ha : IsPolyTime a) (ht : IsPolyTime t) (hv : IsPolyTime v) :
    Costs fun x => ((List.range (s x).length).map fun i =>
      ((List.range ((s x).getD i []).length).map fun j =>
        tableScore (v x) (threaded (a x) (t x) (i, j), ((s x).getD i []).getD j 0)).sum).sum := by
  have row := get (outer ℕ hs) inner []
  have base := letter (outer ℕ (outer ℕ ha)) (outer ℕ (outer ℕ ht)) (pair (outer ℕ inner) inner)
  exact Costs.sum (indices hs) (Costs.sum (indices row)
    (table (outer ℕ (outer ℕ hv)) (pair base (get (outer ℕ row) inner 0))))

private theorem edgeCosts {es : A → List Edge} {a t : A → List ℕ}
    {e : A → List ((ℕ × ℕ × ℕ) × IntCode)} (hes : IsPolyTime es)
    (ha : IsPolyTime a) (ht : IsPolyTime t) (he : IsPolyTime e) :
    Costs fun x => ((es x).map fun r => tableScore (e x)
      (threaded (a x) (t x) r.2.1, threaded (a x) (t x) r.1, r.2.2)).sum := by
  have head := letter (outer Edge ha) (outer Edge ht) (left (right inner))
  have tail := letter (outer Edge ha) (outer Edge ht) (left inner)
  exact Costs.sum hes (table (outer Edge he) (pair head (pair tail (right (right inner)))))

private theorem loopStart {s : A → List (List ℕ)} {t : A → List ℕ} {i : A → ℕ}
    (hs : IsPolyTime s) (ht : IsPolyTime t) (hi : IsPolyTime i) :
    IsPolyTime fun x => if i x = 0 then 0 else
      (t x).getD (i x - 1) 0 + ((s x).getD (i x - 1) []).length := by
  convert plus (get (cons (fixed 0) ht) hi 0) (size (get (cons (fixed []) hs) hi [])) using 2 with x
  cases i x <;> simp

private theorem loopCosts {s : A → List (List ℕ)} {a t : A → List ℕ}
    {l : A → List (List ℕ × IntCode)} (hs : IsPolyTime s)
    (ha : IsPolyTime a) (ht : IsPolyTime t) (hl : IsPolyTime l) :
    Costs fun x => ((List.range ((s x).length + 1)).map fun i => tableScore (l x)
      (segment (a x) (if i = 0 then 0 else (t x).getD (i - 1) 0 + ((s x).getD (i - 1) []).length)
        (if i = (s x).length then (a x).length else (t x).getD i 0))).sum := by
  have start := loopStart (outer ℕ hs) (outer ℕ ht) inner
  have stop := branch (same inner (size (outer ℕ hs)))
    (size (outer ℕ ha)) (get (outer ℕ ht) inner 0)
  exact Costs.sum (moreIndices hs []) (table (outer ℕ hl) (ptSegment (outer ℕ ha) start stop))

private theorem scoreTest : Checks fun x : Input => score x.1 x.2 ≤ x.1.2.2.2.2.2.2.val := by
  have i := left (ptSelf (A := Input))
  have t := right (ptSelf (A := Input))
  have s := left i
  have a := left (right (right i))
  have v := right (right (right i))
  have e := right v
  have l := right e
  have h := ((vertexCosts s a t (left v)).add (edgeCosts (left (right i)) a t (left e))).add
    (loopCosts s a t (left l))
  refine (h.within (right l)).congr ?_
  rintro ⟨⟨s, es, a, v, e, l, k⟩, t⟩
  rfl

private theorem threadingTest {s : A → List (List ℕ)} {a t : A → List ℕ}
    (hs : IsPolyTime s) (ha : IsPolyTime a) (ht : IsPolyTime t) :
    Checks fun x => IsThreading (s x) (a x) (t x) := by
  have nxt := plus (inner (A := A) (B := ℕ)) (fixed 1)
  have gap := (lt nxt (size (outer ℕ hs))).implies
    (le (plus (get (outer ℕ ht) inner 0) (size (get (outer ℕ hs) inner [])))
      (get (outer ℕ ht) nxt 0))
  have last : IsPolyTime fun x => (s x).length - 1 := by
    simpa only [List.length_drop, List.length_range] using size (cuts (indices hs) (fixed 1)).2
  have final := le (plus (get ht last 0) (size (get hs last []))) (size ha)
  refine ((same (size ht) (size hs)).both ((every (indices hs) gap).both final)).congr ?_
  intro x
  simp only [IsThreading, List.mem_range]
  exact and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun i =>
    ⟨fun h hi => h (by omega) hi, fun h _ => h⟩

/-! ### Membership in NP -/

private def accepts (p : Input) : Prop :=
  WellFormed p.1 ∧ IsThreading p.1.1 p.1.2.2.1 p.2 ∧ score p.1 p.2 ≤ p.1.2.2.2.2.2.2.val

private theorem checkAccepts : Checks accepts := by
  have i := left (ptSelf (A := Input))
  have hw : Checks fun x : Input => WellFormed x.1 := i.comp wellFormedTest
  exact hw.both ((threadingTest (left i) (left (right (right i))) inner).both scoreTest)

open Classical in
private noncomputable def verify (p : Bits × Bits) : Bool :=
  ((bitDecode (α := ProteinThreadingInstance) p.1).isSome &&
    (bitDecode (α := List ℕ) p.2).isSome) &&
    decide (accepts (readCode ProteinThreadingInstance p.1, readCode (List ℕ) p.2))

private theorem ptVerify : IsPolyTime verify := by
  have x := left (ptSelf (A := Bits × Bits))
  have w := right (ptSelf (A := Bits × Bits))
  have validX := x.comp (Readable.valid (A := ProteinThreadingInstance) _ ptSelf)
  have validW := w.comp (Readable.valid (A := List ℕ) _ ptSelf)
  have data := pair (x.comp (ptRead ProteinThreadingInstance)) (w.comp (ptRead (List ℕ)))
  exact polyCombinePair (polyCombinePair validX validW) (data.comp checkAccepts)

private theorem positions {s : List (List ℕ)} {a t : List ℕ} (h : IsThreading s a t)
    (u : ℕ) (hu : u ∈ t) : u ≤ a.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  rw [← List.getD_eq_getElem t 0 hi]
  have hi' := hi.trans_eq h.1
  have mono (j : ℕ) (hij : i ≤ j) (hj : j < s.length) : t.getD i 0 ≤ t.getD j 0 := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have := ih (by omega)
      have := h.2.1 j hj
      omega
  have := mono (s.length - 1) (by omega) (by omega)
  have := h.2.2
  omega

private theorem certSize {x : Bits} {i : ProteinThreadingInstance} {t : List ℕ}
    (hx : bitDecode x = some i) (ht : IsThreading i.1 i.2.2.1 t) :
    (bitEncode t).length ≤ (x.length + 1) * (2 * (x.length + 1) + 1) := by
  have hs := decoded_fst_list_length_le hx
  have ha := decoded_fst_list_length_le (decode_pair_fields (decode_pair_fields hx).2).2
  apply bounded_nat_list_encode_length_le _ _ (by rw [ht.1]; omega)
  intro u hu
  exact Nat.lt_succ_of_le ((positions ht u hu).trans (ha.trans
    ((length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x))))

private theorem membership : proteinThreadingDec ∈ NP := by
  classical
  refine ⟨(Polynomial.X + 1) * (Polynomial.C 2 * (Polynomial.X + 1) + 1), verify,
    ptVerify, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := ProteinThreadingInstance) x with
    | none => simp [proteinThreadingDec, hx] at h
    | some i =>
      unfold proteinThreadingDec at h
      rw [hx] at h
      have hh : WellFormed i ∧ ProteinThreadingFeasible i := of_decide_eq_true h
      obtain ⟨hw, t, ht, hs⟩ := hh
      refine ⟨bitEncode t, by simpa using certSize hx ht, ?_⟩
      simp [verify, hx, read_eq hx, accepts, hw, ht, hs]
  · rintro ⟨w, -, h⟩
    cases hx : bitDecode (α := ProteinThreadingInstance) x with
    | none => simp [verify, hx] at h
    | some i =>
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verify, hw] at h
      | some t =>
        have ha : accepts (i, t) := by simpa [verify, hx, hw, read_eq hx, read_eq hw] using h
        unfold proteinThreadingDec
        rw [hx]
        exact decide_eq_true (show WellFormed i ∧ ProteinThreadingFeasible i from ⟨ha.1, t, ha.2⟩)

/-! ### Encoding three colours -/

open Cslib.Complexity.Karp

private def palette (m : ℕ) : List ℕ := (List.replicate m [0, 1, 2]).flatten

private def penalty : List ((ℕ × ℕ × ℕ) × IntCode) :=
  [((0, 0, 0), (1, 0)), ((1, 1, 0), (1, 0)), ((2, 2, 0), (1, 0))]

private def contact (e : ℕ × ℕ) : Edge := ((e.1, 0), (e.2, 0), 0)

private def model (m : ℕ) (es : List (ℕ × ℕ)) : ProteinThreadingInstance :=
  (List.replicate m [0], es.map contact, palette m, [], penalty, [], (0, 0))

private theorem palette_lt (m : ℕ) {x : ℕ} (h : x ∈ palette m) : x < 3 := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
  obtain ⟨-, rfl⟩ := List.mem_replicate.mp hl
  have h : x = 0 ∨ x = 1 ∨ x = 2 := by simpa using hx
  rcases h with rfl | rfl | rfl <;> decide

private theorem palette_length (m : ℕ) : (palette m).length = 3 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ([0, 1, 2] ++ palette m).length = _
    rw [List.length_append, ih]
    change 3 + 3 * m = _
    omega

private theorem palette_get {i m : ℕ} (h : i < m) (c : Fin 3) :
    (palette m).getD (3 * i + c.val) 0 = c.val := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    change (0 :: 1 :: 2 :: palette m).getD (3 * i + c.val) 0 = c.val
    cases i with
    | zero =>
      have hc := c.isLt
      rcases (show c.val = 0 ∨ c.val = 1 ∨ c.val = 2 by omega) with e | e | e <;> rw [e] <;> rfl
    | succ i =>
      rw [show 3 * (i + 1) + c.val = 3 * i + c.val + 3 by omega]
      exact ih (by omega)

private theorem validModel {m : ℕ} {es : List (ℕ × ℕ)} (hm : 0 < m) (hn : es.Nodup)
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) : WellFormed (model m es) := by
  have vertex0 (i : ℕ) (hi : i < m) : IsVertex (List.replicate m [0]) (i, 0) := by
    refine ⟨by simpa using hi, ?_⟩
    rw [List.getD_replicate _ hi]
    exact Nat.zero_lt_succ _
  unfold model
  rw [WellFormed]
  refine ⟨by simp [hm.ne'], ?_, ?_, ?_, fun _ h => (palette_lt m h).trans (by decide),
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  · intro c hc
    rw [(List.mem_replicate.mp hc).2]
    decide
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h₁, h₂, hne⟩ := hb e he
    exact ⟨vertex0 _ h₁, vertex0 _ h₂, fun h => hne (congrArg Prod.fst h)⟩
  · rw [List.map_map]
    apply hn.map
    intro a b hab
    exact Prod.ext (congrArg (fun p => p.1.1) hab) (congrArg (fun p => p.2.1) hab)
  · simp

-- Positions beyond the sequence, even on an invalid proposed threading, give the default 0.
private def colour (m : ℕ) (t : List ℕ) (i : ℕ) : Fin 3 :=
  ⟨threaded (palette m) t (i, 0), by
    simp only [threaded, Nat.add_zero]
    by_cases h : t.getD i 0 < (palette m).length
    · rw [List.getD_eq_getElem _ _ h]
      exact palette_lt m (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (not_lt.mp h)]; decide⟩

private def fee (c : ℕ → Fin 3) (e : ℕ × ℕ) : ℤ :=
  tableScore penalty ((c e.2).val, (c e.1).val, 0)

private theorem fees (c : ℕ → Fin 3) (es : List (ℕ × ℕ)) :
    0 ≤ (es.map (fee c)).sum ∧ ((es.map (fee c)).sum ≤ 0 ↔ ColProper c es) := by
  induction es with
  | nil => simp [ColProper]
  | cons e es ih =>
    have test : ∀ a b : Fin 3, 0 ≤ tableScore penalty (b.val, a.val, 0) ∧
        (tableScore penalty (b.val, a.val, 0) ≤ 0 ↔ a ≠ b) := by decide
    have hx : 0 ≤ fee c e ∧ (fee c e ≤ 0 ↔ c e.1 ≠ c e.2) := test _ _
    rw [List.map_cons, List.sum_cons]
    refine ⟨add_nonneg hx.1 ih.1, ?_⟩
    change _ ↔ ∀ r ∈ e :: es, c r.1 ≠ c r.2
    rw [List.forall_mem_cons, ← hx.2, ← show (es.map (fee c)).sum ≤ 0 ↔
      ∀ r ∈ es, c r.1 ≠ c r.2 from ih.2]
    omega

private theorem scoreModel (m : ℕ) (es : List (ℕ × ℕ)) (t : List ℕ) :
    score (model m es) t ≤ 0 ↔ ColProper (colour m t) es := by
  have empty {K : Type} [DecidableEq K] (k : K) : tableScore [] k = 0 := rfl
  simp only [model, score, empty, List.map_const', List.sum_replicate, smul_zero, zero_add,
    add_zero, List.map_map]
  exact (fees (colour m t) es).2

private def starts (m : ℕ) (c : ℕ → Fin 3) : List ℕ :=
  (List.range m).map fun i => 3 * i + (c i).val

private theorem start_pos {i m : ℕ} (c : ℕ → Fin 3) (h : i < m) :
    (starts m c).getD i 0 = 3 * i + (c i).val := by
  rw [List.getD_eq_getElem _ _ (by simpa [starts] using h)]
  simp [starts]

private theorem starts_ok {m : ℕ} (hm : 0 < m) (c : ℕ → Fin 3) :
    IsThreading (List.replicate m [0]) (palette m) (starts m c) := by
  simp only [IsThreading, List.length_replicate, palette_length]
  refine ⟨by simp [starts], fun i hi => ?_, ?_⟩
  · have h : i < m := by omega
    rw [start_pos c h, start_pos c hi, List.getD_replicate _ h, List.length_singleton]
    omega
  · have h : m - 1 < m := by omega
    rw [start_pos c h, List.getD_replicate _ h, List.length_singleton]
    omega

private theorem feasibleModel {m : ℕ} {es : List (ℕ × ℕ)} (hm : 0 < m)
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m) :
    ProteinThreadingFeasible (model m es) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨t, -, h⟩
    exact ⟨_, (scoreModel m es t).mp h⟩
  · rintro ⟨c, hc⟩
    refine ⟨starts m c, starts_ok hm c, (scoreModel m es _).mpr ?_⟩
    have recovers (i : ℕ) (hi : i < m) : colour m (starts m c) i = c i := by
      apply Fin.ext
      change (palette m).getD ((starts m c).getD i 0 + 0) 0 = _
      rw [start_pos c hi, Nat.add_zero, palette_get hi]
    intro e he
    rw [recovers e.1 (hb e he).1, recovers e.2 (hb e he).2]
    exact hc e he

/-! ### The reduction on bitstrings -/

open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness (target wellFormed_target colorable_target_iff reduceCol_range
  convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)
open Cslib.CookLevin (satDec PolyManyOneRed)

-- The vertex count in a GRAPH COLORING instance is binary. Use the length of the original
-- unary graph encoding to allocate enough singleton cores, including one spare core. Isolated
-- vertices place no restrictions on the colours of the endpoints.
private def expand (p : Bits × GraphColoringInstance) :=
  model (3 * p.1.length + 1) p.2.2.1

private theorem ptExpand : IsPolyTime expand := by
  have x := left (ptSelf (A := Bits × GraphColoringInstance))
  have es := left (right (right (ptSelf (A := Bits × GraphColoringInstance))))
  have slots : IsPolyTime (fun p : Bits × GraphColoringInstance =>
      List.replicate (3 * p.1.length + 1) false) := by
    convert x.comp (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize
      (Polynomial.C 3 * Polynomial.X + 1)) using 2 with p
    simp
  have cores := each slots (fixed [(0 : ℕ)])
  have seq := concat slots (fixed [(0 : ℕ), 1, 2])
  simp only [List.flatMap_def, List.map_const', List.length_replicate] at cores seq
  have edges : IsPolyTime fun p : Bits × GraphColoringInstance => p.2.2.1.map contact := by
    exact each es (pair (pair (left inner) (fixed 0)) (pair (pair (right inner) (fixed 0))
      (fixed 0)))
  exact pair cores (pair edges (pair seq (fixed ([], penalty, [], (0, 0)))))

private noncomputable def convertGraph (s : Bits) : Bits :=
  bitEncode (expand (s, readCode GraphColoringInstance (convF s)))

private theorem ptConvert : IsPolyTime convertGraph :=
  ((ptRawPair ptSelf (isPolyTime_convF.comp (ptRead GraphColoringInstance))).comp ptExpand).comp
    polyEncode

private theorem room (n : ℕ) (es : List (ℕ × ℕ)) :
    (target n es).1 ≤ 3 * (encodeE n es).length + 1 := by
  have count : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
  change n + 3 * es.length ≤ _
  omega

private theorem convert_eq {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = proteinThreadingDec (convertGraph (encodeE n es)) := by
  classical
  let m := 3 * (encodeE n es).length + 1
  let g := target n es
  have hm : 0 < m := Nat.zero_lt_succ _
  have bound : g.1 ≤ m := room n es
  have inRange : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have good : GraphColoring.WellFormed g := wellFormed_target inRange
  have hg : ∀ e ∈ g.2.1, e.1 < g.1 ∧ e.2 < g.1 ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨hu, hv, hne, -⟩ := good.2 e he
    exact ⟨hu, hv, hne⟩
  have fit : ∀ e ∈ g.2.1, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨hu, hv, hne⟩ := hg e he
    exact ⟨hu.trans_le bound, hv.trans_le bound, hne⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, convertGraph, convF_encodeE, read_encode]
  change _ ↔ proteinThreadingDec (bitEncode (model m g.2.1)) = true
  rw [proteinThreadingDec, bitDecode_bitEncode]
  refine (and_iff_right inRange).trans ?_
  refine Iff.trans ?_ decide_eq_true_iff.symm
  rw [and_iff_right (validModel hm good.1 fit),
    feasibleModel hm (fun e he => ⟨(fit e he).1, (fit e he).2.1⟩),
    ← colorable_iff_exists_colProper hg]
  exact (colorable_target_iff hb).symm

private theorem reduction : PolyManyOneRed satDec proteinThreadingDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp ptConvert, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact convert_eq hb

/-- **PROTEIN THREADING is NP-complete.** Source: Lathrop (1994), Appendix (PRO-THREAD). -/
public theorem proteinThreading_npComplete :
    proteinThreadingDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L proteinThreadingDec :=
  ⟨membership, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard reduction⟩

end MetaMathlibExt.Complexity.NPComplete.ProteinThreading
