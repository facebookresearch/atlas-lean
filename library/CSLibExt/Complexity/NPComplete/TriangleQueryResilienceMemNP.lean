/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Resilience of the triangle query

Source:
C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, "The complexity of resilience and
responsibility for self-join-free conjunctive queries", Proceedings of the VLDB Endowment 9(3)
(2015), 180-191, doi:10.14778/2850583.2850592, Definition 2 (resilience) and Proposition 10
(`RES(q△)` is NP-complete); extended version arXiv:1507.00674, Definition 2.1 and
Proposition 3.3 (reduction from 3SAT).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

open Cslib.Databases.ConjunctiveQueries

/-!
# Resilience of the triangle query belongs to NP

The triangle query is the self-join-free Boolean conjunctive query
`q△ :- R(x, y), S(y, z), T(z, x)`, with every relation endogenous (its tuples may be deleted).
Its resilience problem `RES(q△)`:

INSTANCE: a database `D` with binary relations `R`, `S`, `T`, and an integer `k`.
QUESTION: does `D ⊨ q△` hold, and is there a set `Γ` of at most `k` tuples of `D` such that
`D - Γ ⊭ q△`?

The query and the satisfaction relation are those of `CSLibExt.Databases.ConjunctiveQueries`:
`q△` is the `CQ` with empty head and body `R(x, y), S(y, z), T(z, x)`, the relation names
`R, S, T` being `0, 1, 2` and the variables `x, y, z` being `0, 1, 2`; `D ⊨ q` is the
existence of a satisfying assignment (`Satisfies`). The domain is `ℕ` and a relation is given
by the list of its tuples (pairs), without repetition. Deleting `Γ` leaves a database `D'`
with `D' r ⊆ D r` for every relation `r`, and `|Γ|` is the number of tuples removed,
`∑ r ∈ {R, S, T}, |D r \ D' r|`; conversely every such `D'` arises from `Γ = D \ D'`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The verifier scans `R` and `S` for a pair of matching tuples and looks up the closing tuple
in `T`. It performs this test twice: first on the input, then ignoring the tuples listed by
the certificate. The three deletion lists can use the input frames verbatim. Counting all
their frames charges even repeated or absent tuples, so a passing certificate never understates
the number of deletions.
-/

/-- The triangle query `q△ :- R(x, y), S(y, z), T(z, x)`, with `R, S, T` named `0, 1, 2` and
`x, y, z` numbered `0, 1, 2`. -/
def triangleQuery : CQ := ⟨[], [(0, [0, 1]), (1, [1, 2]), (2, [2, 0])]⟩

/-- An instance: the tuples of `R`, `S` and `T`, and the bound `k`. -/
abbrev TriangleQueryResilienceInstance :=
  List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ

/-- The database of the instance: relation `0` is `R`, `1` is `S`, `2` is `T`, and every other
relation is empty. -/
def database (i : TriangleQueryResilienceInstance) : DB := fun r =>
  ((if r = 0 then i.1 else if r = 1 then i.2.1 else if r = 2 then i.2.2.1 else []).map
    fun t => [t.1, t.2]).toFinset

/-- Well-formedness of an instance: no relation lists a tuple twice. -/
def WellFormed (i : TriangleQueryResilienceInstance) : Prop :=
  i.1.Nodup ∧ i.2.1.Nodup ∧ i.2.2.1.Nodup

/-- `(D, k) ∈ RES(q△)`: `D ⊨ q△`, and deleting at most `k` tuples of `D` leaves a database
`D'` with `D' ⊭ q△`. -/
def TriangleQueryResilienceFeasible (i : TriangleQueryResilienceInstance) : Prop :=
  (∃ σ, Satisfies (database i) triangleQuery σ) ∧
    ∃ D' : DB, (∀ r, D' r ⊆ database i r) ∧
      ∑ r ∈ Finset.range 3, (database i r \ D' r).card ≤ i.2.2.2 ∧
      ¬ ∃ σ, Satisfies D' triangleQuery σ

open Classical in
/-- RESILIENCE OF THE TRIANGLE QUERY as a decision problem over bitstrings. -/
noncomputable def triangleQueryResilienceDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleQueryResilienceInstance) x with
  | some i => decide (WellFormed i ∧ TriangleQueryResilienceFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MinimumEquivalentDigraph (list_frames)

private abbrev Rows := List (ℕ × ℕ)

/-! ### Reading tuples and checking for duplicates -/

private def readTuple (p : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem readTuple_eq {p : List Bool} {e : ℕ × ℕ} (h : bitDecode p = some e) :
    readTuple p = e := by
  obtain ⟨ha, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

-- Appending a high bit makes the entire raw payload recoverable, including trailing zeroes.
private theorem tagged_injective : Function.Injective (fun p => decodeNat (p ++ [true])) := by
  intro p q h
  have he := congrArg encodeNat h
  simp only [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat] at he
  simpa using he

private def consistent (p q : List Bool) : Bool :=
  !decide (readTuple p = readTuple q) || decide (decodeNat (p ++ [true]) = decodeNat (q ++ [true]))

-- First exclude repeated frames, then exclude two different frames for a single tuple.
private def distinctRows (r : List Bool) : Bool :=
  FrameCount.countCheck false r [true, true] && allF (fun l p => allF consistent p l) r r

private theorem distinctRows_iff {r : List Bool} {R : Rows} (h : bitDecode r = some R) :
    distinctRows r = true ↔ R.Nodup := by
  obtain ⟨ps, rfl, hp⟩ := list_frames h
  have he : ps.map readTuple = R := by
    clear h
    induction hp with
    | nil => rfl
    | cons ha _ ih => rw [List.map_cons, readTuple_eq ha, ih]
  rw [← he]
  simp only [distinctRows, FrameCount.countCheck, allF, undelimitBlocks_flatten_delimit,
    Bool.and_eq_true, List.all_eq_true, List.length_cons, List.length_nil, beq_iff_eq,
    decide_eq_false_iff_not, not_le, consistent, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, tagged_injective.eq_iff]
  constructor
  · rintro ⟨hcount, hinj⟩
    have hn : ps.Nodup := List.nodup_iff_count_eq_one.mpr fun a ha => by
      have := hcount a ha
      have := List.count_pos_iff.mpr ha
      omega
    exact hn.map_on fun a ha b hb hab => (hinj a ha b hb).resolve_left (not_not.mpr hab)
  · intro hn
    refine ⟨fun a ha => ?_, fun a ha b hb => or_iff_not_imp_left.mpr fun hab => ?_⟩
    · rw [List.nodup_iff_count_eq_one.mp (hn.of_map _) a ha]
      decide
    · exact List.inj_on_of_nodup_map hn ha hb (not_not.mp hab)

private def hasTuple (r p : List Bool) : Bool :=
  anyF (fun k e => decide (readTuple e = readTuple k)) p r

private theorem hasTuple_eq {r : List Bool} {R : Rows} (h : bitDecode r = some R) (p : List Bool) :
    hasTuple r p = decide (readTuple p ∈ R) := by
  rw [hasTuple, anyF_decode h (Q := fun a => decide (a = readTuple p))
    (fun e a he => by rw [readTuple_eq he])]
  rw [Bool.eq_iff_iff]
  simp

/-! ### Looking for a surviving triangle -/

-- Context: the chosen R-tuple, T, and the deletion lists for S and T.
private def closes (q s : List Bool) : Bool :=
  let r := firstFrame q
  let t := delimit (afterFrame s) ++ firstFrame r
  let rest := afterFrame (afterFrame q)
  decide ((readTuple r).2 = (readTuple s).1) && !hasTuple (firstFrame rest) s &&
    hasTuple (firstFrame (afterFrame q)) t && !hasTuple (afterFrame rest) t

-- Context: S, the deletion list for R, then the last three fields expected by `closes`.
private def extendsRow (q r : List Bool) : Bool :=
  !hasTuple (firstFrame (afterFrame q)) r &&
    anyF closes (delimit r ++ afterFrame (afterFrame q)) (firstFrame q)

private def triangle (r s t a b c : List Bool) : Bool :=
  anyF extendsRow (delimit s ++ (delimit a ++ (delimit t ++ (delimit b ++ c)))) r

private def remaining (i : TriangleQueryResilienceInstance) (A B C : Rows) : DB :=
  fun j => database i j \ database (A, B, C, 0) j

/-- The Boolean triangle query holds precisely when the three relations contain a cycle
with matching entries. -/
public theorem satisfies_iff (D : DB) : (∃ σ, Satisfies D triangleQuery σ) ↔
    ∃ x y z, [x, y] ∈ D 0 ∧ [y, z] ∈ D 1 ∧ [z, x] ∈ D 2 := by
  simp only [Satisfies, triangleQuery, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil]
  constructor
  · exact fun ⟨σ, h⟩ => ⟨σ 0, σ 1, σ 2, h⟩
  · exact fun ⟨x, y, z, h⟩ => ⟨fun n => if n = 0 then x else if n = 1 then y else z, h⟩

private theorem mem_rows (R : Rows) (x y : ℕ) :
    [x, y] ∈ (R.map fun p => [p.1, p.2]).toFinset ↔ (x, y) ∈ R := by
  simp [List.mem_map, Prod.exists]

private theorem triangle_iff {r s t a b c : List Bool} {R S T A B C : Rows}
    (hr : bitDecode r = some R) (hs : bitDecode s = some S) (ht : bitDecode t = some T)
    (ha : bitDecode a = some A) (hb : bitDecode b = some B) (hc : bitDecode c = some C) (k : ℕ) :
    triangle r s t a b c = true ↔
      ∃ σ, Satisfies (remaining (R, S, T, k) A B C) triangleQuery σ := by
  let P (u v : ℕ × ℕ) := decide (u.2 = v.1) && !decide (v ∈ B) &&
    decide ((v.2, u.1) ∈ T) && !decide ((v.2, u.1) ∈ C)
  have he : triangle r s t a b c = R.any (fun u => !decide (u ∈ A) && S.any (P u)) := by
    apply anyF_decode hr
    intro p u hp
    simp only [extendsRow, firstFrame_delimit, afterFrame_delimit, hasTuple_eq ha, readTuple_eq hp]
    congr 1
    apply anyF_decode hs
    intro q v hq
    have hclose : readTuple (delimit (afterFrame q) ++ firstFrame p) = (v.2, u.1) := by
      rw [← readTuple_eq hq, ← readTuple_eq hp]
      simp [readTuple]
    simp only [closes, firstFrame_delimit, afterFrame_delimit, hasTuple_eq hb, hasTuple_eq ht,
      hasTuple_eq hc, hclose, readTuple_eq hp, readTuple_eq hq, P]
  rw [he, satisfies_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, P, remaining, Finset.mem_sdiff, database, ↓reduceIte, Nat.one_ne_zero,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, mem_rows]
  constructor
  · rintro ⟨⟨x, y⟩, hR, hA, ⟨y', z⟩, hS, ⟨⟨hy, hB⟩, hT⟩, hC⟩
    change y = y' at hy
    subst y'
    exact ⟨x, y, z, ⟨hR, hA⟩, ⟨hS, hB⟩, hT, hC⟩
  · rintro ⟨x, y, z, ⟨hR, hA⟩, ⟨hS, hB⟩, hT, hC⟩
    exact ⟨(x, y), hR, hA, (y, z), hS, ⟨⟨rfl, hB⟩, hT⟩, hC⟩

/-! ### The verifier -/

-- A certificate supplies three deletion lists. Only the frames of the lists themselves
-- count against the budget; the outer frames just separate the lists.
private def check (r s t k a b c : List Bool) : Bool :=
  (distinctRows r && (distinctRows s && distinctRows t)) &&
    (triangle r s t [] [] [] && (!frameLt k (a ++ b ++ c) && !triangle r s t a b c))

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let a := firstFrame q.2
  let b := firstFrame (afterFrame q.2)
  let c := afterFrame (afterFrame q.2)
  (bitDecode (α := TriangleQueryResilienceInstance) x).isSome &&
    ((bitDecode (α := Rows) a).isSome && ((bitDecode (α := Rows) b).isSome &&
      ((bitDecode (α := Rows) c).isSome && check (firstFrame x) (firstFrame (afterFrame x))
        (firstFrame (afterFrame (afterFrame x))) (afterFrame (afterFrame (afterFrame x))) a b c)))

private theorem decode_rows_append {a b : List Bool} {A B : Rows}
    (ha : bitDecode a = some A) (hb : bitDecode b = some B) :
    bitDecode (a ++ b) = some (A ++ B) := by
  obtain ⟨ps, rfl, hp⟩ := list_frames ha
  clear ha
  induction hp with
  | nil => exact hb
  | cons he _ ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, he,
      Option.bind_some, ih, Option.map_some, List.cons_append]

private theorem check_iff {r s t d a b c : List Bool} {R S T A B C : Rows} {k : ℕ}
    (hr : bitDecode r = some R) (hs : bitDecode s = some S) (ht : bitDecode t = some T)
    (hd : bitDecode d = some k) (ha : bitDecode a = some A) (hb : bitDecode b = some B)
    (hc : bitDecode c = some C) :
    check r s t d a b c = true ↔ WellFormed (R, S, T, k) ∧
      (∃ σ, Satisfies (database (R, S, T, k)) triangleQuery σ) ∧
      A.length + B.length + C.length ≤ k ∧
      ¬ ∃ σ, Satisfies (remaining (R, S, T, k) A B C) triangleQuery σ := by
  have hempty : bitDecode (α := Rows) [] = some [] := rfl
  have hzero : remaining (R, S, T, k) [] [] [] = database (R, S, T, k) := by
    funext j
    simp [remaining, database]
  simp only [check, Bool.and_eq_true, distinctRows_iff hr, distinctRows_iff hs,
    distinctRows_iff ht, triangle_iff hr hs ht hempty hempty hempty k, hzero, Bool.not_eq_true',
    ← Bool.not_eq_true, triangle_iff hr hs ht ha hb hc k,
    frameLt_decode (decode_rows_append (decode_rows_append ha hb) hc), List.length_append,
    show decodeNat d = k from Option.some.inj hd, decide_eq_true_eq, not_lt, WellFormed]

/-! ### Polynomial time on arbitrary bit strings -/

private theorem polyTupleEq {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide (readTuple (f s) = readTuple (g s)) := by
  simp only [readTuple, Prod.mk.injEq, Bool.decide_and]
  exact combine Bool.and (polyNatEq (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
    (polyNatEq (hf.comp polyAfterFrame) (hg.comp polyAfterFrame))

private theorem polyDistinctRows {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => distinctRows (f s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc : IsPolyTime fun s => consistent (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyTupleEq hF hA)) (polyNatEq
      (StreamScan.polyAppend hF (polyConst [true])) (StreamScan.polyAppend hA (polyConst [true])))
  have hm := (StreamScan.polyPair hf (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and hm (polyAllF (P := fun l p => allF consistent p l)
    (polyAllF hc hA hF) hf hf)

private theorem polyHasTuple {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => hasTuple (f s) (g s) :=
  polyAnyF (P := fun k e => decide (readTuple e = readTuple k))
    (polyTupleEq polyAfterFrame polyFirstFrame) hg hf

private theorem polyTriangle {r s t a b c : List Bool → List Bool} (hr : IsPolyTime r)
    (hs : IsPolyTime s) (ht : IsPolyTime t) (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun x => triangle (r x) (s x) (t x) (a x) (b x) (c x) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hR := hF.comp hF
  have hTail := hF.comp hA
  have hRest := hTail.comp hA
  have hT := polyPack (hA.comp hA) (hR.comp hF)
  have hCloses : IsPolyTime fun x => closes (firstFrame x) (afterFrame x) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatEq (hR.comp hA) (hA.comp hF)) (polyNotB (polyHasTuple (hRest.comp hF) hA)))
      (polyHasTuple (hTail.comp hF) hT)) (polyNotB (polyHasTuple (hRest.comp hA) hT))
  have hExtends : IsPolyTime fun x => extendsRow (firstFrame x) (afterFrame x) :=
    combine Bool.and (polyNotB (polyHasTuple (hTail.comp hF) hA))
      (polyAnyF hCloses (polyPack hA hRest) hR)
  exact polyAnyF hExtends (polyPack hs (polyPack ha (polyPack ht (polyPack hb hc)))) hr

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hr := hX.comp hF
  have hs := (hX.comp hA).comp hF
  have ht := ((hX.comp hA).comp hA).comp hF
  have hk := ((hX.comp hA).comp hA).comp hA
  have ha := hW.comp hF
  have hb := (hW.comp hA).comp hF
  have hc := (hW.comp hA).comp hA
  have hRows : PolyDecodable Rows :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable TriangleQueryResilienceInstance :=
    polyDecodable_prod hRows (polyDecodable_prod hRows (polyDecodable_prod hRows polyDecodable_nat))
  have hn := combine Bool.and (polyDistinctRows hr)
    (combine Bool.and (polyDistinctRows hs) (polyDistinctRows ht))
  have hnil := polyConst ([] : List Bool)
  have hbudget := polyNotB (polyFrameLt hk (StreamScan.polyAppend (StreamScan.polyAppend ha hb) hc))
  have hcheck := combine Bool.and hn (combine Bool.and (polyTriangle hr hs ht hnil hnil hnil)
    (combine Bool.and hbudget (polyNotB (polyTriangle hr hs ht ha hb hc))))
  have h := combine Bool.and (hi _ hX) (combine Bool.and (hRows _ ha)
    (combine Bool.and (hRows _ hb) (combine Bool.and (hRows _ hc) hcheck)))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, check]

/-! ### A certificate no longer than the input -/

-- Keep the original encodings, even when a number has a shorter representation.
private theorem filter_frames {r : List Bool} {R : Rows} (hr : bitDecode r = some R)
    (p : ℕ × ℕ → Bool) :
    ∃ a : List Bool, bitDecode a = some (R.filter p) ∧ a.length ≤ r.length := by
  obtain ⟨ps, rfl, hp⟩ := list_frames hr
  clear hr
  induction hp with
  | nil => exact ⟨[], rfl, le_rfl⟩
  | @cons x e _ _ hx _ ih =>
    obtain ⟨a, ha, hlen⟩ := ih
    cases h : p e with
    | false =>
      refine ⟨a, by simpa [h] using ha, ?_⟩
      simpa only [List.map_cons, List.flatten_cons, List.length_append] using
        hlen.trans (Nat.le_add_left _ (delimit x).length)
    | true =>
      refine ⟨delimit x ++ a, ?_, ?_⟩
      · simp [decode_list_delimit, hx, ha, h]
      · simpa using hlen

private theorem encode_deletions {r : List Bool} {R : Rows} (hr : bitDecode r = some R)
    (hn : R.Nodup) (D : Finset (List ℕ)) :
    ∃ (a : List Bool) (A : Rows), bitDecode a = some A ∧ a.length ≤ r.length ∧
      A.length = ((R.map fun e => [e.1, e.2]).toFinset \ D).card ∧
      (A.map fun e => [e.1, e.2]).toFinset = (R.map fun e => [e.1, e.2]).toFinset \ D := by
  let p (e : ℕ × ℕ) := decide ([e.1, e.2] ∉ D)
  let f (e : ℕ × ℕ) := [e.1, e.2]
  obtain ⟨a, ha, hlen⟩ := filter_frames hr p
  have he : ((R.filter p).map f).toFinset = (R.map f).toFinset \ D := by
    ext l
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_sdiff, p,
      decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, hd⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hd⟩
    · rintro ⟨⟨e, he, rfl⟩, hd⟩
      exact ⟨e, ⟨he, hd⟩, rfl⟩
  refine ⟨a, R.filter p, ha, hlen, ?_, he⟩
  have hf : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨u, v⟩
    simp [f]
  rw [← he, List.toFinset_card_of_nodup ((hn.filter p).map hf), List.length_map]

private theorem complete {x : List Bool} {i : TriangleQueryResilienceInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : TriangleQueryResilienceFeasible i) :
    ∃ w : List Bool, w.length ≤ x.length ∧ verify (x, w) = true := by
  obtain ⟨R, S, T, k⟩ := i
  obtain ⟨hyes, D, hsub, hcost, hno⟩ := hf
  obtain ⟨r, x₁, rfl, hr, hx₁⟩ := decoded_pair_parts hx
  obtain ⟨s, x₂, rfl, hs, hx₂⟩ := decoded_pair_parts hx₁
  obtain ⟨t, d, rfl, ht, hd⟩ := decoded_pair_parts hx₂
  obtain ⟨a, A, ha, hla, hA, ea⟩ := encode_deletions hr hw.1 (D 0)
  obtain ⟨b, B, hb, hlb, hB, eb⟩ := encode_deletions hs hw.2.1 (D 1)
  obtain ⟨c, C, hc, hlc, hC, ec⟩ := encode_deletions ht hw.2.2 (D 2)
  refine ⟨delimit a ++ (delimit b ++ c), ?_, ?_⟩
  · simp only [List.length_append, length_delimit]
    omega
  simp only [verify, hx, firstFrame_delimit, afterFrame_delimit, ha, hb, hc, Option.isSome_some,
    Bool.true_and, check_iff hr hs ht hd ha hb hc]
  refine ⟨hw, hyes, ?_, ?_⟩
  · rw [hA, hB, hC]
    simpa [Finset.sum_range_succ, database] using hcost
  · have hrem : remaining (R, S, T, k) A B C = D := by
      funext j
      have hj := hsub j
      apply Eq.trans _ (Finset.sdiff_sdiff_eq_self hj)
      unfold remaining
      congr 1
      match j with
      | 0 => exact ea
      | 1 => exact eb
      | 2 => exact ec
      | _ + 3 => simp [database]
    rw [hrem]
    exact hno

private theorem sound {x w : List Bool} {i : TriangleQueryResilienceInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ TriangleQueryResilienceFeasible i := by
  obtain ⟨R, S, T, k⟩ := i
  obtain ⟨hr, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hs, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨ht, hd⟩ := decode_pair_fields hx₂
  simp only [verify, hx, Option.isSome_some, Bool.and_eq_true, true_and] at hv
  obtain ⟨ha, hb, hc, h⟩ := hv
  obtain ⟨A, ha⟩ := Option.isSome_iff_exists.mp ha
  obtain ⟨B, hb⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨C, hc⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨hw, hyes, hcost, hno⟩ := (check_iff hr hs ht hd ha hb hc).mp h
  refine ⟨hw, hyes, remaining (R, S, T, k) A B C, fun _ => Finset.sdiff_subset, ?_, hno⟩
  have bound (E : Finset (List ℕ)) (L : Rows) :
      (E \ (E \ (L.map fun e => [e.1, e.2]).toFinset)).card ≤ L.length := by
    rw [Finset.sdiff_sdiff_self_left]
    apply (Finset.card_le_card Finset.inter_subset_right).trans
    simpa using List.toFinset_card_le (L.map fun e => [e.1, e.2])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact (Nat.add_le_add (Nat.add_le_add (bound _ A) (bound _ B)) (bound _ C)).trans hcost

/-- **RESILIENCE OF THE TRIANGLE QUERY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem triangleQueryResilience_mem_NP :
    triangleQueryResilienceDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TriangleQueryResilienceInstance) x with
  | none => simp [triangleQueryResilienceDec, hx, verify]
  | some i =>
    simp only [triangleQueryResilienceDec, hx, decide_eq_true_eq, Polynomial.eval_X]
    exact ⟨fun ⟨hw, hf⟩ => complete hx hw hf, fun ⟨_, _, hv⟩ => sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience
