/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeLineGraphsSatDecPolyManyOneRedSteinerTreeLineGraphs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.SteinerTreeMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.LineGraphRoots

/-!
# STEINER TREE IN GRAPHS with unit weights for line graphs belongs to NP

The language is the intersection of STEINER TREE IN GRAPHS, which belongs to NP by
`MetaMathlibExt.Complexity.NPComplete.SteinerTree.steinerTree_mem_NP`, with the instances whose
edges have weight 1 and endpoints below the vertex count, whose graph is a line graph, and whose
vertex count and budget are positive.

The vertex count is binary, so listing a root edge for every vertex can cost exponentially many
bits. A short witness needs rows only for the endpoints of input edges. The verifier rules out
loops and checks that distinct vertex labels have distinct root edges, with a common endpoint
exactly for adjacent vertices. Repeated labels are harmless: choose one row per listed vertex.
Unlisted vertices are isolated and receive fresh root edges. Conversely the root vertices used
by the edges of a line graph representation can be numbered below twice the input vertex count.

Source: derived here. The sparse verifier adapts the frame scans of
`CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeLineGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible
  steinerTreeDec steinerTree_mem_NP)
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph (size_decodeNat_le
  length_encode_list_le)
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphs
  (isLineGraph_of_pairs)
open MetaMathlibExt.LineGraphRoots (exists_mem_sym2_mk_iff
  exists_pairs_of_isLineGraph exists_endpoint_support extend_line_labels)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Pair := ℕ × ℕ

private abbrev Edge := ℕ × ℕ × ℕ

/-- Vertex label and root edge. -/
private abbrev Row := ℕ × Pair

/-! ### The restriction as a separate language -/

/-- The conditions that the restriction adds, with the parent's endpoint bounds. -/
private def Shape (i : SteinerTreeInstance) : Prop :=
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.2.2 = 1) ∧
    MetaMathlibExt.SimpleGraph.IsLineGraph (SteinerTree.Graph i i.2.1) ∧ 0 < i.2.2.2 ∧ 0 < i.1

open Classical in
private noncomputable def shapeDec : DecisionProblem := fun x =>
  match bitDecode (α := SteinerTreeInstance) x with
  | some i => decide (Shape i)
  | none => false

private theorem dec_eq_inf :
    steinerTreeLineGraphsDec = fun x => steinerTreeDec x && shapeDec x := by
  classical
  funext x
  unfold steinerTreeLineGraphsDec steinerTreeDec shapeDec
  cases bitDecode (α := SteinerTreeInstance) x with
  | none => rfl
  | some i =>
    change decide (WellFormed i ∧ SteinerTreeFeasible i) =
      (decide (SteinerTree.WellFormed i ∧ SteinerTreeFeasible i) && decide (Shape i))
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      decide_eq_true_eq, WellFormed, Shape]
    constructor
    · rintro ⟨⟨hw, hu, hg, hk, hn⟩, hf⟩
      exact ⟨⟨hw, hf⟩, fun e he => ⟨(hw.2.1 e he).1, (hw.2.1 e he).2.1, hu e he⟩, hg, hk, hn⟩
    · rintro ⟨⟨hw, hf⟩, hb, hg, hk, hn⟩
      exact ⟨⟨hw, fun e he => (hb e he).2.2, hg, hk, hn⟩, hf⟩

/-! ### The decoded check -/

private def pr (e : Edge) : Pair := (e.1, e.2.1)

private def listed (E : List Edge) (u v : ℕ) : Prop := (u, v) ∈ E.map pr ∨ (v, u) ∈ E.map pr

private def oriented (u v : ℕ) (e : Edge) : Bool :=
  decide (u = e.1) && decide (v = e.2.1) || decide (v = e.1) && decide (u = e.2.1)

private theorem any_oriented (E : List Edge) (u v : ℕ) :
    E.any (oriented u v) = true ↔ listed E u v := by
  simp only [List.any_eq_true, oriented, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    listed, List.mem_map, pr, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact Or.inl ⟨e, he, h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨e, he, h₁.symm, h₂.symm⟩
  · rintro (⟨e, he, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩)
    · exact ⟨e, he, Or.inl ⟨h₁.symm, h₂.symm⟩⟩
    · exact ⟨e, he, Or.inr ⟨h₁.symm, h₂.symm⟩⟩

private def keyed (L : List Row) (u : ℕ) : Bool := L.any fun x => decide (u = x.1)

private def edgeOk (n : ℕ) (L : List Row) (e : Edge) : Bool :=
  decide (e.1 < n) && decide (e.2.1 < n) && decide (e.2.2 = 1) && keyed L e.1 && keyed L e.2.1

/-- For distinct labels, require different root edges and verify input adjacency exactly. -/
private def test (x y : Row) (edge : Bool) : Bool :=
  let a := x.2
  let b := y.2
  let ac := decide (a.1 = b.1)
  let ad := decide (a.1 = b.2)
  let bc := decide (a.2 = b.1)
  let bd := decide (a.2 = b.2)
  decide (x.1 = y.1) || (!(ac && bd || ad && bc) && (edge == (ac || ad || bc || bd)))

private def check (n K : ℕ) (E : List Edge) (L : List Row) : Bool :=
  !decide (n = 0) && !decide (K = 0) && E.all (edgeOk n L) &&
    L.all fun x => !decide (x.2.1 = x.2.2) && L.all fun y =>
      test x y (E.any (oriented x.1 y.1))

private def validPair (a b : Pair) (edge : Prop) : Prop :=
  s(a.1, a.2) ≠ s(b.1, b.2) ∧ (edge ↔ ∃ t, t ∈ s(a.1, a.2) ∧ t ∈ s(b.1, b.2))

private theorem test_iff (x y : Row) (E : List Edge) :
    test x y (E.any (oriented x.1 y.1)) = true ↔
      (x.1 ≠ y.1 → validPair x.2 y.2 (listed E x.1 y.1)) := by
  simp only [test, validPair, exists_mem_sym2_mk_iff, Sym2.eq_iff, ne_eq,
    Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, beq_iff_eq, decide_eq_true_eq]
  have he := any_oriented E x.1 y.1
  grind

private theorem check_iff (n K : ℕ) (E : List Edge) (L : List Row) :
    check n K E L = true ↔
      0 < n ∧ 0 < K ∧
      (∀ e ∈ E, e.1 < n ∧ e.2.1 < n ∧ e.2.2 = 1 ∧ (∃ x ∈ L, e.1 = x.1) ∧ ∃ y ∈ L, e.2.1 = y.1) ∧
      ∀ x ∈ L, x.2.1 ≠ x.2.2 ∧ ∀ y ∈ L, x.1 ≠ y.1 → validPair x.2 y.2 (listed E x.1 y.1) := by
  simp only [check, edgeOk, keyed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.pos_iff_ne_zero, List.all_eq_true, List.any_eq_true, decide_eq_true_eq, test_iff,
    and_assoc, ne_eq]

/-! ### Soundness -/

private theorem adj {n : ℕ} {E : List Edge} {R : List ℕ} {K : ℕ} (u v : Fin n) (h : u ≠ v) :
    (SteinerTree.Graph (n, E, R, K) E).Adj u v ↔ listed E u v :=
  (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right h)

/-- Choosing a single row per listed vertex is enough, even if a certificate repeats labels. -/
private theorem extend_rows {n : ℕ} {E : List Edge} {L : List Row}
    (hc : ∀ e ∈ E, (∃ x ∈ L, e.1 = x.1) ∧ ∃ y ∈ L, e.2.1 = y.1)
    (hl : ∀ x ∈ L, x.2.1 ≠ x.2.2 ∧
      ∀ y ∈ L, x.1 ≠ y.1 → validPair x.2 y.2 (listed E x.1 y.1)) :
    ∃ f : Fin n → Pair, (∀ v, (f v).1 ≠ (f v).2) ∧
      ∀ u v, u ≠ v → validPair (f u) (f v) (listed E u v) := by
  have cover : ∀ e ∈ E.map pr, (∃ x ∈ L, e.1 = x.1) ∧ ∃ y ∈ L, e.2 = y.1 := by
    intro e he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
    exact hc z hz
  obtain ⟨m, f, hf⟩ := extend_line_labels (n := n) cover (fun z => z.1 + z.2)
    (fun a => (a, a + 1))
  refine ⟨f, fun v => ?_, fun u v huv => ?_⟩
  · rcases hf v with ⟨hv, -⟩ | ⟨-, hv⟩
    · exact (hl _ hv).1
    · simp [hv]
  · have hn := Fin.val_ne_of_ne huv
    rcases hf u with ⟨hu, hsu⟩ | ⟨hu, hfu⟩ <;> rcases hf v with ⟨hv, hsv⟩ | ⟨hv, hfv⟩
    · exact (hl _ hu).2 _ hv hn
    · have he : ¬listed E u v := fun h => h.elim (hv u).2 (hv u).1
      simp only [validPair, he, hfv, exists_mem_sym2_mk_iff, ne_eq, Sym2.eq_iff, false_iff]
      omega
    · have he : ¬listed E u v := fun h => h.elim (hu v).1 (hu v).2
      simp only [validPair, he, hfu, exists_mem_sym2_mk_iff, ne_eq, Sym2.eq_iff, false_iff]
      omega
    · have he : ¬listed E u v := fun h => h.elim (hu v).1 (hu v).2
      simp only [validPair, he, hfu, hfv, exists_mem_sym2_mk_iff, ne_eq, Sym2.eq_iff, false_iff]
      omega

private theorem sound {n K : ℕ} {E : List Edge} {R : List ℕ} {L : List Row}
    (h : check n K E L = true) : Shape (n, E, R, K) := by
  obtain ⟨hn, hk, he, hl⟩ := (check_iff ..).mp h
  obtain ⟨f, hf, hp⟩ := extend_rows (n := n) (fun e h => (he e h).2.2.2) hl
  refine ⟨fun e h => ⟨(he e h).1, (he e h).2.1, (he e h).2.2.1⟩, ?_, hk, hn⟩
  exact isLineGraph_of_pairs f hf (fun u v huv => (hp u v huv).1)
    (fun u v huv => (adj u v huv).trans (hp u v huv).2)

/-! ### Completeness and certificate length -/

private theorem short {x : List Bool} {n K : ℕ} {E : List Edge} {R : List ℕ}
    (hx : bitDecode x = some (n, E, R, K)) {L : List Row} (hl : L.length ≤ 2 * E.length)
    (hl' : ∀ z ∈ L, z.1 < n ∧ z.2.1 < 2 * n ∧ z.2.2 < 2 * n) :
    (bitEncode L).length ≤ 64 * (x.length + 1) ^ 2 := by
  have hm := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← (show decodeNat p = n from Option.some.inj hp), List.length_append, length_delimit]
    have := size_decodeNat_le p
    omega
  have hs (a : ℕ) (ha : a < 2 * n) : a.size ≤ x.length + 2 := by
    apply Nat.size_le.mpr
    rw [show x.length + 2 = x.length + 1 + 1 from rfl, pow_succ]
    have := Nat.size_le.mp hn
    omega
  have hL : (bitEncode L).length ≤ L.length * (2 * (5 * (x.length + 2) + 2) + 1) := by
    apply length_encode_list_le
    intro z hz
    obtain ⟨hv, ha, hb⟩ := hl' z hz
    have := hs _ (show z.1 < 2 * n by omega)
    have := hs _ ha
    have := hs _ hb
    change (delimit (bitEncode z.1) ++ bitEncode z.2).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode]
    omega
  have hlB := hL.trans (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 hm)))
  nlinarith [Nat.zero_le (x.length ^ 2)]

private theorem complete {x : List Bool} {n K : ℕ} {E : List Edge} {R : List ℕ}
    (hx : bitDecode x = some (n, E, R, K)) (h : Shape (n, E, R, K)) :
    ∃ L : List Row, check n K E L = true ∧ (bitEncode L).length ≤ 64 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨hb, hg, hk, hn⟩ := h
  obtain ⟨S, hS, hs⟩ := exists_endpoint_support (n := n) E Prod.fst (fun e => e.2.1)
    fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨p, hp, hr⟩ := exists_pairs_of_isLineGraph hg
  let row (v : Fin n) : Row := (v.val, p v)
  let L := S.toList.map row
  have mem (v : Fin n) (hv : v ∈ S) : row v ∈ L :=
    List.mem_map_of_mem (Finset.mem_toList.mpr hv)
  refine ⟨L, (check_iff ..).mpr ⟨hn, hk, ?_, ?_⟩, ?_⟩
  · intro e h
    obtain ⟨⟨u, hu, h₁⟩, v, hv, h₂⟩ := hs e h
    exact ⟨(hb e h).1, (hb e h).2.1, (hb e h).2.2, ⟨_, mem u hu, h₁⟩, _, mem v hv, h₂⟩
  · intro a ha
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    refine ⟨(hp u).2.2, ?_⟩
    intro b h' hne
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h'
    have huv : u ≠ v := fun e => hne (congrArg Fin.val e)
    obtain ⟨hd, hs'⟩ := hr u v huv
    exact ⟨hd, (adj (R := R) (K := K) u v huv).symm.trans hs'⟩
  · refine short hx ?_ ?_
    · simpa [L] using hS
    · intro z hz
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hz
      exact ⟨v.isLt, (hp v).1, (hp v).2.1⟩

/-! ### Running the check on arbitrary encodings -/

private abbrev Bits := List Bool

-- The weighted edges and the witness rows both encode triples of natural numbers.
private def readTriple (e : Bits) : ℕ × ℕ × ℕ :=
  (decodeNat (firstFrame e), decodeNat (firstFrame (afterFrame e)),
    decodeNat (afterFrame (afterFrame e)))

private def hasKey (v x : Bits) : Bool := decide (decodeNat v = decodeNat (firstFrame x))

/-- The context carries the vertex count followed by the rows. -/
private def edgeRaw (c e : Bits) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (firstFrame (afterFrame e)) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame (afterFrame e)) = decodeNat [true]) &&
    anyF hasKey (firstFrame e) (afterFrame c) &&
    anyF hasKey (firstFrame (afterFrame e)) (afterFrame c)

private def sameEdge (p e : Bits) : Bool :=
  oriented (decodeNat (firstFrame p)) (decodeNat (afterFrame p)) (readTriple e)

/-- The context carries the input edge list followed by the first row. -/
private def compareRows (c y : Bits) : Bool :=
  let x := afterFrame c
  test (readTriple x) (readTriple y)
    (anyF sameEdge (delimit (firstFrame x) ++ firstFrame y) (firstFrame c))

/-- The context carries the input edge list followed by the rows. -/
private def rowCheck (c x : Bits) : Bool :=
  !decide ((readTriple x).2.1 = (readTriple x).2.2) &&
    allF compareRows (delimit (firstFrame c) ++ x) (afterFrame c)

private def fields (N E K L : Bits) : Bool :=
  !N.isEmpty && !K.isEmpty && allF edgeRaw (delimit N ++ L) E &&
    allF rowCheck (delimit E ++ L) L

private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := SteinerTreeInstance) x).isSome && (bitDecode (α := List Row) w).isSome &&
    fields (firstFrame x) (firstFrame (afterFrame x))
      (afterFrame (afterFrame (afterFrame x))) w

private theorem readTriple_eq {e : Bits} {a : ℕ × ℕ × ℕ} (he : bitDecode e = some a) :
    readTriple e = a := by
  obtain ⟨h, h'⟩ := decode_pair_fields he
  obtain ⟨hp, ht⟩ := decode_pair_fields h'
  exact Prod.ext (Option.some.inj h) (Prod.ext (Option.some.inj hp) (Option.some.inj ht))

private theorem keyed_eq {L v : Bits} {l : List Row} {u : ℕ} (hl : bitDecode L = some l)
    (hv : decodeNat v = u) : anyF hasKey v L = keyed l u :=
  anyF_decode hl fun x a hx => by
    simp only [hasKey, hv, Option.some.inj (decode_pair_fields hx).1]

private theorem edgeRaw_eq {N L e : Bits} {n : ℕ} {l : List Row} {p : Edge}
    (hn : bitDecode (α := ℕ) N = some n) (hl : bitDecode L = some l)
    (he : bitDecode e = some p) : edgeRaw (delimit N ++ L) e = edgeOk n l p := by
  obtain ⟨hu, hvw⟩ := decode_pair_fields he
  obtain ⟨hv, hw⟩ := decode_pair_fields hvw
  simp only [edgeRaw, edgeOk, firstFrame_delimit, afterFrame_delimit,
    keyed_eq hl (Option.some.inj hu), keyed_eq hl (Option.some.inj hv), Option.some.inj hu,
    Option.some.inj hv, Option.some.inj hw, Option.some.inj hn]
  rfl

private theorem rowCheck_eq {E L x : Bits} {es : List Edge} {l : List Row} {a : Row}
    (he : bitDecode E = some es) (hl : bitDecode L = some l) (hx : bitDecode x = some a) :
    rowCheck (delimit E ++ L) x = (!decide (a.2.1 = a.2.2) && l.all fun b =>
      test a b (es.any (oriented a.1 b.1))) := by
  simp only [rowCheck, firstFrame_delimit, afterFrame_delimit, readTriple_eq hx]
  congr 1
  refine allF_decode hl fun y b hy => ?_
  have aux : anyF sameEdge (delimit (firstFrame x) ++ firstFrame y) E =
      es.any (oriented a.1 b.1) := by
    refine anyF_decode he fun e p hp => ?_
    rw [sameEdge, readTriple_eq hp]
    simp only [firstFrame_delimit, afterFrame_delimit,
      Option.some.inj (decode_pair_fields hx).1, Option.some.inj (decode_pair_fields hy).1]
  simp only [compareRows, firstFrame_delimit, afterFrame_delimit, readTriple_eq hx,
    readTriple_eq hy, aux]

private theorem verify_eq {x w : Bits} {n K : ℕ} {E : List Edge} {R : List ℕ} {L : List Row}
    (hx : bitDecode x = some (n, E, R, K)) (hw : bitDecode w = some L) :
    verify (x, w) = check n K E L := by
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨he, htail⟩ := decode_pair_fields hrest
  obtain ⟨-, hk⟩ := decode_pair_fields htail
  have hzn : (firstFrame x).isEmpty = decide (n = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← Option.some.inj hn,
      decodeNat_eq_zero_iff]
  have hzk : (afterFrame (afterFrame (afterFrame x))).isEmpty = decide (K = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← Option.some.inj hk,
      decodeNat_eq_zero_iff]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields, check, hzn, hzk]
  rw [allF_decode he fun e p hp => edgeRaw_eq hn hw hp,
    allF_decode hw fun z a ha => rowCheck_eq he hw ha]

/-! ### Polynomial time -/

private theorem polyCompareRows :
    IsPolyTime fun s => compareRows (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have he : IsPolyTime fun s => sameEdge (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (f.comp f) (g.comp f))
        (polyNatEq (f.comp g) ((g.comp g).comp f)))
      (combine Bool.and (polyNatEq (f.comp g) (g.comp f))
        (polyNatEq (f.comp f) ((g.comp g).comp f)))
  -- First row in the context; second row in the payload.
  have x := f.comp g
  have y := g
  have p := polyPack (x.comp f) (y.comp f)
  have edge := polyAnyF he p (f.comp f)
  have a := x.comp g
  have b := y.comp g
  have ac := polyNatEq (a.comp f) (b.comp f)
  have ad := polyNatEq (a.comp f) (b.comp g)
  have bc := polyNatEq (a.comp g) (b.comp f)
  have bd := polyNatEq (a.comp g) (b.comp g)
  have diff := polyNotB (combine Bool.or (combine Bool.and ac bd) (combine Bool.and ad bc))
  have share := combine Bool.or (combine Bool.or (combine Bool.or ac ad) bc) bd
  exact combine Bool.or (polyNatEq (x.comp f) (y.comp f))
    (combine Bool.and diff (combine (· == ·) edge share))

private theorem polyFields {N E K L : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime K) (hl : IsPolyTime L) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (L s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have key : IsPolyTime fun s => hasKey (firstFrame s) (afterFrame s) := polyNatEq f (g.comp f)
  have eu := g.comp f
  have ev := (g.comp g).comp f
  have ew := (g.comp g).comp g
  have cn := f.comp f
  have cl := f.comp g
  have edge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt eu cn) (polyNatLt ev cn)) (polyNatEq ew (polyConst [true])))
      (polyAnyF key eu cl)) (polyAnyF key ev cl)
  have a := g.comp g
  have ok := polyNotB (polyNatEq (a.comp f) (a.comp g))
  have row : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and ok (polyAllF polyCompareRows (polyPack (f.comp f) g) (f.comp g))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (hn.comp polyIsEmpty)) (polyNotB (hk.comp polyIsEmpty)))
    (polyAllF edge (polyPack hn hl) he)) (polyAllF row (polyPack he hl) hl)

private theorem polyVerify : IsPolyTime verify := by
  have nat := polyDecodable_nat
  have edge := polyDecodable_prod nat (polyDecodable_prod nat nat)
  have inst := polyDecodable_prod nat (polyDecodable_prod (polyDecodable_list edge)
    (polyDecodable_prod (polyDecodable_list nat) nat))
  have rows := polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat nat))
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have i := x.comp polyAfterFrame
  have h := polyFields (x.comp polyFirstFrame) (i.comp polyFirstFrame)
    ((i.comp polyAfterFrame).comp polyAfterFrame) w
  have dec := combine Bool.and (inst _ x) (rows _ w)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw (combine Bool.and dec h)
  rintro ⟨a, b⟩
  change verify (StreamScan.unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)),
    StreamScan.unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = _
  rw [firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode,
    StreamScan.unframeBits_encode]

private theorem shapeDec_mem_NP : shapeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  unfold shapeDec
  cases hx : bitDecode (α := SteinerTreeInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, E, R, K⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · intro hs
      obtain ⟨L, h, hb⟩ := complete hx hs
      exact ⟨bitEncode L, by simpa using hb, (verify_eq hx (bitDecode_bitEncode _)).trans h⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some L => exact sound ((verify_eq hx hw).symm.trans hv)

/-- **STEINER TREE IN GRAPHS with unit weights belongs to NP for line graphs.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem steinerTreeLineGraphs_mem_NP :
    steinerTreeLineGraphsDec ∈ Cslib.Complexity.NP := by
  rw [dec_eq_inf]
  exact Cslib.Complexity.and_mem_NP steinerTree_mem_NP shapeDec_mem_NP

/-! ### Checks on the private shape verifier -/

-- A path with many isolated vertices: only the three edge endpoints get rows.
example : verify (bitEncode ((2 ^ 64, [(0, 1, 1), (1, 2, 1)], [0, 2], 2) : SteinerTreeInstance),
    bitEncode ([(0, (0, 1)), (1, (1, 2)), (2, (2, 3))] : List Row)) = true := by
  rw [verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A zero budget is rejected.
example : check 3 0 [(0, 1, 1), (1, 2, 1)] [(0, (0, 1)), (1, (1, 2)), (2, (2, 3))] = false := by
  decide

-- Edge weights other than 1 are rejected.
example : check 2 1 [(0, 1, 2)] [(0, (0, 1)), (1, (1, 2))] = false := by
  decide

-- Two vertices cannot name the same root edge, even in reverse order.
example : check 2 1 [(0, 1, 1)] [(0, (0, 1)), (1, (1, 0))] = false := by
  decide

-- Root edges sharing an endpoint force an input edge.
example : check 2 1 [] [(0, (0, 1)), (1, (1, 2))] = false := by
  decide

-- Every endpoint of an input edge needs a row.
example : check 3 1 [(0, 1, 1), (1, 2, 1)] [(0, (0, 1)), (1, (1, 2))] = false := by
  decide

-- An endpoint outside the vertex range is rejected.
example : check 2 1 [(0, 2, 1)] [(0, (0, 1)), (2, (1, 2))] = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeLineGraphs
