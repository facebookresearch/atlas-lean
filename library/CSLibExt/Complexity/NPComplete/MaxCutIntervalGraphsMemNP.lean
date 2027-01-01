/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionDefs
public import CSLibExt.Complexity.NPComplete.MaxCutDefs
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAX CUT on interval graphs belongs to NP

A certificate selects `K` distinct input edges forming a bipartite graph. The two graph
coloring checks validate the original edge list and the selection. A separate table records
closed intervals for just the input edge endpoints, since the binary vertex count may be
exponentially larger than the input. The table must represent both edges and nonedges exactly.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs

open MaxCut (MaxCutInstance MaxCutFeasible)
open IntervalGraphCompletion (IsIntervalGraph)

@[expose] public section

/-- An instance: the vertex count `n`, the edge list, and the bound `k`; this is the MAXIMUM
CUT instance type. -/
abbrev MaxCutIntervalGraphsInstance := MaxCutInstance

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is an interval graph, and `1 ≤ k ≤ |E|`. -/
def WellFormed (i : MaxCutIntervalGraphsInstance) : Prop :=
  MaxCut.WellFormed i ∧ IsIntervalGraph (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧
    1 ≤ i.2.2 ∧ i.2.2 ≤ i.2.1.length

/-- A partition `A = S`, `B = V - S` with at least `k` edges between the two sets (the MAXIMUM
CUT question). -/
def MaxCutIntervalGraphsFeasible (i : MaxCutIntervalGraphsInstance) : Prop :=
  MaxCutFeasible i

open Classical in
/-- MAX CUT on interval graphs as a decision problem over bitstrings. -/
noncomputable def maxCutIntervalGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MaxCutIntervalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ MaxCutIntervalGraphsFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open IntervalGraphCompletionLineGraphs (intersects interval_labels meets support)
open SimpleMaxCutCoBipartite (cut_of_bipartite bipartite_of_cut coords coords_eq occurs occurs_eq
  polyOccurs)
open GraphColoring.Verification (ok gcCheck sound complete witness_length_le isPolyTime_gcCheck)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Certificate := Edges × Edges × Edges × List Row

/-! ### Interval certificates on the support -/

private def agrees (E : Edges) (a b : Row) : Bool :=
  decide (a.1 = b.1) ||
    ((decide ((a.1, b.1) ∈ E) || decide ((b.1, a.1) ∈ E)) ==
      (!decide (b.2.2 < a.2.1) && !decide (a.2.2 < b.2.1)))

private def model (E : Edges) (L : List Row) : Bool :=
  E.all (fun e => decide (e.1 ∈ L.map Prod.fst) && decide (e.2 ∈ L.map Prod.fst)) &&
    L.all fun a => !decide (a.2.2 < a.2.1) && L.all (agrees E a)

private theorem model_iff (E : Edges) (L : List Row) : model E L = true ↔
    (∀ e ∈ E, e.1 ∈ L.map Prod.fst ∧ e.2 ∈ L.map Prod.fst) ∧
    ∀ a ∈ L, a.2.1 ≤ a.2.2 ∧ ∀ b ∈ L, a.1 ≠ b.1 →
      ((a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E ↔ meets a.2 b.2) := by
  have pair (a b : Row) : agrees E a b = true ↔ (a.1 ≠ b.1 →
      ((a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E ↔ meets a.2 b.2)) := by
    by_cases h : a.1 = b.1
    · simp [agrees, h]
    simp only [agrees, h, decide_false, Bool.false_or, beq_iff_eq, ne_eq, not_false_eq_true,
      true_implies]
    rw [Bool.eq_iff_iff]
    simp [meets]
  simp only [model, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, pair]

/-- Translate the table by `n`, reserving the first `n` point intervals for unlisted vertices.
If a key appears several times, all comparisons hold for any choice of its row. -/
private theorem model_sound {n : ℕ} {E : Edges} {L : List Row} (h : model E L) :
    IsIntervalGraph (edgeGraph n E) := by
  classical
  obtain ⟨hc, hp⟩ := (model_iff ..).mp h
  let D (u : Fin n) := u.val ∈ L.map Prod.fst
  have pick (u : Fin n) (hu : D u) : ∃ t : ℕ × ℕ, (u.val, t) ∈ L := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hu
    exact ⟨a.2, he ▸ ha⟩
  let f (u : Fin n) := if hu : D u then
      let t := (pick u hu).choose
      (n + t.1, n + t.2)
    else (u.val, u.val)
  have ordered (u : Fin n) : (f u).1 ≤ (f u).2 := by
    by_cases hu : D u
    · simpa only [f, dite_eq_left hu, Nat.add_le_add_iff_left] using
        (hp _ (pick u hu).choose_spec).1
    simp [f, hu]
  have missing (u v : Fin n) (hu : ¬D u) (huv : u ≠ v) :
      ¬(edgeGraph n E).Adj u v ∧ ¬meets (f u) (f v) := by
    constructor
    · intro he
      exact hu (he.2.elim (fun e => (hc _ e).1) (fun e => (hc _ e).2))
    · have hne := Fin.val_ne_of_ne huv
      by_cases hv : D v <;> simp [f, meets, hu, hv] <;> omega
  have le (u : Fin n) : ((f u).1 : ℝ) ≤ (f u).2 := Nat.cast_le.mpr (ordered u)
  refine ⟨fun u => (f u).1, fun u => (f u).2, le, fun u v huv => ?_⟩
  rw [intersects (le u) (le v), Nat.cast_le, Nat.cast_le]
  change (edgeGraph n E).Adj u v ↔ meets (f u) (f v)
  by_cases hu : D u
  · by_cases hv : D v
    · have hpair := (hp _ (pick u hu).choose_spec).2 _ (pick v hv).choose_spec
        (Fin.val_ne_of_ne huv)
      rw [edgeGraph, SimpleGraph.fromRel_adj, and_iff_right huv]
      simpa only [f, dite_eq_left hu, dite_eq_left hv, meets, Nat.add_le_add_iff_left] using hpair
    · obtain ⟨ha, hb⟩ := missing v u hv huv.symm
      exact iff_of_false (fun h => ha h.symm) (fun h => hb h.symm)
  · exact (missing u v hu huv).elim iff_of_false

private theorem short_model {n K : ℕ} {E : Edges} (he : MaxCut.WellFormed (n, E, K))
    (hi : IsIntervalGraph (edgeGraph n E)) :
    ∃ L : List Row, model E L = true ∧ L.length ≤ 2 * E.length ∧
      ∀ a ∈ L, a.1 < n ∧ a.2.1 < 2 * n ∧ a.2.2 < 2 * n := by
  obtain ⟨S, hS, hs⟩ := support (n := n) (E := E) he
  obtain ⟨t, ht, ht'⟩ := interval_labels hi
  let L := S.toList.map fun v => (v.val, t v)
  refine ⟨L, (model_iff ..).mpr ⟨?_, ?_⟩, by simpa [L] using hS, ?_⟩
  · intro e h
    obtain ⟨⟨u, hu, h₁⟩, v, hv, h₂⟩ := hs _ h
    simp only [L, List.map_map, Function.comp_def, List.mem_map, Finset.mem_toList]
    exact ⟨⟨u, hu, h₁.symm⟩, v, hv, h₂.symm⟩
  · intro a ha
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    refine ⟨(ht u).2.2, fun b hb hne => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    exact (and_iff_right huv).symm.trans (ht' u v huv)
  · intro a ha
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨u.isLt, (ht u).1, (ht u).2.1⟩

/-! ### The combined certificate and its size -/

private def accepts (n : ℕ) (E : Edges) (K : ℕ) (C T W : Edges) (L : List Row) : Bool :=
  (ok n n E C && model E L) && (decide (0 < K) && decide (T.length = K)) &&
    (ok n 2 T W && T.all fun e => decide (e ∈ E))

private theorem accepts_sound {n K : ℕ} {E C T W : Edges} {L : List Row}
    (h : accepts n E K C T W L) :
    WellFormed (n, E, K) ∧ MaxCutIntervalGraphsFeasible (n, E, K) := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hm⟩, hk, hl⟩, hw, hs⟩ := h
  have he := (sound hc).1
  obtain ⟨ht, hb⟩ := sound hw
  exact ⟨⟨he, model_sound hm, hk, hl.symm.le.trans (ht.1.length_le_of_subset fun _ => hs _)⟩,
    cut_of_bipartite he.1 ht hb hl hs⟩

private theorem accepts_complete {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : MaxCutIntervalGraphsFeasible (n, E, K)) :
    ∃ (C T W : Edges) (L : List Row), accepts n E K C T W L = true ∧
      (bitEncode (C, T, W, L)).length ≤ 128 * (x.length + 1) ^ 2 := by
  obtain ⟨he, hi, hk, -⟩ := hw
  obtain ⟨L, hm, hL, hb⟩ := short_model (n := n) (E := E) he hi
  obtain ⟨T, ht, hl, htw, htf⟩ := bipartite_of_cut he hf
  obtain ⟨W, hW, hwlen, hwb⟩ := complete (n := n) (K := 2) (es := T) htw htf
  obtain ⟨C, hC, hclen, hcb⟩ := complete (n := n) (K := n) (es := E) he
    ⟨SimpleGraph.Coloring.mk id fun {_ _} h => h.ne⟩
  refine ⟨C, T, W, L, ?_, ?_⟩
  · simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨hC, hm⟩, hk, hl⟩, hW, fun _ h => ht.subset h⟩
  have he' := decoded_middle_list_length_le hx
  have ht' := ht.length_le.trans he'
  have colorBound (A : Edges) {m : ℕ} (hm : m ≤ x.length) (ha : A.length = m)
      (hb : ∀ p ∈ A, p.1 < 2 * m ∧ p.2 < 2 * m) :
      (bitEncode A).length ≤ x.length * (12 * x.length + 3) := by
    refine (witness_length_le A _ hb).trans (Nat.mul_le_mul (ha.le.trans hm) ?_)
    omega
  have bc := colorBound C he' hclen hcb
  have bw := colorBound W ht' hwlen hwb
  -- Bound even a rank from the full interval representation by the width of the vertex count.
  have size (a : ℕ) (ha : a < 2 * n) : a.size ≤ x.length + 2 := by
    have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat,
      show decodeNat (firstFrame x) = n from Option.some.inj (decode_pair_fields hx).1] at hn
    have := length_frames x
    have hn' := Nat.size_le.mp (show n.size ≤ x.length + 1 by omega)
    rw [Nat.size_le, pow_succ]
    omega
  have records {α : Type} [BitstringEncoding α] (A : List α) (m k : ℕ) (ha : A.length ≤ m)
      (hk : ∀ a ∈ A, (bitEncode a).length ≤ k) : (bitEncode A).length ≤ m * (2 * k + 1) := by
    change ((A.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    refine (List.sum_le_length_nsmul _ (2 * k + 1) ?_).trans ?_
    · intro z hz
      obtain ⟨a, h, rfl⟩ := List.mem_map.mp hz
      simpa only [Function.comp_apply, length_delimit] using Nat.add_le_add_right
        (Nat.mul_le_mul_left 2 (hk a h)) 1
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ha
  have bt := records T x.length (3 * (x.length + 2) + 1) ht' fun e h => by
    obtain ⟨h₁, h₂, -⟩ := he.2 e (ht.subset h)
    change e.1 < n at h₁
    change e.2 < n at h₂
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := size e.1 (by omega)
    have := size e.2 (by omega)
    omega
  have bl := records L (2 * x.length) (5 * (x.length + 2) + 2)
      (hL.trans (Nat.mul_le_mul_left 2 he')) fun a h => by
    obtain ⟨hv, hu, hw⟩ := hb a h
    have := size a.1 (by omega)
    have := size _ hu
    have := size _ hw
    change (delimit (bitEncode a.1) ++ bitEncode a.2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  change (delimit (bitEncode C) ++ (delimit (bitEncode T) ++
    (delimit (bitEncode W) ++ bitEncode L))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-! ### Reading arbitrary bit strings -/

private abbrev Bits := List Bool

private def hasRow (L v : Bits) : Bool :=
  anyF (fun i a => decide (decodeNat (firstFrame a) = decodeNat i)) v L

private def rawPair (ctx b : Bits) : Bool :=
  let E := firstFrame ctx
  let a := afterFrame ctx
  let u := firstFrame a
  let v := firstFrame b
  let t := coords (afterFrame a)
  let s := coords (afterFrame b)
  decide (decodeNat u = decodeNat v) ||
    ((occurs E (delimit u ++ v) || occurs E (delimit v ++ u)) ==
      (!decide (s.2 < t.1) && !decide (t.2 < s.1)))

private def rawRow (ctx a : Bits) : Bool :=
  let t := coords (afterFrame a)
  !decide (t.2 < t.1) && allF rawPair (delimit (firstFrame ctx) ++ a) (afterFrame ctx)

private def rawModel (E L : Bits) : Bool :=
  allF (fun l e => hasRow l (firstFrame e) && hasRow l (afterFrame e)) L E &&
    allF rawRow (delimit E ++ L) L

private theorem rawModel_eq {E L : Bits} {es : Edges} {rows : List Row}
    (he : bitDecode E = some es) (hl : bitDecode L = some rows) : rawModel E L = model es rows := by
  have lookup (v : Bits) : hasRow L v = decide (decodeNat v ∈ rows.map Prod.fst) := by
    unfold hasRow
    rw [anyF_decode (Q := fun a => decide (a.1 = decodeNat v)) hl, Bool.eq_iff_iff]
    · simp [List.any_eq_true]
    · intro a r ha
      rw [show decodeNat (firstFrame a) = r.1 from Option.some.inj (decode_pair_fields ha).1]
  unfold rawModel model
  congr 1
  · refine allF_decode he fun e p hp => ?_
    rw [lookup, lookup, Option.some.inj (decode_pair_fields hp).1,
      Option.some.inj (decode_pair_fields hp).2]
  · refine allF_decode hl fun a r ha => ?_
    obtain ⟨hu, ht⟩ := decode_pair_fields ha
    simp only [rawRow, firstFrame_delimit, afterFrame_delimit, coords_eq ht]
    congr 1
    refine allF_decode hl fun b q hb => ?_
    obtain ⟨hv, hs⟩ := decode_pair_fields hb
    simp only [rawPair, agrees, firstFrame_delimit, afterFrame_delimit, occurs_eq he,
      coords_eq ht, coords_eq hs]
    simp only [coords, firstFrame_delimit, afterFrame_delimit, Option.some.inj hu,
      Option.some.inj hv]

/-- `C` validates the input graph, `T` selects the cut edges with coloring `W`, and `L`
represents the interval graph. Validate both encodings before using any of their fields. -/
private def verify (q : Bits × Bits) : Bool :=
  let x := q.1
  let w := q.2
  let n := firstFrame x
  let E := firstFrame (afterFrame x)
  let k := afterFrame (afterFrame x)
  let C := firstFrame w
  let T := firstFrame (afterFrame w)
  let W := firstFrame (afterFrame (afterFrame w))
  let L := afterFrame (afterFrame (afterFrame w))
  (bitDecode (α := MaxCutInstance) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    ((gcCheck (delimit n ++ (delimit E ++ n)) C && rawModel E L) &&
      (decide (decodeNat [] < decodeNat k) && frameCountEq k T) &&
      (gcCheck (delimit n ++ (delimit T ++ bitEncode (2 : ℕ))) W && allF occurs E T))

private theorem verify_eq {x w : Bits} {n K : ℕ} {E C T W : Edges} {L : List Row}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, T, W, L)) :
    verify (x, w) = accepts n E K C T W L := by
  obtain ⟨hn, hi⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hi
  obtain ⟨hc, htw⟩ := decode_pair_fields hw
  obtain ⟨ht, hwl⟩ := decode_pair_fields htw
  obtain ⟨hw', hl⟩ := decode_pair_fields hwl
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, rawModel_eq he hl,
    frameCountEq_decode ht, Option.some.inj hk, gcCheck, accepts,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    hn, he, ht, hc, hw', bitDecode_bitEncode, Option.bind_some, Option.map_some]
  rw [allF_decode (Q := fun e => decide (e ∈ E)) ht fun _ _ h => by rw [occurs_eq he, coords_eq h]]
  rfl

/-! ### Polynomial time -/

private theorem polyRawModel {E L : Bits → Bits} (he : IsPolyTime E) (hl : IsPolyTime L) :
    IsPolyTime fun z => rawModel (E z) (L z) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have has {l v : Bits → Bits} (h : IsPolyTime l) (hv : IsPolyTime v) :
      IsPolyTime fun z => hasRow (l z) (v z) :=
    polyAnyF (polyNatEq (g.comp f) f) hv h
  have pair : IsPolyTime fun z => rawPair (firstFrame z) (afterFrame z) := by
    have e := f.comp f
    have a := f.comp g
    have u := a.comp f
    have v := g.comp f
    have t := a.comp g
    have s := g.comp g
    have edge := combine Bool.or (polyOccurs e (polyPack u v)) (polyOccurs e (polyPack v u))
    have overlap := combine Bool.and (polyNotB (polyNatLt (s.comp g) (t.comp f)))
      (polyNotB (polyNatLt (t.comp g) (s.comp f)))
    exact combine Bool.or (polyNatEq u v) (combine (· == ·) edge overlap)
  have row : IsPolyTime fun z => rawRow (firstFrame z) (afterFrame z) := by
    have t := g.comp g
    exact combine Bool.and (polyNotB (polyNatLt (t.comp g) (t.comp f)))
      (polyAllF pair (polyPack (f.comp f) g) (f.comp g))
  exact combine Bool.and (polyAllF (combine Bool.and (has f (g.comp f)) (has f (g.comp g))) hl he)
    (polyAllF row (polyPack he hl) hl)

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp bits
  have w := g.comp bits
  have n := x.comp f
  have e := (x.comp g).comp f
  have k := (x.comp g).comp g
  have t := (w.comp g).comp f
  have wl := (w.comp g).comp g
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have edges := polyDecodable_list pair
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat pair)
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod edges polyDecodable_nat)
  have cert := polyDecodable_prod edges (polyDecodable_prod edges (polyDecodable_prod edges rows))
  have input := (polyPair (polyPack n (polyPack e n)) (w.comp f)).comp isPolyTime_gcCheck
  have cut := (polyPair (polyPack n (polyPack t (polyConst (bitEncode (2 : ℕ)))))
    (wl.comp f)).comp isPolyTime_gcCheck
  have sub := polyAllF (P := occurs) (polyOccurs f g) e t
  have graph := combine Bool.and input (polyRawModel e (wl.comp g))
  have threshold := combine Bool.and (polyNatLt (polyConst []) k) (polyFrameCountEq k t)
  have checks := combine Bool.and (combine Bool.and graph threshold) (combine Bool.and cut sub)
  apply polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) checks)
  rintro ⟨a, b⟩
  change verify (unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)),
    unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = verify (a, b)
  rw [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, unframeBits_encode]

/-- **MAX CUT on interval graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maxCutIntervalGraphs_mem_NP :
    maxCutIntervalGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 128 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  unfold maxCutIntervalGraphsDec
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [verify, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, T, W, L, h, hb⟩ := accepts_complete hx hw hf
      exact ⟨bitEncode (C, T, W, L), by simpa using hb,
        (verify_eq hx (bitDecode_bitEncode _)).trans h⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨C, T, W, L⟩ := c
        exact accepts_sound ((verify_eq hx hw).symm.trans h)

end MetaMathlibExt.Complexity.NPComplete.MaxCutIntervalGraphs
