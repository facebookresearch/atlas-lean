/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM CUT belongs to NP

This module proves `maxCut_mem_NP`. A certificate for an instance `(n, E, K)` has two parts.

* A certificate of GRAPH COLORING for the instance `(n, E, n)`, checked by the verifier
  `GraphColoring.Verification.gcCheck`. MAXIMUM CUT and GRAPH COLORING define well-formed edge
  lists alike, and every graph on `n` vertices is `n`-colorable, so `(n, E, n)` is a yes-instance
  of GRAPH COLORING exactly when `(n, E, K)` is well formed (`gc_complete`, `gc_sound`).
* A side `S`, a list of vertices, and a list `B` of Booleans, one for each edge, that marks the
  edges of a cut. The check `check` asks that the vertices of `S` are below `n`, that `B` has one
  entry for each edge, that each marked edge has exactly one endpoint in `S`, and that exactly `K`
  edges are marked. The marked edges form a sublist of `E` (`check_sound`). A feasible instance
  passes with `K` edges of a cut and, as `S`, the endpoints of edges that lie in a side of that
  cut, so the certificate is short (`check_complete`).

`checkRaw` reads the check on the raw input with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`, and a finite-state scan writes one frame for each
marked edge, which `frameCountEq` counts (`marks`).

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyCombinePair)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Well-formedness through GRAPH COLORING

MAXIMUM CUT has the instances and the well-formedness of GRAPH COLORING, and every graph on `n`
vertices is `n`-colorable. So an instance `(n, E, K)` is well formed exactly when `(n, E, n)` is a
yes-instance of GRAPH COLORING, whose certificates `gcCheck` checks. Sibling membership proofs for
problems on the instances of GRAPH COLORING repeat this glue (`reduce`, `reduce_decode`,
`gc_complete`, `gc_sound`), which could become one shared lemma.
-/

-- The raw GRAPH COLORING instance `(n, E, n)` of a raw instance `(n, E, K)`.
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

-- Decoding a pair whose first field is framed.
private theorem decode_delimit_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) :
    bitDecode (α := α × β) (delimit p ++ r) =
      (bitDecode (α := α) p).bind fun a => (bitDecode (α := β) r).map fun b => (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases bitDecode (α := α) p <;> cases bitDecode (α := β) r <;> rfl

private theorem reduce_decode {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := MaxCutInstance) x = some (n, E, K)) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (n, E, n) := by
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨q, t, rfl, hq, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  simp only [reduce, firstFrame_delimit, afterFrame_delimit]
  rw [decode_delimit_append, hp, decode_delimit_append, hq, hp]
  rfl

private theorem length_reduce_le (x : List Bool) : (reduce x).length ≤ 2 * x.length + 2 := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  simp only [reduce, List.length_append, length_delimit]
  omega

-- A well-formed instance gives a yes-instance of GRAPH COLORING.
private theorem gc_complete {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := MaxCutInstance) x = some (n, E, K)) (hw : WellFormed (n, E, K)) :
    GraphColoring.graphColoringDec (reduce x) = true := by
  classical
  unfold GraphColoring.graphColoringDec
  rw [reduce_decode hx]
  simp only [decide_eq_true_eq]
  refine ⟨hw, ?_⟩
  unfold GraphColoring.GraphColoringFeasible
  simpa using (GraphColoring.Graph (n, E, n)).colorable_of_fintype

-- A passing certificate of GRAPH COLORING gives a well-formed instance.
private theorem gc_sound {x w : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := MaxCutInstance) x = some (n, E, K))
    (h : GraphColoring.Verification.gcCheck (reduce x) w = true) : WellFormed (n, E, K) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [reduce_decode hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none =>
    rw [hw] at h
    exact absurd h (by simp)
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The check on decoded instances -/

-- The certificate for the cut: a side, as a list of vertices, and one Boolean for each edge,
-- marking the edges of the cut.
private abbrev Certificate := List ℕ × List Bool

-- The vertex `u` is in the side `S`.
private def inSide (S : List ℕ) (u : ℕ) : Bool := S.any fun s => decide (s = u)

-- The edge `e` has exactly one endpoint in the side `S`.
private def crosses (S : List ℕ) (e : ℕ × ℕ) : Bool := inSide S e.1 != inSide S e.2

-- The check of a certificate `(S, B)` against a decoded instance `(n, E, K)`.
private def check (i : MaxCutInstance) (T : Certificate) : Bool :=
  T.1.all (fun v => decide (v < i.1)) &&
    (decide (i.2.1.length = T.2.length) &&
      (i.2.1.zip T.2).all fun p => !p.2 || crosses T.1 p.1) &&
    decide (T.2.count true = i.2.2)

private theorem inSide_iff {S : List ℕ} {u : ℕ} : inSide S u = true ↔ u ∈ S := by
  simp [inSide]

-- The marked edges, in the order of `E`.
private def marked (E : List (ℕ × ℕ)) (B : List Bool) : List (ℕ × ℕ) :=
  ((E.zip B).filter fun p => p.2).map Prod.fst

private theorem marked_sublist : ∀ (E : List (ℕ × ℕ)) (B : List Bool), (marked E B).Sublist E
  | [], B => by simp [marked]
  | e :: E, [] => by simp [marked]
  | e :: E, b :: B => by
    cases b
    · simpa [marked] using (marked_sublist E B).cons e
    · simpa [marked] using (marked_sublist E B).cons_cons e

private theorem length_marked : ∀ (E : List (ℕ × ℕ)) (B : List Bool), E.length = B.length →
    (marked E B).length = B.count true
  | [], [], _ => rfl
  | e :: E, b :: B, h => by
    have ih := length_marked E B (by simpa using h)
    cases b <;> simp_all [marked]

private theorem exists_mask {C E : List (ℕ × ℕ)} (h : C.Sublist E) :
    ∃ B : List Bool, B.length = E.length ∧ marked E B = C := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨B, hl, hm⟩ := ih
    exact ⟨false :: B, by simp [hl], by simpa [marked] using hm⟩
  | cons_cons a _ ih =>
    obtain ⟨B, hl, hm⟩ := ih
    exact ⟨true :: B, by simp [hl], by simpa [marked] using hm⟩

/-- **Soundness.** A passing certificate gives a feasible instance: its side, and its marked edges
as the cut. -/
private theorem check_sound {i : MaxCutInstance} {T : Certificate} (h : check i T = true) :
    MaxCutFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, B⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hS, hlen, hcross⟩, hK⟩ := h
  refine ⟨S.toFinset, fun v hv => hS v (List.mem_toFinset.1 hv), marked E B,
    marked_sublist E B, ?_, fun e he => ?_⟩
  · rw [length_marked E B hlen, hK]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨hpz, hp2⟩ := List.mem_filter.1 hp
    have hc := hcross p hpz
    rw [hp2] at hc
    simp only [Bool.not_true, Bool.false_or, crosses, bne_iff_ne, ne_eq] at hc
    rw [Bool.eq_iff_iff, inSide_iff, inSide_iff] at hc
    simp only [List.mem_toFinset]
    tauto

/-- **Completeness.** A feasible instance passes a certificate whose side has at most two entries
per edge, all below `n`, and which has one mark per edge. -/
private theorem check_complete {i : MaxCutInstance} (hf : MaxCutFeasible i) :
    ∃ T : Certificate, check i T = true ∧ T.1.length ≤ 2 * i.2.1.length ∧
      T.2.length = i.2.1.length ∧ ∀ v ∈ T.1, v < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hS, cut, hsub, hK, hcross⟩ := hf
  dsimp only at hS hsub hK hcross ⊢
  obtain ⟨B, hBlen, hBm⟩ := exists_mask ((List.take_sublist K cut).trans hsub)
  -- The endpoints of edges that lie in the side.
  let S' : List ℕ := (E.map Prod.fst ++ E.map Prod.snd).filter fun v => decide (v ∈ S)
  have hS' : ∀ v, v ∈ S' ↔ v ∈ E.map Prod.fst ++ E.map Prod.snd ∧ v ∈ S := fun v => by
    simp only [S', List.mem_filter, decide_eq_true_eq]
  have hS'lt : ∀ v ∈ S', v < n := fun v hv => hS v ((hS' v).1 hv).2
  refine ⟨(S', B), ?_, ?_, hBlen, hS'lt⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hS'lt, hBlen.symm, fun p hp => ?_⟩, ?_⟩
    · obtain ⟨e, b⟩ := p
      cases b with
      | false => rfl
      | true =>
        have hem : e ∈ marked E B := List.mem_map.2 ⟨(e, true), List.mem_filter.2 ⟨hp, rfl⟩, rfl⟩
        rw [hBm] at hem
        have hc := hcross e ((List.take_sublist K cut).subset hem)
        have heE := (List.of_mem_zip hp).1
        have h₁ : e.1 ∈ S' ↔ e.1 ∈ S := ⟨fun h => ((hS' _).1 h).2,
          fun h => (hS' _).2 ⟨List.mem_append_left _ (List.mem_map_of_mem heE), h⟩⟩
        have h₂ : e.2 ∈ S' ↔ e.2 ∈ S := ⟨fun h => ((hS' _).1 h).2,
          fun h => (hS' _).2 ⟨List.mem_append_right _ (List.mem_map_of_mem heE), h⟩⟩
        simp only [Bool.not_true, Bool.false_or, crosses, bne_iff_ne, ne_eq]
        rw [Bool.eq_iff_iff, inSide_iff, inSide_iff, h₁, h₂]
        tauto
    · have h := length_marked E B hBlen.symm
      rw [hBm, List.length_take, min_eq_left hK] at h
      exact h.symm
  · exact (List.length_filter_le _ _).trans (by simp; omega)

/-! ### The check on raw bit strings -/

-- A vertex `v` below `n`, read on `delimit N ++ v`.
private def belowRaw (N v : List Bool) : Bool := decide (decodeNat v < decodeNat N)

-- A vertex `s` of the side equal to `u`, read on `delimit u ++ s`.
private def eqRaw (u s : List Bool) : Bool := decide (decodeNat s = decodeNat u)

-- An edge `e` with the mark `b`, read on `delimit S ++ delimit e ++ b`: unmarked, or with exactly
-- one endpoint in the side `S`.
private def edgeRaw (S e b : List Bool) : Bool :=
  !(b.headD false) || (anyF eqRaw (firstFrame e) S != anyF eqRaw (afterFrame e) S)

-- One step of the scan `marks` at the position `0`, `1` or `2` inside the frame
-- `delimit [b] = [true, b, false]` of a mark `b`: a mark `true` writes the frame `[false]`.
private def marksStep (q : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  if q = 0 then (1, []) else if q = 1 then (2, if b then [false] else []) else (0, [])

-- One frame for each mark `true` of a raw list of marks.
private def marks : List Bool → List Bool := scan marksStep (fun _ => []) 0

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  allF belowRaw (firstFrame x) (firstFrame w) &&
    all2 edgeRaw (firstFrame w) (firstFrame (afterFrame x)) (afterFrame w) &&
    frameCountEq (afterFrame (afterFrame x)) (marks (afterFrame w))

/-! ### The raw check reads the decoded instance -/

private theorem marks_frames (B : List Bool) :
    marks (B.map fun b => delimit [b]).flatten = List.replicate (B.count true) false := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    cases b <;> simp_all [marks, scan, marksStep, delimit, List.replicate_succ]

private theorem bools_of_decode {y B : List Bool} (h : bitDecode (α := List Bool) y = some B) :
    y = (B.map fun b => delimit [b]).flatten := by
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some B at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp [bool_eq_of_decode hba, ih]

private theorem encode_replicate_zero (c : ℕ) :
    bitEncode (List.replicate c (0 : ℕ)) = List.replicate c false := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change delimit (bitEncode (0 : ℕ)) ++ bitEncode (List.replicate c (0 : ℕ)) = _
    rw [ih]
    rfl

private theorem edgeRaw_eq {Sr e b : List Bool} {S : List ℕ} {p : ℕ × ℕ} {c : Bool}
    (hS : bitDecode Sr = some S) (he : bitDecode e = some p) (hb : bitDecode b = some c) :
    edgeRaw Sr e b = (!c || crosses S p) := by
  obtain ⟨u, v⟩ := p
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  rw [bool_eq_of_decode hb]
  simp only [edgeRaw, List.headD_cons, crosses, inSide]
  rw [anyF_decode hS (Q := fun s => decide (s = u)) fun s a hs => by
      simp only [eqRaw, Option.some.inj hs, Option.some.inj hu],
    anyF_decode hS (Q := fun s => decide (s = v)) fun s a hs => by
      simp only [eqRaw, Option.some.inj hs, Option.some.inj hv]]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MaxCutInstance} {T : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some T) : checkRaw x w = check i T := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, B⟩ := T
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hS, hB⟩ := decode_pair_fields hw
  have hc : bitDecode (α := List ℕ) (List.replicate (B.count true) false) =
      some (List.replicate (B.count true) 0) := by
    rw [← encode_replicate_zero, bitDecode_bitEncode]
  simp only [checkRaw, check]
  rw [allF_decode hS (Q := fun v => decide (v < n)) fun v a hv => by
      simp only [belowRaw, Option.some.inj hv, Option.some.inj hN],
    all2_decode hE hB (Q := fun e b => !b || crosses S e) fun e b p c he hb => edgeRaw_eq hS he hb,
    bools_of_decode hB, marks_frames, frameCountEq_decode hc, Option.some.inj hK]
  simp

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hEdge : IsPolyTime fun s =>
      edgeRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyHead (hA.comp hA)))
      (combine (fun a b => a != b) (polyAnyF hEq ((hA.comp hF).comp hF) hF)
        (polyAnyF hEq ((hA.comp hF).comp hA) hF))
  have hBelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) := polyNatLt hA hF
  have hMarks : IsPolyTime marks := polyScan _ _ _
  exact combine Bool.and (combine Bool.and (polyAllF hBelow (hX.comp hF) (hW.comp hF))
      (polyAll2 hEdge (hW.comp hF) ((hX.comp hA).comp hF) (hW.comp hA)))
    (polyFrameCountEq ((hX.comp hA).comp hA) ((hW.comp hA).comp hMarks))

-- The check of the side and the cut: the instance and the certificate decode, and `checkRaw`
-- passes.
private def cutVerify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaxCutInstance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    checkRaw q.1 q.2

private theorem polyCutVerify : IsPolyTime cutVerify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaxCutInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_bool)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, cutVerify]

-- The verifier: the first frame of the certificate is a certificate of GRAPH COLORING for
-- `(n, E, n)`, and the rest is a side and the marks of a cut.
private def verify (q : List Bool × List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    cutVerify (q.1, afterFrame q.2)

-- Mapping the second component of an encoded pair is polynomial-time.
private theorem polySnd {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun q : List Bool × List Bool => (q.1, g q.2) :=
  (isPolyTime_swap.comp hg.map_fst).comp isPolyTime_swap

private theorem polyVerify : IsPolyTime verify :=
  polyCombinePair
    ((polyReduce.map_fst.comp (polySnd polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck)
    ((polySnd polyAfterFrame).comp polyCutVerify)

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_certificate_le {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := MaxCutInstance) x = some (n, E, K)) {T : Certificate}
    (hS : T.1.length ≤ 2 * E.length) (hB : T.2.length = E.length) (hlt : ∀ v ∈ T.1, v < n) :
    (bitEncode T).length ≤ 4 * x.length * (2 * x.length + 3) + 3 * x.length + 1 := by
  obtain ⟨S, B⟩ := T
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hN : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  have hn : n.size ≤ x.length + 1 := by
    have := size_decodeNat_le (firstFrame x)
    have := length_frames x
    rw [hN] at *
    omega
  have hSl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le S (x.length + 1)
    fun v hv => (Nat.size_le_size (hlt v hv).le).trans hn
  have hBl := length_bitEncode_bits B
  change (delimit (bitEncode S) ++ bitEncode B).length ≤ _
  simp only [List.length_append, length_delimit] at hSl ⊢
  dsimp only at hS hB
  have h₁ : S.length * (2 * (x.length + 1) + 1) ≤ 2 * x.length * (2 * x.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 4 * x.length * (2 * x.length + 3) = 2 * (2 * x.length * (2 * x.length + 3)) := by
    ring
  omega

/-- **MAXIMUM CUT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem maxCut_mem_NP :
    maxCutDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none =>
    simp [maxCutDec, hx, verify, cutVerify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [maxCutDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w₁, hw₁, hg⟩ :=
        (GraphColoring.Verification.graphColoringDec_iff (reduce x)).1 (gc_complete hx hw)
      obtain ⟨T, hT, hS, hB, hlt⟩ := check_complete hf
      refine ⟨delimit w₁ ++ bitEncode T, ?_, ?_⟩
      · have hc := length_certificate_le hx hS hB hlt
        have hr := length_reduce_le x
        rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hw₁' : w₁.length ≤ 15 * (2 * x.length + 3) ^ 2 :=
          hw₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp [verify, cutVerify, hg, hx, checkRaw_eq hx (bitDecode_bitEncode T), hT]
    · rintro ⟨w, -, hv⟩
      simp only [verify, cutVerify, Bool.and_eq_true] at hv
      obtain ⟨hg, ⟨-, hwd⟩, hc⟩ := hv
      refine ⟨gc_sound hx hg, ?_⟩
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hwd
      rw [checkRaw_eq hx hT] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.MaxCut
