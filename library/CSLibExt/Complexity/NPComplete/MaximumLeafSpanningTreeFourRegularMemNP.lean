/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM LEAF SPANNING TREE on 4-regular graphs belongs to NP

This module proves `maximumLeafSpanningTreeFourRegular_mem_NP`: MAXIMUM LEAF SPANNING TREE
restricted to graphs that are regular of degree 4, with `0 < K ≤ |V|`, belongs to NP.

The proof adds a polynomial-time test of the extra conditions to the verifier of MAXIMUM LEAF
SPANNING TREE that `MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP` provides, in the way
`BoundedOccurrenceThreeSat.boundedOccurrenceThreeSat_mem_NP` adds its occurrence test. The number
`n` of vertices is written in binary, so the test never runs over the vertices; it reads the edge
list. On a well-formed instance of MAXIMUM LEAF SPANNING TREE, the degree of a vertex `v` is the
number of times `v` occurs as an endpoint of an edge, so the graph is regular of degree 4 exactly
when every endpoint occurs at most 4 times and there are `2 n` edges: the `n` degrees, each at
most 4, then sum to twice the number of edges, `4 n` (`regular_iff`). The test `sideCheck` writes
the canonical numerals of the endpoints, one frame each, with two finite-state scans over the edges
(`endpointCodes`), and checks with the frame-multiplicity test
`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` that none occurs five times; it counts
the edges with `Cslib.Complexity.PolynomialEncoding.FrameLoop.frameCountEq` against the binary
numeral of `2 n`, which is `false` followed by a nonempty numeral of `n`, and compares `K` with `0`
and `n`. `dec_eq` shows that the restricted problem is MAXIMUM LEAF SPANNING TREE together with
this test.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity (isPolyTime_fst)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyPair polyAppend polyCombinePair)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MaximumLeafSpanningTree (maximumLeafSpanningTreeDec)
open Cslib.Complexity.Karp (edgeGraph)

/-! ### Degrees in the graph of an edge list -/

/-- The endpoints of the edges of an edge list: the first endpoints, then the second ones. -/
private def endpoints (es : List (ℕ × ℕ)) : List ℕ := es.map Prod.fst ++ es.map Prod.snd

-- Without loops, `v` occurs among the endpoints once for each edge at `v`.
private theorem count_endpoints {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 ≠ e.2) (v : ℕ) :
    (endpoints es).count v = es.countP fun e => e.1 = v ∨ e.2 = v := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hes e List.mem_cons_self
    have h := ih fun e' he' => hes e' (List.mem_cons_of_mem e he')
    simp only [endpoints, List.map_cons, List.cons_append, List.count_append, List.count_cons,
      List.countP_cons, beq_iff_eq] at h ⊢
    by_cases h1 : e.1 = v
    · have h2 : ¬e.2 = v := fun h2 => he (h1.trans h2.symm)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (decide_eq_true (Or.inl h1))]
      omega
    · by_cases h2 : e.2 = v
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (decide_eq_true (Or.inr h2))]
        omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by simp [h1, h2])]
        omega

/-- On a well-formed instance, the degree of a vertex is its number of occurrences as an
endpoint. -/
private theorem degree_eq {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) (v : Fin n)
    [Fintype ((edgeGraph n es).neighborSet v)] :
    (edgeGraph n es).degree v = (endpoints es).count (v : ℕ) := by
  classical
  obtain ⟨-, hnd, hes⟩ := hw
  -- The edges at `v`, and the other endpoint of an edge at `v`.
  set inc := es.filter fun e => e.1 = (v : ℕ) ∨ e.2 = (v : ℕ) with hinc
  let other : ℕ × ℕ → ℕ := fun e => if e.1 = (v : ℕ) then e.2 else e.1
  have hadj : ∀ w : Fin n, (edgeGraph n es).Adj v w ↔
      (v : ℕ) ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ es ∨ ((w : ℕ), (v : ℕ)) ∈ es) := by
    intro w
    simp only [edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  have hmem : ∀ w : ℕ, w ∈ inc.map other ↔
      ∃ hw : w < n, (edgeGraph n es).Adj v ⟨w, hw⟩ := by
    intro w
    simp only [hadj, List.mem_map, hinc, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨e, ⟨he, hv⟩, rfl⟩
      obtain ⟨h1, h2, hne, -⟩ := hes e he
      by_cases h : e.1 = (v : ℕ)
      · have ho : other e = e.2 := ite_eq_left h
        rw [ho]
        refine ⟨h2, fun h' => hne (h.trans h'), Or.inl ?_⟩
        rw [← h]
        exact he
      · have hv2 : e.2 = (v : ℕ) := hv.resolve_left h
        have ho : other e = e.1 := ite_eq_right h
        rw [ho]
        refine ⟨h1, fun h' => h h'.symm, Or.inr ?_⟩
        rw [← hv2]
        exact he
    · rintro ⟨hwn, hne, hvw | hwv⟩
      · exact ⟨((v : ℕ), w), ⟨hvw, Or.inl rfl⟩, ite_eq_left rfl⟩
      · exact ⟨(w, (v : ℕ)), ⟨hwv, Or.inr rfl⟩, ite_eq_right fun h => hne h.symm⟩
  have hnodup : (inc.map other).Nodup := by
    refine List.Nodup.map_on ?_ (hnd.filter _)
    intro x hx y hy hxy
    simp only [hinc, List.mem_filter, decide_eq_true_eq] at hx hy
    obtain ⟨-, -, hx12, hxr⟩ := hes x hx.1
    obtain ⟨-, -, hy12, hyr⟩ := hes y hy.1
    simp only [other] at hxy
    by_cases h1 : x.1 = (v : ℕ) <;> by_cases h2 : y.1 = (v : ℕ) <;>
      simp only [h1, h2, ↓reduceIte] at hxy
    · exact Prod.ext (h1.trans h2.symm) hxy
    · have hy2 : y.2 = (v : ℕ) := hy.2.resolve_left h2
      exact absurd (show (x.2, x.1) ∈ es by rw [hxy, h1, ← hy2]; exact hy.1) hxr
    · have hx2 : x.2 = (v : ℕ) := hx.2.resolve_left h1
      exact absurd (show (y.2, y.1) ∈ es by rw [← hxy, h2, ← hx2]; exact hx.1) hyr
    · exact Prod.ext hxy ((hx.2.resolve_left h1).trans (hy.2.resolve_left h2).symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    count_endpoints (fun e he => (hes e he).2.2.1), List.countP_eq_length_filter, ← hinc,
    ← List.length_map (f := other), ← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun w _ => (w : ℕ)) (fun w hw => ?_) (fun a _ b _ h => Fin.ext h)
    (fun b hb => ?_)
  · rw [List.mem_toFinset, hmem]
    exact ⟨w.isLt, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩
  · obtain ⟨hbn, hadj⟩ := (hmem b).mp (List.mem_toFinset.mp hb)
    exact ⟨⟨b, hbn⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩

/-- **Regularity from the endpoint counts.** On a well-formed instance, the graph is regular of
degree 4 exactly when every endpoint occurs at most four times and there are `2 n` edges. -/
private theorem regular_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) {hlf : (edgeGraph n es).LocallyFinite} :
    (edgeGraph n es).IsRegularOfDegree 4 ↔
      (∀ a ∈ endpoints es, (endpoints es).count a ≤ 4) ∧ es.length = 2 * n := by
  classical
  have hall : ∀ a ∈ endpoints es, a < n := by
    intro a ha
    simp only [endpoints, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (hw.2.2 e he).1
    · exact (hw.2.2 e he).2.1
  -- The endpoint counts of the vertices sum to twice the number of edges.
  have hsum : ∑ v : Fin n, (endpoints es).count (v : ℕ) = 2 * es.length := by
    rw [Fin.sum_univ_eq_sum_range (fun a => (endpoints es).count a) n]
    have hlen : (endpoints es).length = 2 * es.length := by
      simp only [endpoints, List.length_append, List.length_map]
      omega
    rw [← hlen, ← List.sum_toFinset_count_eq_length]
    refine (Finset.sum_subset (fun a ha => Finset.mem_range.mpr (hall a (List.mem_toFinset.mp ha)))
      (fun a _ ha => List.count_eq_zero_of_not_mem (by simpa using ha))).symm
  have hfour : ∑ _v : Fin n, 4 = 4 * n := by simp [mul_comm]
  constructor
  · intro hreg
    refine ⟨fun a ha => ?_, ?_⟩
    · have h := hreg ⟨a, hall a ha⟩
      rw [degree_eq hw] at h
      exact h.le
    · have h : ∑ v : Fin n, (endpoints es).count (v : ℕ) = ∑ _v : Fin n, 4 :=
        Finset.sum_congr rfl fun v _ => by rw [← degree_eq hw v, hreg v]
      omega
  · rintro ⟨hle, hE⟩ v
    have hle' : ∀ u : Fin n, (endpoints es).count (u : ℕ) ≤ 4 := by
      intro u
      by_cases hu : (u : ℕ) ∈ endpoints es
      · exact hle _ hu
      · rw [List.count_eq_zero_of_not_mem hu]
        omega
    have heq : ∑ u : Fin n, (endpoints es).count (u : ℕ) = ∑ _u : Fin n, 4 := by omega
    rw [degree_eq hw]
    exact (Finset.sum_eq_sum_iff_of_le fun u _ => hle' u).mp heq v (Finset.mem_univ v)

/-! ### The endpoints of a raw edge list -/

-- A scan of a raw edge `delimit u ++ w` that writes the canonical numeral of `u`. States `0` and
-- `1` expect a frame mark, after a last payload bit `true` (or none) and `false`; state `2`
-- expects a payload bit; states `3` and `4` have read the frame of `u`, after a last bit `true`
-- (or none) and `false`.
private def fstStep : Fin 5 → Bool → Fin 5 × List Bool
  | 0, true => (2, [])
  | 0, false => (3, [])
  | 1, true => (2, [])
  | 1, false => (4, [])
  | 2, b => (if b then 0 else 1, [b])
  | q, _ => (q, [])

private def fstFinish (q : Fin 5) : List Bool := if q = 4 then [true] else []

private theorem scan_fstStep_after (q : Fin 5) (hq : q = 3 ∨ q = 4) (w : List Bool) :
    scan fstStep fstFinish q w = fstFinish q := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rcases hq with rfl | rfl <;> cases c <;> exact ih

private theorem scan_fstStep (u w : List Bool) (l : Bool) :
    scan fstStep fstFinish (if l then 0 else 1) (delimit u ++ w) =
      u ++ if u.getLast?.getD l = false then [true] else [] := by
  induction u generalizing l with
  | nil =>
    cases l
    · exact scan_fstStep_after 4 (Or.inr rfl) w
    · exact scan_fstStep_after 3 (Or.inl rfl) w
  | cons c u ih =>
    have h := ih c
    cases l <;> cases c <;> simpa [delimit, scan, fstStep, List.getLast?_cons] using h

private theorem scan_fstStep_normalize (u w : List Bool) :
    scan fstStep fstFinish 0 (delimit u ++ w) = normalizeNat u := by
  have h := scan_fstStep u w true
  rw [normalizeNat]
  cases hu : u.getLast? with
  | none => simpa [hu] using h
  | some b => cases b <;> simpa [hu] using h

-- A scan of a raw edge `delimit u ++ w` that writes the canonical numeral of `w`. States `0` and
-- `1` read the frame of `u`, expecting a mark and a payload bit; states `2` and `3` copy `w`, after
-- a last bit `true` (or none) and `false`.
private def sndStep : Fin 4 → Bool → Fin 4 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, _ => (0, [])
  | _, b => (if b then 2 else 3, [b])

private def sndFinish (q : Fin 4) : List Bool := if q = 3 then [true] else []

private theorem scan_sndStep_copy (w : List Bool) (l : Bool) :
    scan sndStep sndFinish (if l then 2 else 3) w =
      w ++ if w.getLast?.getD l = false then [true] else [] := by
  induction w generalizing l with
  | nil => cases l <;> rfl
  | cons c w ih =>
    have h := ih c
    cases l <;> cases c <;> simpa [scan, sndStep, List.getLast?_cons] using h

private theorem scan_sndStep (u w : List Bool) :
    scan sndStep sndFinish 0 (delimit u ++ w) = normalizeNat w := by
  induction u with
  | nil =>
    have h := scan_sndStep_copy w true
    rw [normalizeNat]
    cases hw : w.getLast? with
    | none => simpa [delimit, scan, sndStep, hw] using h
    | some b => cases b <;> simpa [delimit, scan, sndStep, hw] using h
  | cons c u ih => simpa [delimit, scan, sndStep] using ih

/-- The canonical numerals of the endpoints of a raw edge list, one frame each: those of the first
endpoints, then those of the second ones. -/
private def endpointCodes (E : List Bool) : List Bool :=
  frameMap fstStep fstFinish 0 E ++ frameMap sndStep sndFinish 0 E

private theorem endpointCodes_eq {E : List Bool} {es : List (ℕ × ℕ)}
    (h : bitDecode E = some es) :
    endpointCodes E = (((endpoints es).map encodeNat).map delimit).flatten := by
  change (undelimitBlocks E).bind (List.mapM bitDecode) = some es at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [endpointCodes, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps,
    frameMap_frames, frameMap_frames, endpoints, List.map_append, List.map_append,
    List.flatten_append]
  clear h hps hm
  congr 1
  · induction hf with
    | nil => rfl
    | @cons p e ps es hpe _ ih =>
      obtain ⟨uR, wR, rfl, hu, -⟩ :=
        Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hpe
      have hn : normalizeNat uR = encodeNat e.1 := by
        rw [normalizeNat_eq_encode_decode, (Option.some.inj hu : decodeNat uR = e.1)]
      simp only [List.map_cons, List.flatten_cons, scan_fstStep_normalize, hn, ih]
  · induction hf with
    | nil => rfl
    | @cons p e ps es hpe _ ih =>
      obtain ⟨uR, wR, rfl, -, hw⟩ :=
        Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hpe
      have hn : normalizeNat wR = encodeNat e.2 := by
        rw [normalizeNat_eq_encode_decode, (Option.some.inj hw : decodeNat wR = e.2)]
      simp only [List.map_cons, List.flatten_cons, scan_sndStep, hn, ih]

-- The multiplicity test, with five marks, on the canonical numerals of a list of numbers: every
-- number of the list occurs at most four times.
private theorem countCheck_endpoints (L : List ℕ) :
    countCheck false ((L.map encodeNat).map delimit).flatten [true, true, true, true, true] =
      decide (∀ a ∈ L, L.count a ≤ 4) := by
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [countCheck, undelimitBlocks_flatten_delimit, Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [List.all_map, List.all_eq_true, Function.comp_apply,
    List.count_map_of_injective _ _ hinj, List.length_cons, List.length_nil, beq_iff_eq,
    decide_eq_false_iff_not, not_le]
  exact forall₂_congr fun a _ => by omega

-- With `p` nonempty, the numeral `false :: p` has twice the value of `p`.
private theorem decodeNat_false_cons {p : List Bool} (hp : p ≠ []) :
    decodeNat (false :: p) = 2 * decodeNat p := by
  simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum, hp,
    two_mul]

/-! ### The test of the restriction -/

/-- The conditions of the restriction on a raw instance `delimit n ++ (delimit E ++ K)`: no
endpoint of `E` occurs five times, `E` has as many frames as the value of `false :: n`, and
`0 < K ≤ n`. -/
private def sideCheck (x : List Bool) : Bool :=
  countCheck false (endpointCodes (firstFrame (afterFrame x))) [true, true, true, true, true] &&
    frameCountEq (false :: firstFrame x) (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x)))

private theorem isPolyTime_sideCheck : IsPolyTime sideCheck := by
  have hE : IsPolyTime fun x => firstFrame (afterFrame x) := polyAfterFrame.comp polyFirstFrame
  have hK : IsPolyTime fun x => afterFrame (afterFrame x) := polyAfterFrame.comp polyAfterFrame
  have hC : IsPolyTime fun x => endpointCodes (firstFrame (afterFrame x)) :=
    hE.comp (polyAppend (polyFrameMap _ _ _) (polyFrameMap _ _ _))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    ((polyPair hC (polyConst _)).comp (isPolyTime_countCheck false))
    (polyFrameCountEq (polyAppend (polyConst [false]) polyFirstFrame :
      IsPolyTime fun x => false :: firstFrame x) hE))
    (polyNotB (hK.comp polyIsEmpty)))
    (polyNotB (polyNatLt polyFirstFrame hK))

/-- On the encoding of a well-formed instance of MAXIMUM LEAF SPANNING TREE, the test reads the
endpoint counts, the number of edges and the bounds on `K`. -/
private theorem sideCheck_eq {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, K)) (hw : MaximumLeafSpanningTree.WellFormed (n, es, K)) :
    sideCheck x = (decide (∀ a ∈ endpoints es, (endpoints es).count a ≤ 4) &&
      decide (es.length = 2 * n) && decide (0 < K) && decide (K ≤ n)) := by
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ek : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hne : firstFrame x ≠ [] := fun h => by
    have h0 : 0 < decodeNat (firstFrame x) := en ▸ hw.1
    rw [h] at h0
    exact lt_irrefl 0 h0
  have hK0 : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < K) := by
    rw [← ek]
    cases h : afterFrame (afterFrame x) with
    | nil => rfl
    | cons b t =>
      have h0 : decodeNat (b :: t) ≠ 0 := fun h0 => by
        simpa using (decodeNat_eq_zero_iff _).mp h0
      simp [Nat.pos_iff_ne_zero, h0]
  have hle : (!decide (n < K)) = decide (K ≤ n) := by
    by_cases hkn : K ≤ n
    · rw [decide_eq_true hkn, decide_eq_false (Nat.not_lt.mpr hkn)]
      rfl
    · rw [decide_eq_false hkn, decide_eq_true (Nat.lt_of_not_le hkn)]
      rfl
  rw [sideCheck, endpointCodes_eq hE, countCheck_endpoints, frameCountEq_decode hE,
    decodeNat_false_cons hne, en, hK0, ek, hle]

/-! ### Membership in NP -/

/-- The restricted problem is MAXIMUM LEAF SPANNING TREE together with the test. -/
private theorem dec_eq (x : List Bool) :
    maximumLeafSpanningTreeFourRegularDec x = (maximumLeafSpanningTreeDec x && sideCheck x) := by
  classical
  unfold maximumLeafSpanningTreeFourRegularDec maximumLeafSpanningTreeDec
  cases hx : bitDecode (α := MaximumLeafSpanningTree.MaximumLeafSpanningTreeInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨n, es, K⟩ := i
    by_cases hw : MaximumLeafSpanningTree.WellFormed (n, es, K)
    · rw [sideCheck_eq hx hw, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      dsimp only [WellFormed]
      rw [regular_iff hw]
      tauto
    · simp [WellFormed, hw]

/-- **MAXIMUM LEAF SPANNING TREE on 4-regular graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLeafSpanningTreeFourRegular_mem_NP :
    maximumLeafSpanningTreeFourRegularDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP
  refine ⟨p, fun q => R q && sideCheck q.1,
    polyCombinePair hR (isPolyTime_fst.comp isPolyTime_sideCheck), fun x => ?_⟩
  rw [dec_eq, Bool.and_eq_true, hiff x]
  exact ⟨fun ⟨⟨w, hw, hRw⟩, hs⟩ => ⟨w, hw, by simp only [hRw, hs, Bool.and_self]⟩,
    fun ⟨w, hw, h⟩ => ⟨⟨w, hw, (Bool.and_eq_true _ _).mp h |>.1⟩,
      (Bool.and_eq_true _ _).mp h |>.2⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular
