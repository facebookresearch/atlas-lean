/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTreeDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# SAT reduces to MAXIMUM MINIMUM METRIC K-SPANNING TREE

This module proves `satDec_polyManyOneRed_maximumMinimumMetricKSpanningTree`.

The reduction first maps SAT to CLIQUE with the repository's Karp reduction, then sends a
graph on `n` vertices with clique size `k` to the metric with length `2` on edges and `1` on
non-edges, with spanning-tree bound `2 (k - 1)`. Lengths in `{1, 2}` satisfy the triangle
inequality, and a tree on `k` vertices has `k - 1` edges, so every tree on a set `V'` of `k`
vertices has length at least `2 (k - 1)` exactly when every pair in `V'` is an edge, that is,
when `V'` is a `k`-clique (a star tree shows the forward direction).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree

section Helpers

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private abbrev Edges := List (ℕ × ℕ)

private def lengthOf (es : Edges) (a b : ℕ) : ℕ :=
  if a = b then 0 else if (min a b, max a b) ∈ es then 2 else 1

private abbrev metricInstance (n k : ℕ) (es : Edges) :
    MaximumMinimumMetricKSpanningTreeInstance :=
  (n, (List.range n).map fun a => (List.range n).map (lengthOf es a), k, 2 * (k - 1))

private theorem lengthOf_symm (es : Edges) (a b : ℕ) :
    lengthOf es a b = lengthOf es b a := by
  simp only [lengthOf, min_comm a b, max_comm a b, eq_comm]

private theorem lengthOf_le_two (es : Edges) (a b : ℕ) : lengthOf es a b ≤ 2 := by
  unfold lengthOf
  split_ifs <;> omega

private theorem lengthOf_pos (es : Edges) {a b : ℕ} (h : a ≠ b) :
    0 < lengthOf es a b := by
  simp only [lengthOf, h, ite_false]
  split_ifs <;> omega

private theorem metric_dist (n k : ℕ) (es : Edges) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    dist (metricInstance n k es) a b = lengthOf es a b := by
  simp [dist, ha, hb]

private theorem metric_wellFormed {n k : ℕ} (es : Edges) (hk : 1 ≤ k) (hkn : k ≤ n) :
    WellFormed (metricInstance n k es) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, hk, hkn⟩
  · simp
  · intro a ha
    rw [metric_dist n k es ha ha]
    simp [lengthOf]
  · intro a ha b hb hab
    rw [metric_dist n k es ha hb]
    exact lengthOf_pos es hab
  · intro a ha b hb
    rw [metric_dist n k es ha hb, metric_dist n k es hb ha, lengthOf_symm]
  · intro a ha b hb c hc
    rw [metric_dist n k es ha hc, metric_dist n k es ha hb,
      metric_dist n k es hb hc]
    by_cases hab : a = b
    · subst b
      simp [lengthOf]
    by_cases hbc : b = c
    · subst c
      simp [lengthOf]
    have := lengthOf_pos es hab
    have := lengthOf_pos es hbc
    have := lengthOf_le_two es a c
    omega

private theorem metric_edge (n k : ℕ) (es : Edges) (s : Finset (Fin n)) (a b : s) :
    edgeLength (metricInstance n k es) s s(a, b) = lengthOf es a.val b.val := by
  change min (dist (metricInstance n k es) a.val b.val)
    (dist (metricInstance n k es) b.val a.val) = lengthOf es a.val b.val
  rw [metric_dist n k es a.val.isLt b.val.isLt,
    metric_dist n k es b.val.isLt a.val.isLt, lengthOf_symm es b.val a.val, min_self]

open Classical in
private theorem tree_edges {n k : ℕ} {s : Finset (Fin n)} (hs : s.card = k)
    (T : SimpleGraph s) (hT : T.IsTree) : T.edgeFinset.card = k - 1 := by
  classical
  have h := hT.card_edgeFinset
  simp only [Fintype.card_coe, hs] at h
  omega

private theorem metric_feasible_iff {n k : ℕ} (es : Edges) :
    MaximumMinimumMetricKSpanningTreeFeasible (metricInstance n k es) ↔
      ∃ s : Finset (Fin n), s.card = k ∧
        ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (min a.val b.val, max a.val b.val) ∈ es := by
  classical
  change (∃ s : Finset (Fin n), s.card = k ∧ ∀ T : SimpleGraph s, T.IsTree →
    2 * (k - 1) ≤ ∑ e ∈ T.edgeFinset, edgeLength (metricInstance n k es) s e) ↔ _
  constructor
  · rintro ⟨s, hs, htrees⟩
    refine ⟨s, hs, ?_⟩
    intro a ha b hb hab
    by_contra hpair
    let a' : s := ⟨a, ha⟩
    let b' : s := ⟨b, hb⟩
    let T := SimpleGraph.starGraph a'
    let : DecidableRel T.Adj := fun _ _ => Classical.propDecidable _
    have hT : T.IsTree := SimpleGraph.isTree_starGraph a'
    have he : s(a', b') ∈ T.edgeFinset := by
      apply SimpleGraph.mem_edgeFinset.mpr
      exact SimpleGraph.starGraph_center_adj
        (show a' ≠ b' from fun h => hab (congrArg Subtype.val h))
    have hlt : (∑ e ∈ T.edgeFinset, edgeLength (metricInstance n k es) s e) <
        ∑ _e ∈ T.edgeFinset, 2 := by
      apply Finset.sum_lt_sum
      · intro e _
        induction e using Sym2.inductionOn with
        | _ u v => rw [metric_edge]; exact lengthOf_le_two es _ _
      · refine ⟨s(a', b'), he, ?_⟩
        rw [metric_edge]
        simp [lengthOf, a', b', Fin.val_ne_of_ne hab, hpair]
    have hcard : T.edgeFinset.card = k - 1 := tree_edges hs T hT
    have hlo := htrees T hT
    have hlt' : (∑ e ∈ T.edgeFinset, edgeLength (metricInstance n k es) s e) <
        2 * (k - 1) := by
      simpa only [Finset.sum_const, smul_eq_mul, hcard, mul_comm] using hlt
    exact (not_lt_of_ge hlo) hlt'
  · rintro ⟨s, hs, hpairs⟩
    refine ⟨s, hs, ?_⟩
    intro T hT
    have hsum : (∑ e ∈ T.edgeFinset, edgeLength (metricInstance n k es) s e) =
        ∑ _e ∈ T.edgeFinset, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hadj : T.Adj a b := by simpa using he
        have hab : a.val ≠ b.val := fun h => hadj.ne (Subtype.ext h)
        rw [metric_edge]
        simp [lengthOf, Fin.val_ne_of_ne hab, hpairs a.val a.property b.val b.property hab]
    rw [hsum]
    have hcard := tree_edges hs T hT
    simp [hcard, mul_comm]

private theorem metric_clique_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    MaximumMinimumMetricKSpanningTreeFeasible (metricInstance n k (edgesOfBits n bits)) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  rw [metric_feasible_iff]
  apply exists_congr
  intro s
  rw [SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨?_, hs⟩
    intro a ha b hb' hab
    refine ⟨hab, ?_⟩
    have hm := hp a ha b hb' hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact (mem_edges hb h b.isLt).mp (by simpa [min_eq_left h.le, max_eq_right h.le] using hm)
    · rw [adjBits_comm]
      exact (mem_edges hb h a.isLt).mp (by simpa [min_eq_right h.le, max_eq_left h.le] using hm)
  · rintro ⟨hp, hs⟩
    refine ⟨hs, ?_⟩
    intro a ha b hb' hab
    have hm := (hp ha hb' hab).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using (mem_edges hb h b.isLt).mpr hm
    · rw [adjBits_comm] at hm
      simpa [min_eq_right h.le, max_eq_left h.le] using (mem_edges hb h a.isLt).mpr hm

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)

private def unaryPrefix : List Bool → List Bool :=
  scan (fun (q b : Bool) => (q && b, if q && b then [true] else [])) (fun _ => []) true

private def unarySuffix : List Bool → List Bool :=
  scan (fun (q b : Bool) => (q || !b, if q then [b] else [])) (fun _ => []) false

private theorem unaryPrefix_code (n : ℕ) (x : List Bool) :
    unaryPrefix (List.replicate n true ++ false :: x) = List.replicate n true := by
  have hz : scan (fun (q b : Bool) => (q && b, if q && b then [true] else []))
      (fun _ => []) false x = [] := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using ih
  induction n with
  | zero => simpa [unaryPrefix, scan] using hz
  | succ n ih => simpa [unaryPrefix, List.replicate_succ, scan] using congrArg (true :: ·) ih

private theorem unarySuffix_code (n : ℕ) (x : List Bool) :
    unarySuffix (List.replicate n true ++ false :: x) = x := by
  have hz : scan (fun (q b : Bool) => (q || !b, if q then [b] else []))
      (fun _ => []) true x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan] using congrArg (b :: ·) ih
  induction n with
  | zero => simpa [unarySuffix, scan] using hz
  | succ n ih => simpa [unarySuffix, List.replicate_succ, scan] using ih

private def inputEdges (x : List Bool) : Edges :=
  match decodeKG x with
  | some (_, n, bits) => if bits.length = (pairs n).length then edgesOfBits n bits else []
  | none => []

private theorem inputEdges_encoding (x : List Bool) :
    firstFrame (afterFrame (cliqueToDensest x)) = bitEncode (inputEdges x) := by
  cases h : decodeKG x with
  | none => simp only [cliqueToDensest, inputEdges, h]; rfl
  | some p =>
    rcases p with ⟨k, n, bits⟩
    by_cases hb : bits.length = (pairs n).length
    · simp only [cliqueToDensest, inputEdges, h, hb, ite_true]
      change firstFrame (afterFrame (delimit (bitEncode n) ++
        (delimit (bitEncode (edgesOfBits n bits)) ++ bitEncode (k, k.choose 2)))) = _
      simp
    · simp only [cliqueToDensest, inputEdges, h, hb, ite_false]; rfl

private theorem polyBinaryLength {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun x => bitEncode (f x).length := by
  let mark : List Bool → List Bool := scan (fun (_ : Unit) (_ : Bool) => ((), [true]))
    (fun _ => []) ()
  have hm (x : List Bool) : mark x = List.replicate x.length true := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [mark, scan, List.replicate_succ] using congrArg (true :: ·) ih
  have hg : IsPolyTime (fun x => mark (f x) ++ [false, false]) :=
    polyAppend (hf.comp (show IsPolyTime mark from polyScan _ _ _)) (polyConst [false, false])
  have hh := (hg.comp isPolyTime_cliqueToDensest).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  convert hh using 2 with x
  change bitEncode (f x).length = firstFrame (afterFrame (afterFrame
    (cliqueToDensest (mark (f x) ++ [false, false]))))
  rw [hm]
  change _ = firstFrame (afterFrame (afterFrame (cliqueToDensest (encodeKG (f x).length 0 []))))
  simp only [cliqueToDensest, decodeKG_encodeKG, show pairs 0 = [] from rfl,
    List.length_nil, ite_true]
  change _ = firstFrame (afterFrame (afterFrame (delimit (bitEncode (0 : ℕ)) ++
    (delimit (bitEncode (edgesOfBits 0 [])) ++
      (delimit (bitEncode (f x).length) ++ bitEncode ((f x).length.choose 2))))))
  simp

private def pairEqual (c e : List Bool) : Bool :=
  decide (Computability.decodeNat (firstFrame c) = Computability.decodeNat (firstFrame e)) &&
    decide (Computability.decodeNat (afterFrame c) = Computability.decodeNat (afterFrame e))

private theorem pairEqual_decode (a b : ℕ) {x : List Bool} {e : ℕ × ℕ}
    (hx : bitDecode x = some e) :
    pairEqual (delimit (bitEncode a) ++ bitEncode b) x = decide ((a, b) = e) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
  change some (Computability.decodeNat (firstFrame x)) = some e.1 at h₁
  change some (Computability.decodeNat (afterFrame x)) = some e.2 at h₂
  simp [pairEqual, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat,
    Option.some.inj h₁, Option.some.inj h₂, Prod.ext_iff]

private theorem polyEncodedLengthOf {a b : List Bool → List Bool} {es : List Bool → Edges}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => bitEncode (lengthOf (es x) (a x).length (b x).length) := by
  have hle : IsPolyTime fun x => decide ((a x).length ≤ (b x).length) :=
    (polyPair hb ha).comp polyLengthLe
  have hmin := polyBinaryLength (polyIte hle ha hb)
  have hmax := polyBinaryLength (polyIte hle hb ha)
  have hcmp : IsPolyTime fun s => pairEqual (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine (· && ·)
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  have hmem := polyAnyF hcmp (polyPack hmin hmax) he
  have heq := polyNatEq (polyBinaryLength ha) (polyBinaryLength hb)
  have h := polyIte heq (polyConst (bitEncode (0 : ℕ)))
    (polyIte hmem (polyConst (bitEncode (2 : ℕ))) (polyConst (bitEncode (1 : ℕ))))
  convert h using 2 with x
  have hmin' : (if (a x).length ≤ (b x).length then a x else b x).length =
      min (a x).length (b x).length := by split_ifs <;> simp_all [min_def]
  have hmax' : (if (a x).length ≤ (b x).length then b x else a x).length =
      max (a x).length (b x).length := by split_ifs <;> simp_all
  have hany : anyF pairEqual
      (delimit (bitEncode (min (a x).length (b x).length)) ++
        bitEncode (max (a x).length (b x).length)) (bitEncode (es x)) =
      decide ((min (a x).length (b x).length, max (a x).length (b x).length) ∈ es x) := by
    rw [anyF_decode (bitDecode_bitEncode (es x)) (fun y e hy => pairEqual_decode _ _ hy)]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨e, he, h⟩
      exact h.symm ▸ he
    · intro he
      exact ⟨_, he, rfl⟩
  simp only [BinaryNatEncoding.bitEncode_nat] at hany
  simp only [hmin', hmax', decide_eq_true_eq, BinaryNatEncoding.bitEncode_nat,
    Computability.decode_encodeNat]
  rw [hany]
  simp only [lengthOf, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem encodeList {α : Type} [BitstringEncoding α] (l : List α) :
    bitEncode l = l.flatMap (fun a => delimit (bitEncode a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change delimit (bitEncode a) ++ bitEncode l =
      delimit (bitEncode a) ++ l.flatMap (fun a => delimit (bitEncode a))
    rw [ih]

private theorem polyMetric {n k : List Bool → List Bool} {es : List Bool → Edges}
    (hn : IsPolyTime n) (hk : IsPolyTime k) (he : IsPolyTime fun x => bitEncode (es x)) :
    IsPolyTime fun x => bitEncode (metricInstance (n x).length (k x).length (es x)) := by
  let cell (j c : List Bool) := delimit (bitEncode
    (lengthOf (es (afterFrame c)) (firstFrame c).length j.length))
  have hcell : IsPolyTime fun s => cell (firstFrame s) (afterFrame s) := by
    simpa only [cell, Function.comp_def] using
      (polyEncodedLengthOf (polyAfterFrame.comp polyFirstFrame) polyFirstFrame
        ((polyAfterFrame.comp polyAfterFrame).comp he)).comp polyDelimit
  have ht := polyTabulate (polyAfterFrame.comp hn)
    (show IsPolyTime (fun x : List Bool => x) from ⟨Turing.idComputableInPolyTime _⟩)
    hcell
  let row (i x : List Bool) := delimit ((List.range (n x).length).flatMap fun j =>
    delimit (bitEncode (lengthOf (es x) i.length j)))
  have hrow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) := by
    simpa only [row, cell, Function.comp_def, firstFrame_delimit, afterFrame_delimit,
      List.length_replicate] using
      (polyPack polyFirstFrame polyAfterFrame).comp (ht.comp polyDelimit)
  have hmatrix := polyTabulate hn
    (show IsPolyTime (fun x : List Bool => x) from ⟨Turing.idComputableInPolyTime _⟩)
    hrow
  have hbound := polyBinaryLength (polyAppend (hk.comp polyTail) (hk.comp polyTail))
  have h := polyPack (polyBinaryLength hn)
    (polyPack hmatrix (polyPack (polyBinaryLength hk) hbound))
  convert h using 2 with x
  change delimit (bitEncode (n x).length) ++
    (delimit (bitEncode ((List.range (n x).length).map fun a =>
      (List.range (n x).length).map (lengthOf (es x) a))) ++
        (delimit (bitEncode (k x).length) ++ bitEncode (2 * ((k x).length - 1)))) = _
  simp only [encodeList, List.flatMap_map, List.length_replicate, List.length_append,
    Function.comp_apply, List.length_tail, two_mul, row]

private def convertGraph (x : List Bool) : List Bool :=
  if (unaryPrefix x).isEmpty then bitEncode (metricInstance 1 1 []) else
    bitEncode (metricInstance (unaryPrefix (unarySuffix x)).length
      (unaryPrefix x).length (inputEdges x))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hp : IsPolyTime unaryPrefix := polyScan _ _ _
  have hs : IsPolyTime unarySuffix := polyScan _ _ _
  have he : IsPolyTime fun x => bitEncode (inputEdges x) := by
    rw [show (fun x => bitEncode (inputEdges x)) =
      fun x => firstFrame (afterFrame (cliqueToDensest x)) from
        funext fun x => (inputEdges_encoding x).symm]
    exact (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (hp.comp polyIsEmpty) (polyConst _) (polyMetric (hs.comp hp) hp he)

private theorem metric_one_accepts :
    maximumMinimumMetricKSpanningTreeDec (bitEncode (metricInstance 1 1 [])) = true := by
  classical
  simp only [maximumMinimumMetricKSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨metric_wellFormed [] (by omega) (by omega), ?_⟩
  rw [metric_feasible_iff]
  refine ⟨{0}, by simp, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb
  exact False.elim (hab (ha.trans hb.symm))

private theorem convertGraph_correct {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) =
      maximumMinimumMetricKSpanningTreeDec (convertGraph (encodeKG k n bits)) := by
  classical
  have hp : unaryPrefix (encodeKG k n bits) = List.replicate k true :=
    unaryPrefix_code _ _
  have hs : unarySuffix (encodeKG k n bits) = List.replicate n true ++ false :: bits :=
    unarySuffix_code _ _
  have he : inputEdges (encodeKG k n bits) = edgesOfBits n bits := by
    simp [inputEdges, hb]
  by_cases hk : k = 0
  · subst k
    simp only [convertGraph, hp, List.replicate_zero, List.isEmpty_nil, ite_true,
      metric_one_accepts]
    rw [cliqueDec, kgDec_encodeKG_eq_true]
    exact ⟨hb, ∅, by simp [SimpleGraph.isNClique_iff]⟩
  · have hk' : 1 ≤ k := by omega
    have hconv : convertGraph (encodeKG k n bits) =
        bitEncode (metricInstance n k (edgesOfBits n bits)) := by
      simp [convertGraph, hp, hs, he, unaryPrefix_code, hk]
    rw [hconv, Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true]
    simp only [hb, true_and, maximumMinimumMetricKSpanningTreeDec,
      bitDecode_bitEncode, decide_eq_true_eq, metric_clique_iff hb]
    constructor
    · rintro ⟨s, hcl⟩
      have hkn : k ≤ n := by
        have hcard := Finset.card_le_univ s
        rw [Fintype.card_fin, hcl.card_eq] at hcard
        exact hcard
      exact ⟨metric_wellFormed _ hk' hkn, s, hcl⟩
    · exact And.right

private def reduceSat (x : List Bool) : List Bool := convertGraph (reduceClique x)

private theorem polyReduceSat : IsPolyTime reduceSat :=
  isPolyTime_reduceClique.comp polyConvertGraph

private theorem reduceSat_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = maximumMinimumMetricKSpanningTreeDec (reduceSat x) := by
  rw [satDec_eq_cliqueDec_reduceClique]
  unfold reduceSat reduceClique
  cases h : Cslib.CookLevin.decodeCNF x with
  | none => exact convertGraph_correct (n := 0) (k := 1) (bits := []) rfl
  | some φ =>
    exact convertGraph_correct (n := (occs φ).length) (k := φ.length)
      (bits := cliqueBits φ) (by simp [cliqueBits])

end Helpers

/-- **SAT reduces to MAXIMUM MINIMUM METRIC K-SPANNING TREE.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: derived from Halldórsson, Iwano, Katoh and Tokuyama (1999)
(abstract: REMOTE-MST on metric graphs is NP-hard to approximate within a factor of less than 2) and
Crescenzi and Kann, MAXIMUM MINIMUM METRIC K-SPANNING TREE (APX-complete, not approximable within
$2 - \varepsilon$ for any $\varepsilon \gt 0$; reduction from MAXIMUM INDEPENDENT SET). -/
public theorem satDec_polyManyOneRed_maximumMinimumMetricKSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumMinimumMetricKSpanningTreeDec
    := by
  exact ⟨reduceSat, polyReduceSat, reduceSat_correct⟩


end MetaMathlibExt.Complexity.NPComplete.MaximumMinimumMetricKSpanningTree
