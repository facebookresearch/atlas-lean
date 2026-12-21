/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.GetD

/-!
# EDGE COLORING belongs to NP

The certificate lists one binary color per edge. The GRAPH COLORING verifier checks the
edge list by using the endpoints themselves as vertex colors, with `n` colors available.
Two nested lockstep scans compare every pair of colored edges. Since the edge list has no
repetitions, comparing the edges for equality suffices to detect a comparison with itself.
The vertex count and color bound occur only in binary comparisons, not as loop bounds.
For an input of length `L`, the edge list has at most `L` entries. The binary color bound
can gain one bit when normalized, so a framed color takes at most `2 (L + 1) + 1` bits.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), EDGE COLORING; I. Holyer,
"The NP-completeness of edge-coloring" (1981).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeColoring

/-- **Edge coloring instances.** An instance of EDGE COLORING is a triple $(n, E, K)$ consisting
of a natural number $n$, the number of vertices, a finite list $E$ of ordered pairs of natural
numbers, the edges, and a natural number $K$, the bound on the number of colors. -/
abbrev EdgeColoringInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- **Adjacency in an edge coloring edge list.** Given a list $E$ of ordered pairs of natural
numbers and natural numbers $u$ and $v$, the boolean adjacency of $u$ and $v$ in $E$ is true
exactly when $(u, v)$ or $(v, u)$ occurs in $E$. -/
def Adj (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

/-- **Well-formed edge coloring instances.** An edge coloring instance $(n, E, K)$ is well formed
when the list $E$ has no repeated entries and every pair $(a, b)$ in $E$ satisfies $a < n$,
$b < n$ and $a \ne b$, and $(b, a)$ does not occur in $E$. -/
def WellFormed (i : EdgeColoringInstance) : Prop :=
  i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1

/-- **Feasible edge coloring instances.** Let $(n, E, K)$ be an edge coloring instance with edge
list $E = (e_0, \dots, e_{m-1})$, where the endpoints of a pair $(x, y)$ are $x$ and $y$. The
instance is feasible when there is a list $(c_0, \dots, c_{m-1})$ of natural numbers with
$c_j < K$ for every $j$ such that $c_a \ne c_b$ for all distinct $a, b < m$ for which $e_a$ and
$e_b$ share an endpoint. -/
def EdgeColoringFeasible
    (i : EdgeColoringInstance) : Prop :=
  ∃ coloring : List ℕ, coloring.length = i.2.1.length ∧ (∀ c ∈ coloring, c < i.2.2) ∧
    ∀ a < i.2.1.length, ∀ b < i.2.1.length, a ≠ b →
      ((i.2.1.getD a (0, 0)).1 = (i.2.1.getD b (0, 0)).1 ∨
        (i.2.1.getD a (0, 0)).1 = (i.2.1.getD b (0, 0)).2 ∨
        (i.2.1.getD a (0, 0)).2 = (i.2.1.getD b (0, 0)).1 ∨
        (i.2.1.getD a (0, 0)).2 = (i.2.1.getD b (0, 0)).2) →
      coloring.getD a 0 ≠ coloring.getD b 0

open Classical in
/-- **EDGE COLORING as a decision problem.** The EDGE COLORING decision problem accepts a
bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding of edge coloring
instances, to an instance that is well formed and feasible. Bitstrings that do not decode are
rejected. -/
noncomputable def edgeColoringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EdgeColoringInstance) x with
  | some i => decide (WellFormed i ∧ EdgeColoringFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Checking the edge list and the coloring -/

open GraphColoring.Verification in
-- The identity vertex coloring is available even for the graph on zero vertices.
private theorem identity_ok (n k : ℕ) (es : List (ℕ × ℕ)) :
    ok n n es es = true ↔ WellFormed (n, es, k) := by
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  have hr := recs_map es id
  rw [List.map_id] at hr
  simp only [ok, hr, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true, allPairs_iff, List.pairwise_map, id_eq]
  refine ⟨⟨⟨trivial, eq_or_ne n 0⟩, ?_⟩, ?_⟩
  · intro r h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨hu, hv, hne, -⟩ := hw e he
    exact (single_iff _ _ _).mpr ⟨hu, hv, hu, hv, hne, hne⟩
  · refine List.Pairwise.imp_of_mem ?_ hnd
    intro e f he hf hne
    apply (pairOk_iff _ _).mpr
    refine ⟨fun h => hne (Prod.ext h.1 h.2), ?_, id, id, id, id⟩
    intro h
    exact (hw e he).2.2.2 ((Prod.ext h.2 h.1 : (e.2, e.1) = f).symm ▸ hf)

private def compareEdges (e : ℕ × ℕ) (c : ℕ) (f : ℕ × ℕ) (d : ℕ) : Bool :=
  (decide (e.1 = f.1) && decide (e.2 = f.2)) ||
    !(decide (e.1 = f.1) || decide (e.1 = f.2) || decide (e.2 = f.1) || decide (e.2 = f.2)) ||
    !decide (c = d)

private theorem compareEdges_iff (e f : ℕ × ℕ) (c d : ℕ) :
    compareEdges e c f d = true ↔ e ≠ f →
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → c ≠ d := by
  simp only [compareEdges, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Prod.ext_iff]
  tauto

-- Compare positions by comparing edges: the graph check has excluded repeated edges.
private theorem coloredEdges_iff {es : List (ℕ × ℕ)} {cs : List ℕ}
    (hnd : es.Nodup) (hlen : es.length = cs.length) :
    (∀ p ∈ es.zip cs, ∀ q ∈ es.zip cs, compareEdges p.1 p.2 q.1 q.2 = true) ↔
      ∀ a < es.length, ∀ b < es.length, a ≠ b →
        ((es.getD a (0, 0)).1 = (es.getD b (0, 0)).1 ∨
          (es.getD a (0, 0)).1 = (es.getD b (0, 0)).2 ∨
          (es.getD a (0, 0)).2 = (es.getD b (0, 0)).1 ∨
          (es.getD a (0, 0)).2 = (es.getD b (0, 0)).2) → cs.getD a 0 ≠ cs.getD b 0 := by
  have hz : (es.zip cs).length = es.length := by simp [← hlen]
  simp only [List.forall_mem_iff_getElem, List.getElem_zip, compareEdges_iff, ne_eq,
    hnd.getElem_inj_iff]
  constructor
  · intro h a ha b hb
    rw [List.getD_eq_getElem es _ ha, List.getD_eq_getElem es _ hb,
      List.getD_eq_getElem cs _ (ha.trans_eq hlen), List.getD_eq_getElem cs _ (hb.trans_eq hlen)]
    exact h a (ha.trans_eq hz.symm) b (hb.trans_eq hz.symm)
  · intro h a ha b hb
    have h' := h a (ha.trans_eq hz) b (hb.trans_eq hz)
    rw [List.getD_eq_getElem es _ (ha.trans_eq hz), List.getD_eq_getElem es _ (hb.trans_eq hz),
      List.getD_eq_getElem cs _ (ha.trans_eq (hz.trans hlen)),
      List.getD_eq_getElem cs _ (hb.trans_eq (hz.trans hlen))] at h'
    exact h'

/-! ### Scanning the raw frames -/

private def readEdge (p : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem readEdge_eq {p : List Bool} {e : ℕ × ℕ} (hp : bitDecode p = some e) :
    readEdge p = e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj ha) (Option.some.inj hb)

-- The inner scan retains one edge with its color as context.
private def edgePair (p f d : List Bool) : Bool :=
  compareEdges (readEdge (firstFrame p)) (decodeNat (afterFrame p)) (readEdge f) (decodeNat d)

-- The outer scan retains both full lists as context.
private def compareRow (lists e c : List Bool) : Bool :=
  all2 edgePair (delimit e ++ c) (firstFrame lists) (afterFrame lists)

private def checkColors (edges colors : List Bool) : Bool :=
  all2 compareRow (delimit edges ++ colors) edges colors

private theorem checkColors_eq {edges colors : List Bool} {es : List (ℕ × ℕ)} {cs : List ℕ}
    (he : bitDecode edges = some es) (hc : bitDecode colors = some cs) :
    checkColors edges colors = (decide (es.length = cs.length) && (es.zip cs).all fun p =>
      decide (es.length = cs.length) && (es.zip cs).all fun q =>
        compareEdges p.1 p.2 q.1 q.2) := by
  unfold checkColors
  apply all2_decode he hc (Q := fun a b => decide (es.length = cs.length) &&
    (es.zip cs).all fun q => compareEdges a b q.1 q.2)
  intro e c a b ha hb
  rw [compareRow, firstFrame_delimit, afterFrame_delimit]
  apply all2_decode he hc (Q := compareEdges a b)
  intro f d u v hu hv
  rw [edgePair, firstFrame_delimit, afterFrame_delimit, readEdge_eq ha, readEdge_eq hu,
    (Option.some.inj hb : decodeNat c = b), (Option.some.inj hv : decodeNat d = v)]

private def verifyEdges (q : List Bool × List Bool) : Bool :=
  let n := firstFrame q.1
  let es := firstFrame (afterFrame q.1)
  let k := afterFrame (afterFrame q.1)
  (bitDecode (α := EdgeColoringInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    GraphColoring.Verification.gcCheck (delimit n ++ (delimit es ++ n)) es &&
    allF (fun b c => decide (decodeNat c < decodeNat b)) k q.2 && checkColors es q.2

private theorem verifyEdges_iff {x w : List Bool} {n k : ℕ} {es : List (ℕ × ℕ)} {cs : List ℕ}
    (hx : bitDecode x = some (n, es, k)) (hw : bitDecode w = some cs) :
    verifyEdges (x, w) = true ↔ WellFormed (n, es, k) ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c < k) ∧
      ∀ p ∈ es.zip cs, ∀ q ∈ es.zip cs, compareEdges p.1 p.2 q.1 q.2 = true := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  have hlt : allF (fun b c => decide (decodeNat c < decodeNat b)) (afterFrame (afterFrame x)) w =
      cs.all (fun c => decide (c < k)) := by
    apply allF_decode hw
    intro p c hp
    rw [(Option.some.inj hp : decodeNat p = c),
      (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = k)]
  simp only [verifyEdges, hx, hw, Option.isSome_some, GraphColoring.Verification.gcCheck, hg, he,
    hlt, checkColors_eq he hw, Bool.and_eq_true, true_and, identity_ok n k, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, hb⟩, hl, hp⟩
    exact ⟨h, hl.symm, hb, fun p hmem => (hp p hmem).2⟩
  · rintro ⟨h, hl, hb, hp⟩
    exact ⟨⟨h, hb⟩, hl.symm, fun p hmem => ⟨hl.symm, hp p hmem⟩⟩

/-! ### Polynomial time and certificate size -/

private theorem polyCheckColors {E C : List Bool → List Bool} (hE : IsPolyTime E)
    (hC : IsPolyTime C) : IsPolyTime fun s => checkColors (E s) (C s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s =>
      edgePair (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have hu := (hF.comp hF).comp hF
    have hv := (hF.comp hF).comp hA
    have ha := (hA.comp hF).comp hF
    have hb := (hA.comp hF).comp hA
    have hua := polyNatEq hu ha
    have hvb := polyNatEq hv hb
    exact combine Bool.or (combine Bool.or (combine Bool.and hua hvb)
      (polyNotB (combine Bool.or (combine Bool.or (combine Bool.or hua (polyNatEq hu hb))
        (polyNatEq hv ha)) hvb))) (polyNotB (polyNatEq (hF.comp hA) (hA.comp hA)))
  have hRow : IsPolyTime fun s =>
      compareRow (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hPair (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF) (hF.comp hA)
  exact polyAll2 hRow (polyPack hE hC) hE hC

private theorem polyVerifyEdges : IsPolyTime verifyEdges := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := hx.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hi : PolyDecodable EdgeColoringInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat)
  have hg := (StreamScan.polyPair (polyPack hn (polyPack he hn)) he).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hb : IsPolyTime fun s => allF (fun b c => decide (decodeNat c < decodeNat b))
      (afterFrame (afterFrame (StreamScan.unframeBits (firstFrame s))))
      (StreamScan.unframeBits (afterFrame s)) :=
    polyAllF (polyNatLt polyAfterFrame polyFirstFrame) hk hw
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (hi _ hx) (polyDecodable_list polyDecodable_nat _ hw)) hg) hb) (polyCheckColors he hw)
  refine Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verifyEdges]

-- A color below `k` takes at most as many bits as the normalized binary bound.
private theorem color_length_le {x : List Bool} {n k : ℕ} {es : List (ℕ × ℕ)} {cs : List ℕ}
    (hx : bitDecode x = some (n, es, k)) (hl : cs.length = es.length) (hb : ∀ c ∈ cs, c < k) :
    (bitEncode cs).length ≤ (Polynomial.X * (2 * (Polynomial.X + 1) + 1) : Polynomial ℕ).eval
      x.length := by
  have hk : decodeNat (afterFrame (afterFrame x)) = k :=
    Option.some.inj (decode_pair_fields (decode_pair_fields hx).2).2
  have hs : k.size ≤ x.length + 1 := by
    rw [← hk, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans
      (Nat.add_le_add_right ((length_afterFrame_le _).trans (length_afterFrame_le x)) 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  refine (list_nat_encode_length_le cs (x.length + 1) fun c hc =>
    (Nat.size_le_size (hb c hc).le).trans hs).trans ?_
  exact Nat.mul_le_mul_right _ (hl.trans_le (decoded_middle_list_length_le hx))

/-- **EDGE COLORING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem edgeColoring_mem_NP :
    edgeColoringDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (2 * (Polynomial.X + 1) + 1), verifyEdges, polyVerifyEdges, fun x => ?_⟩
  cases hx : bitDecode (α := EdgeColoringInstance) x with
  | none => simp [edgeColoringDec, verifyEdges, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simp only [edgeColoringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨h, cs, hl, hb, hp⟩
      refine ⟨bitEncode cs, color_length_le hx hl hb, ?_⟩
      exact (verifyEdges_iff hx (bitDecode_bitEncode cs)).mpr
        ⟨h, hl, hb, (coloredEdges_iff h.1 hl.symm).mpr hp⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [verifyEdges, hw] at hv
      | some cs =>
        obtain ⟨h, hl, hb, hp⟩ := (verifyEdges_iff hx hw).mp hv
        exact ⟨h, cs, hl, hb, (coloredEdges_iff h.1 hl.symm).mp hp⟩

end MetaMathlibExt.Complexity.NPComplete.EdgeColoring
