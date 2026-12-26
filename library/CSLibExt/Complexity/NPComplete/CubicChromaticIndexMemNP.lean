/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# CHROMATIC INDEX of cubic graphs belongs to NP

A proper edge coloring with three colors gives every vertex degree at most three. So once the
verifier has checked the coloring and the simple edge list, it suffices to check `2 |E| = 3 n`:
the degree sum then forces equality at every vertex. In particular, a vertex absent from the
list makes this check fail even if the listed edges admit a proper three-edge-coloring.

The certificate contains a GRAPH COLORING witness for `(n, E, n)` to check the simple edge list,
a list of length `n` to check the degree sum by comparing frame counts, and a table of colors and
edges. The verifier never enumerates a binary vertex count. On yes-instances `n ≤ |E|`, so the
extra list and the table have short encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev CubicChromaticIndexInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : CubicChromaticIndexInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

open Classical in
/-- Well-formedness of an instance: the edge list describes a simple graph (no duplicate edges
in either orientation, no self-loops, endpoints in range), and the graph is cubic: every vertex
has degree exactly 3. -/
def WellFormed (i : CubicChromaticIndexInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).IsRegularOfDegree 3

/-- The edges can be colored with 3 colors, edges sharing an endpoint getting different
colors: the line graph is 3-colorable (chromatic index at most 3). -/
def CubicChromaticIndexFeasible (i : CubicChromaticIndexInstance) : Prop :=
  (Graph i).lineGraph.Colorable 3

open Classical in
/-- CHROMATIC INDEX of cubic graphs as a decision problem over bitstrings. -/
noncomputable def cubicChromaticIndexDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CubicChromaticIndexInstance) x with
  | some i => decide (WellFormed i ∧ CubicChromaticIndexFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding (decoded_snd_list_length_le blocks_decode_sound
  length_eq_of_mapM_eq_some list_nat_encode_length_le)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyPair polyDelimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumLeafSpanningTree (length_encode_list_le gcInst touches)

/-! ### From listed pairs to the line graph -/

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The edge represented by one entry of a simple edge list. -/
private def asEdge (h : GraphColoring.WellFormed (n, es, n)) (p : ↥es.toFinset) :
    (Graph (n, es)).edgeSet :=
  let hp := List.mem_toFinset.mp p.property
  let hb := h.2 p.val hp
  ⟨s(⟨p.val.1, hb.1⟩, ⟨p.val.2, hb.2.1⟩), (Graph (n, es)).mem_edgeSet.mpr
    ⟨fun he => hb.2.2.1 (congrArg Fin.val he), Or.inl hp⟩⟩

/-- A valid edge list represents each undirected edge exactly once. -/
private noncomputable def listedEdges (h : GraphColoring.WellFormed (n, es, n)) :
    ↥es.toFinset ≃ (Graph (n, es)).edgeSet := by
  refine Equiv.ofBijective (asEdge h) ⟨?_, ?_⟩
  · intro p q he
    have he' := congrArg Subtype.val he
    simp only [asEdge, Sym2.eq_iff, Fin.ext_iff] at he'
    rcases he' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Subtype.ext (Prod.ext ha hb)
    · have hq := List.mem_toFinset.mp q.property
      have hs : q.val = (p.val.2, p.val.1) := Prod.ext hb.symm ha.symm
      exact absurd (hs ▸ hq) (h.2 _ (List.mem_toFinset.mp p.property)).2.2.2
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | mk a b =>
      rcases ((Graph (n, es)).mem_edgeSet.mp he).2 with hab | hba
      · exact ⟨⟨(a.val, b.val), List.mem_toFinset.mpr hab⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(b.val, a.val), List.mem_toFinset.mpr hba⟩, Subtype.ext Sym2.eq_swap⟩

/-- The two listed pairs share an endpoint. -/
private def overlap (p q : ℕ × ℕ) : Bool := touches p.1 q || touches p.2 q

private theorem listed_adj (h : GraphColoring.WellFormed (n, es, n)) (p q : ↥es.toFinset) :
    (Graph (n, es)).lineGraph.Adj (listedEdges h p) (listedEdges h q) ↔
      p.val ≠ q.val ∧ overlap p.val q.val = true := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, (listedEdges h).injective.ne_iff,
    ← Subtype.val_injective.ne_iff]
  apply and_congr_right
  intro _
  change (∃ v, v ∈ (asEdge h p).val ∧ v ∈ (asEdge h q).val) ↔ _
  simp only [asEdge, Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]
  simp only [Fin.ext_iff, overlap, touches, Bool.or_eq_true, decide_eq_true_eq]
  grind

open Classical in
/-- With a proper three-edge-coloring the degree sum detects cubicity. -/
private theorem cubic_iff (h : GraphColoring.WellFormed (n, es, n))
    (hc : CubicChromaticIndexFeasible (n, es)) :
    (Graph (n, es)).IsRegularOfDegree 3 ↔ 2 * es.length = 3 * n := by
  let G := Graph (n, es)
  obtain ⟨c⟩ := hc
  have hle (v : Fin n) (_ : v ∈ Finset.univ) : G.degree v ≤ 3 := by
    let f : G.incidenceSet v → Fin 3 := fun e => c ⟨e.val, e.property.1⟩
    have hi : Function.Injective f := by
      intro e e' he
      by_contra hne
      apply c.valid (v := ⟨e.val, e.property.1⟩) (w := ⟨e'.val, e'.property.1⟩) _ he
      exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun heq => hne (Subtype.ext (Subtype.mk.inj heq)), v, e.property.2, e'.property.2⟩
    simpa only [SimpleGraph.card_incidenceSet_eq_degree, Fintype.card_fin] using
      Fintype.card_le_of_injective f hi
  have hcard : G.edgeFinset.card = es.length := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (listedEdges h),
      Fintype.card_coe, List.toFinset_card_of_nodup h.1]
  have heq := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun v : Fin n => G.degree v)
    (g := fun _ => 3) hle
  rw [G.sum_degrees_eq_twice_card_edges, hcard, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_fin, Nat.mul_comm n] at heq
  simpa only [SimpleGraph.IsRegularOfDegree, Finset.mem_univ, forall_const] using heq.symm

/-! ### The certificate check -/

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Certificate := List (ℕ × ℕ) × List ℕ × List Row

/-- Each listed pair needs a row with a color below three. -/
private def covers (e : ℕ × ℕ) (r : Row) : Bool := decide (r.1 < 3) && decide (r.2 = e)

/-- Different edges of the same color must be disjoint. -/
private def compatible (r s : Row) : Bool :=
  !decide (r.1 = s.1) || decide (r.2 = s.2) || !overlap r.2 s.2

private def check (i : CubicChromaticIndexInstance) (w : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2 w.1 && decide (w.2.1.length = i.1) &&
    decide (2 * i.2.length = 3 * w.2.1.length) &&
    i.2.all (fun e => w.2.2.any (covers e)) && w.2.2.all fun r => w.2.2.all (compatible r)

private theorem sound {w : Certificate} (hw : check (n, es) w = true) :
    WellFormed (n, es) ∧ CubicChromaticIndexFeasible (n, es) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨hg, hd⟩, hsize⟩, hcov⟩, hp⟩ := hw
  have h := (GraphColoring.Verification.sound hg).1
  have hrow : ∀ p : ↥es.toFinset, ∃ a : Fin 3, (a.val, p.val) ∈ w.2.2 := by
    intro p
    obtain ⟨⟨a, e⟩, hm, ha⟩ := List.any_eq_true.mp (hcov _ (List.mem_toFinset.mp p.property))
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ⟨⟨a, ha.1⟩, ha.2 ▸ hm⟩
  choose col hc using hrow
  have hf : CubicChromaticIndexFeasible (n, es) := by
    refine ⟨SimpleGraph.Coloring.mk (fun e => col ((listedEdges h).symm e)) ?_⟩
    intro a b
    obtain ⟨p, rfl⟩ := (listedEdges h).surjective a
    obtain ⟨q, rfl⟩ := (listedEdges h).surjective b
    rw [listed_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rintro ⟨hne, ho⟩ he
    have hc' := hp _ (hc p) _ (hc q)
    simp [compatible, he, hne, ho] at hc'
  exact ⟨⟨h, (cubic_iff h hf).mpr (by rwa [hd] at hsize)⟩, hf⟩

private theorem complete {x : List Bool} (hx : bitDecode x = some (n, es))
    (hw : WellFormed (n, es)) (hf : CubicChromaticIndexFeasible (n, es)) :
    ∃ w : Certificate, check (n, es) w = true ∧ (bitEncode w).length ≤ 60 * (x.length + 1) ^ 2 := by
  classical
  have h : GraphColoring.WellFormed (n, es, n) := hw.1
  have hs := (cubic_iff h hf).mp hw.2
  have hg : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n es).colorable_of_fintype
  obtain ⟨g, hok, hlen, hb⟩ := GraphColoring.Verification.complete h hg
  obtain ⟨c⟩ := hf
  let row : ↥es.toFinset → Row := fun p => ((c (listedEdges h p)).val, p.val)
  let rows := es.toFinset.attach.toList.map row
  let d := List.replicate n (0 : ℕ)
  refine ⟨(g, d, rows), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, d,
      List.length_replicate]
    refine ⟨⟨⟨⟨hok, trivial⟩, hs⟩, ?_⟩, ?_⟩
    · intro e he
      let p : ↥es.toFinset := ⟨e, List.mem_toFinset.mpr he⟩
      refine List.any_eq_true.mpr ⟨row p, List.mem_map.mpr ⟨p, by simp, rfl⟩, ?_⟩
      simp only [covers, row, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨(c (listedEdges h p)).isLt, rfl⟩
    · intro r hr s hs'
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hs'
      by_cases he : p.val = q.val
      · simp [compatible, row, he]
      by_cases ho : overlap p.val q.val = true
      · have hd := c.valid ((listed_adj h p q).mpr ⟨he, ho⟩)
        simp [compatible, row, Fin.val_ne_of_ne hd]
      · simp [compatible, row, ho]
  · have hl := decoded_snd_list_length_le hx
    have hn : n ≤ es.length := by omega
    have bg := GraphColoring.Verification.witness_length_le g (2 * es.length) hb
    rw [hlen] at bg
    have bd := list_nat_encode_length_le d 0 (by simp [d])
    simp only [d, List.length_replicate, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at bd
    have br : (bitEncode rows).length ≤ rows.length * (2 * (3 * n + 8) + 1) := by
      refine length_encode_list_le rows fun r hr => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hu, hv, -⟩ := h.2 _ (List.mem_toFinset.mp p.property)
      change p.val.1 < n at hu
      change p.val.2 < n at hv
      have su := Nat.size_le.mpr (hu.trans Nat.lt_two_pow_self)
      have sv := Nat.size_le.mpr (hv.trans Nat.lt_two_pow_self)
      have sc := Nat.size_le.mpr ((c (listedEdges h p)).isLt.trans Nat.lt_two_pow_self)
      change (delimit (bitEncode (c (listedEdges h p)).val) ++
        (delimit (bitEncode p.val.1) ++ bitEncode p.val.2)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega
    have hrl : rows.length = es.length := by
      simp [rows, List.toFinset_card_of_nodup h.1]
    rw [hrl] at br
    change (delimit (bitEncode g) ++ (delimit (bitEncode d) ++ bitEncode rows)).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith [Nat.mul_le_mul hn hl]

/-! ### Reading the certificate on raw bits -/

private def readPair (b : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame b), decodeNat (afterFrame b))

private def readRow (b : List Bool) : Row :=
  (decodeNat (firstFrame b), readPair (afterFrame b))

private theorem readPair_eq {b : List Bool} {p : ℕ × ℕ} (h : bitDecode b = some p) :
    readPair b = p :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem readRow_eq {b : List Bool} {r : Row} (h : bitDecode b = some r) :
    readRow b = r :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (readPair_eq (decode_pair_fields h).2)

/-- Compare two copies of the edge list with three copies of the vertex tally. -/
private def balance (E D : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (E ++ E) (D ++ D ++ D)

private theorem balance_eq {E D : List Bool} {d : List ℕ} (he : bitDecode E = some es)
    (hd : bitDecode D = some d) : balance E D = decide (2 * es.length = 3 * d.length) := by
  obtain ⟨xs, hx, hxs⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨ys, hy, hys⟩ := Option.bind_eq_some_iff.mp hd
  have h := all2_frames (fun _ _ _ => true) [] (xs ++ xs) (ys ++ ys ++ ys)
  rw [balance, blocks_decode_sound hx, blocks_decode_sound hy, length_eq_of_mapM_eq_some _ hxs,
    length_eq_of_mapM_eq_some _ hys]
  have ht (l : List (List Bool × List Bool)) : l.all (fun _ => true) = true :=
    List.all_eq_true.mpr fun _ _ => rfl
  have triple (t : ℕ) : 3 * t = t + (t + t) := by omega
  simpa [ht, two_mul, triple] using h

private def hasColor (R e : List Bool) : Bool :=
  anyF (fun p r => covers (readPair p) (readRow r)) e R

private def fits (R r : List Bool) : Bool :=
  allF (fun p q => compatible (readRow p) (readRow q)) r R

private def raw (N E G D R : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) G && frameCountEq N D && balance E D &&
    allF hasColor R E && allF fits R R

/-- Reject failed decodings before interpreting the raw fields. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CubicChromaticIndexInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    raw (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (firstFrame (afterFrame q.2))
      (afterFrame (afterFrame q.2))

private theorem verify_eq {x w : List Bool} {t : Certificate} (hx : bitDecode x = some (n, es))
    (hw : bitDecode w = some t) : verify (x, w) = check (n, es) t := by
  obtain ⟨g, d, rows⟩ := t
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨hg, ht⟩ := decode_pair_fields hw
  obtain ⟨hd, hr⟩ := decode_pair_fields ht
  have hgc : bitDecode (α := GraphColoring.GraphColoringInstance)
      (gcInst (firstFrame x) (afterFrame x)) = some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, raw, check,
    GraphColoring.Verification.gcCheck, hgc, hg, frameCountEq_decode hd, Option.some.inj hn,
    balance_eq he hd]
  congr 1
  · congr 1
    refine allF_decode he fun b p hb => ?_
    exact anyF_decode hr fun a r ha => by rw [readPair_eq hb, readRow_eq ha]
  · refine allF_decode hr fun b p hb => ?_
    exact allF_decode hr fun a r ha => by rw [readRow_eq hb, readRow_eq ha]

/-! ### Running time and NP membership -/

private theorem polyRaw {N E G D R : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hg : IsPolyTime G) (hd : IsPolyTime D) (hr : IsPolyTime R) :
    IsPolyTime fun s => raw (N s) (E s) (G s) (D s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hgc := (polyPair (polyAppend (polyAppend (hn.comp polyDelimit) (he.comp polyDelimit)) hn)
    hg).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hbal : IsPolyTime fun s => balance (E s) (D s) :=
    polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst [])
      (polyAppend he he) (polyAppend (polyAppend hd hd) hd)
  have hcov : IsPolyTime fun s => covers (readPair (firstFrame s)) (readRow (afterFrame s)) := by
    simp only [covers, readPair, readRow, Prod.ext_iff, Bool.decide_and]
    exact combine Bool.and (polyNatLt (a.comp f) (polyConst (bitEncode (3 : ℕ))))
      (combine Bool.and (polyNatEq ((a.comp a).comp f) (f.comp f))
        (polyNatEq ((a.comp a).comp a) (f.comp a)))
  have hc : IsPolyTime fun s => hasColor (firstFrame s) (afterFrame s) :=
    polyAnyF (P := fun p r => covers (readPair p) (readRow r)) hcov a f
  have hfit : IsPolyTime fun s => compatible (readRow (firstFrame s)) (readRow (afterFrame s)) := by
    have u := (f.comp a).comp f
    have v := (f.comp a).comp a
    have x := (a.comp a).comp f
    have y := (a.comp a).comp a
    simp only [compatible, readRow, readPair, Prod.ext_iff, Bool.decide_and, overlap, touches]
    exact combine Bool.or (combine Bool.or (polyNotB (polyNatEq (f.comp f) (a.comp f)))
      (combine Bool.and (polyNatEq u x) (polyNatEq v y)))
      (polyNotB (combine Bool.or (combine Bool.or (polyNatEq x u) (polyNatEq y u))
        (combine Bool.or (polyNatEq x v) (polyNatEq y v))))
  have hp : IsPolyTime fun s => fits (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun p q => compatible (readRow p) (readRow q)) hfit a f
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hgc (polyFrameCountEq hn hd)) hbal) (polyAllF hc hr he)) (polyAllF hp hr hr)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have rest := w.comp polyAfterFrame
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable CubicChromaticIndexInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list pair)
  have cert : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list pair)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair)))
  have hr := polyRaw (x.comp polyFirstFrame) (x.comp polyAfterFrame) (w.comp polyFirstFrame)
    (rest.comp polyFirstFrame) (rest.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) hr) ?_
  rintro ⟨s, t⟩
  have enc : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [Function.comp_apply, enc, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **CHROMATIC INDEX of cubic graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cubicChromaticIndex_mem_NP :
    cubicChromaticIndexDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CubicChromaticIndexInstance) x with
  | none => simp [cubicChromaticIndexDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [cubicChromaticIndexDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hp, hl⟩ := complete hx hw hf
      exact ⟨bitEncode w, by simpa using hl, (verify_eq hx (bitDecode_bitEncode w)).trans hp⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some t => exact sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex
