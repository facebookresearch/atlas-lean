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
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# CHROMATIC INDEX of regular graphs belongs to NP

For fixed `k ≥ 3`, a certificate supplies a GRAPH COLORING certificate with `n` colors to check
that the input lists the edges of a simple graph on `Fin n`, a list of `n` placeholders, and a
table giving a color below `k` for every edge. Distinct edges sharing an endpoint must receive
distinct colors. Thus each vertex has degree at most `k`, so regularity is equivalent to the
single count `k * n = 2 * |E|`. Comparing `k` copies of the placeholder list with two copies of
the input edge list checks this without iterating up to the binary vertex count. On yes-instances
`n ≤ 2 * |E|`, so a polynomially bounded certificate suffices even for sparse encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev ChromaticIndexRegularInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : ChromaticIndexRegularInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

open Classical in
/-- Well-formedness of an instance for the fixed degree `k`: the edge list describes a simple
graph (no duplicate edges in either orientation, no self-loops, endpoints in range), and the
graph is `k`-regular: every vertex has degree exactly `k`. -/
def WellFormed (k : ℕ) (i : ChromaticIndexRegularInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).IsRegularOfDegree k

/-- The edges can be colored with `k` colors, edges sharing an endpoint getting different
colors: the line graph is `k`-colorable (chromatic index at most `k`). -/
def ChromaticIndexRegularFeasible (k : ℕ) (i : ChromaticIndexRegularInstance) : Prop :=
  (Graph i).lineGraph.Colorable k

open Classical in
/-- CHROMATIC INDEX of `k`-regular graphs, for the fixed `k`, as a decision problem over
bitstrings. -/
noncomputable def chromaticIndexRegularDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ChromaticIndexRegularInstance) x with
  | some i => decide (WellFormed k i ∧ ChromaticIndexRegularFeasible k i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Reading the edge list -/

private abbrev Edge := ℕ × ℕ
private abbrev Entry := ℕ × Edge
private abbrev Certificate := List Edge × List ℕ × List Entry

variable {n k : ℕ} {es : List (ℕ × ℕ)}

private def listedEdge (h : GraphColoring.WellFormed (n, es, n)) (e : ↥es.toFinset) :
    (Graph (n, es)).edgeSet :=
  let he := List.mem_toFinset.mp e.property
  let b := h.2 _ he
  ⟨s(⟨e.val.1, b.1⟩, ⟨e.val.2, b.2.1⟩), by
    rw [SimpleGraph.mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun hh => b.2.2.1 (congrArg Fin.val hh), Or.inl he⟩⟩

private theorem listedEdge_bijective (h : GraphColoring.WellFormed (n, es, n)) :
    Function.Bijective (listedEdge h) := by
  constructor
  · rintro ⟨⟨a, b⟩, he⟩ ⟨⟨c, d⟩, hf⟩ heq
    have hval := congrArg Subtype.val heq
    simp only [listedEdge, Sym2.eq_iff, Fin.mk.injEq] at hval
    rcases hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (h.2 _ (List.mem_toFinset.mp he)).2.2.2.elim (List.mem_toFinset.mp hf)
  · rintro ⟨⟨a, b⟩, hab⟩
    rw [SimpleGraph.mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with he | he
    · exact ⟨⟨_, List.mem_toFinset.mpr he⟩, rfl⟩
    · exact ⟨⟨_, List.mem_toFinset.mpr he⟩, Subtype.ext Sym2.eq_swap⟩

private def meet (e f : Edge) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2

private theorem listedEdge_adj (h : GraphColoring.WellFormed (n, es, n)) (e f : ↥es.toFinset) :
    (Graph (n, es)).lineGraph.Adj (listedEdge h e) (listedEdge h f) ↔
      e.val ≠ f.val ∧ meet e.val f.val := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, (listedEdge_bijective h).1.ne_iff,
    ← Subtype.val_injective.ne_iff]
  simp only [listedEdge, Sym2.mem_iff, meet]
  simp only [or_and_right, exists_or, exists_eq_left, Fin.mk.injEq, or_assoc]

/-- A proper edge coloring bounds all degrees. Equality in the degree sum then detects
regularity, including isolated vertices which do not appear in the input list. -/
private theorem regular_iff (h : GraphColoring.WellFormed (n, es, n))
    (hc : ChromaticIndexRegularFeasible k (n, es)) :
    WellFormed k (n, es) ↔ k * n = 2 * es.length := by
  classical
  let G := Graph (n, es)
  obtain ⟨C⟩ := hc
  have le (v : Fin n) : G.degree v ≤ k := by
    let castEdge : G.incidenceSet v → G.edgeSet := fun e => ⟨e.val, e.property.1⟩
    have inj : Function.Injective (fun e => C (castEdge e)) := by
      intro e f heq
      by_contra hne
      have hdiff : castEdge e ≠ castEdge f := by
        intro he
        have he' := congrArg Subtype.val he
        exact hne (Subtype.ext he')
      exact C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hdiff, v, e.property.2, f.property.2⟩) heq
    rw [← G.card_incidenceSet_eq_degree]
    simpa using Fintype.card_le_of_injective _ inj
  have hcard : G.edgeFinset.card = es.length := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (Equiv.ofBijective _
      (listedEdge_bijective h)), Fintype.card_coe, List.toFinset_card_of_nodup h.1]
  have hsum : (∑ v : Fin n, G.degree v) = ∑ _v : Fin n, k ↔ ∀ v : Fin n, G.degree v = k := by
    rw [Finset.sum_eq_sum_iff_of_le (fun v _ => le v)]
    simp
  rw [G.sum_degrees_eq_twice_card_edges, hcard, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm n, eq_comm] at hsum
  exact ⟨fun hw => hsum.mpr hw.2, fun he => ⟨h, hsum.mp he⟩⟩

/-! ### The certificate on decoded data -/

private def covers (k : ℕ) (e : Edge) (r : Entry) : Bool :=
  decide (r.1 < k) && decide (e = r.2)

private def compatible (r s : Entry) : Bool :=
  decide (r.2 = s.2) || !(decide (r.2.1 = s.2.1) || decide (r.2.1 = s.2.2) ||
    decide (r.2.2 = s.2.1) || decide (r.2.2 = s.2.2)) || !decide (r.1 = s.1)

private theorem compatible_iff (r s : Entry) : compatible r s = true ↔
    r.2 ≠ s.2 → meet r.2 s.2 → r.1 ≠ s.1 := by
  simp only [compatible, meet, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  tauto

private def check (k n : ℕ) (es : List Edge) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok n n es c.1 && decide (c.2.1.length = n) &&
    decide (k * c.2.1.length = 2 * es.length) &&
    es.all (fun e => c.2.2.any (covers k e)) && c.2.2.all (fun r => c.2.2.all (compatible r))

private theorem check_sound {c : Certificate} (hc : check k n es c = true) :
    WellFormed k (n, es) ∧ ChromaticIndexRegularFeasible k (n, es) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    covers, compatible_iff] at hc
  obtain ⟨⟨⟨⟨hg, hn⟩, hsize⟩, hcov⟩, hp⟩ := hc
  have h := (GraphColoring.Verification.sound hg).1
  have existsColor (e : ↥es.toFinset) : ∃ a : Fin k, (a.val, e.val) ∈ c.2.2 := by
    obtain ⟨r, hr, ha, he⟩ := hcov _ (List.mem_toFinset.mp e.property)
    exact ⟨⟨r.1, ha⟩, by rw [he]; exact hr⟩
  -- The table need not be a function. Choose any in-range color recorded for each edge;
  -- compatibility holds for all pairs of rows and hence for the chosen ones.
  choose col hcol using existsColor
  let equiv := Equiv.ofBijective _ (listedEdge_bijective h)
  have hf : ChromaticIndexRegularFeasible k (n, es) := by
    refine ⟨SimpleGraph.Coloring.mk (fun e => col (equiv.symm e)) ?_⟩
    intro e f hadj
    have ha := (listedEdge_adj h (equiv.symm e) (equiv.symm f)).mp (by
      change (Graph (n, es)).lineGraph.Adj (equiv _) (equiv _)
      simpa using hadj)
    exact fun heq => hp _ (hcol _) _ (hcol _) ha.1 ha.2 (congrArg Fin.val heq)
  exact ⟨(regular_iff h hf).mpr (hn ▸ hsize), hf⟩

private theorem table_length (rs : List Entry)
    (hb : ∀ r ∈ rs, r.1 < k ∧ r.2.1 < n ∧ r.2.2 < n) :
    (bitEncode rs).length ≤ rs.length * (4 * k + 6 * n + 5) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨ha, hu, hv⟩ := hb r List.mem_cons_self
    have hs {a b : ℕ} (h : a < b) : a.size ≤ b := Nat.size_le.mpr (h.trans Nat.lt_two_pow_self)
    have ht := ih fun s h => hb s (List.mem_cons_of_mem _ h)
    change (delimit (delimit (bitEncode r.1) ++
      (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons]
    rw [Nat.add_mul rs.length 1, one_mul]
    have := hs ha
    have := hs hu
    have := hs hv
    omega

private theorem check_complete {x : List Bool} (hk : 3 ≤ k) (hx : bitDecode x = some (n, es))
    (hw : WellFormed k (n, es)) (hf : ChromaticIndexRegularFeasible k (n, es)) :
    ∃ c : Certificate, check k n es c = true ∧
      (bitEncode c).length ≤ 60 * (x.length + k + 1) ^ 2 := by
  classical
  have h : GraphColoring.WellFormed (n, es, n) := hw.1
  have hcount := (regular_iff h hf).mp hw
  have hgc : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n es).colorable_of_fintype
  obtain ⟨cs, hc, hlen, hb⟩ := GraphColoring.Verification.complete h hgc
  obtain ⟨C⟩ := hf
  let row : ↥es.toFinset → Entry := fun e => ((C (listedEdge h e)).val, e.val)
  let rs := (Finset.univ : Finset ↥es.toFinset).toList.map row
  let vs := List.replicate n (0 : ℕ)
  refine ⟨(cs, vs, rs), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      covers, compatible_iff, vs, List.length_replicate]
    refine ⟨⟨⟨⟨hc, trivial⟩, hcount⟩, ?_⟩, ?_⟩
    · intro e he
      let a : ↥es.toFinset := ⟨e, List.mem_toFinset.mpr he⟩
      exact ⟨row a, List.mem_map.mpr ⟨a, by simp, rfl⟩, (C (listedEdge h a)).isLt, rfl⟩
    · intro r hr s hs hne hm
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp hs
      exact fun he => C.valid ((listedEdge_adj h e f).mpr ⟨hne, hm⟩) (Fin.ext he)
  · have hcs := GraphColoring.Verification.witness_length_le cs _ hb
    rw [hlen] at hcs
    have hvs : (bitEncode vs).length ≤ n := by
      simpa [vs] using list_nat_encode_length_le vs 0 (by simp [vs])
    have hrs := table_length (k := k) (n := n) rs (by
      intro r hr
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
      have he := h.2 _ (List.mem_toFinset.mp e.property)
      exact ⟨(C (listedEdge h e)).isLt, he.1, he.2.1⟩)
    have hrl : rs.length = es.length := by
      simp [rs, List.toFinset_card_of_nodup h.1]
    rw [hrl] at hrs
    have hn : n ≤ 2 * es.length := hcount ▸ Nat.le_mul_of_pos_left n (by omega : 0 < k)
    have hm := decoded_snd_list_length_le hx
    change (delimit (bitEncode cs) ++ (delimit (bitEncode vs) ++ bitEncode rs)).length ≤ _
    simp only [List.length_append, length_delimit]
    have h₁ := Nat.mul_le_mul hm (show 6 * (2 * es.length) + 3 ≤ 12 * x.length + 3 by omega)
    have h₂ := Nat.mul_le_mul hm (show 4 * k + 6 * n + 5 ≤ 4 * k + 12 * x.length + 5 by omega)
    nlinarith

/-! ### The same check on arbitrary bit strings -/

private def readEdge (e : List Bool) : Edge :=
  (decodeNat (firstFrame e), decodeNat (afterFrame e))

private def readEntry (r : List Bool) : Entry :=
  (decodeNat (firstFrame r), readEdge (afterFrame r))

private def lookupRow (k : ℕ) (e r : List Bool) : Bool := covers k (readEdge e) (readEntry r)

private def compareRows (r s : List Bool) : Bool := compatible (readEntry r) (readEntry s)

private def copies (m : ℕ) (x : List Bool) := (List.replicate m x).flatten

private def counts (k : ℕ) (V E : List Bool) : Bool :=
  all2 (fun _ _ _ => true) [] (copies k V) (copies 2 E)

private def fields (k : ℕ) (N E C V R : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C &&
    frameCountEq N V && counts k V E &&
    allF (fun t e => anyF (lookupRow k) e t) R E && allF (fun t r => allF compareRows r t) R R

private def verify (k : ℕ) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ChromaticIndexRegularInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    fields k (firstFrame q.1) (afterFrame q.1) (firstFrame q.2)
      (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

private theorem copies_blocks {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) (m : ℕ) :
    ∃ bs : List (List Bool), copies m x = (bs.map delimit).flatten ∧ bs.length = m * as.length := by
  obtain ⟨ys, hy, hm⟩ := Option.bind_eq_some_iff.mp h
  have he := blocks_decode_sound hy
  have hl := length_eq_of_mapM_eq_some _ hm
  induction m with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ m ih =>
    obtain ⟨bs, hb, hlen⟩ := ih
    refine ⟨ys ++ bs, ?_, by rw [List.length_append, hlen, Nat.succ_mul, hl, add_comm]⟩
    change (List.replicate (m + 1) x).flatten = _
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.flatten_append]
    exact congrArg₂ List.append he hb

private theorem counts_eq {V E : List Bool} {vs : List ℕ} (hv : bitDecode V = some vs)
    (he : bitDecode E = some es) : counts k V E = decide (k * vs.length = 2 * es.length) := by
  obtain ⟨bs, hb, hl⟩ := copies_blocks hv k
  obtain ⟨cs, hc, hm⟩ := copies_blocks he 2
  rw [counts, hb, hc, all2_frames, hl, hm, Bool.eq_iff_iff]
  simp [List.all_eq_true]

private theorem readEdge_eq {e : List Bool} {a : Edge} (he : bitDecode e = some a) :
    readEdge e = a := by
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  exact Prod.ext (Option.some.inj hu) (Option.some.inj hv)

private theorem readEntry_eq {r : List Bool} {a : Entry} (hr : bitDecode r = some a) :
    readEntry r = a := by
  obtain ⟨hc, he⟩ := decode_pair_fields hr
  exact Prod.ext (Option.some.inj hc) (readEdge_eq he)

private theorem fields_eq {N E C V R : List Bool} {cs : List Edge} {vs : List ℕ} {rs : List Entry}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) (hc : bitDecode C = some cs)
    (hv : bitDecode V = some vs) (hr : bitDecode R = some rs) :
    fields k N E C V R = check k n es (cs, vs, rs) := by
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit E ++ N)) = some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  have hcov : allF (fun t e => anyF (lookupRow k) e t) R E =
      es.all (fun e => rs.any (covers k e)) := by
    refine allF_decode he fun e a ha => anyF_decode hr fun r b hb => ?_
    rw [lookupRow, readEdge_eq ha, readEntry_eq hb]
  have hpair : allF (fun t r => allF compareRows r t) R R =
      rs.all (fun r => rs.all (compatible r)) := by
    refine allF_decode hr fun r a ha => allF_decode hr fun s b hb => ?_
    rw [compareRows, readEntry_eq ha, readEntry_eq hb]
  simp only [fields, GraphColoring.Verification.gcCheck, hg, hc, frameCountEq_decode hv,
    Option.some.inj hn, counts_eq hv he, hcov, hpair, check]

private theorem verify_eq {x w : List Bool} {c : Certificate}
    (hx : bitDecode x = some (n, es)) (hw : bitDecode w = some c) :
    verify k (x, w) = check k n es c := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  obtain ⟨hc, hrest⟩ := decode_pair_fields hw
  obtain ⟨hv, hr⟩ := decode_pair_fields hrest
  simp [verify, hx, hw, fields_eq hn he hc hv hr]

/-! ### Polynomial time on the canonical encoding -/

private theorem polyCopies (m : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun x => copies m (f x) := by
  induction m with
  | zero => exact polyConst []
  | succ m ih =>
    simpa only [copies, List.replicate_succ, List.flatten_cons] using StreamScan.polyAppend hf ih

private theorem polyLookup (k : ℕ) :
    IsPolyTime fun s => lookupRow k (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hlt := polyNatLt (hA.comp hF) (polyConst (encodeNat k))
  simp only [decode_encodeNat] at hlt
  simp only [lookupRow, covers, readEntry, readEdge, Prod.ext_iff, Bool.decide_and]
  exact combine Bool.and hlt (combine Bool.and
    (polyNatEq (hF.comp hF) ((hA.comp hA).comp hF))
    (polyNatEq (hF.comp hA) ((hA.comp hA).comp hA)))

private theorem polyCompareRows :
    IsPolyTime fun s => compareRows (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu := (hF.comp hA).comp hF
  have hv := (hF.comp hA).comp hA
  have ha := (hA.comp hA).comp hF
  have hb := (hA.comp hA).comp hA
  have hsame := combine Bool.and (polyNatEq hu ha) (polyNatEq hv hb)
  have hmeet := combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq hu ha)
    (polyNatEq hu hb)) (polyNatEq hv ha)) (polyNatEq hv hb)
  simp only [compareRows, compatible, readEntry, readEdge, Prod.ext_iff, Bool.decide_and]
  exact combine Bool.or (combine Bool.or hsame (polyNotB hmeet))
    (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))

private theorem polyFields (k : ℕ) {N E C V R : List Bool → List Bool}
    (hN : IsPolyTime N) (hE : IsPolyTime E) (hC : IsPolyTime C) (hV : IsPolyTime V)
    (hR : IsPolyTime R) : IsPolyTime fun s => fields k (N s) (E s) (C s) (V s) (R s) := by
  have hgc := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hC).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hcounts : IsPolyTime fun s => counts k (V s) (E s) :=
    polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst [])
      (polyCopies k hV) (polyCopies 2 hE)
  have hcov := polyAllF (P := fun t e => anyF (lookupRow k) e t)
    (polyAnyF (polyLookup k) polyAfterFrame polyFirstFrame) hR hE
  have hp := polyAllF (P := fun t r => allF compareRows r t)
    (polyAllF polyCompareRows polyAfterFrame polyFirstFrame) hR hR
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hgc (polyFrameCountEq hN hV)) hcounts) hcov) hp

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinput := polyDecodable_prod polyDecodable_nat (polyDecodable_list hp)
  have hrows := polyDecodable_list (polyDecodable_prod polyDecodable_nat hp)
  have hcert := polyDecodable_prod (polyDecodable_list hp)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) hrows)
  have hf := polyFields k (hx.comp polyFirstFrame) (hx.comp polyAfterFrame)
    (hw.comp polyFirstFrame) ((hw.comp polyAfterFrame).comp polyFirstFrame)
    ((hw.comp polyAfterFrame).comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hinput _ hx) (hcert _ hw)) hf) ?_
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]

/-- **CHROMATIC INDEX of k-regular graphs belongs to NP for every fixed `k ≥ 3`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chromaticIndexRegular_mem_NP (k : ℕ) (_hk : 3 ≤ k) :
    chromaticIndexRegularDec k ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + Polynomial.C k + 1) ^ 2, verify k, polyVerify k,
    fun x => ?_⟩
  cases hx : bitDecode (α := ChromaticIndexRegularInstance) x with
  | none => simp [chromaticIndexRegularDec, hx, verify]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [chromaticIndexRegularDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete _hk hx hw hf
      exact ⟨bitEncode c, by simpa using hl, (verify_eq hx (bitDecode_bitEncode c)).trans hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact check_sound ((verify_eq hx hw).symm.trans hv)

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular
