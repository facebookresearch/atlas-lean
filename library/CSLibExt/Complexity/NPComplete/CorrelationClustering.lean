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
public import Mathlib.Data.Fintype.Prod
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith

/-!
# CORRELATION CLUSTERING belongs to NP

INSTANCE: a complete graph on `n` vertices in which every edge `{u, v}` is labeled `+` or `-`,
and an integer `K ≥ 0`.
QUESTION: is there a clustering (a partition of the vertices) with at most `K` disagreements,
where an edge is a disagreement (a mistake) if it is labeled `+` and its endpoints lie in
different clusters, or it is labeled `-` and its endpoints lie in the same cluster?

The vertices are `0, …, n - 1` and the labels are given as an `n × n` Boolean matrix (row `u`,
column `v` is `true` iff the edge `{u, v}` is labeled `+`), which must be symmetric; its
diagonal is not used. This is the input of the source, a complete graph with a label on each
edge, so the vertex count is not succinct. A clustering is given by a map
`c : Fin n → Fin n` sending each vertex to the index of its cluster: every partition of `n`
vertices has at most `n` blocks, and unused indices are empty blocks, which do not affect the
count. The edges are counted once each, as the pairs `u < v`.

The problem is also known as CLUSTER EDITING: the `+` edges form a graph, and the
disagreements of a clustering are the edges that must be deleted or added to turn that graph
into the disjoint union of cliques given by the clusters.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

A certificate gives the vertex count, the increasing list of vertices, one cluster index per
vertex, and a list of at most `K` pairs covering all disagreements. The verifier compares the
vertex list with its shift by one to check that the loops over the list miss no vertex. It
uses the frame loops of `Cslib.Complexity.PolynomialEncoding.FrameLoop` for the checks on the
actual input, with the same raw-input approach as `BanksWinnerMemNP`.

Source:
N. Bansal, A. Blum and S. Chawla, "Correlation clustering", Machine Learning 56 (2004),
89-113, doi:10.1023/B:MACH.0000033116.57574.95, Section 3 (decision version of minimizing
disagreements; reduction from PARTITION INTO TRIANGLES).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CorrelationClustering

/-- An instance: the rows of the `n × n` label matrix (`true` is `+`, `false` is `-`) and the
bound `K`. -/
abbrev CorrelationClusteringInstance := List (List Bool) × ℕ

/-- The label of the edge `{u, v}`: entry `(u, v)` of the matrix (`false` outside it). -/
def label (i : CorrelationClusteringInstance) (u v : ℕ) : Bool :=
  (i.1.getD u []).getD v false

/-- Well-formedness of an instance: the label matrix is square and symmetric. -/
def WellFormed (i : CorrelationClusteringInstance) : Prop :=
  (∀ row ∈ i.1, row.length = i.1.length) ∧
    ∀ u < i.1.length, ∀ v < i.1.length, label i u v = label i v u

/-- The number of disagreements of the clustering `c`: the edges `{u, v}` (`u < v`) labeled `+`
whose endpoints lie in different clusters, plus those labeled `-` whose endpoints lie in the
same cluster. -/
def disagreements (i : CorrelationClusteringInstance) (c : Fin i.1.length → Fin i.1.length) :
    ℕ :=
  ((Finset.univ : Finset (Fin i.1.length × Fin i.1.length)).filter fun e =>
    e.1 < e.2 ∧
      ((label i e.1 e.2 = true ∧ c e.1 ≠ c e.2) ∨
        (label i e.1 e.2 = false ∧ c e.1 = c e.2))).card

/-- Some clustering has at most `K` disagreements. -/
def CorrelationClusteringFeasible (i : CorrelationClusteringInstance) : Prop :=
  ∃ c : Fin i.1.length → Fin i.1.length, disagreements i c ≤ i.2

open Classical in
/-- CORRELATION CLUSTERING as a decision problem over bitstrings. -/
noncomputable def correlationClusteringDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CorrelationClusteringInstance) x with
  | some i => decide (WellFormed i ∧ CorrelationClusteringFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Certificates on decoded data -/

private abbrev Certificate := ℕ × List ℕ × List ℕ × List (ℕ × ℕ)

private def edgeOK (i : CorrelationClusteringInstance) (C : List ℕ) (B : List (ℕ × ℕ))
    (u v : ℕ) : Bool :=
  (label i u v == label i v u) && (!decide (u < v) ||
    (label i u v == decide (C.getD u 0 = C.getD v 0)) || B.contains (u, v))

private def Valid (i : CorrelationClusteringInstance) (t : Certificate) : Prop :=
  let (n, U, C, B) := t
  i.1.length = n ∧ (∀ row ∈ i.1, row.length = n) ∧ U.length = n ∧
    (U ++ [n]).Pairwise (· < ·) ∧ C.length = n ∧ (∀ a ∈ C, a < n) ∧ B.length ≤ i.2 ∧
    ∀ u ∈ U, ∀ v ∈ U, edgeOK i C B u v = true

private theorem edgeOK_iff {i : CorrelationClusteringInstance} {C : List ℕ}
    {B : List (ℕ × ℕ)} {c : Fin i.1.length → Fin i.1.length}
    (hc : ∀ u, C.getD u.val 0 = (c u).val) (u v : Fin i.1.length) :
    edgeOK i C B u v = true ↔ label i u v = label i v u ∧
      (u < v → ((label i u v = true ∧ c u ≠ c v) ∨ (label i u v = false ∧ c u = c v)) →
        (u.val, v.val) ∈ B) := by
  simp only [edgeOK, hc, ← Fin.ext_iff, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.contains_iff_mem, Fin.lt_def]
  cases label i u v <;> simp [imp_iff_not_or, or_assoc]

private theorem sound {i : CorrelationClusteringInstance} {t : Certificate} (h : Valid i t) :
    WellFormed i ∧ CorrelationClusteringFeasible i := by
  obtain ⟨n, U, C, B⟩ := t
  obtain ⟨rfl, hs, hU, hp, hC, hb, hk, he⟩ := h
  obtain ⟨hord, -, hbound⟩ := List.pairwise_append.mp hp
  have hperm := (hord.nodup.subperm (l₂ := List.range i.1.length)
    (fun a ha => List.mem_range.mpr (hbound a ha _ (by simp)))).perm_of_length_le (by simp [hU])
  have hu (u : Fin i.1.length) : u.val ∈ U := hperm.mem_iff.mpr (List.mem_range.mpr u.isLt)
  have hlt (u : Fin i.1.length) : u.val < C.length := hC.symm ▸ u.isLt
  let c : Fin i.1.length → Fin i.1.length := fun u =>
    ⟨C[u.val]'(hlt u), hb _ (List.getElem_mem (hlt u))⟩
  have hc (u : Fin i.1.length) : C.getD u.val 0 = (c u).val := List.getD_eq_getElem _ _ (hlt u)
  have hedge (u v : Fin i.1.length) :=
    (edgeOK_iff hc u v).mp (he _ (hu u) _ (hu v))
  refine ⟨⟨hs, fun u h₁ v h₂ => (hedge ⟨u, h₁⟩ ⟨v, h₂⟩).1⟩, c, ?_⟩
  -- Each disagreement maps to its own pair in `B`. Repetitions and extra pairs in `B`
  -- can only make its length a looser upper bound.
  apply le_trans _ ((List.toFinset_card_le B).trans hk)
  apply Finset.card_le_card_of_injOn (fun e => (e.1.val, e.2.val))
  · rintro ⟨u, v⟩ hmem
    obtain ⟨-, huv, hbad⟩ := Finset.mem_filter.mp hmem
    exact List.mem_toFinset.mpr ((hedge u v).2 huv hbad)
  · intro p _ q _ hEq
    exact Prod.ext (Fin.ext (congrArg Prod.fst hEq)) (Fin.ext (congrArg Prod.snd hEq))

private theorem length_bound {n : ℕ} {C : List ℕ} {B : List (ℕ × ℕ)}
    (hC : C.length = n) (hb : ∀ a ∈ C, a < n) (hB : B.length ≤ n * n)
    (hp : ∀ p ∈ B, p.1 < n ∧ p.2 < n) :
    (bitEncode (n, List.range n, C, B)).length ≤ 20 * (n + 1) ^ 3 := by
  have hu := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun _ h => List.mem_range.mp h)
  have hc := bounded_nat_list_encode_length_le C n hC.le hb
  have he := (GraphColoring.Verification.witness_length_le B n hp).trans
    (Nat.mul_le_mul_right _ hB)
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode n) ++ (delimit (bitEncode (List.range n)) ++
    (delimit (bitEncode C) ++ bitEncode B))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.zero_le (n ^ 3)]

private theorem complete {i : CorrelationClusteringInstance} (hw : WellFormed i)
    (hf : CorrelationClusteringFeasible i) :
    ∃ t : Certificate, (bitEncode t).length ≤ 20 * (i.1.length + 1) ^ 3 ∧ Valid i t := by
  obtain ⟨c, hk⟩ := hf
  let C := List.ofFn (fun u => (c u).val)
  let D := (Finset.univ : Finset (Fin i.1.length × Fin i.1.length)).filter fun e =>
    e.1 < e.2 ∧ ((label i e.1 e.2 = true ∧ c e.1 ≠ c e.2) ∨
      (label i e.1 e.2 = false ∧ c e.1 = c e.2))
  let B := D.toList.map fun e => (e.1.val, e.2.val)
  have hC : C.length = i.1.length := List.length_ofFn
  have hb : ∀ a ∈ C, a < i.1.length := by
    intro a ha
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
    exact (c u).isLt
  have hB : B.length = D.card := by simp [B]
  have hc (u : Fin i.1.length) : C.getD u.val 0 = (c u).val := by
    rw [List.getD_eq_getElem _ _ (by simp [C])]
    simp [C]
  refine ⟨(i.1.length, List.range i.1.length, C, B), length_bound hC hb ?_ ?_,
    rfl, hw.1, List.length_range, ?_, hC, hb, hB.le.trans hk, ?_⟩
  · rw [hB]
    simpa using Finset.card_le_univ D
  · intro p hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨e.1.isLt, e.2.isLt⟩
  · rw [← List.range_succ]
    exact List.pairwise_lt_range
  · intro u hu v hv
    have h₁ := List.mem_range.mp hu
    have h₂ := List.mem_range.mp hv
    refine (edgeOK_iff hc ⟨u, h₁⟩ ⟨v, h₂⟩).mpr ⟨hw.2 u h₁ v h₂, fun huv hbad => ?_⟩
    exact List.mem_map.mpr ⟨(⟨u, h₁⟩, ⟨v, h₂⟩), Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hbad⟩), rfl⟩

/-! ### Checks on the frames of the input and witness -/

-- Compare consecutive entries of `U ++ [n]`, including the last comparison with `n`.
private def ordered (N U : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a < decodeNat b)) N U (afterFrame (U ++ delimit N))

private def labelRaw (M u v : List Bool) : Bool := (frameAt v (frameAt u M)).headD false

private def listed (B u v : List Bool) : Bool :=
  anyF (fun k e => decide (decodeNat (firstFrame k) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame k) = decodeNat (afterFrame e))) (delimit u ++ v) B

-- The context of the inner loop is the first vertex, the matrix, the cluster list and the
-- list of exceptions, in that order.
private def edgeRaw (k v : List Bool) : Bool :=
  let u := firstFrame k
  let M := firstFrame (afterFrame k)
  let C := firstFrame (afterFrame (afterFrame k))
  let B := afterFrame (afterFrame (afterFrame k))
  (labelRaw M u v == labelRaw M v u) && (!decide (decodeNat u < decodeNat v) ||
    (labelRaw M u v == decide (decodeNat (frameAt u C) = decodeNat (frameAt v C))) ||
      listed B u v)

private def rowRaw (k u : List Bool) : Bool :=
  allF edgeRaw (delimit u ++ afterFrame k) (firstFrame k)

private def checkRaw (x w : List Bool) : Bool :=
  let M := firstFrame x
  let N := firstFrame w
  let U := firstFrame (afterFrame w)
  let CB := afterFrame (afterFrame w)
  let C := firstFrame CB
  let B := afterFrame CB
  frameCountEq N M && allF frameCountEq N M && frameCountEq N U && ordered N U &&
    frameCountEq N C && allF (fun n a => decide (decodeNat a < decodeNat n)) N C &&
    !frameLt (afterFrame x) B && allF rowRaw (delimit U ++ (delimit M ++ CB)) U

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CorrelationClusteringInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### Correctness on all successfully decoded words -/

private theorem shift_chain (U : List ℕ) (n : ℕ) :
    (U.zip (U ++ [n]).tail).all (fun p => decide (p.1 < p.2)) = true ↔
      (U ++ [n]).IsChain (· < ·) := by
  induction U with
  | nil => simp
  | cons a U ih =>
    cases U with
    | nil => simp
    | cons b U => simpa [List.zip_cons_cons, List.isChain_cons_cons] using
        and_congr_right' (a := a < b) ih

private theorem ordered_iff {U : List ℕ} {r : List Bool} (h : bitDecode r = some U)
    (N : List Bool) : ordered N r = true ↔ (U ++ [decodeNat N]).Pairwise (· < ·) := by
  have ht : bitDecode (α := List ℕ) (afterFrame (r ++ delimit N)) =
      some (U ++ [decodeNat N]).tail := by
    rw [decode_list_nat] at h ⊢
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [blocks_decode_sound hb]
    cases bs with
    | nil =>
      rw [List.map_nil, List.flatten_nil, List.nil_append, ← List.append_nil (delimit N),
        afterFrame_delimit]
      rfl
    | cons b bs =>
      have happ : (bs.map delimit).flatten ++ delimit N = ((bs ++ [N]).map delimit).flatten :=
        by simp
      rw [List.map_cons, List.flatten_cons, List.append_assoc, afterFrame_delimit, happ,
        undelimitBlocks_flatten_delimit]
      simp
  unfold ordered
  rw [all2_decode (Q := fun a b => decide (a < b)) h ht (by
    intro a b u v ha hb
    rw [Option.some.inj ha, Option.some.inj hb])]
  simp only [List.length_tail, List.length_append, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_sub_cancel, decide_true, Bool.true_and, shift_chain,
    List.isChain_iff_pairwise]

-- Reading a frame through a decoder with a default commutes with `getD`, also out of bounds.
private theorem read_frame {α β : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) (j : List Bool) (d : α) (f : List Bool → β) (g : α → β)
    (hd : f [] = g d) (hf : ∀ b a, bitDecode b = some a → f b = g a) :
    f (frameAt j x) = g (as.getD (decodeNat j) d) := by
  by_cases hj : decodeNat j < as.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact hf _ _ (frameAt_decode h hj)
  · change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
    have hl := length_eq_of_mapM_eq_some _ hm
    simp only [frameAt, hb]
    rw [List.getD_eq_default bs _ (by omega), List.getD_eq_default as _ (by omega), hd]

private theorem labelRaw_eq {i : CorrelationClusteringInstance} {M : List Bool}
    (hM : bitDecode M = some i.1) (u v : List Bool) :
    labelRaw M u v = label i (decodeNat u) (decodeNat v) := by
  refine read_frame hM u [] (fun r => (frameAt v r).headD false)
    (fun row => row.getD (decodeNat v) false) ?_ ?_
  · simp [frameAt, undelimitBlocks, undelimitBlocksAux]
  · intro r row hr
    exact read_frame hr v false (fun b => b.headD false) id rfl
      (fun _ _ h => by rw [bool_eq_of_decode h]; rfl)

private theorem listed_eq {B : List (ℕ × ℕ)} {r : List Bool} (hB : bitDecode r = some B)
    (u v : List Bool) : listed r u v = B.contains (decodeNat u, decodeNat v) := by
  unfold listed
  rw [anyF_decode (Q := fun e => decide (decodeNat u = e.1) && decide (decodeNat v = e.2))
    hB (by
      rintro _ ⟨a, b⟩ h
      obtain ⟨ha, hb⟩ := decode_pair_fields h
      rw [firstFrame_delimit, afterFrame_delimit, Option.some.inj ha, Option.some.inj hb])]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.contains_iff_mem, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, h, ha, hb⟩
    rw [ha, hb]
    exact h
  · exact fun h => ⟨_, h, rfl, rfl⟩

private theorem edgeRaw_eq {i : CorrelationClusteringInstance} {C : List ℕ} {B : List (ℕ × ℕ)}
    {M cb : List Bool} (hM : bitDecode M = some i.1) (hcb : bitDecode cb = some (C, B))
    (u v : List Bool) : edgeRaw (delimit u ++ (delimit M ++ cb)) v =
      edgeOK i C B (decodeNat u) (decodeNat v) := by
  obtain ⟨hC, hB⟩ := decode_pair_fields hcb
  have he (a : List Bool) : decodeNat (frameAt a (firstFrame cb)) = C.getD (decodeNat a) 0 :=
    read_frame hC a 0 decodeNat id rfl (fun _ _ h => Option.some.inj h)
  simp only [edgeRaw, edgeOK, firstFrame_delimit, afterFrame_delimit, labelRaw_eq (i := i) hM,
    he, listed_eq hB]

private theorem checkRaw_iff {i : CorrelationClusteringInstance} {t : Certificate}
    {x w : List Bool} (hx : bitDecode x = some i) (hw : bitDecode w = some t) :
    checkRaw x w = true ↔ Valid i t := by
  obtain ⟨n, U, C, B⟩ := t
  obtain ⟨hM, hK⟩ := decode_pair_fields hx
  obtain ⟨hN, hr⟩ := decode_pair_fields hw
  obtain ⟨hU, hcb⟩ := decode_pair_fields hr
  obtain ⟨hC, hB⟩ := decode_pair_fields hcb
  have hrw := allF_decode (P := frameCountEq) (c := firstFrame w)
    (Q := fun row => decide (row.length = n)) hM (fun _ _ h => by
      rw [frameCountEq_decode h, Option.some.inj hN])
  have hc := allF_decode (P := fun a b => decide (decodeNat b < decodeNat a)) (c := firstFrame w)
    (Q := fun a => decide (a < n)) hC (fun _ _ h => by rw [Option.some.inj h, Option.some.inj hN])
  have he := allF_decode (P := rowRaw) (c := delimit (firstFrame (afterFrame w)) ++
      (delimit (firstFrame x) ++ afterFrame (afterFrame w)))
    (Q := fun a => U.all (edgeOK i C B a)) hU (by
      intro a u ha
      rw [rowRaw, firstFrame_delimit, afterFrame_delimit]
      apply allF_decode hU
      intro b v hb
      rw [edgeRaw_eq (i := i) hM hcb, Option.some.inj ha, Option.some.inj hb])
  simp only [checkRaw, Valid, frameCountEq_decode hM, frameCountEq_decode hU,
    frameCountEq_decode hC, hrw, hc, he, frameLt_decode hB, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true,
    ordered_iff hU, Option.some.inj hN, Option.some.inj hK, not_lt, and_assoc]

/-! ### Polynomial running time -/

private theorem polyEdgeRaw : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu := hF.comp hF
  have hv := hA
  have hm := (hF.comp hA).comp hF
  have hcb := (hF.comp hA).comp hA
  have hc := hcb.comp hF
  have huv := polyHead (polyFrameAt hv (polyFrameAt hu hm))
  have hvu := polyHead (polyFrameAt hu (polyFrameAt hv hm))
  have hsame := polyNatEq (polyFrameAt hu hc) (polyFrameAt hv hc)
  have hlisted : IsPolyTime fun s => listed (afterFrame (afterFrame (afterFrame (firstFrame s))))
      (firstFrame (firstFrame s)) (afterFrame s) := by
    apply polyAnyF _ (polyPack hu hv) (hcb.comp hA)
    exact combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNatEq (hF.comp hA) (hA.comp hA))
  exact combine Bool.and (combine (· == ·) huv hvu)
    (combine Bool.or (combine Bool.or (polyNotB (polyNatLt hu hv))
      (combine (· == ·) huv hsame)) hlisted)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hx : IsPolyTime X)
    (hw : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hm := hx.comp hF
  have hn := hw.comp hF
  have hu := (hw.comp hA).comp hF
  have hcb := (hw.comp hA).comp hA
  have hc := hcb.comp hF
  have hsquare := combine Bool.and (polyFrameCountEq hn hm)
    (polyAllF (P := frameCountEq) (polyFrameCountEq hF hA) hn hm)
  have horder : IsPolyTime fun s => ordered (firstFrame (W s)) (firstFrame (afterFrame (W s))) := by
    apply polyAll2 _ hn hu ((polyAppend hu (hn.comp polyDelimit)).comp hA)
    exact polyNatLt (hA.comp hF) (hA.comp hA)
  have henum := combine Bool.and (combine Bool.and hsquare (polyFrameCountEq hn hu)) horder
  have hcolors := combine Bool.and (combine Bool.and henum (polyFrameCountEq hn hc))
    (polyAllF (P := fun a b => decide (decodeNat b < decodeNat a)) (polyNatLt hA hF) hn hc)
  have hbudget := polyNotB (polyFrameLt (hx.comp hA) (hcb.comp hA))
  have hrow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAllF polyEdgeRaw (polyPack hA (hF.comp hA)) (hF.comp hF)
  exact combine Bool.and (combine Bool.and hcolors hbudget)
    (polyAllF hrow (polyPack hu (polyPack hm hcb)) hu)

private theorem polyVerify : IsPolyTime verify := by
  have hm := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hb := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable CorrelationClusteringInstance := polyDecodable_prod hm hn
  have ht : PolyDecodable Certificate :=
    polyDecodable_prod hn (polyDecodable_prod hl (polyDecodable_prod hl hb))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hi _ hx) (ht _ hw)) (polyCheckRaw hx hw)
  apply MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h
  rintro ⟨x, w⟩
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, hp, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **CORRELATION CLUSTERING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem correlationClustering_mem_NP :
    correlationClusteringDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CorrelationClusteringInstance) x with
  | none => simp [correlationClusteringDec, verify, hx]
  | some i =>
    simp only [correlationClusteringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨t, hsize, ht⟩ := complete hw hf
      refine ⟨bitEncode t, ?_, ?_⟩
      · have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
        exact hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _))
      · simp [verify, hx, bitDecode_bitEncode, checkRaw_iff hx (bitDecode_bitEncode t), ht]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some t =>
        apply sound (t := t)
        simpa [verify, hx, hw, checkRaw_iff hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.CorrelationClustering
