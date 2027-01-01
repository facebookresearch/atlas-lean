/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsDefs

import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.RangeTabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to PARTITION INTO PERFECT MATCHINGS

`satDec_polyManyOneRed_partitionIntoPerfectMatchings`: a polynomial-time many-one reduction from
SAT to PARTITION INTO PERFECT MATCHINGS.

SAT is first reduced to 3-COLOR by `Cslib.Complexity.Karp.reduceCol`. A graph on `n` vertices is
then sent to the graph on `2n` vertices that keeps the edge `(u, v)` for every pair `u < v` of
adjacent vertices and attaches to every vertex `v` a private leaf `n + v`, with `K = 3`. A leaf
has a single neighbour, so it lies in the block of its parent and is that parent's partner;
hence two adjacent original vertices lie in different blocks. Conversely, the blocks of a proper
3-coloring, each vertex taken together with its leaf, induce perfect matchings. The target
instance is emitted with bounded loops over unary counters.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT16] PARTITION INTO PERFECT MATCHINGS.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings

section Helpers

open ComplexityTheory BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameLoop.UnaryFrame
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

/-! ### The leaf gadget -/

private def leaves (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun v => (v, n + v)

private abbrev attach (i : PartitionIntoPerfectMatchingsInstance) :
    PartitionIntoPerfectMatchingsInstance :=
  (i.1 + i.1, i.2.1 ++ leaves i.1, i.2.2)

private theorem mem_leaves (n u v : ℕ) :
    (u, v) ∈ leaves n ↔ u < n ∧ v = n + u := by
  simp [leaves, List.mem_map, Prod.mk.injEq, eq_comm]

private theorem attach_old_old (i : PartitionIntoPerfectMatchingsInstance)
    (u v : Fin i.1) :
    (Graph (attach i)).Adj (u.castAdd i.1) (v.castAdd i.1) ↔ (Graph i).Adj u v := by
  have hne : u.castAdd i.1 ≠ v.castAdd i.1 ↔ u ≠ v := by
    constructor
    · intro h he
      subst v
      exact h rfl
    · intro h he
      apply h
      exact Fin.ext (congrArg (fun w : Fin (i.1 + i.1) => w.val) he)
  simp only [Graph, attach, edgeGraph, SimpleGraph.fromRel_adj, hne,
    Fin.val_castAdd, List.mem_append, mem_leaves]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro ⟨hne, (h | h) | (h | h)⟩
    · exact ⟨hne, Or.inl h⟩
    · omega
    · exact ⟨hne, Or.inr h⟩
    · omega
  · rintro ⟨hne, h⟩
    exact ⟨hne, h.elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))⟩

private theorem attach_old_leaf (i : PartitionIntoPerfectMatchingsInstance)
    (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) (u v : Fin i.1) :
    (Graph (attach i)).Adj (u.castAdd i.1) (v.natAdd i.1) ↔ u = v := by
  simp only [Graph, attach, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_castAdd,
    Fin.val_natAdd, List.mem_append, mem_leaves]
  have hu := u.isLt
  have hv := v.isLt
  have hne : u.castAdd i.1 ≠ v.natAdd i.1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · have := hb _ h
      omega
    · apply Fin.ext
      omega
    · have := hb _ h
      omega
    · omega
  · rintro rfl
    exact ⟨hne, Or.inl (Or.inr ⟨hu, rfl⟩)⟩

private theorem attach_leaf_old (i : PartitionIntoPerfectMatchingsInstance)
    (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) (u v : Fin i.1) :
    (Graph (attach i)).Adj (u.natAdd i.1) (v.castAdd i.1) ↔ u = v := by
  rw [SimpleGraph.adj_comm, attach_old_leaf i hb, eq_comm]

private theorem attach_leaf_leaf (i : PartitionIntoPerfectMatchingsInstance)
    (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) (u v : Fin i.1) :
    ¬ (Graph (attach i)).Adj (u.natAdd i.1) (v.natAdd i.1) := by
  simp only [Graph, attach, edgeGraph, SimpleGraph.fromRel_adj, Fin.val_natAdd,
    List.mem_append, mem_leaves]
  rintro ⟨_, (h | h) | (h | h)⟩
  · have := hb _ h
    omega
  · omega
  · have := hb _ h
    omega
  · omega

private theorem attach_feasible (i : PartitionIntoPerfectMatchingsInstance)
    (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) :
    PartitionIntoPerfectMatchingsFeasible (attach i) ↔ (Graph i).Colorable i.2.2 := by
  constructor
  · rintro ⟨k, hk, c, hc⟩
    have same (u : Fin i.1) : c (u.natAdd i.1) = c (u.castAdd i.1) := by
      obtain ⟨w, hw, _⟩ := hc (c (u.natAdd i.1)) (v := u.natAdd i.1) rfl
      have ha := hw.adj_sub
      have hm := hw.snd_mem
      simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hm
      induction w using Fin.addCases with
      | left w =>
        have h := (attach_leaf_old i hb u w).1 ha
        subst w
        exact hm.symm
      | right w => exact False.elim (attach_leaf_leaf i hb u w ha)
    have proper : ∀ u v : Fin i.1, (Graph i).Adj u v →
        c (u.castAdd i.1) ≠ c (v.castAdd i.1) := by
      intro u v huv heq
      obtain ⟨w, _, huniq⟩ := hc (c (u.castAdd i.1)) (v := u.castAdd i.1) rfl
      have hleaf : ((⊤ : (Graph (attach i)).Subgraph).induce
          {x | c x = c (u.castAdd i.1)}).Adj (u.castAdd i.1) (u.natAdd i.1) := by
        simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj]
        exact ⟨rfl, same u, (attach_old_leaf i hb u u).2 rfl⟩
      have hold : ((⊤ : (Graph (attach i)).Subgraph).induce
          {x | c x = c (u.castAdd i.1)}).Adj (u.castAdd i.1) (v.castAdd i.1) := by
        simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj]
        exact ⟨rfl, heq.symm, (attach_old_old i u v).2 huv⟩
      have he : v.castAdd i.1 = u.natAdd i.1 := (huniq _ hold).trans (huniq _ hleaf).symm
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have hv := v.isLt
      omega
    exact (show (Graph i).Colorable k from
      ⟨.mk (fun u => c (u.castAdd i.1)) (fun h => proper _ _ h)⟩).mono hk
  · rintro ⟨c⟩
    let d : Fin (i.1 + i.1) → Fin i.2.2 := Fin.addCases c c
    refine ⟨i.2.2, le_rfl, d, fun j v hv => ?_⟩
    simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hv
    induction v using Fin.addCases with
    | left v =>
      simp only [d, Fin.addCases_left] at hv
      refine ⟨v.natAdd i.1, ?_, fun w hw => ?_⟩
      · change d (v.castAdd i.1) = j ∧ d (v.natAdd i.1) = j ∧
          (Graph (attach i)).Adj (v.castAdd i.1) (v.natAdd i.1)
        simpa only [d, Fin.addCases_left, Fin.addCases_right] using
          And.intro hv (And.intro hv ((attach_old_leaf i hb v v).2 rfl))
      · have ha := hw.adj_sub
        have hm := hw.snd_mem
        simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hm
        induction w using Fin.addCases with
        | left w =>
          have hne := c.valid ((attach_old_old i v w).1 ha)
          exact False.elim (hne (by simpa [d] using hv.trans hm.symm))
        | right w =>
          have h := (attach_old_leaf i hb v w).1 ha
          subst w
          rfl
    | right v =>
      simp only [d, Fin.addCases_right] at hv
      refine ⟨v.castAdd i.1, ?_, fun w hw => ?_⟩
      · change d (v.natAdd i.1) = j ∧ d (v.castAdd i.1) = j ∧
          (Graph (attach i)).Adj (v.natAdd i.1) (v.castAdd i.1)
        simpa only [d, Fin.addCases_left, Fin.addCases_right] using
          And.intro hv (And.intro hv ((attach_leaf_old i hb v v).2 rfl))
      · have ha := hw.adj_sub
        induction w using Fin.addCases with
        | left w =>
          have h := (attach_leaf_old i hb v w).1 ha
          subst w
          rfl
        | right w => exact False.elim (attach_leaf_leaf i hb v w ha)

/-! ### The target instance -/

private def adj (es : List (ℕ × ℕ)) (u v : ℕ) : Bool := decide ((u, v) ∈ es ∨ (v, u) ∈ es)

private def edges (n : ℕ) (es : List (ℕ × ℕ)) :=
  (List.range n).flatMap fun v =>
    ((List.range v).filter fun u => adj es u v).map fun u => (u, v)

private theorem mem_edges (n u v : ℕ) (es : List (ℕ × ℕ)) :
    (u, v) ∈ edges n es ↔ v < n ∧ u < v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  simp [edges, adj, and_assoc]

private theorem nodup_edges (n : ℕ) (es : List (ℕ × ℕ)) : (edges n es).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, List.nodup_range.imp ?_⟩
  · intro i _
    exact (List.nodup_range.filter _).map (fun a b h => (Prod.mk.inj h).1)
  · intro i j hij
    apply List.disjoint_left.mpr
    rintro ⟨u, v⟩ hi hj
    obtain ⟨_, _, hi⟩ := List.mem_map.mp hi
    obtain ⟨_, _, hj⟩ := List.mem_map.mp hj
    exact hij (congrArg Prod.snd (hi.trans hj.symm))

private abbrev base (n : ℕ) (es : List (ℕ × ℕ)) : PartitionIntoPerfectMatchingsInstance :=
  (n, edges n es, 3)

private abbrev target (n : ℕ) (es : List (ℕ × ℕ)) : PartitionIntoPerfectMatchingsInstance :=
  attach (base n es)

private theorem graph_base (n : ℕ) (es : List (ℕ × ℕ)) :
    Graph (base n es) = edgeGraph n es := by
  change edgeGraph n (edges n es) = edgeGraph n es
  ext u v
  simp only [edgeGraph, SimpleGraph.fromRel_adj, mem_edges]
  constructor
  · rintro ⟨hne, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, h.symm⟩
  · rintro ⟨hne, h⟩
    have h' : (u : ℕ) ≠ v := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne h' with hl | hl
    · exact ⟨hne, Or.inl ⟨v.isLt, hl, h⟩⟩
    · exact ⟨hne, Or.inr ⟨u.isLt, hl, h.symm⟩⟩

private theorem wellFormed_target (n : ℕ) (es : List (ℕ × ℕ)) (hn : 2 ≤ n) :
    WellFormed (target n es) := by
  change ((edges n es ++ leaves n).Nodup ∧
    ∀ e ∈ edges n es ++ leaves n, e.1 < n + n ∧ e.2 < n + n ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges n es ++ leaves n) ∧ 0 < 3 ∧ 3 ≤ n + n
  have hl : (leaves n).Nodup := by
    apply (List.nodup_range (n := n)).map
    intro u v h
    exact (Prod.mk.inj h).1
  have hd : ∀ a ∈ edges n es, ∀ b ∈ leaves n, a ≠ b := by
    rintro ⟨u, v⟩ ha b hb heq
    subst heq
    obtain ⟨hv, huv, -⟩ := (mem_edges n u v es).1 ha
    obtain ⟨-, h⟩ := (mem_leaves n u v).1 hb
    omega
  refine ⟨⟨List.nodup_append.2 ⟨nodup_edges n es, hl, hd⟩, ?_⟩, by omega, by omega⟩
  rintro ⟨u, v⟩ h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨hv, huv, -⟩ := (mem_edges n u v es).1 h
    refine ⟨by omega, by omega, by omega, fun h' => ?_⟩
    rcases List.mem_append.1 h' with h' | h'
    · obtain ⟨-, h₁, -⟩ := (mem_edges n v u es).1 h'
      omega
    · obtain ⟨h₀, h₁⟩ := (mem_leaves n v u).1 h'
      omega
  · obtain ⟨hu, hv⟩ := (mem_leaves n u v).1 h
    refine ⟨by omega, by omega, by omega, fun h' => ?_⟩
    rcases List.mem_append.1 h' with h' | h'
    · obtain ⟨h₁, h₂, -⟩ := (mem_edges n v u es).1 h'
      omega
    · obtain ⟨h₀, h₁⟩ := (mem_leaves n v u).1 h'
      omega

private theorem dec_target (n : ℕ) (es : List (ℕ × ℕ)) (hn : 2 ≤ n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    partitionIntoPerfectMatchingsDec (bitEncode (target n es)) = col3Dec (encodeE n es) := by
  classical
  have hbe : ∀ e ∈ (base n es).2.1, e.1 < (base n es).1 ∧ e.2 < (base n es).1 := by
    rintro ⟨u, v⟩ he
    obtain ⟨hv, huv, -⟩ := (mem_edges n u v es).1 he
    exact ⟨by change u < n; omega, hv⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hb]
  simp only [partitionIntoPerfectMatchingsDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [attach_feasible _ hbe, graph_base]
  exact and_iff_right (wellFormed_target n es hn)

/-! ### Emitting the target instance -/

-- For each upper endpoint v, consider exactly the lower endpoints u < v.
private def emit (s : Bits) : Bits :=
  let u := firstFrame s
  let v := firstFrame (afterFrame s)
  let es := afterFrame (afterFrame s)
  if anyF sameEdge (delimit u ++ v) es then
    delimit (delimit (bitEncode u.length) ++ bitEncode v.length)
  else []

private def row (s : Bits) := collect emit (firstFrame s).length s

private theorem emit_eq (u v : ℕ) (es : List (ℕ × ℕ)) :
    emit (delimit (unary u) ++ (delimit (unary v) ++ rawEdges es)) =
      if adj es u v then delimit (bitEncode (u, v)) else [] := by
  simp only [emit, firstFrame_delimit, afterFrame_delimit, hasEdge, adj, decide_eq_true_eq,
    show ∀ i, (unary i).length = i from fun i => List.length_replicate]
  rfl

private theorem row_eq (v : ℕ) (es : List (ℕ × ℕ)) :
    row (delimit (unary v) ++ rawEdges es) =
      bitEncode (((List.range v).filter fun u => adj es u v).map fun u => (u, v)) := by
  rw [row, firstFrame_delimit, show (unary v).length = v from List.length_replicate, collect]
  generalize List.range v = us
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons, emit_eq, ih, List.filter_cons]
    split <;> rfl

private theorem encode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl


private theorem length_unary (i : ℕ) : (unary i).length = i := List.length_replicate

private theorem collect_encode {α : Type} [BitstringEncoding α] (f : Bits → Bits) (g : ℕ → α)
    (m : ℕ) (ctx : Bits) (hf : ∀ i, f (delimit (unary i) ++ ctx) = delimit (bitEncode (g i))) :
    collect f m ctx = bitEncode ((List.range m).map g) := by
  unfold collect
  generalize List.range m = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, hf, ih, List.map_cons]
    rfl

-- The input is `v`, `n` (both unary) and the raw edges; the output is the leaf edge `(v, n + v)`.
private def pend (t : Bits) : Bits :=
  delimit (delimit (bitEncode (firstFrame t).length) ++
    bitEncode (firstFrame (afterFrame t) ++ firstFrame t).length)

private theorem pend_eq (v n : ℕ) (es : List (ℕ × ℕ)) :
    pend (delimit (unary v) ++ (delimit (unary n) ++ rawEdges es)) =
      delimit (bitEncode (v, n + v)) := by
  simp only [pend, firstFrame_delimit, afterFrame_delimit, List.length_append, length_unary]
  rfl

private def convertGraph (s : Bits) : Bits :=
  delimit (bitEncode (firstFrame s ++ firstFrame s).length) ++
    (delimit (collect row (firstFrame s).length (afterFrame s) ++
      collect pend (firstFrame s).length s) ++ bitEncode (3 : ℕ))

private theorem polyConvert : IsPolyTime convertGraph := by
  have hu := polyFirstFrame
  have hv := polyAfterFrame.comp polyFirstFrame
  have he : IsPolyTime emit :=
    polyIte (polyAnyF polySameEdge (polyPack hu hv) (polyAfterFrame.comp polyAfterFrame))
      ((polyPack (hu.comp polyLength) (hv.comp polyLength)).comp polyDelimit) (polyConst [])
  have hr : IsPolyTime fun s => collect row (firstFrame s).length (afterFrame s) :=
    polyRange (f := fun x i => row (delimit (unary i) ++ x))
      ((polyPack (polyZeros polyAfterFrame) hu).comp (polyCollect hu he)) polyAfterFrame hu
  have hp : IsPolyTime pend :=
    (polyPack (hu.comp polyLength) ((polyAppend hv hu).comp polyLength)).comp polyDelimit
  exact polyPack ((polyAppend hu hu).comp polyLength)
    (polyPack (polyAppend hr (polyCollect hu hp)) (polyConst _))

private theorem convert_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (delimit (unary n) ++ rawEdges es) = bitEncode (target n es) := by
  have h : collect row n (rawEdges es) = bitEncode (edges n es) := by
    unfold collect edges
    generalize List.range n = vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons, row_eq, ih, List.flatMap_cons]
      exact (encode_append _ _).symm
  have hp : collect pend n (delimit (unary n) ++ rawEdges es) = bitEncode (leaves n) :=
    collect_encode _ _ _ _ fun v => pend_eq v n es
  rw [convertGraph, firstFrame_delimit, afterFrame_delimit, List.length_append, length_unary, h,
    hp, ← encode_append]
  rfl

/-! ### The reduction -/

private def reduce (x : Bits) : Bits := convertGraph (readGraph (reduceCol x))

private theorem polyReduce : IsPolyTime reduce :=
  isPolyTime_reduceCol.comp (polyReadGraph.comp polyConvert)

private theorem reduce_encodeE (x : Bits) (n : ℕ) (es : List (ℕ × ℕ))
    (h : reduceCol x = encodeE n es) : reduce x = bitEncode (target n es) := by
  rw [reduce, h, read_encodeE, convert_eq]

private theorem reduce_correct (x : Bits) :
    Cslib.CookLevin.satDec x = partitionIntoPerfectMatchingsDec (reduce x) := by
  rw [satDec_eq_col3Dec_reduceCol]
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    have hx : reduceCol x = encodeE (colSt φ).next (colSt φ).em.reverse := by
      simp only [reduceCol, hd, toCol]
    have h3 := (colGood_colSt φ).three_le
    rw [reduce_encodeE x _ _ hx, hx]
    refine (dec_target _ _ (by omega) fun e he => ?_).symm
    have h := (colGood_colSt φ).em_lt e (List.mem_reverse.mp he)
    exact ⟨h.1, h.2.1⟩
  | none =>
    have hx : reduceCol x = encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by
      simp only [reduceCol, hd, noCol]
    rw [reduce_encodeE x _ _ hx, hx]
    exact (dec_target _ _ (by omega) (by decide)).symm

end Helpers

/-- **SAT reduces to PARTITION INTO PERFECT MATCHINGS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT16]; Schaefer (1978). -/
public theorem satDec_polyManyOneRed_partitionIntoPerfectMatchings :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoPerfectMatchingsDec
    := ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
