/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialGridRecognitionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BinaryTreePartialGridRecognitionHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PathInP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-!
# SAT reduces to PARTIAL GRID GRAPH RECOGNITION

This module proves `satDec_polyManyOneRed_partialGridRecognition`: SAT reduces to PARTIAL GRID
GRAPH RECOGNITION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartialGridRecognition

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Path (arc encodeP pathCheck pathDec pathDec_eq_pathCheck encodeP_inj
  isPolyTime_pathCheck)
open BinaryTreePartialGridRecognition (binaryTreePartialGridRecognitionDec
  satDec_polyManyOneRed_binaryTreePartialGridRecognition)
open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance Graph)

/-! ### Counting the edges of a simple edge list -/

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem adj_iff (hw : WellFormed (n, es)) (u v : Fin n) :
    (Graph (n, es)).Adj u v ↔ ((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es := by
  refine (SimpleGraph.fromRel_adj _ _ _).trans (and_iff_right_of_imp ?_)
  rintro (h | h) rfl <;> exact (hw.2 _ h).2.2.1 rfl

-- A set of edges that consists of the listed ones with the property `p` has as many elements as
-- the list has entries with this property.
private theorem ncard_eq (hw : WellFormed (n, es)) (p : ℕ × ℕ → Bool) {S : Set (Sym2 (Fin n))}
    (hS : ∀ u v : Fin n, s(u, v) ∈ S ↔
      (((u : ℕ), (v : ℕ)) ∈ es ∧ p (u, v)) ∨ ((v : ℕ), (u : ℕ)) ∈ es ∧ p (v, u)) :
    S.ncard = (es.filter p).length := by
  have hd : ((es.filter p).map fun e => s(e.1, e.2)).Nodup := by
    refine (hw.1.filter p).map_on fun e he f hf h => ?_
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext h.1 h.2
    · have := (hw.2 e (List.mem_of_mem_filter he)).2.2.2
      rw [h.1, h.2] at this
      exact (this (List.mem_of_mem_filter hf)).elim
  rw [← Set.ncard_image_of_injective S (Sym2.map.injective Fin.val_injective),
    ← List.length_map (fun e : ℕ × ℕ => s(e.1, e.2)), ← List.toFinset_card_of_nodup hd,
    ← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [Set.mem_image, List.coe_toFinset, List.mem_map, List.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw', rfl⟩
    induction w using Sym2.inductionOn with
    | _ u v =>
      rcases (hS u v).mp hw' with h | h
      exacts [⟨_, h, rfl⟩, ⟨_, h, Sym2.eq_swap⟩]
  · rintro ⟨e, he, rfl⟩
    have h := hw.2 e he.1
    exact ⟨s(⟨e.1, h.1⟩, ⟨e.2, h.2.1⟩), (hS _ _).mpr (Or.inl he), rfl⟩

private theorem card_edgeSet (hw : WellFormed (n, es)) :
    Nat.card (Graph (n, es)).edgeSet = es.length := by
  have := ncard_eq hw (fun _ => true) (S := (Graph (n, es)).edgeSet) fun u v => by
    simp [adj_iff hw]
  simpa using this

private theorem ncard_neighborSet (hw : WellFormed (n, es)) (w : Fin n) :
    ((Graph (n, es)).neighborSet w).ncard =
      (es.filter fun e => decide (e.1 = (w : ℕ)) || decide (e.2 = (w : ℕ))).length := by
  classical
  rw [← ncard_eq hw _ (S := (Graph (n, es)).incidenceSet w) fun u v => ?_]
  · exact Nat.card_congr ((Graph (n, es)).incidenceSetEquivNeighborSet w).symm
  · simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, adj_iff hw,
      Sym2.mem_iff, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
    tauto

/-! ### Recognising binary trees -/

private theorem connected_iff (hw : WellFormed (n, es)) (hn : 0 < n) :
    (Graph (n, es)).Connected ↔
      ∀ v < n, Relation.ReflTransGen (arc n (es ++ es.map Prod.swap)) 0 v := by
  have harc (u v : ℕ) : arc n (es ++ es.map Prod.swap) u v ↔
      ∃ (hu : u < n) (hv : v < n), (Graph (n, es)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
    simp only [arc, adj_iff hw, List.mem_append, List.mem_map, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h | ⟨_, _, h, rfl, rfl⟩, hu, hv⟩
      exacts [⟨hu, hv, Or.inl h⟩, ⟨hu, hv, Or.inr h⟩]
    · rintro ⟨hu, hv, h | h⟩
      exacts [⟨Or.inl h, hu, hv⟩, ⟨Or.inr ⟨_, _, h, rfl, rfl⟩, hu, hv⟩]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  constructor
  · rintro ⟨r, hr⟩ v hv
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      ((hr ⟨0, hn⟩).symm.trans (hr ⟨v, hv⟩))
    exact h.lift Fin.val fun a b hab => (harc _ _).mpr ⟨a.isLt, b.isLt, hab⟩
  · intro h
    refine ⟨⟨0, hn⟩, fun v => ?_⟩
    have key (t : ℕ) (ht : Relation.ReflTransGen (arc n (es ++ es.map Prod.swap)) 0 t) :
        ∀ ht' : t < n, (Graph (n, es)).Reachable ⟨0, hn⟩ ⟨t, ht'⟩ := by
      induction ht with
      | refl => exact fun _ => .rfl
      | tail _ hab ih =>
        obtain ⟨ha, hb, hab⟩ := (harc _ _).mp hab
        exact fun _ => (ih ha).trans hab.reachable
    exact key v (h v v.isLt) v.isLt

-- The number `k` cut off at `m`, which keeps it short in unary.
private def cut (m k : ℕ) : ℕ := min k m

-- For numbers below `m`: the instance of PATH that asks whether the vertex `v` can be reached from
-- the vertex `0` in the graph on `m` vertices with the edges `es`.
private def pathWord (m : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) : List Bool :=
  encodeP 0 (cut m v) m ((es ++ es.map Prod.swap).map fun e => (cut m e.1, cut m e.2))

-- For a simple edge list: the graph has one vertex more than edges and is connected, and every
-- vertex is on fewer than four edges.
private def isBinaryTree (i : UnitLengthTreeGridEmbeddingInstance) : Bool :=
  decide (i.2.length + 1 = i.1) && (List.range (i.2.length + 1)).all fun v =>
    pathCheck (pathWord (i.2.length + 1) i.2 v) &&
      decide ((i.2.filter fun e => decide (e.1 = v) || decide (e.2 = v)).length < 4)

private theorem pathCheck_iff (hw : WellFormed (n, es)) {v : ℕ} (hv : v < n) :
    pathCheck (pathWord n es v) = true ↔
      Relation.ReflTransGen (arc n (es ++ es.map Prod.swap)) 0 v := by
  have hcut : ((es ++ es.map Prod.swap).map fun e => (cut n e.1, cut n e.2)) =
      es ++ es.map Prod.swap := by
    refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
    have h : e.1 < n ∧ e.2 < n := by
      rcases List.mem_append.mp he with h | h
      · exact ⟨(hw.2 e h).1, (hw.2 e h).2.1⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
        exact ⟨(hw.2 f hf).2.1, (hw.2 f hf).1⟩
    exact Prod.ext (Nat.min_eq_left h.1.le) (Nat.min_eq_left h.2.le)
  classical
  rw [pathWord, hcut, cut, Nat.min_eq_left hv.le, ← pathDec_eq_pathCheck, pathDec,
    decide_eq_true_eq]
  constructor
  · rintro ⟨s, t, m, l, h, -, -, hr⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := encodeP_inj h
    exact hr
  · exact fun h => ⟨_, _, _, _, rfl, by omega, hv, h⟩

private theorem isBinaryTree_iff {i : UnitLengthTreeGridEmbeddingInstance} (hw : WellFormed i) :
    isBinaryTree i = true ↔ BinaryTreePartialGridRecognition.WellFormed i := by
  obtain ⟨n, es⟩ := i
  have hdeg : (∀ v : Fin n, ((Graph (n, es)).neighborSet v).ncard ≤ 3) ↔
      ∀ v < n, (es.filter fun e => decide (e.1 = v) || decide (e.2 = v)).length < 4 := by
    simp only [ncard_neighborSet hw, Fin.forall_iff, Nat.lt_succ_iff]
  have htree : (Graph (n, es)).IsTree ↔
      es.length + 1 = n ∧ ∀ v < n, pathCheck (pathWord n es v) = true := by
    rw [SimpleGraph.isTree_iff_connected_and_card, card_edgeSet hw, Nat.card_fin, and_comm]
    refine and_congr_right fun hn => ?_
    rw [connected_iff hw (by omega)]
    exact forall₂_congr fun v hv => (pathCheck_iff hw hv).symm
  change _ ↔ (WellFormed (n, es) ∧ (Graph (n, es)).IsTree) ∧ _
  rw [hdeg, htree, and_iff_right hw, and_assoc, isBinaryTree, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine and_congr_right fun hn => ?_
  dsimp only at hn ⊢
  simp only [hn, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, forall_and]

/-! ### The test runs in polynomial time -/

section Poly

variable {α : Type} [BitstringEncoding α]

private theorem polyUnary {l : α → List (ℕ × ℕ)} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k) :
    PolyRaw fun a => List.replicate (cut (l a).length (k a)) true := by
  have h : PolyRaw fun a => ((l a).map fun _ => true).take (k a) := by fun_prop
  exact h.congr fun a => by rw [List.map_const', List.take_replicate, cut]

private theorem polyPathWord {es : α → List (ℕ × ℕ)} {v : α → ℕ} (hes : PolyRaw es)
    (hv : PolyRaw v) : PolyRaw fun a => pathWord ((es a).length + 1) (es a) (v a) := by
  have hl : PolyRaw fun a => (0, 0) :: es a := by fun_prop
  have hs : PolyRaw fun a => es a ++ (es a).map Prod.swap := by unfold Prod.swap; fun_prop
  have hE := PolyRaw.listFlatMap (f := fun a (e : ℕ × ℕ) =>
      List.replicate (cut ((0, 0) :: es a).length e.1) true ++
        false :: (List.replicate (cut ((0, 0) :: es a).length e.2) true ++ [false])) hs
    ((polyUnary (PolyRaw.fst.comp hl) (by fun_prop)).append ((PolyRaw.const false).cons
      ((polyUnary (PolyRaw.fst.comp hl) (by fun_prop)).append (PolyRaw.const [false]))))
  refine ((PolyRaw.const false).cons ((polyUnary hl hv).append ((PolyRaw.const false).cons
    ((polyUnary hl hl.length_comp).append ((PolyRaw.const false).cons hE))))).congr fun a => ?_
  simp [pathWord, encodeP, Cslib.Complexity.Karp.encodeE, List.flatMap_map, cut]

private theorem polyIsBinaryTree : PolyRaw isBinaryTree := by
  have hr : PolyRaw fun i : UnitLengthTreeGridEmbeddingInstance =>
      List.range (((0, 0) : ℕ × ℕ) :: i.2).length := by fun_prop
  have hp : PolyRaw fun q : UnitLengthTreeGridEmbeddingInstance × ℕ =>
      pathCheck (pathWord (q.1.2.length + 1) q.1.2 q.2) :=
    (polyPathWord (by fun_prop) (by fun_prop)).comp (PolyRaw.of_bits isPolyTime_pathCheck)
  exact PolyRaw.and_comp (by fun_prop) (hr.all_comp (hp.and_comp (by fun_prop)))

end Poly

/-! ### The reduction -/

-- An instance that passes the test is passed on unchanged, and any other input is replaced by a
-- malformed instance.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x).elim (0, [(0, 0)]) fun i =>
    if isBinaryTree i then i else (0, [(0, 0)]))

private theorem polyReduce : ComplexityTheory.IsPolyTime reduce :=
  (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)))
    (PolyRaw.ite polyIsBinaryTree PolyRaw.id (PolyRaw.const (0, [(0, 0)]))) _).comp
    KeyTheorems.PHCollapse.polyEncode

private theorem binaryTreePartialGridRecognitionDec_eq (x : List Bool) :
    binaryTreePartialGridRecognitionDec x = partialGridRecognitionDec (reduce x) := by
  have hloop : ¬ WellFormed (0, [(0, 0)]) := fun h =>
    Nat.not_lt_zero _ (h.2 _ List.mem_cons_self).1
  rw [Bool.eq_iff_iff, reduce]
  simp only [binaryTreePartialGridRecognitionDec, partialGridRecognitionDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  cases bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x with
  | none => simp [hloop]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases hw : WellFormed i
    · by_cases ht : isBinaryTree i = true
      · rw [ite_eq_left ht]
        exact and_congr_left fun _ => iff_of_true ((isBinaryTree_iff hw).mp ht) hw
      · rw [ite_eq_right ht]
        exact iff_of_false (fun h => ht ((isBinaryTree_iff hw).mpr h.1)) fun h => hloop h.1
    · refine iff_of_false (fun h => hw h.1.1.1) fun h => ?_
      split at h
      exacts [hw h.1, hloop h.1]

/-- **SAT reduces to PARTIAL GRID GRAPH RECOGNITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the general recognition problem, see de Sá, da Fonseca, Machado and de Figueiredo (2011), §1 and
Table 1; for the tree hardness reduction of Bhatt and Cosmadakis (1987), see the account in de Sá et
al., §2. -/
public theorem satDec_polyManyOneRed_partialGridRecognition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partialGridRecognitionDec :=
  satDec_polyManyOneRed_binaryTreePartialGridRecognition.trans
    ⟨reduce, polyReduce, binaryTreePartialGridRecognitionDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.PartialGridRecognition
