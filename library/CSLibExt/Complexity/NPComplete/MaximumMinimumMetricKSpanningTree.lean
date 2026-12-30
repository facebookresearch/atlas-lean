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
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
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
open Cslib.Complexity.PolynomialEncoding

private def lengthOf (n : ℕ) (bits : List Bool) (a b : ℕ) : ℕ :=
  if a = b then 0 else if adjBits n bits a b then 2 else 1

private abbrev metricInstance (n k : ℕ) (bits : List Bool) :
    MaximumMinimumMetricKSpanningTreeInstance :=
  (n, (List.range n).map fun a => (List.range n).map (lengthOf n bits a), k, 2 * (k - 1))

private theorem lengthOf_symm (n : ℕ) (bits : List Bool) (a b : ℕ) :
    lengthOf n bits a b = lengthOf n bits b a := by
  simp only [lengthOf, adjBits_comm n bits a b, eq_comm]

private theorem lengthOf_le_two (n : ℕ) (bits : List Bool) (a b : ℕ) : lengthOf n bits a b ≤ 2 := by
  unfold lengthOf
  split_ifs <;> omega

private theorem lengthOf_pos (n : ℕ) (bits : List Bool) {a b : ℕ} (h : a ≠ b) :
    0 < lengthOf n bits a b := by
  simp only [lengthOf, h, ite_false]
  split_ifs <;> omega

private theorem metric_dist (n k : ℕ) (bits : List Bool) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    dist (metricInstance n k bits) a b = lengthOf n bits a b := by
  simp [dist, ha, hb]

private theorem metric_wellFormed {n k : ℕ} (bits : List Bool) (hk : 1 ≤ k) (hkn : k ≤ n) :
    WellFormed (metricInstance n k bits) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, hk, hkn⟩
  · simp
  · intro a ha
    rw [metric_dist n k bits ha ha]
    simp [lengthOf]
  · intro a ha b hb hab
    rw [metric_dist n k bits ha hb]
    exact lengthOf_pos n bits hab
  · intro a ha b hb
    rw [metric_dist n k bits ha hb, metric_dist n k bits hb ha, lengthOf_symm]
  · intro a ha b hb c hc
    rw [metric_dist n k bits ha hc, metric_dist n k bits ha hb,
      metric_dist n k bits hb hc]
    by_cases hab : a = b
    · subst b
      simp [lengthOf]
    by_cases hbc : b = c
    · subst c
      simp [lengthOf]
    have := lengthOf_pos n bits hab
    have := lengthOf_pos n bits hbc
    have := lengthOf_le_two n bits a c
    omega

private theorem metric_edge (n k : ℕ) (bits : List Bool) (s : Finset (Fin n)) (a b : s) :
    edgeLength (metricInstance n k bits) s s(a, b) = lengthOf n bits a.val b.val := by
  change min (dist (metricInstance n k bits) a.val b.val)
    (dist (metricInstance n k bits) b.val a.val) = lengthOf n bits a.val b.val
  rw [metric_dist n k bits a.val.isLt b.val.isLt,
    metric_dist n k bits b.val.isLt a.val.isLt, lengthOf_symm n bits b.val a.val, min_self]

open Classical in
private theorem tree_edges {n k : ℕ} {s : Finset (Fin n)} (hs : s.card = k)
    (T : SimpleGraph s) (hT : T.IsTree) : T.edgeFinset.card = k - 1 := by
  classical
  have h := hT.card_edgeFinset
  simp only [Fintype.card_coe, hs] at h
  omega

private theorem metric_feasible_iff {n k : ℕ} (bits : List Bool) :
    MaximumMinimumMetricKSpanningTreeFeasible (metricInstance n k bits) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  classical
  change (∃ s : Finset (Fin n), s.card = k ∧ ∀ T : SimpleGraph s, T.IsTree →
    2 * (k - 1) ≤ ∑ e ∈ T.edgeFinset, edgeLength (metricInstance n k bits) s e) ↔ _
  constructor
  · rintro ⟨s, hs, htrees⟩
    refine ⟨s, fun a ha b hb hab => ⟨hab, ?_⟩, hs⟩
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
    have hlt : (∑ e ∈ T.edgeFinset, edgeLength (metricInstance n k bits) s e) <
        ∑ _e ∈ T.edgeFinset, 2 := by
      apply Finset.sum_lt_sum
      · intro e _
        induction e using Sym2.inductionOn with
        | _ u v => rw [metric_edge]; exact lengthOf_le_two n bits _ _
      · refine ⟨s(a', b'), he, ?_⟩
        rw [metric_edge]
        simp [lengthOf, a', b', Fin.val_ne_of_ne hab, hpair]
    have hcard : T.edgeFinset.card = k - 1 := tree_edges hs T hT
    have hlo := htrees T hT
    have hlt' : (∑ e ∈ T.edgeFinset, edgeLength (metricInstance n k bits) s e) <
        2 * (k - 1) := by
      simpa only [Finset.sum_const, smul_eq_mul, hcard, mul_comm] using hlt
    exact (not_lt_of_ge hlo) hlt'
  · rintro ⟨s, hpairs, hs⟩
    refine ⟨s, hs, ?_⟩
    intro T hT
    have hsum : (∑ e ∈ T.edgeFinset, edgeLength (metricInstance n k bits) s e) =
        ∑ _e ∈ T.edgeFinset, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hadj : T.Adj a b := by simpa using he
        have hab : a.val ≠ b.val := fun h => hadj.ne (Subtype.ext h)
        rw [metric_edge]
        simp [lengthOf, Fin.val_ne_of_ne hab, (hpairs a.property b.property hab).2]
    rw [hsum]
    have hcard := tree_edges hs T hT
    simp [hcard, mul_comm]

-- The lookup in `adjBits`, written with list operations that the `PolyRaw` rules cover.
private theorem adjBits_eq (n : ℕ) (bits : List Bool) (a b : ℕ) : adjBits n bits a b =
    (((pairs n).zip bits).flatMap fun e =>
      if (min a b, max a b) = e.1 then [e.2] else []).headD false := by
  simp [adjBits, List.lookup_eq_findSome?, List.headD_eq_head?_getD, List.head?_flatMap,
    apply_ite]

-- The instance for the string `y` made of `k` ones, a zero, `n` ones, a zero and the adjacency
-- bits of a graph on `n` vertices. Every graph has a clique of size `0`, so for `k = 0` the
-- instance is a fixed one with answer yes.
private def target (y : List Bool) : MaximumMinimumMetricKSpanningTreeInstance :=
  let k := y.idxOf false
  let r := y.drop (k + 1)
  if k = 0 then metricInstance 1 1 []
  else metricInstance (r.take (r.idxOf false)).length k (r.drop (r.idxOf false + 1))

attribute [local fun_prop] PolyRaw.reverse PolyRaw.zip in
private theorem polyTarget : PolyRaw target := by
  unfold target metricInstance lengthOf
  simp only [adjBits_eq, pairs, min_def_lt, max_def_lt]
  fun_prop

private theorem target_correct {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) =
      maximumMinimumMetricKSpanningTreeDec (bitEncode (target (encodeKG k n bits))) := by
  classical
  have ht : target (encodeKG k n bits) =
      if k = 0 then metricInstance 1 1 [] else metricInstance n k bits := by
    simp [target, encodeKG, List.idxOf_append, List.drop_append]
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, ht]
  simp only [hb, true_and, maximumMinimumMetricKSpanningTreeDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  split_ifs with hk
  · subst k
    exact iff_of_true ⟨∅, by simp [SimpleGraph.isNClique_iff]⟩
      ⟨metric_wellFormed [] le_rfl le_rfl, (metric_feasible_iff []).mpr ⟨{0}, by simp⟩⟩
  · rw [metric_feasible_iff]
    refine ⟨fun ⟨s, hs⟩ => ⟨metric_wellFormed _ (by omega) ?_, s, hs⟩, And.right⟩
    simpa [hs.card_eq] using s.card_le_univ

private def reduceSat (x : List Bool) : List Bool := bitEncode (target (reduceClique x))

private theorem polyReduceSat : IsPolyTime reduceSat := by
  have hbits : PolyRaw fun x : List Bool => bitEncode x := by
    simp only [PolyRaw.encode_list, List.map_map, Function.comp_def, PolyRaw.encode_bool, delimit]
    fun_prop
  exact (isPolyTime_reduceClique.comp polyTarget.isPolyTime).comp (g := bitEncode)
    (StreamScan.polyEncoded hbits.isPolyTime fun _ => rfl)

private theorem reduceSat_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = maximumMinimumMetricKSpanningTreeDec (reduceSat x) := by
  rw [satDec_eq_cliqueDec_reduceClique]
  unfold reduceSat reduceClique
  split
  · exact target_correct (by simp [cliqueBits])
  · exact target_correct rfl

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
