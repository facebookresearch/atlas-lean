/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import CSLibExt.Complexity.NPComplete.DominatingSetDefs

import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to dominating set on co-trapezoid graphs

The model and theorem statement come from `DominatingSetCoTrapezoidGraphsWanted`.
The construction uses the library's
SAT-to-3-COLOR reduction (`Cslib.Complexity.Karp.reduceCol`), including its fixed negative
instance on malformed inputs. A choice of colours becomes a choice of points on two tracks.
Each requirement is an interval on each track, to be hit on at least one track. In the
output graph, the points are candidates for a dominating set, and copies of a requirement
are vertices whose neighbourhood consists of its eligible points. Opposite tracks are
completely joined. We realize the complement directly by convex hulls.

Source: the reduction from 3-COLOR and its polynomial-time implementation are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs

@[expose] public section

/-- The trapezoid between the lines `y = 1` and `y = 0` whose top side joins `(a, 1)` and
`(b, 1)` and whose bottom side joins `(c, 0)` and `(d, 0)`: the convex hull of these four corners.
No order of the endpoints is assumed; `a ≤ b` and `c ≤ d` are imposed only in `IsTrapezoidGraph`.
-/
def trapezoid (a b c d : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(a, 1), (b, 1), (c, 0), (d, 0)}

/-- `H` is a trapezoid graph: each vertex `v` has a trapezoid with top side `[a v, b v]` and
bottom side `[c v, d v]`, and two distinct vertices are adjacent exactly when their trapezoids
intersect. -/
def IsTrapezoidGraph {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ a b c d : V → ℝ, (∀ v, a v ≤ b v ∧ c v ≤ d v) ∧
    ∀ u v, u ≠ v → (H.Adj u v ↔
      (trapezoid (a u) (b u) (c u) (d u) ∩ trapezoid (a v) (b v) (c v) (d v)).Nonempty)

/-- Well-formedness of an instance: the parent's (a simple edge list on `Fin n`), the complement
of the graph is a trapezoid graph, and `0 < K ≤ n`. -/
def WellFormed (i : DominatingSet.DominatingSetInstance) : Prop :=
  DominatingSet.WellFormed i ∧ IsTrapezoidGraph (DominatingSet.Graph i)ᶜ ∧
    0 < i.2.2 ∧ i.2.2 ≤ i.1

open Classical in
/-- DOMINATING SET for co-trapezoid graphs as a decision problem over bitstrings. -/
noncomputable def dominatingSetCoTrapezoidGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := DominatingSet.DominatingSetInstance) x with
  | some i => decide (WellFormed i ∧ DominatingSet.DominatingSetFeasible i)
  | none => false

end

open BitstringEncoding ComplexityTheory KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

/-! ### Two tracks of candidates and a list of requests

A request is a pair of half-open intervals, one per track. The candidates on opposite
tracks are completely joined. Each request is represented by an independent block of `k + 1`
vertices with the specified neighbourhood. A set of size `k` cannot contain an entire block.
-/

private abbrev Request := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Edges := List (ℕ × ℕ)

private def inside (p : ℕ × ℕ) (i : ℕ) := decide (p.1 ≤ i) && decide (i < p.2)

private theorem inside_iff (p : ℕ × ℕ) (i : ℕ) : inside p i ↔ p.1 ≤ i ∧ i < p.2 := by
  rw [inside, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

private def hits (k : ℕ) (d : Request) (i : ℕ) :=
  if i < k then inside d.1 i else inside d.2 (i - k)

private def link (k : ℕ) (ds : List Request) (i j : ℕ) : Bool :=
  if j < 2 * k then decide (i < k) && decide (k ≤ j)
  else decide (i < 2 * k) && hits k (ds.getD (j - 2 * k) default) i

private def network (k : ℕ) (ds : List Request) : DominatingSet.DominatingSetInstance :=
  let nodes := List.range (2 * k + ds.length)
  (2 * k + ds.length, (nodes ×ˢ nodes).filter (fun e => link k ds e.1 e.2), k)

private theorem increasing {k i j : ℕ} {ds : List Request} (h : link k ds i j) : i < j := by
  unfold link at h
  split at h <;> simp at h <;> omega

private theorem simple (k : ℕ) (ds : List Request) : DominatingSet.WellFormed (network k ds) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨i, j⟩ he
  simp only [network, List.mem_filter, List.mem_product, List.mem_range] at he ⊢
  exact ⟨he.1.1, he.1.2, (increasing he.2).ne, fun hr => (increasing he.2).not_ge
    (increasing hr.2).le⟩

private theorem adjacent {k : ℕ} {ds : List Request} (u v : Fin (2 * k + ds.length)) :
    (DominatingSet.Graph (network k ds)).Adj u v ↔ link k ds u v ∨ link k ds v u := by
  simp only [DominatingSet.Graph, network, edgeGraph, SimpleGraph.fromRel_adj, List.mem_filter,
    List.mem_product, List.mem_range, u.isLt, v.isLt, true_and]
  refine and_iff_right_of_imp ?_
  rintro (h | h) <;> intro e <;> subst v <;> exact (increasing h).false

private def copies (k : ℕ) (ds : List Request) :=
  ds.flatMap fun d => (List.range (k + 1)).map fun _ => d

private theorem necessary {k : ℕ} {ds : List Request}
    (h : DominatingSet.DominatingSetFeasible (network k (copies k ds))) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ d ∈ ds, ∃ i ∈ S, i < 2 * k ∧ hits k d i := by
  obtain ⟨S, hc, hs⟩ := h
  refine ⟨S.image Fin.val, Finset.card_image_le.trans hc, ?_⟩
  intro d hd
  obtain ⟨a, b, he⟩ := List.mem_iff_append.mp hd
  let l := copies k a
  let r := copies k b
  have hds : copies k ds = l ++ (List.replicate (k + 1) d ++ r) := by
    rw [he]; simp [copies, l, r, List.map_const']
  let v (j : Fin (k + 1)) : Fin (2 * k + (copies k ds).length) :=
    ⟨2 * k + l.length + j.val, by rw [hds]; simp; omega⟩
  obtain ⟨j, hj⟩ : ∃ j, v j ∉ S := by
    by_contra! hall
    have hinj : Function.Injective v := by
      intro i j hij
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))
    have hc' := (Finset.card_le_card_of_injOn v (s := Finset.univ) (t := S)
      (fun j _ => hall j) hinj.injOn).trans hc
    simp [network] at hc'
  obtain ⟨u, hu, hadj⟩ := (hs (v j)).resolve_left hj
  have hv : 2 * k ≤ (v j).val := by simp [v]; omega
  have hget : (copies k ds).getD ((v j).val - 2 * k) default = d := by
    rw [show (v j).val - 2 * k = l.length + j.val from by simp [v]; omega, hds,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
  have hadj' := (adjacent (k := k) (ds := copies k ds) u (v j)).mp hadj
  have hn : ¬link k (copies k ds) (v j) u := by
    unfold link; split <;> simp <;> omega
  have ht := hadj'.resolve_right hn
  rw [link, ite_eq_right (by omega), hget] at ht
  exact ⟨_, Finset.mem_image_of_mem _ hu, of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1,
    (Bool.and_eq_true_iff.mp ht).2⟩

private theorem sufficient {k : ℕ} {ds : List Request} (S : Finset ℕ) (hc : S.card ≤ k)
    (hb : ∀ i ∈ S, i < 2 * k) (hl : ∃ i ∈ S, i < k) (hr : ∃ i ∈ S, k ≤ i)
    (hh : ∀ d ∈ ds, ∃ i ∈ S, hits k d i) :
    DominatingSet.DominatingSetFeasible (network k (copies k ds)) := by
  let f (i : S) : Fin (2 * k + (copies k ds).length) :=
    ⟨i, (hb i i.property).trans_le (Nat.le_add_right _ _)⟩
  refine ⟨S.attach.image f, Finset.card_image_le.trans (by simpa [network] using hc),
    fun v => Or.inr ?_⟩
  suffices ∃ i ∈ S, link k (copies k ds) i v ∨ link k (copies k ds) v i by
    obtain ⟨i, hi, h⟩ := this
    exact ⟨_, Finset.mem_image_of_mem f (Finset.mem_attach S ⟨i, hi⟩), (adjacent _ _).mpr h⟩
  change Fin (2 * k + (copies k ds).length) at v
  by_cases h : v.val < k
  · obtain ⟨i, hi, he⟩ := hr
    exact ⟨i, hi, Or.inr (by simp [link, hb i hi, h, he])⟩
  by_cases h' : v.val < 2 * k
  · obtain ⟨i, hi, he⟩ := hl
    exact ⟨i, hi, Or.inl (by simp [link, h', not_lt.mp h, he])⟩
  have hv : v.val - 2 * k < (copies k ds).length := by omega
  have hd : (copies k ds).getD (v.val - 2 * k) default ∈ ds := by
    rw [List.getD_eq_getElem _ _ hv]
    obtain ⟨d, hd, hm⟩ := List.mem_flatMap.mp (List.getElem_mem hv)
    obtain ⟨_, _, he⟩ := List.mem_map.mp hm
    exact he ▸ hd
  obtain ⟨i, hi, he⟩ := hh _ hd
  exact ⟨i, hi, Or.inl (by simp only [link, ite_eq_right h', decide_eq_true (hb i hi), he,
    Bool.true_and])⟩

/-! ### The trapezoid model

Left candidates extend from 0 to opposite rankings of the same indices on the two lines.
Right candidates are reflected copies. A request reaches from the cut specified on the left
to the cut specified on the right; all requests contain a common point on the top line.
-/

private structure Tile where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

private noncomputable def Tile.region (p : Tile) := trapezoid p.a p.b p.c p.d

private def Tile.valid (p : Tile) := p.a ≤ p.b ∧ p.c ≤ p.d

private theorem horizontal {S : Set (ℝ × ℝ)} (h : Convex ℝ S) {a b x : ℕ} {y : ℝ}
    (ha : ((a : ℝ), y) ∈ S) (hb : ((b : ℝ), y) ∈ S) (hl : a ≤ x) (hr : x ≤ b) :
    ((x : ℝ), y) ∈ S := by
  have hx : (x : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  obtain ⟨u, v, hu, hv, huv, he⟩ := Icc_subset_segment hx
  have hm := h ha hb hu hv huv
  convert hm using 1
  ext
  · exact he.symm
  · change y = u * y + v * y
    rw [← add_mul, huv, one_mul]

private theorem meet_iff {p q : Tile} (hp : p.valid) (hq : q.valid)
    (ha : p.a ≤ q.b) (hc : p.c ≤ q.d) :
    (p.region ∩ q.region).Nonempty ↔ ¬(p.b < q.a ∧ p.d < q.c) := by
  constructor
  · rintro ⟨z, hz, hz'⟩ ⟨ht, hb⟩
    -- The right edge of `p` gives a separating line when both gaps are strict.
    let f : (ℝ × ℝ) → ℝ := fun w => w.1 - (p.b - (p.d : ℝ)) * w.2
    have hf : IsLinearMap ℝ f := by
      constructor <;> intros <;> simp [f] <;> ring
    have h₁ : p.region ⊆ {w | f w ≤ p.d} := by
      apply convexHull_min _ (convex_halfSpace_le hf _)
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq, f]
      have hab : (p.a : ℝ) ≤ p.b := by exact_mod_cast hp.1
      have hcd : (p.c : ℝ) ≤ p.d := by exact_mod_cast hp.2
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have h₂ : q.region ⊆ {w | (p.d : ℝ) < f w} := by
      apply convexHull_min _ (convex_halfSpace_gt hf _)
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq, f]
      have ht' : (p.b : ℝ) < q.a := by exact_mod_cast ht
      have hb' : (p.d : ℝ) < q.c := by exact_mod_cast hb
      have hab : (q.a : ℝ) ≤ q.b := by exact_mod_cast hq.1
      have hcd : (q.c : ℝ) ≤ q.d := by exact_mod_cast hq.2
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    exact (show f z ≤ p.d from h₁ hz).not_gt (h₂ hz')
  · intro h
    by_cases ht : p.b < q.a
    · have hb := le_of_not_gt (fun e => h ⟨ht, e⟩)
      refine ⟨((max p.c q.c : ℕ), (0 : ℝ)), ?_, ?_⟩
      · exact horizontal (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (le_max_left p.c q.c) (max_le hp.2 hb)
      · exact horizontal (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (le_max_right p.c q.c) (max_le hc hq.2)
    · refine ⟨((max p.a q.a : ℕ), (1 : ℝ)), ?_, ?_⟩
      · exact horizontal (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (le_max_left p.a q.a) (max_le hp.1 (le_of_not_gt ht))
      · exact horizontal (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (le_max_right p.a q.a) (max_le ha hq.1)

private def tile (k : ℕ) (ds : List Request) (i : ℕ) : Tile :=
  let z := 3 * k + 3
  if i < k then ⟨0, i, 0, k - i⟩
  else if i < 2 * k then ⟨z - (i - k), z, z - (k - (i - k)), z⟩
  else
    let d := ds.getD (i - 2 * k) default
    ⟨min k d.1.2, z - min k d.2.2, k + 1 - d.1.1, z - (k + 1 - d.2.1)⟩

private theorem tile_valid (k : ℕ) (ds : List Request) (i : ℕ) : (tile k ds i).valid := by
  unfold tile
  split_ifs <;> simp only [Tile.valid] <;> omega

private theorem meet_ordered (k : ℕ) (ds : List Request) (i j : ℕ) (h : i < j) :
    ((tile k ds i).region ∩ (tile k ds j).region).Nonempty ↔ ¬link k ds i j := by
  have hi := tile_valid k ds i
  have hj := tile_valid k ds j
  by_cases hr : k ≤ i ∧ i < 2 * k ∧ 2 * k ≤ j
  · rw [Set.inter_comm, meet_iff hj hi]
    all_goals simp [tile, link, hits, inside, hr.2.1, not_lt.mpr hr.1,
      not_lt.mpr hr.2.2, show ¬ j < k from by omega]
    all_goals omega
  rw [meet_iff hi hj]
  all_goals
    simp only [tile, link, hits, inside]
    split_ifs <;> simp <;> omega

private theorem representation (k : ℕ) (ds : List Request) :
    IsTrapezoidGraph (DominatingSet.Graph (network k ds))ᶜ := by
  refine ⟨fun v => (tile k ds v).a, fun v => (tile k ds v).b, fun v => (tile k ds v).c,
    fun v => (tile k ds v).d, fun v => ?_, fun u v huv => ?_⟩
  · exact ⟨Nat.cast_le.mpr (tile_valid k ds v).1, Nat.cast_le.mpr (tile_valid k ds v).2⟩
  rw [SimpleGraph.compl_adj, and_iff_right huv]
  change ¬(DominatingSet.Graph _).Adj u v ↔
    ((tile k ds u).region ∩ (tile k ds v).region).Nonempty
  have hadj := adjacent (k := k) (ds := ds) u v
  rw [hadj]
  rcases lt_or_gt_of_ne (mt Fin.ext huv) with h | h
  · rw [meet_ordered _ _ _ _ h, or_iff_left (fun e => h.not_ge (increasing e).le)]
  · rw [Set.inter_comm, meet_ordered _ _ _ _ h, or_iff_right (fun e => h.not_ge (increasing e).le)]

/-! ### Encoding a proper three-colouring

For each occurrence (an edge and one of its ends) and each colour there are two candidates:
left means present, right means absent. On the left group by occurrence, on the right by
edge and colour. Thus a triple can require a colour at an occurrence, and a pair can forbid a
common colour at the ends of an edge. A singleton on each track expresses an implication
between occurrences of the same vertex. There are six occurrence-colour pairs per edge.
Each reflexive implication forces a choice for one pair, so the budget of six per edge
forces exactly one of present and absent for each pair. An occurrence can have more than
one present colour; the implications let us choose any one consistently across occurrences.
-/

private def label (es : Edges) (i : ℕ) (a : Fin 2) :=
  if a = 0 then (es.getD i default).1 else (es.getD i default).2

private def left (i : ℕ) (a : Fin 2) (c : Fin 3) := 6 * i + 3 * a.val + c.val
private def right (i : ℕ) (a : Fin 2) (c : Fin 3) := 6 * i + 2 * c.val + a.val

private def pick (i : ℕ) (a : Fin 2) : Request :=
  ((6 * i + 3 * a.val, 6 * i + 3 * a.val + 3), (0, 0))

private def forbid (i : ℕ) (c : Fin 3) : Request :=
  ((0, 0), (6 * i + 2 * c.val, 6 * i + 2 * c.val + 2))

private def imply (i : ℕ) (a : Fin 2) (j : ℕ) (b : Fin 2) (c : Fin 3) : Request :=
  ((left j b c, left j b c + 1), (right i a c, right i a c + 1))

private def requests (es : Edges) : List Request :=
  (List.range es.length).flatMap fun i =>
    (List.finRange 2).map (pick i) ++ (List.finRange 3).map (forbid i) ++
      (List.range es.length).flatMap fun j =>
        (List.finRange 2).flatMap fun a => (List.finRange 2).flatMap fun b =>
          if label es i a = label es j b then (List.finRange 3).map (imply i a j b) else []

private theorem mem_requests {es : Edges} {d : Request} :
    d ∈ requests es ↔ ∃ i : Fin es.length,
      (∃ a, pick i a = d) ∨ (∃ c, forbid i c = d) ∨
      ∃ j : Fin es.length, ∃ a b, label es i a = label es j b ∧ ∃ c, imply i a j b c = d := by
  simp [requests, List.mem_flatMap, List.mem_map, List.mem_ite_nil_right, Fin.exists_iff]

private abbrev Slot (es : Edges) := Fin es.length × Fin 2 × Fin 3

private theorem slot_card (es : Edges) : Fintype.card (Slot es) = 6 * es.length := by
  simp [Slot, Fintype.card_prod, Nat.mul_comm]

private theorem left_lt {es : Edges} (i : Fin es.length) (a : Fin 2) (c : Fin 3) :
    left i a c < 6 * es.length := by unfold left; omega

private theorem right_lt {es : Edges} (i : Fin es.length) (a : Fin 2) (c : Fin 3) :
    right i a c < 6 * es.length := by unfold right; omega

private theorem hits_imply {es : Edges} (i : Fin es.length) (a : Fin 2) (j : Fin es.length)
    (b : Fin 2) (c : Fin 3) (x : ℕ) : hits (6 * es.length) (imply i a j b c) x ↔
    x = left j b c ∨ x = 6 * es.length + right i a c := by
  have := left_lt j b c
  unfold hits
  split <;> rw [inside_iff] <;> dsimp only [imply] <;> omega

private theorem of_coloring {es : Edges} (hne : 0 < es.length) {g : ℕ → Fin 3}
    (hg : ColProper g es) :
    DominatingSet.DominatingSetFeasible
      (network (6 * es.length) (copies (6 * es.length) (requests es))) := by
  let select (s : Slot es) : ℕ :=
    if g (label es s.1 s.2.1) = s.2.2 then left s.1 s.2.1 s.2.2
    else 6 * es.length + right s.1 s.2.1 s.2.2
  let S := Finset.univ.image select
  have hl (i : Fin es.length) (a : Fin 2) : left i a (g (label es i a)) ∈ S :=
    Finset.mem_image.mpr ⟨(i, a, g (label es i a)), Finset.mem_univ _, by simp [select]⟩
  have hr (i : Fin es.length) (c : Fin 3) : ∃ a, 6 * es.length + right i a c ∈ S := by
    have hn : g (label es i 0) ≠ g (label es i 1) := by
      simpa [label, List.getElem?_eq_getElem i.isLt] using hg es[i.val] (List.getElem_mem i.isLt)
    obtain ⟨a, ha⟩ : ∃ a, g (label es i a) ≠ c := by
      by_contra! h
      exact hn ((h 0).trans (h 1).symm)
    exact ⟨a, Finset.mem_image.mpr ⟨(i, a, c), Finset.mem_univ _, by simp [select, ha]⟩⟩
  let z : Fin es.length := ⟨0, hne⟩
  refine sufficient S (Finset.card_image_le.trans (by rw [Finset.card_univ, slot_card])) ?_
    ⟨_, hl z 0, left_lt _ _ _⟩ ?_ ?_
  · intro x hx
    obtain ⟨⟨i, a, c⟩, _, rfl⟩ := Finset.mem_image.mp hx
    have := left_lt i a c
    have := right_lt i a c
    unfold select
    split <;> dsimp only <;> omega
  · obtain ⟨a, ha⟩ := hr z 0
    exact ⟨_, ha, Nat.le_add_right _ _⟩
  intro d hd
  obtain ⟨i, (⟨a, rfl⟩ | ⟨c, rfl⟩ | ⟨j, a, b, he, c, rfl⟩)⟩ := mem_requests.mp hd
  · refine ⟨_, hl i a, ?_⟩
    rw [hits, ite_eq_left (left_lt i a _)]
    simp [pick, inside, left]
  · obtain ⟨a, ha⟩ := hr i c
    refine ⟨_, ha, ?_⟩
    rw [hits, ite_eq_right (by omega)]
    simp [inside, forbid, right]
    omega
  · by_cases he' : g (label es i a) = c
    · refine ⟨_, hl j b, ?_⟩
      exact (hits_imply i a j b c _).mpr (Or.inl (by rw [← he, he']))
    · refine ⟨select (i, a, c), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      exact (hits_imply i a j b c _).mpr (Or.inr (by simp [select, he']))

private theorem exclusive {es : Edges} {S : Finset ℕ} (hc : S.card ≤ 6 * es.length)
    (pairs : ∀ (i : Fin es.length) a c,
      left i a c ∈ S ∨ 6 * es.length + right i a c ∈ S)
    (i : Fin es.length) (a : Fin 2) (c : Fin 3) (hl : left i a c ∈ S) :
    6 * es.length + right i a c ∉ S := by
  let L (s : Slot es) := left s.1 s.2.1 s.2.2
  let R (s : Slot es) := 6 * es.length + right s.1 s.2.1 s.2.2
  have unique (s t : Slot es) (x : ℕ) (hs : x = L s ∨ x = R s) (ht : x = L t ∨ x = R t) :
      s = t := by
    obtain ⟨j, b, d⟩ := s
    obtain ⟨l, e, f⟩ := t
    simp only [L, R, left, right] at hs ht
    have hj : j.val = l.val := by omega
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega
  let pickOne (s : Slot es) := if L s ∈ S then L s else R s
  have choice (s : Slot es) : pickOne s = L s ∨ pickOne s = R s := by
    unfold pickOne
    split <;> simp
  have mem : ∀ s, pickOne s ∈ S := by
    intro s
    unfold pickOne
    split
    · assumption
    · exact (pairs s.1 s.2.1 s.2.2).resolve_left (by assumption)
  have inj : Function.Injective pickOne := by
    intro s t he
    exact unique s t _ (choice s) (he.symm ▸ choice t)
  have surj := Finset.surjOn_of_injOn_of_card_le pickOne (s := Finset.univ) (t := S)
    (fun s _ => mem s) inj.injOn (by rw [Finset.card_univ, slot_card]; exact hc)
  intro hr
  obtain ⟨s, _, hs⟩ := surj hr
  have he := unique s (i, a, c) _ (choice s) (Or.inr hs)
  subst s
  simp [pickOne, L, R, hl] at hs
  have := left_lt i a c
  omega

private theorem coloring_of_hits {es : Edges} {S : Finset ℕ} (hc : S.card ≤ 6 * es.length)
    (hh : ∀ d ∈ requests es, ∃ x ∈ S, x < 2 * (6 * es.length) ∧ hits (6 * es.length) d x) :
    ∃ g, ColProper g es := by
  have impl (i : Fin es.length) (a : Fin 2) (j : Fin es.length) (b : Fin 2)
      (h : label es i a = label es j b) (c : Fin 3) :
      left j b c ∈ S ∨ 6 * es.length + right i a c ∈ S := by
    obtain ⟨x, hx, _, he⟩ := hh (imply i a j b c)
      (mem_requests.mpr ⟨i, Or.inr (Or.inr ⟨j, a, b, h, c, rfl⟩)⟩)
    rcases (hits_imply i a j b c x).mp he with rfl | rfl <;> simp [hx]
  have ex := exclusive hc (fun i a c => impl i a i a rfl c)
  have chooseColor (v : ℕ) : ∃ c, ∀ (i : Fin es.length) a, label es i a = v → left i a c ∈ S := by
    by_cases h : ∃ i : Fin es.length, ∃ a, label es i a = v
    · obtain ⟨i, a, rfl⟩ := h
      obtain ⟨x, hx, _, he⟩ := hh (pick i a) (mem_requests.mpr ⟨i, Or.inl ⟨a, rfl⟩⟩)
      obtain ⟨c, rfl⟩ : ∃ c : Fin 3, left i a c = x := by
        unfold hits at he
        split at he <;> rw [inside_iff] at he <;> dsimp only [pick] at he
        · exact ⟨⟨x - (6 * i.val + 3 * a.val), by omega⟩, by dsimp [left]; omega⟩
        · omega
      exact ⟨c, fun j b he => (impl i a j b he.symm c).resolve_right (ex i a c hx)⟩
    · exact ⟨0, fun i a he => (h ⟨i, a, he⟩).elim⟩
  choose g hg using chooseColor
  refine ⟨g, ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  let t : Fin es.length := ⟨i, hi⟩
  intro h
  let c := g es[i].1
  have h0 : left t 0 c ∈ S := hg _ t 0 (by simp [label, t, hi])
  have h1 : left t 1 c ∈ S := by
    unfold c; rw [h]; exact hg _ t 1 (by simp [label, t, hi])
  obtain ⟨x, hx, _, he⟩ := hh (forbid i c) (mem_requests.mpr ⟨t, Or.inr (Or.inl ⟨c, rfl⟩)⟩)
  have hm : x = 6 * es.length + right t 0 c ∨ x = 6 * es.length + right t 1 c := by
    unfold hits at he
    split at he <;> rw [inside_iff] at he <;> dsimp only [forbid] at he
    · omega
    · simp [right, t]; omega
  rcases hm with rfl | rfl
  · exact ex t 0 c h0 hx
  · exact ex t 1 c h1 hx

/-! ### Polynomial-time tabulation

Generate a list of blocks in descending index order, prepending each block to the output.
`IsPolyTime.iterate` needs a uniform one-step growth bound, even on malformed states. We pay
for each prepended bit by dropping a bit of padding, and check the balance before each step.
The length bound on the block writer tells us how much padding to supply.
-/

private def peel (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDrop {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (g x).drop (f x).length) := by
  have hp : IsPolyTime peel := polyIte (polyFirstFrame.comp polyIsEmpty)
    (polyDecode polyEncode) (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have it := hp.iterate 3 fun s => by
    have := length_frames s
    simp only [length_bitEncode_bits, peel]
    split <;> simp [length_delimit]
    omega
  have run (a b : Bits) (t : ℕ) (h : a.length ≤ t) :
      afterFrame (peel^[t] (delimit a ++ b)) = b.drop a.length := by
    induction a generalizing t b with
    | nil =>
      rw [Function.iterate_fixed (show peel (delimit [] ++ b) = _ by simp [peel])]
      simp
    | cons a as ih =>
      cases t with
      | zero => simp at h
      | succ t =>
        rw [Function.iterate_succ_apply, show peel (delimit (a :: as) ++ b) =
            delimit as ++ b.tail by simp [peel], ih b.tail t (by simpa using h)]
        simp [List.drop_tail]
  convert ((polyPack hf hg).comp it).comp polyAfterFrame using 2 with x
  exact (run (f x) (g x) _ (by simp [length_bitEncode_bits, length_delimit]; omega)).symm

private def emit (f : Bits → Bits) (s : Bits) : Bits :=
  let i := firstFrame s
  let x := firstFrame (afterFrame s)
  let r := afterFrame (afterFrame s)
  let pad := firstFrame r
  let w := f (delimit i.tail ++ x)
  if i.isEmpty then s else if w.length ≤ pad.length then
    delimit i.tail ++ (delimit x ++ (delimit (pad.drop w.length) ++ (w ++ afterFrame r)))
  else s

private theorem emit_poly {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (emit f) := by
  have hi := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hp := hr.comp polyFirstFrame
  have hw := (polyPack hi hx).comp hf
  have hle := (polyPair hp hw).comp polyLengthLe
  have idp : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have h := polyIte (polyFirstFrame.comp polyIsEmpty) idp (polyIte hle
    (polyPack hi (polyPack hx (polyPack (polyDrop hw hp) (polyAppend hw
      (hr.comp polyAfterFrame))))) idp)
  unfold emit
  simpa only [Function.comp_def, decide_eq_true_eq] using h

private theorem emit_bound (f : Bits → Bits) (s : Bits) :
    (bitEncode (emit f s)).length ≤ (bitEncode s).length + 9 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  simp only [length_bitEncode_bits, emit]
  split_ifs <;> simp [length_delimit]
  omega

private theorem emit_run (f : Bits → Bits) (x : Bits) (B : ℕ) (n t : ℕ) (out pad : Bits)
    (ht : n ≤ t) (hp : n * B ≤ pad.length)
    (hb : ∀ i < n, (f (delimit (List.replicate i false) ++ x)).length ≤ B) :
    let start := delimit (List.replicate n false) ++ (delimit x ++ (delimit pad ++ out))
    afterFrame (afterFrame (afterFrame ((emit f)^[t] start))) =
      (List.range n).flatMap (fun i => f (delimit (List.replicate i false) ++ x)) ++ out := by
  induction n generalizing t out pad with
  | zero =>
    let s := delimit [] ++ (delimit x ++ (delimit pad ++ out))
    have h : emit f s = s := by simp [s, emit]
    dsimp only [List.replicate_zero]
    rw [Function.iterate_fixed h]
    simp [s]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      let w := f (delimit (List.replicate n false) ++ x)
      have hw : w.length ≤ B := hb n (by omega)
      rw [Nat.succ_mul] at hp
      have step : emit f (delimit (List.replicate (n + 1) false) ++
          (delimit x ++ (delimit pad ++ out))) = delimit (List.replicate n false) ++
          (delimit x ++ (delimit (pad.drop w.length) ++ (w ++ out))) := by
        have he : (f (delimit (List.replicate n false) ++ x)).length ≤ pad.length := by
          exact hw.trans (by omega)
        simp [emit, List.replicate_succ, he, w]
      dsimp only
      rw [Function.iterate_succ_apply, step, ih t (w ++ out) (pad.drop w.length)
        (by omega) (by rw [List.length_drop]; omega) (fun i hi => hb i (by omega))]
      simp [List.range_succ, List.append_assoc, w]

private theorem tabulate {f n : Bits → Bits} (hf : IsPolyTime f) (hn : IsPolyTime n) :
    IsPolyTime (fun x => (List.range (n x).length).flatMap fun i =>
      f (delimit (List.replicate i false) ++ x)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have idp : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hu := hn.comp (polySize Polynomial.X)
  -- At input length `m` (including the framed counter) there are at most `m` blocks,
  -- each of length at most `q.eval m`. The state ends with the accumulated output.
  have init := polyPack hu (polyPack idp (polyPack
    ((polyPack hu idp).comp (polySize (Polynomial.X * q))) (polyConst [])))
  have hit := (emit_poly hf).iterate 9 (emit_bound f)
  have h := (init.comp hit).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  convert h using 2 with x
  simp only [Function.comp_apply, Polynomial.eval_X, Polynomial.eval_mul]
  let n' := (n x).length
  let m := (delimit (List.replicate n' false) ++ x).length
  have hm : n' ≤ m := by simp [m, length_delimit]; omega
  have hb (i : ℕ) (hi : i < n') := (hq (delimit (List.replicate i false) ++ x)).trans
    (TM2Composition.eval_mono q (b := m) (by simp [m, length_delimit]; omega))
  have hp : n' * q.eval m ≤ (List.replicate (m * q.eval m) false).length := by
    rw [List.length_replicate]; exact Nat.mul_le_mul_right _ hm
  symm
  exact (emit_run f x (q.eval m) n' _ [] _
    (by simp [length_bitEncode_bits, length_delimit, n']; omega) hp hb).trans (List.append_nil _)

/-! ### Computing with unary indices and framed lists

`Writes x y` requires a total polynomial-time machine, but specifies its output only on
strings of the form `x a`. Each nested tabulation pushes one unary index onto that input.
-/

private def Writes {α β : Type} [BitstringEncoding β] (x : α → Bits) (y : α → β) : Prop :=
  ∃ f : Bits → β, IsPolyTime f ∧ ∀ a, f (x a) = y a

private abbrev Counts {α : Type} (x : α → Bits) (n : α → ℕ) :=
  Writes x (fun a => List.replicate (n a) false)

private def push {α : Type} (x : α → Bits) (p : α × ℕ) :=
  delimit (List.replicate p.2 false) ++ x p.1

private def tape {β : Type} (f : β → ℕ) (l : List β) : Bits :=
  l.flatMap fun b => delimit (List.replicate (f b) false)

section
variable {α β : Type} {x : α → Bits} {u v : α → Bits} {n m : α → ℕ}

private theorem Writes.constant (b : Bits) : Writes x (fun _ => b) := ⟨_, polyConst b, fun _ => rfl⟩

private theorem Writes.append (hu : Writes x u) (hv : Writes x v) :
    Writes x (fun a => u a ++ v a) := by
  obtain ⟨_, hp, he⟩ := hu
  obtain ⟨_, hq, hd⟩ := hv
  exact ⟨_, polyAppend hp hq, fun a => by rw [he, hd]⟩

private theorem Writes.pack (hu : Writes x u) (hv : Writes x v) :
    Writes x (fun a => delimit (u a) ++ v a) := by
  obtain ⟨_, hp, he⟩ := hu
  obtain ⟨_, hq, hd⟩ := hv
  exact ⟨_, polyPack hp hq, fun a => by rw [he, hd]⟩

private theorem Writes.wrap (hu : Writes x u) : Writes x (fun a => delimit (u a)) := by
  simpa using hu.pack (.constant [])

private theorem Writes.branch {b : α → Bool} (hb : Writes x b) (hu : Writes x u)
    (hv : Writes x v) : Writes x (fun a => if b a then u a else v a) := by
  obtain ⟨_, hp, he⟩ := hu
  obtain ⟨_, hq, hd⟩ := hv
  obtain ⟨_, hg, ht⟩ := hb
  exact ⟨_, polyIte hg hp hq, fun a => by rw [ht, he, hd]⟩

private theorem Writes.cond {b : α → Prop} [DecidablePred b] (hb : Writes x (fun a => decide (b a)))
    (hu : Writes x u) (hv : Writes x v) : Writes x (fun a => if b a then u a else v a) := by
  simpa only [decide_eq_true_eq] using hb.branch hu hv

private theorem Writes.op (op : Bool → Bool → Bool) {b c : α → Bool}
    (hb : Writes x b) (hc : Writes x c) : Writes x (fun a => op (b a) (c a)) := by
  obtain ⟨_, hp, he⟩ := hb
  obtain ⟨_, hq, hd⟩ := hc
  exact ⟨_, IsPolyTime.combine op hp hq, fun a => by rw [he, hd]⟩

private theorem Writes.outer (hu : Writes x u) : Writes (push x) (fun p => u p.1) := by
  obtain ⟨_, hp, he⟩ := hu
  exact ⟨_, polyAfterFrame.comp hp, fun p => by simp [push, he]⟩

private theorem Counts.index : Counts (push x) Prod.snd :=
  ⟨_, polyFirstFrame, fun p => by simp [push]⟩

private theorem Counts.const (k : ℕ) : Counts x (fun _ => k) := Writes.constant _

private theorem Counts.outer (h : Counts x n) : Counts (push x) (fun p => n p.1) :=
  Writes.outer h

private theorem Counts.add (hn : Counts x n) (hm : Counts x m) : Counts x (fun a => n a + m a) := by
  simpa only [Counts, List.replicate_add] using Writes.append hn hm

private theorem Counts.mul (k : ℕ) (hn : Counts x n) : Counts x (fun a => k * n a) := by
  induction k with
  | zero => simpa using (Counts.const (x := x) 0)
  | succ k ih => simpa only [Nat.succ_mul] using ih.add hn

private theorem Counts.sub (hn : Counts x n) (hm : Counts x m) : Counts x (fun a => n a - m a) := by
  obtain ⟨_, hp, he⟩ := hn
  obtain ⟨_, hq, hd⟩ := hm
  exact ⟨_, polyDrop hq hp, fun a => by simp [he, hd]⟩

open Cslib.Complexity.PolynomialEncoding in
/-- A polynomial-time unary count yields its canonical binary encoding in polynomial time.
The host setup is adapted from `CardinalitySubsetSum.polyFramedLength` in
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`, using the raw output mode
of `UnaryNat` instead of producing a frame. -/
private theorem Counts.binary (hn : Counts x n) : Writes x (fun a => bitEncode (n a)) := by
  obtain ⟨_, hp, he⟩ := hn
  have raw : IsPolyTime (fun s : Bits => bitEncode s.length) := by
    refine Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
      (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
      (start := .emit .hv) (done := .done) (Equiv.refl Bool) _
      (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl fun s => ?_
    obtain ⟨v, st, run, out, -⟩ := UnaryNat.run_raw s.length [] false
      (Function.update (fun _ => []) .A (s.map fun _ => EmitSS.U))
      (by simp [TM2Program.cnt]) (by simp) (by simp) (by simp) (by simp)
    refine ⟨v, st, ?_, ?_⟩
    · simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] using run
    · change st .O = List.map id (bitEncode s.length)
      simpa [BinaryNatEncoding.bitEncode_nat] using out
  exact ⟨_, hp.comp raw, fun a => by simp [he]⟩

private theorem Counts.le (hn : Counts x n) (hm : Counts x m) :
    Writes x (fun a => decide (n a ≤ m a)) := by
  obtain ⟨_, hp, he⟩ := hn
  obtain ⟨_, hq, hd⟩ := hm
  exact ⟨_, (polyPair hq hp).comp polyLengthLe, fun a => by simp [he, hd]⟩

private theorem Counts.lt (hn : Counts x n) (hm : Counts x m) :
    Writes x (fun a => decide (n a < m a)) := by
  obtain ⟨_, hp, he⟩ := hn.binary
  obtain ⟨_, hq, hd⟩ := hm.binary
  exact ⟨_, polyNatLt hp hq, fun a => by
    simp only [he, hd, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]⟩

private theorem Counts.eq (hn : Counts x n) (hm : Counts x m) :
    Writes x (fun a => decide (n a = m a)) := by
  obtain ⟨_, hp, he⟩ := hn.binary
  obtain ⟨_, hq, hd⟩ := hm.binary
  exact ⟨_, polyNatEq hp hq, fun a => by
    simp only [he, hd, BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]⟩

private theorem Counts.loop (hn : Counts x n) {body : α → ℕ → Bits}
    (hw : Writes (push x) (fun p => body p.1 p.2)) :
    Writes x (fun a => (List.range (n a)).flatMap (body a)) := by
  obtain ⟨_, hp, he⟩ := hn
  obtain ⟨f, hq, hd⟩ := hw
  refine ⟨_, tabulate hq hp, fun a => ?_⟩
  simp only [he, List.length_replicate]
  exact congrArg (fun g => (List.range (n a)).flatMap g) (funext fun i => hd (a, i))

open Cslib.Complexity.PolynomialEncoding.FrameMap in
private theorem tape_length {l : α → List β} {f : β → ℕ}
    (h : Writes x (fun a => tape f (l a))) : Counts x (fun a => (l a).length) := by
  obtain ⟨_, hp, he⟩ := h
  refine ⟨_, (hp.comp (show IsPolyTime frameMarks from polyScan _ _ _)).comp
    (polySize Polynomial.X), fun a => ?_⟩
  let bs := (l a).map fun b => List.replicate (f b) false
  have ht : tape f (l a) = (bs.map delimit).flatten := by
    simp [tape, bs, List.flatMap_def, Function.comp_def]
  simp only [Function.comp_apply, he, ht, frameMarks_frames, Polynomial.eval_X,
    List.length_replicate, bs, List.length_map]

private theorem tape_get {l : α → List β} {f : β → ℕ} (d : β) (hd : f d = 0)
    (h : Writes x (fun a => tape f (l a))) (hn : Counts x n) :
    Counts x (fun a => f ((l a).getD (n a) d)) := by
  obtain ⟨_, hp, he⟩ := h
  obtain ⟨_, hq, hj⟩ := hn.binary
  refine ⟨_, polyFrameAt hq hp, fun a => ?_⟩
  let bs := (l a).map fun b => List.replicate (f b) false
  have ht : tape f (l a) = (bs.map delimit).flatten := by
    simp [tape, bs, List.flatMap_def, Function.comp_def]
  simp only [hj, he, frameAt, ht, undelimitBlocks_flatten_delimit,
    BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
  simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (l a)[n a]? <;> simp [hd]

end

/-! ### Reading the source edge list

Ignore the unary vertex count. To form one endpoint column, skip the other endpoint of each
edge and emit the selected endpoint in a self-delimited unary frame.
-/

private def readEnd (side : Bool) (q : Option Bool) (b : Bool) : Option Bool × Bits :=
  match q with
  | none => (if b then none else some false, [])
  | some a => (some (if b then a else !a),
      if a = side then (if b then [true, false] else [false]) else [])

private theorem read_run (side a : Bool) (n : ℕ) (s : Bits) :
    scan (readEnd side) (fun _ => []) (some a) (List.replicate n true ++ false :: s) =
      (if a = side then delimit (List.replicate n false) else []) ++
        scan (readEnd side) (fun _ => []) (some (!a)) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : a = side
    · subst a
      simp [List.replicate_succ, scan, readEnd, ih, delimit]
    · simp [List.replicate_succ, scan, readEnd, ih, h]

private theorem read_edges (side : Bool) (es : Edges) :
    scan (readEnd side) (fun _ => []) (some false) (edgeBits es) =
      tape (if side then Prod.snd else Prod.fst) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) := by simp [edgeBits, List.append_assoc]
    rw [h, read_run, read_run]
    cases side <;> simp [ih, tape] at *

private def input (p : ℕ × Edges) := encodeE p.1 p.2

private theorem end_tape (side : Bool) : Writes input (fun p =>
    tape (if side then Prod.snd else Prod.fst) p.2) := by
  refine ⟨_, polyScan (readEnd side) (fun _ => []) none, ?_⟩
  rintro ⟨n, es⟩
  simp only [input, encodeE_eq]
  induction n with
  | zero => exact read_edges side es
  | succ n ih => simpa [List.replicate_succ, scan, readEnd] using ih

private theorem count_edges : Counts input (fun p => p.2.length) := tape_length (end_tape false)

private theorem count_label {α : Type} {x : α → Bits} {es : α → Edges} {i : α → ℕ}
    (h : ∀ side : Bool, Writes x (fun p => tape (if side then Prod.snd else Prod.fst) (es p)))
    (hi : Counts x i) (a : Fin 2) : Counts x (fun p => label (es p) (i p) a) := by
  by_cases ha : a = 0
  · simp only [label, ha, ↓reduceIte]
    exact tape_get (0, 0) rfl (h false) hi
  · simp only [label, ha, ↓reduceIte]
    exact tape_get (0, 0) rfl (h true) hi

private theorem Writes.fixed {α β : Type} {x : α → Bits} (l : List β) {body : α → β → Bits}
    (h : ∀ b, Writes x (fun a => body a b)) : Writes x (fun a => l.flatMap (body a)) := by
  induction l with
  | nil => exact Writes.constant []
  | cons b l ih => exact (h b).append ih

private def coord (side upper : Bool) (d : Request) : ℕ :=
  let p := if side then d.2 else d.1
  if upper then p.2 else p.1

private theorem write_requests (side upper : Bool) :
    Writes input (fun p => tape (coord side upper) (requests p.2)) := by
  simp only [requests, tape, List.flatMap_assoc, List.flatMap_append, List.flatMap_map]
  apply count_edges.loop
  refine Writes.append (Writes.append ?_ ?_) ?_
  · apply Writes.fixed
    intro a
    apply Writes.wrap
    cases side <;> cases upper
    · exact (Counts.index.mul 6).add (.const (3 * a.val))
    · exact ((Counts.index.mul 6).add (.const (3 * a.val))).add (.const 3)
    · exact Counts.const 0
    · exact Counts.const 0
  · apply Writes.fixed
    intro c
    apply Writes.wrap
    cases side <;> cases upper
    · exact Counts.const 0
    · exact Counts.const 0
    · exact (Counts.index.mul 6).add (.const (2 * c.val))
    · exact ((Counts.index.mul 6).add (.const (2 * c.val))).add (.const 2)
  · apply count_edges.outer.loop
    apply Writes.fixed
    intro a
    apply Writes.fixed
    intro b
    have hx (s : Bool) := ((end_tape s).outer).outer
    have hi := count_label (es := fun p : ((ℕ × Edges) × ℕ) × ℕ => p.1.1.2) hx Counts.index.outer a
    have hj := count_label (es := fun p : ((ℕ × Edges) × ℕ) × ℕ => p.1.1.2) hx Counts.index b
    simp only [apply_ite (List.flatMap _), List.flatMap_nil, List.flatMap_map]
    apply Writes.cond (hi.eq hj)
    · apply Writes.fixed
      intro c
      apply Writes.wrap
      have hl := ((Counts.index (x := push input)).mul 6).add (.const (3 * b.val))
      have hr := ((Counts.index (x := input)).outer.mul 6).add (.const (2 * c.val))
      cases side <;> cases upper
      · exact hl.add (.const c.val)
      · exact (hl.add (.const c.val)).add (.const 1)
      · exact hr.add (.const a.val)
      · exact (hr.add (.const a.val)).add (.const 1)
    · exact Writes.constant []

/-! ### Writing the target instance -/

private theorem write_copies (side upper : Bool) : Writes input (fun p =>
    tape (coord side upper) (copies (6 * p.2.length) (requests p.2))) := by
  -- Repeat each framed interval endpoint, rather than the whole tape.
  have hw := write_requests side upper
  let ds (p : ℕ × Edges) := requests p.2
  let f := coord side upper
  have he (p : ℕ × Edges) : tape f (copies (6 * p.2.length) (ds p)) =
      (List.range (ds p).length).flatMap (fun i => (List.range (6 * p.2.length + 1)).flatMap
        fun _ => delimit (List.replicate (f ((ds p).getD i default)) false)) := by
    simp only [copies, tape, List.flatMap_assoc, List.flatMap_map]
    have hr : (List.range (ds p).length).map (fun i => (ds p).getD i default) = ds p := by
      apply List.ext_getElem (by simp)
      intro i _ hi
      simp [hi]
    conv => lhs; arg 2; rw [← hr]
    rw [List.flatMap_map]
  change Writes input (fun p => tape f (copies (6 * p.2.length) (ds p)))
  simp_rw [he]
  apply (tape_length hw).loop
  apply ((count_edges.mul 6).add (.const 1)).outer.loop
  apply Writes.wrap
  exact (tape_get (default : Request) (f := coord side upper)
    (by cases side <;> cases upper <;> rfl) hw.outer Counts.index).outer

private theorem Writes.condBool {α : Type} {x : α → Bits} {b : α → Prop} [DecidablePred b]
    {u v : α → Bool} (hb : Writes x (fun a => decide (b a))) (hu : Writes x u) (hv : Writes x v) :
    Writes x (fun a => if b a then u a else v a) := by
  obtain ⟨_, hp, he⟩ := hu
  obtain ⟨_, hq, hd⟩ := hv
  obtain ⟨_, hg, ht⟩ := hb
  exact ⟨_, polyIteB hg hp hq, fun a => by simp only [ht, he, hd, decide_eq_true_eq]⟩

private theorem write_link {α : Type} {x : α → Bits} {k i j : α → ℕ} {ds : α → List Request}
    (hk : Counts x k) (hi : Counts x i) (hj : Counts x j)
    (ht : ∀ s t, Writes x (fun a => tape (coord s t) (ds a))) :
    Writes x (fun a => link (k a) (ds a) (i a) (j a)) := by
  have hd (s t : Bool) := tape_get (default : Request) (f := coord s t)
    (by cases s <;> cases t <;> rfl) (ht s t) (hj.sub (hk.mul 2))
  apply Writes.condBool (hj.lt (hk.mul 2))
  · exact Writes.op Bool.and (hi.lt hk) (hk.le hj)
  apply Writes.op Bool.and (hi.lt (hk.mul 2))
  apply Writes.condBool (hi.lt hk)
  · exact Writes.op Bool.and ((hd false false).le hi) (hi.lt (hd false true))
  · exact Writes.op Bool.and ((hd true false).le (hi.sub hk)) ((hi.sub hk).lt (hd true true))

private theorem edge_code (k : ℕ) (ds : List Request) :
    let nodes := List.range (2 * k + ds.length)
    bitEncode (network k ds).2.1 = nodes.flatMap fun i => nodes.flatMap fun j =>
      if link k ds i j then delimit (bitEncode ((i, j) : ℕ × ℕ)) else [] := by
  change bitEncode (((List.range (2 * k + ds.length)).product
    (List.range (2 * k + ds.length))).filter (fun e => link k ds e.1 e.2)) = _
  simp only [bitEncode_eq_flatMap, List.product, List.map_eq_flatMap, List.filter_flatMap,
    List.flatMap_assoc, List.filter_singleton, Bool.cond_eq_ite, apply_ite (List.flatMap _),
    List.flatMap_singleton, List.flatMap_nil]

private def target (es : Edges) := network (6 * es.length) (copies (6 * es.length) (requests es))

private theorem write_network {α : Type} {x : α → Bits} {k : α → ℕ} {ds : α → List Request}
    (hk : Counts x k) (ht : ∀ s t, Writes x (fun a => tape (coord s t) (ds a))) :
    Writes x (fun a => bitEncode (network (k a) (ds a))) := by
  have code (r : ℕ) (l : List Request) : bitEncode (network r l) =
      delimit (bitEncode (2 * r + l.length)) ++
        (delimit (bitEncode (network r l).2.1) ++ bitEncode r) := rfl
  simp only [code, edge_code]
  have hn := (hk.mul 2).add (tape_length (ht false false))
  apply Writes.pack hn.binary
  refine Writes.pack ?_ hk.binary
  apply hn.loop
  apply hn.outer.loop
  have hi := (Counts.index (x := x)).outer
  have hj := Counts.index (x := push x)
  have hl := write_link (ds := fun p : (α × ℕ) × ℕ => ds p.1.1)
    hk.outer.outer hi hj (fun s t => (ht s t).outer.outer)
  exact hl.branch (hi.binary.pack hj.binary).wrap (.constant [])

private theorem write_target : Writes input (fun p => bitEncode (target p.2)) := by
  unfold target
  exact write_network (x := input) (k := fun p => 6 * p.2.length)
    (ds := fun p => copies (6 * p.2.length) (requests p.2)) (count_edges.mul 6) write_copies

private theorem correct (n : ℕ) (es : Edges) (hne : 0 < es.length)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = dominatingSetCoTrapezoidGraphsDec (bitEncode (target es)) := by
  have hw : WellFormed (target es) := by
    refine ⟨simple _ _, representation _ _, ?_, ?_⟩ <;> simp [target, network] <;> omega
  have he : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right he, colorable_iff_exists_colProper hb]
  simp only [dominatingSetCoTrapezoidGraphsDec, bitDecode_bitEncode, decide_eq_true_eq, hw,
    true_and]
  constructor
  · rintro ⟨_, hg⟩
    exact of_coloring hne hg
  · intro h
    obtain ⟨_, hc, hh⟩ := necessary h
    exact coloring_of_hits hc hh

/-- **SAT reduces to DOMINATING SET for co-trapezoid graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Keil and Belleville (2004); Garey and Johnson (1979),
[GT2]. -/
public theorem satDec_polyManyOneRed_dominatingSetCoTrapezoidGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetCoTrapezoidGraphsDec := by
  obtain ⟨f, hf, he⟩ := write_target
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  refine (satDec_eq_col3Dec_reduceCol x).trans ?_
  have aux (n : ℕ) (es : Edges) (hne : (0, 1) ∈ es)
      (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
      col3Dec (encodeE n es) = dominatingSetCoTrapezoidGraphsDec (f (encodeE n es)) := by
    rw [show f (encodeE n es) = bitEncode (target es) from he (n, es)]
    exact correct n es (List.length_pos_of_mem hne) hb
  simp only [Function.comp_apply, reduceCol]
  split
  · rename_i φ _
    have h := colGood_colSt φ
    exact aux _ _ (List.mem_reverse.mpr h.palette.1)
      (fun e he => h.em_lt e (List.mem_reverse.mp he))
  · unfold noCol
    apply aux <;> decide

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCoTrapezoidGraphs
