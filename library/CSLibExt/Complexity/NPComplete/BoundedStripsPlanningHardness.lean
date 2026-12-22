/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# From 3SAT to bounded STRIPS planning

Use 3SAT membership in NP and Cook–Levin to reach SAT, then the reduction in
`CSLibExt.Complexity.NPComplete.GraphColoring.Hardness` to get a well-formed graph with
three colors, even on no-instances. The composition through SAT follows the approach of
`CSLibExt.Complexity.NPComplete.ListColoringHardness`.

An operator colors one vertex, provided none of its neighbors has that color. It adds
both the color and a marker that the vertex has been colored. Nothing is deleted. A vertex
may acquire several colors, but adjacent vertices have disjoint palettes, so any choice
of a color at each marked vertex works. Only endpoints need markers; one step per endpoint
occurrence suffices, without enumerating the possibly large set of isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding

private abbrev Edges := List (ℕ × ℕ)

private def arcs (es : Edges) : Edges := es ++ es.map Prod.swap

private def mark (v : ℕ) : ℕ := 4 * v

private def color (v k : ℕ) : ℕ := mark v + k + 1

private def blockers (es : Edges) (v k : ℕ) : List ℕ :=
  (arcs es).flatMap fun e => if decide (e.1 = v) then [color e.2 k] else []

private def paint (es : Edges) (v k : ℕ) : Operator :=
  ([], blockers es v k, [mark v, color v k], [])

private def moves (es : Edges) : List Operator :=
  (arcs es).flatMap fun e => (List.range 3).map (paint es e.1)

private def fromGraph (g : GraphColoring.GraphColoringInstance) : BoundedStripsPlanningInstance :=
  let es := g.2.1
  (4 * g.1, moves es, [], ((arcs es).map (fun e => mark e.1), []), (arcs es).map fun _ => true)

variable {es : Edges} {n v w k p : ℕ}

private theorem mem_arcs : (v, w) ∈ arcs es ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  simp [arcs]

private theorem mem_blockers : p ∈ blockers es v k ↔ ∃ w, (v, w) ∈ arcs es ∧ p = color w k := by
  simp [blockers, List.mem_ite_nil_right, Prod.exists, and_left_comm]

private theorem wellFormed_fromGraph (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    WellFormed (fromGraph (n, es, 3)) := by
  have bound (e : ℕ × ℕ) (he : e ∈ arcs es) : e.1 < n ∧ e.2 < n := by
    rcases mem_arcs.mp he with h | h
    · exact hb _ h
    · exact (hb _ h).symm
  refine ⟨?_, by simp [fromGraph], ?_, by simp [fromGraph]⟩
  · intro o ho
    obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp (show o ∈ moves es from ho)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    have h := (bound e he).1
    have hk' := List.mem_range.mp hk
    have hblock : ∀ p ∈ blockers es e.1 k, p < 4 * n := by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := mem_blockers.mp hp
      have hw' : w < n := (bound _ hw).2
      unfold color mark
      omega
    have hm : mark e.1 < 4 * n := by unfold mark; omega
    have hc : color e.1 k < 4 * n := by unfold color mark; omega
    simpa [fromGraph, paint, SatisfiableConj, hm, hc] using hblock
  · refine ⟨?_, by simp [fromGraph], by simp [fromGraph]⟩
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact Nat.mul_lt_mul_of_pos_left (bound e he).1 (by decide : 0 < 4)

private theorem result_paint (S : Finset ℕ) (es : Edges) (v k : ℕ) :
    result S (paint es v k) = if Disjoint (blockers es v k).toFinset S then
      insert (mark v) (insert (color v k) S) else S := by
  simp [result, paint]

private theorem mem_color_insert {S : Finset ℕ} (hk : k < 3) (j : Fin 3) :
    color w j ∈ insert (mark v) (insert (color v k) S) ↔
      (w = v ∧ j.val = k) ∨ color w j ∈ S := by
  have hm : color w j ≠ mark v := by unfold color mark; omega
  have he : color w j = color v k ↔ w = v ∧ j.val = k := by unfold color mark; omega
  simp only [Finset.mem_insert, hm, he, false_or]

/-! ### Soundness: every reachable state has compatible palettes. -/

private def Compatible (es : Edges) (S : Finset ℕ) : Prop :=
  (∀ u, mark u ∈ S → ∃ j : Fin 3, color u j ∈ S) ∧
    ∀ e ∈ es, ∀ j : Fin 3, color e.1 j ∈ S → color e.2 j ∉ S

private theorem compatible_step (hne : ∀ e ∈ es, e.1 ≠ e.2) {S : Finset ℕ}
    (hs : Compatible es S) {o : Operator} (ho : o ∈ moves es) : Compatible es (result S o) := by
  obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp ho
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  have hk' := List.mem_range.mp hk
  rw [result_paint]
  split
  · rename_i hd
    have absent (u : ℕ) (hu : (a.1, u) ∈ arcs es) : color u k ∉ S :=
      Finset.disjoint_left.mp hd (List.mem_toFinset.mpr (mem_blockers.mpr ⟨u, hu, rfl⟩))
    constructor
    · intro u hu
      simp only [Finset.mem_insert] at hu
      rcases hu with he | he | hu
      · have : u = a.1 := by unfold mark at he; omega
        exact ⟨⟨k, hk'⟩, (mem_color_insert hk' _).mpr (.inl ⟨this, rfl⟩)⟩
      · unfold color mark at he
        omega
      · obtain ⟨j, hj⟩ := hs.1 u hu
        exact ⟨j, (mem_color_insert hk' j).mpr (.inr hj)⟩
    · intro e he j h₁ h₂
      rw [mem_color_insert hk' j] at h₁ h₂
      rcases h₁ with ⟨hu, hj⟩ | h₁ <;> rcases h₂ with ⟨hv, hj'⟩ | h₂
      · exact hne e he (hu.trans hv.symm)
      · rw [hj] at h₂
        exact absent e.2 (hu ▸ mem_arcs.mpr (.inl he)) h₂
      · rw [hj'] at h₁
        exact absent e.1 (hv ▸ mem_arcs.mpr (.inr he)) h₁
      · exact hs.2 e he j h₁ h₂
  · exact hs

private theorem coloring_of_plan (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (hf : BoundedStripsPlanningFeasible (fromGraph (n, es, 3))) : ∃ c, ColProper c es := by
  obtain ⟨plan, _, goal⟩ := hf
  let ops := plan.map fun i => (moves es)[i]
  let S := resultSeq ∅ ops
  have hs : Compatible es S := by
    refine List.foldlRecOn (motive := Compatible es) ops result (by simp [Compatible]) ?_
    intro s h o ho
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ho
    exact compatible_step hne h (List.getElem_mem i.isLt)
  have pick (u : ℕ) : ∃ j : Fin 3, mark u ∈ S → color u j ∈ S := by
    by_cases hu : mark u ∈ S
    · obtain ⟨j, hj⟩ := hs.1 u hu
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose c hc using pick
  have painted (u w : ℕ) (h : (u, w) ∈ arcs es) : color u (c u) ∈ S := by
    apply hc u
    exact goal.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, w), h, rfl⟩))
  refine ⟨c, fun e he h => ?_⟩
  have hu := painted _ _ (mem_arcs.mpr (.inl he))
  rw [h] at hu
  exact hs.2 e he _ hu (painted _ _ (mem_arcs.mpr (.inr he)))

/-! ### Completeness: follow a fixed proper coloring. -/

private theorem plan_of_coloring {c : ℕ → Fin 3} (hc : ColProper c es) (n : ℕ) :
    BoundedStripsPlanningFeasible (fromGraph (n, es, 3)) := by
  let agrees (S : Finset ℕ) := ∀ u, ∀ j : Fin 3, color u j ∈ S → j = c u
  have build (xs : Edges) (hx : xs ⊆ arcs es) (S : Finset ℕ) (hs : agrees S) :
      ∃ plan : List (Fin (moves es).length), plan.length = xs.length ∧
        S ∪ (xs.map fun e => mark e.1).toFinset ⊆
          resultSeq S (plan.map fun i => (moves es)[i]) := by
    induction xs generalizing S with
    | nil => exact ⟨[], rfl, by simp [resultSeq]⟩
    | cons e xs ih =>
      have hm : paint es e.1 (c e.1) ∈ moves es := List.mem_flatMap.mpr
        ⟨e, hx List.mem_cons_self, List.mem_map.mpr ⟨_, List.mem_range.mpr (c e.1).isLt, rfl⟩⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
      have hd : Disjoint (blockers es e.1 (c e.1)).toFinset S := by
        refine Finset.disjoint_left.mpr ?_
        intro p hp hpS
        obtain ⟨w, hw, rfl⟩ := mem_blockers.mp (List.mem_toFinset.mp hp)
        have heq := hs w (c e.1) hpS
        rcases mem_arcs.mp hw with h | h
        · exact hc _ h heq
        · exact hc _ h heq.symm
      let T := insert (mark e.1) (insert (color e.1 (c e.1)) S)
      have ht : agrees T := by
        intro u j hj
        rcases (mem_color_insert (c e.1).isLt j).mp hj with ⟨rfl, h⟩ | h
        · exact Fin.ext h
        · exact hs u j h
      obtain ⟨plan, hlen, hgoal⟩ := ih (fun _ h => hx (List.mem_cons_of_mem _ h)) T ht
      refine ⟨i :: plan, by simp [hlen], ?_⟩
      change _ ⊆ resultSeq (result S ((moves es).get i)) _
      rw [hi, result_paint, ite_eq_left hd]
      apply Finset.Subset.trans _ hgoal
      intro p hp
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert, T] at hp ⊢
      tauto
  obtain ⟨plan, hlen, hgoal⟩ := build (arcs es) (.refl _) ∅ (by simp [agrees])
  refine ⟨plan, by simp [fromGraph, hlen], ?_, by simp [fromGraph]⟩
  exact fun _ h => hgoal (Finset.mem_union_right _ h)

/-! ### Polynomial time on canonical encodings -/

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const singleton cons listMap listFlatMap)

private theorem polyArcs : PolyRaw arcs := by
  have h : PolyRaw (fun es : Edges => es.map Prod.swap) :=
    listMap (f := fun (_ : Edges) => Prod.swap) PolyRaw.id (pair snd_snd snd_fst)
  exact PolyRaw.id.append h

private theorem polyMark : PolyRaw mark := natMul (const 4) PolyRaw.id

private theorem polyColor : PolyRaw (fun q : ℕ × ℕ => color q.1 q.2) :=
  natAdd (natAdd (fst.comp polyMark) snd) (const 1)

private theorem polyPaint : PolyRaw (fun q : Edges × ℕ × ℕ => paint q.1 q.2.1 q.2.2) := by
  have hb : PolyRaw (fun q : Edges × ℕ × ℕ => blockers q.1 q.2.1 q.2.2) := by
    refine listFlatMap (f := fun (q : Edges × ℕ × ℕ) (e : ℕ × ℕ) =>
      if decide (e.1 = q.2.1) then [color e.2 q.2.2] else []) (fst.comp polyArcs) ?_
    exact PolyRaw.ite ((pair snd_fst (fst.comp snd_fst)).comp PolyRaw.natEq)
      (singleton ((pair snd_snd (fst.comp snd_snd)).comp polyColor)) PolyRaw.nil
  exact pair PolyRaw.nil (pair hb (pair (cons (snd_fst.comp polyMark)
    (singleton (snd.comp polyColor))) PolyRaw.nil))

private theorem polyMoves : PolyRaw moves := by
  have h : PolyRaw (fun q : Edges × ℕ => (List.range 3).map (paint q.1 q.2)) := by
    refine listMap (f := fun (q : Edges × ℕ) => paint q.1 q.2) (const (List.range 3)) ?_
    have hq : PolyRaw (fun p : (Edges × ℕ) × ℕ => (p.1.1, p.1.2, p.2)) :=
      pair (fst.comp fst) (pair (fst.comp snd) snd)
    exact hq.comp polyPaint
  exact listFlatMap (f := fun es (e : ℕ × ℕ) => (List.range 3).map (paint es e.1)) polyArcs
    ((pair fst snd_fst).comp h)

private theorem polyFromGraph : PolyRaw fromGraph := by
  have ha : PolyRaw (fun g : GraphColoring.GraphColoringInstance => arcs g.2.1) :=
    snd_fst.comp polyArcs
  have goals := listMap (f := fun _ (e : ℕ × ℕ) => mark e.1) ha (snd_fst.comp polyMark)
  have bound := listMap (f := fun _ _ => true) ha (const true)
  exact pair (fst.comp polyMark) (pair (snd_fst.comp polyMoves)
    (pair PolyRaw.nil (pair (pair goals PolyRaw.nil) bound)))

open GraphColoring (GraphColoringInstance graphColoringDec)
open GraphColoring.Hardness GraphColoring.Transducer

private theorem fromGraph_correct (hw : GraphColoring.WellFormed (n, es, 3)) :
    boundedStripsPlanningDec (bitEncode (fromGraph (n, es, 3))) =
      graphColoringDec (bitEncode ((n, es, 3) : GraphColoringInstance)) := by
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have wf := wellFormed_fromGraph (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff]
  simp only [boundedStripsPlanningDec, GraphColoring.graphColoringDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, wf, true_and]
  change _ ↔ (edgeGraph n es).Colorable 3
  rw [colorable_iff_exists_colProper hb]
  exact ⟨coloring_of_plan (fun e he => (hb e he).2.2), fun ⟨_, hc⟩ => plan_of_coloring hc n⟩

/-- **3SAT reduces to BOUNDED STRIPS PLANNING with the plan length in unary.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bylander (1994), Section 2.1 and Theorem 4.2; Speck,
Hecher, Gnad, Fichte, and Corrêa (2025), Section 2. -/
public theorem sat3Dec_polyManyOneRed_boundedStripsPlanning :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec boundedStripsPlanningDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.satDec_npHard sat3Dec sat3Dec_npComplete.1)
  obtain ⟨F, hF, henc⟩ := polyFromGraph
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    henc, ← graphColoringDec_target hb]
  exact (fromGraph_correct hw).symm

end MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning
