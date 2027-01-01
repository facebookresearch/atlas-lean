/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FeedbackArcSetHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Combinatorics.Digraph.FiniteDAG
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.List.Sigma
import Mathlib.Data.List.Sort
import Mathlib.Order.Fin.Basic

/-!
# SAT reduces to FEEDBACK VERTEX SET on edge digraphs

Compose the reduction to FEEDBACK ARC SET with the line digraph construction. A vertex of the
line digraph is the position of an arc in the input list. Only the explicit list is enumerated,
not the potentially exponentially many vertices specified by the binary vertex count.

The source allows a zero or arbitrarily large budget. Cap it at the arc count, add a disjoint
two-cycle and raise the budget by one. This forces exactly one extra deletion in an optimum.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph

open BitstringEncoding ComplexityTheory
open FeedbackArcSet (FeedbackArcSetInstance FeedbackArcSetFeasible feedbackArcSetDec)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Entry := (ℕ × ℕ) × ℕ

/-! ### The line digraph -/

private def pairs (E : Edges) := E.zipIdx ×ˢ E.zipIdx

private def arcs (E : Edges) : Edges :=
  ((pairs E).filter fun p => decide (p.1.1.2 = p.2.1.1)).map fun p => (p.1.2, p.2.2)

private def line (E : Edges) (k : ℕ) : FeedbackVertexSetEdgeDigraphInstance :=
  (E.length, arcs E, k)

private theorem adjacent (E : Edges) (a b : Fin E.length) :
    (a.val, b.val) ∈ arcs E ↔ (E.get a).2 = (E.get b).1 := by
  constructor
  · intro h
    obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, hp, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ : i = a.val ∧ j = b.val := Prod.mk.inj he
    obtain ⟨hm, hc⟩ := List.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := List.mem_product.mp hm
    simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem a.isLt,
      List.getElem?_eq_getElem b.isLt, Option.some.injEq] at hx hy
    simpa only [List.get_eq_getElem, hx, hy] using of_decide_eq_true hc
  · intro h
    refine List.mem_map.mpr ⟨((E.get a, a.val), (E.get b, b.val)),
      List.mem_filter.mpr ⟨List.mem_product.mpr ?_, decide_eq_true h⟩, rfl⟩
    simp [List.mem_zipIdx_iff_getElem?, List.get_eq_getElem]

private theorem line_wellFormed {n k : ℕ} {E : Edges}
    (hw : FeedbackArcSet.WellFormed (n, E, k)) (hk : 0 < k) (hle : k ≤ E.length) :
    WellFormed (line E k) := by
  have hn := List.nodup_zipIdx_map_snd E
  have hd := List.Nodup.of_map _ hn
  refine ⟨⟨((hd.product hd).filter _).map_on ?_, ?_⟩, ?_, hk, hle⟩
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    obtain ⟨ha, hb⟩ := List.mem_product.mp (List.mem_of_mem_filter hp)
    obtain ⟨hc, hd'⟩ := List.mem_product.mp (List.mem_of_mem_filter hq)
    exact Prod.ext (List.inj_on_of_nodup_map hn ha hc (Prod.mk.inj h).1)
      (List.inj_on_of_nodup_map hn hb hd' (Prod.mk.inj h).2)
  · rintro ⟨u, v⟩ h
    obtain ⟨⟨⟨x, i⟩, ⟨y, j⟩⟩, hp, he⟩ := List.mem_map.mp h
    obtain ⟨hi, hj⟩ := List.mem_product.mp (List.mem_of_mem_filter hp)
    obtain ⟨rfl, rfl⟩ : i = u ∧ j = v := Prod.mk.inj he
    have hu : i < E.length := by simpa using (List.mem_zipIdx hi).2.1
    have hv : j < E.length := by simpa using (List.mem_zipIdx hj).2.1
    refine ⟨hu, hv, ?_⟩
    change i ≠ j
    rintro rfl
    exact (hw.2 _ (E.get_mem ⟨i, hu⟩)).2.2 ((adjacent E ⟨i, hu⟩ ⟨i, hu⟩).mp h).symm
  · let tail (a : Fin E.length) : Fin n := ⟨(E.get a).1, (hw.2 _ (E.get_mem a)).1⟩
    let head (a : Fin E.length) : Fin n := ⟨(E.get a).2, (hw.2 _ (E.get_mem a)).2.1⟩
    refine ⟨n, tail, head, fun a b h => hw.1.injective_get ?_, fun a b => ?_⟩
    · exact Prod.ext (congrArg Fin.val (Prod.mk.inj h).1) (congrArg Fin.val (Prod.mk.inj h).2)
    · change (a.val, b.val) ∈ arcs E ↔ head a = tail b
      rw [Fin.ext_iff]
      exact adjacent E a b

/-! ### Ranks and cycle hitting -/

-- Count ties as violations: all surviving arcs must strictly increase the rank.
private def violations (E : Edges) (r : ℕ → ℕ) :=
  E.filter fun e => decide (r e.2 ≤ r e.1)

private theorem hit_of_rank {E : Edges} {k : ℕ} (hd : E.Nodup) (r : ℕ → ℕ)
    (h : (violations E r).length ≤ k) : FeedbackVertexSetEdgeDigraphFeasible (line E k) := by
  classical
  let bad := (violations E r).toFinset
  let S := bad.preimage E.get hd.injective_get.injOn
  simp only [FeedbackVertexSetEdgeDigraphFeasible, line]
  refine ⟨S, ?_, fun m f hf => ?_⟩
  · rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans h)
  · by_contra! hn
    have inc : StrictMono (fun j => r (E.get (f j)).1) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro j
      change r (E.get (f j.castSucc)).1 < r (E.get (f j.succ)).1
      rw [← (adjacent E _ _).mp (hf.2 j)]
      exact lt_of_not_ge fun he => hn j.castSucc (Finset.mem_preimage.mpr (List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨E.get_mem _, decide_eq_true he⟩)))
    have hlt := inc (show (0 : Fin (m + 2)) < Fin.last (m + 1) from Nat.zero_lt_succ m)
    simp only [hf.1, lt_self_iff_false] at hlt

-- Read off the arc indices of a closed walk in the surviving root graph. Repeating the first
-- index at the end closes the corresponding walk in the line digraph.
private theorem acyclic_of_hit {n : ℕ} {E : Edges} (S : Finset (Fin E.length))
    (hit : ∀ (m : ℕ) (f : Fin (m + 2) → Fin E.length),
      SimpleGraph.IsDirectedCycle (fun a b => (a.val, b.val) ∈ arcs E) m f → ∃ j, f j ∈ S) :
    (Digraph.mk fun u v : Fin n => ∃ i ∉ S, E.get i = (u.val, v.val)).IsAcyclic := by
  intro a h
  obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hba
  let p : Fin (l.length + 2) → Fin n := (a :: b :: l).get
  have closed : p (Fin.last (l.length + 1)) = p 0 := by
    rw [← List.getLast_cons_cons (a := a), List.getLast_eq_getElem] at hlast
    exact hlast
  have edge (j : Fin (l.length + 1)) :
      ∃ i ∉ S, E.get i = ((p j.castSucc).val, (p j.succ).val) :=
    (List.IsChain.cons_cons hab hl).getElem j.val (by simp; omega)
  choose i hi he using edge
  let f : Fin (l.length + 2) → Fin E.length := Fin.snoc i (i 0)
  have step (j : Fin (l.length + 1)) : f j.castSucc = i j := Fin.snoc_castSucc _ _ _
  have last : f (Fin.last (l.length + 1)) = i 0 := Fin.snoc_last _ _
  have cycle : SimpleGraph.IsDirectedCycle (fun a b => (a.val, b.val) ∈ arcs E) l.length f := by
    refine ⟨(step 0).trans last.symm, fun j => ?_⟩
    apply (adjacent E _ _).mpr
    rw [step, he]
    induction j using Fin.lastCases with
    | last => rw [Fin.succ_last, last, he, closed]; rfl
    | cast j => rw [← Fin.castSucc_succ, step, he]
  obtain ⟨j, hj⟩ := hit _ f cycle
  induction j using Fin.lastCases with
  | last => exact hi 0 (by simpa [f] using hj)
  | cast j => exact hi j (by simpa [f] using hj)

private theorem rank_of_hit {n k : ℕ} {E : Edges} (hw : FeedbackArcSet.WellFormed (n, E, k))
    (h : FeedbackVertexSetEdgeDigraphFeasible (line E k)) :
    ∃ r : ℕ → ℕ, (violations E r).length ≤ k := by
  obtain ⟨S, hs, hit⟩ := h
  obtain ⟨σ, hσ⟩ := (acyclic_of_hit (n := n) (E := E) S hit).exists_isTopologicalOrder
  let r (a : ℕ) := if ha : a < n then (σ ⟨a, ha⟩).val else 0
  refine ⟨r, ?_⟩
  rw [show (violations E r).length = _ from (List.toFinset_card_of_nodup (hw.1.filter _)).symm]
  refine (Finset.card_le_card (t := S.image E.get) ?_).trans (Finset.card_image_le.trans hs)
  intro e he
  obtain ⟨hm, hv⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
  obtain ⟨hu, hw', -⟩ := hw.2 _ hm
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
  by_contra hn
  have lt := hσ (u := ⟨_, hu⟩) (v := ⟨_, hw'⟩) ⟨i, hn, rfl⟩
  simp only [r, dite_eq_left hu, dite_eq_left hw', decide_eq_true_eq] at hv
  exact (not_le_of_gt lt) hv

/-- Ranking with ties and counting non-increasing arcs is equivalent to ordering the vertices
and counting backward arcs. As in `FeedbackArcSetHardness` and `FeedbackArcSetDegreeThreeMemNP`,
only the proof sorts the vertex range, not the reduction. -/
private theorem feasible_iff_rank {n k : ℕ} {E : Edges} (hw : FeedbackArcSet.WellFormed (n, E, k)) :
    FeedbackArcSetFeasible (n, E, k) ↔ ∃ r : ℕ → ℕ, (violations E r).length ≤ k := by
  constructor
  · rintro ⟨ord, hp, hb⟩
    refine ⟨(ord.idxOf ·), ?_⟩
    unfold violations
    rw [List.filter_congr (q := fun e => decide (ord.idxOf e.2 < ord.idxOf e.1)) ?_]
    · exact hb
    intro e he
    have hm : e.2 ∈ ord := hp.mem_iff.mpr (List.mem_range.mpr (hw.2 e he).2.1)
    have hne := mt (List.idxOf_inj hm).mp (hw.2 e he).2.2.symm
    exact decide_eq_decide.mpr ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
  · rintro ⟨r, hr⟩
    let cmp (a b : ℕ) := decide (r a ≤ r b)
    let ord := (List.range n).mergeSort cmp
    have hp : ord.Perm (List.range n) := List.mergeSort_perm _ _
    have ho : ord.Pairwise (fun a b => cmp a b = true) := List.pairwise_mergeSort
      (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _) _
    have pos (a : ℕ) (ha : a < n) : ord.idxOf a < ord.length :=
      List.idxOf_lt_length_of_mem (hp.mem_iff.mpr (List.mem_range.mpr ha))
    refine ⟨ord, hp, (List.Nodup.subperm (hw.1.filter _) ?_).length_le.trans hr⟩
    intro e he
    obtain ⟨hm, hb⟩ := List.mem_filter.mp he
    obtain ⟨hu, hv, -⟩ := hw.2 e hm
    have h := List.pairwise_iff_getElem.mp ho _ _ (pos _ hv) (pos _ hu) (of_decide_eq_true hb)
    rw [List.getElem_idxOf, List.getElem_idxOf] at h
    exact List.mem_filter.mpr ⟨hm, h⟩

/-! ### A fresh two-cycle makes the budget positive -/

private def pad (n : ℕ) (E : Edges) : Edges := (n, n + 1) :: (n + 1, n) :: E

private def target (i : FeedbackArcSetInstance) : FeedbackVertexSetEdgeDigraphInstance :=
  line (pad i.1 i.2.1) (min i.2.2 i.2.1.length + 1)

private theorem pad_wellFormed {n k : ℕ} {E : Edges} (hw : FeedbackArcSet.WellFormed (n, E, k))
    (b : ℕ) : FeedbackArcSet.WellFormed (n + 2, pad n E, b) := by
  have h₁ : (n, n + 1) ∉ E := fun h => lt_irrefl n (hw.2 _ h).1
  have h₂ : (n + 1, n) ∉ E := fun h => lt_irrefl n (hw.2 _ h).2.1
  constructor
  · simp [pad, h₁, h₂, hw.1]
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    rcases List.mem_cons.mp he with rfl | he
    · simp
    obtain ⟨hu, hv, hne⟩ := hw.2 _ he
    exact ⟨by dsimp; omega, by dsimp; omega, hne⟩

private theorem target_correct {n k : ℕ} {E : Edges} (hw : FeedbackArcSet.WellFormed (n, E, k)) :
    WellFormed (target (n, E, k)) ∧
      (FeedbackVertexSetEdgeDigraphFeasible (target (n, E, k)) ↔
        FeedbackArcSetFeasible (n, E, k)) := by
  have hp := pad_wellFormed hw (min k E.length + 1)
  refine ⟨line_wellFormed hp (Nat.succ_pos _) (by simp only [pad, List.length_cons]; omega), ?_⟩
  rw [feasible_iff_rank hw]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := rank_of_hit hp h
    refine ⟨r, ?_⟩
    simp only [violations, pad, List.filter_cons, decide_eq_true_eq, apply_ite List.length,
      List.length_cons] at hr ⊢
    split_ifs at hr <;> omega
  · rintro ⟨r, hr⟩
    let s (v : ℕ) := if v < n then r v else v
    have hs : violations E s = violations E r := by
      apply List.filter_congr
      intro e he
      simp only [s, (hw.2 e he).1, (hw.2 e he).2.1, ↓reduceIte]
    have hpad : violations (pad n E) s = (n + 1, n) :: violations E s := by
      simp [pad, violations, s]
    apply hit_of_rank hp.1 s
    rw [hpad, hs, List.length_cons]
    exact Nat.succ_le_succ (le_min hr (List.length_filter_le _ _))

/-! ### Checking the source instance -/

-- Checking all pairs of indexed arcs also checks individual arcs, using the diagonal pairs.
private def invalid (n : ℕ) (p : Entry × Entry) : Bool :=
  let ((u, v), i) := p.1
  let ((x, y), j) := p.2
  let simple := decide (u < n) && decide (v < n) && !(decide (u = v))
  let same := decide (u = x) && decide (v = y)
  !(simple && (!same || decide (i = j)))

private def valid (i : FeedbackArcSetInstance) :=
  decide (((pairs i.2.1).filter (invalid i.1)).length = 0)

private theorem valid_iff (i : FeedbackArcSetInstance) :
    valid i = true ↔ FeedbackArcSet.WellFormed i := by
  obtain ⟨n, E, k⟩ := i
  have eq (a b : Entry) : ¬ invalid n (a, b) = true ↔
      a.1.1 < n ∧ a.1.2 < n ∧ a.1.1 ≠ a.1.2 ∧ (a.1 = b.1 → a.2 = b.2) := by
    simp [invalid, Prod.ext_iff, or_iff_not_imp_left, and_assoc]
  rw [valid, decide_eq_true_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h
    have aux (a b : Fin E.length) := (eq (E.get a, a.val) (E.get b, b.val)).mp
      (h _ (List.mem_product.mpr (by simp [List.mem_zipIdx_iff_getElem?])))
    refine ⟨List.nodup_iff_injective_get.mpr (fun a b hab => Fin.ext ((aux a b).2.2.2 hab)), ?_⟩
    intro e he
    obtain ⟨a, rfl⟩ := List.mem_iff_get.mp he
    exact ⟨(aux a a).1, (aux a a).2.1, (aux a a).2.2.1⟩
  · rintro hw ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := List.mem_product.mp h
    obtain ⟨ha', hxa⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ha)
    obtain ⟨hb', hub⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hb)
    obtain ⟨hx, hy, hn⟩ := hw.2 a.1 (List.mem_iff_getElem.mpr ⟨a.2, ha', hxa⟩)
    exact (eq a b).mpr ⟨hx, hy, hn, fun he =>
      hw.1.getElem_inj_iff.mp (hxa.trans (he.trans hub.symm))⟩

/-! ### Polynomial time on the canonical encoding -/

private theorem poly_pairs : PolyRaw pairs := by
  have h : PolyRaw (fun p : Edges × Entry => p.1.zipIdx) := PolyRaw.fst.comp PolyRaw.zipIdx
  exact PolyRaw.listFlatMap (h := fun E : Edges => E.zipIdx)
    (f := fun E a => E.zipIdx.map (Prod.mk a)) PolyRaw.zipIdx
    (h.listMap (f := fun p b => (p.2, b)) ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

-- Both the adjacency test and the input check filter a list of pairs of indexed arcs.
private theorem poly_filter {α : Type} [enc : BitstringEncoding α]
    {l : α → List (Entry × Entry)} {p : α → Entry × Entry → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun x : α × (Entry × Entry) => p x.1 x.2)) :
    PolyRaw (fun a => (l a).filter (p a)) := by
  refine (hl.listFlatMap (f := fun a e => if p a e then [e] else [])
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  rw [← List.filterMap_eq_filter, List.filterMap_eq_flatMap_toList]
  congr 1
  funext e
  cases h : p a e <;> simp [Option.guard, h]

private theorem poly_arcs : PolyRaw arcs := by
  have a : PolyRaw (fun p : Edges × (Entry × Entry) => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have b : PolyRaw (fun p : Edges × (Entry × Entry) => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have h := poly_filter (p := fun _ p => decide (p.1.1.2 = p.2.1.1)) poly_pairs
    ((((a.comp PolyRaw.fst).comp PolyRaw.snd).pair
      ((b.comp PolyRaw.fst).comp PolyRaw.fst)).comp PolyRaw.natEq)
  exact h.listMap (f := fun _ p => (p.1.2, p.2.2))
    ((a.comp PolyRaw.snd).pair (b.comp PolyRaw.snd))

private theorem poly_valid : PolyRaw valid := by
  let X := FeedbackArcSetInstance × (Entry × Entry)
  have a : PolyRaw (fun x : X => x.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have b : PolyRaw (fun x : X => x.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have n : PolyRaw (fun x : X => x.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have u := (a.comp PolyRaw.fst).comp PolyRaw.fst
  have v := (a.comp PolyRaw.fst).comp PolyRaw.snd
  have neg {p : X → Bool} (hp : PolyRaw p) : PolyRaw (fun x => !(p x)) :=
    PolyRaw.boolOp (fun c _ => !c) hp (PolyRaw.const false)
  have bounds := PolyRaw.boolOp Bool.and ((u.pair n).comp PolyRaw.natLt)
    ((v.pair n).comp PolyRaw.natLt)
  have simple := PolyRaw.boolOp Bool.and bounds (neg ((u.pair v).comp PolyRaw.natEq))
  have same := PolyRaw.boolOp Bool.and
    ((u.pair ((b.comp PolyRaw.fst).comp PolyRaw.fst)).comp PolyRaw.natEq)
    ((v.pair ((b.comp PolyRaw.fst).comp PolyRaw.snd)).comp PolyRaw.natEq)
  have index := ((a.comp PolyRaw.snd).pair (b.comp PolyRaw.snd)).comp PolyRaw.natEq
  have ok := PolyRaw.boolOp Bool.and simple (PolyRaw.boolOp Bool.or (neg same) index)
  have ps : PolyRaw (fun i : FeedbackArcSetInstance => pairs i.2.1) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp poly_pairs
  have bad := poly_filter (p := fun i => invalid i.1) ps (neg ok)
  exact ((bad.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq

private theorem poly_target : PolyRaw target := by
  have n : PolyRaw (fun i : FeedbackArcSetInstance => i.1) := PolyRaw.fst
  have E : PolyRaw (fun i : FeedbackArcSetInstance => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have k : PolyRaw (fun i : FeedbackArcSetInstance => i.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have m := n.comp PolyRaw.succ
  have es := (n.pair m).cons ((m.pair n).cons E)
  have len := E.comp PolyRaw.length
  have cap : PolyRaw (fun i : FeedbackArcSetInstance => min i.2.2 i.2.1.length) := by
    refine (((k.pair len).comp PolyRaw.natLt).ite k len).congr fun i => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
  exact (es.comp PolyRaw.length).pair ((es.comp poly_arcs).pair (cap.comp PolyRaw.succ))

-- The default instance has budget zero and is therefore rejected.
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := FeedbackArcSetInstance) x).elim
    ((0, [], 0) : FeedbackVertexSetEdgeDigraphInstance) fun i =>
      if valid i then target i else (0, [], 0))

private theorem poly_reduce : IsPolyTime reduce := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have hc := polyCanonical_prod c
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c c)) c)
  have hd := polyDecodable_prod d
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d d)) d)
  have h := poly_valid.ite poly_target (PolyRaw.const (0, [], 0))
  exact (PolyRaw.decodeElim hc hd h (0, [], 0)).comp polyEncode

private theorem reduce_correct (x : List Bool) :
    feedbackArcSetDec x = feedbackVertexSetEdgeDigraphDec (reduce x) := by
  classical
  have no : ¬ WellFormed (0, [], 0) := by simp [WellFormed]
  simp only [reduce, feedbackArcSetDec, feedbackVertexSetEdgeDigraphDec, bitDecode_bitEncode]
  cases bitDecode (α := FeedbackArcSetInstance) x with
  | none => simp [no]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    by_cases hw : FeedbackArcSet.WellFormed (n, E, k)
    · obtain ⟨h₁, h₂⟩ := target_correct hw
      simp [valid_iff, hw, h₁, h₂]
    · simp [valid_iff, hw, no]

/-- **SAT reduces to FEEDBACK VERTEX SET on edge digraphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT7]; Gavril (1977). -/
public theorem satDec_polyManyOneRed_feedbackVertexSetEdgeDigraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetEdgeDigraphDec :=
  FeedbackArcSet.satDec_polyManyOneRed_feedbackArcSet.trans ⟨reduce, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph
