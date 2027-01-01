/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasksDefs
public import CSLibExt.Computability.Complexity.Karp.Clique
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import Mathlib.Data.Fintype.EquivFin

/-!
# CLIQUE reduces to SEQUENCING TO MINIMIZE TARDY TASKS

Use `cliqueToDensest` to obtain an edge list and the threshold `m = k.choose 2`.
The reduction below uses only unit tasks. The vertex block has deadline one, so at most
one of its tasks can be on time. Each edge requires its endpoints and a common extra
vertex, and has deadline `k + 1 + m`. We require at least `m + 1` tasks on time, hence
at least `m` edges on time. If any edge is on time, the common predecessor also occupies
a slot before the edge deadline, leaving room for at most `k` real vertices. With no
on-time edge, `m = 0` and any `k` vertices suffice (we check `k ≤ n`). Conversely, run
the common predecessor and the chosen vertices, then `m` induced edges, then all remaining
tasks in index order.

Padding the vertex block to the CLIQUE input length plus two lets us generate it by a
list map and keeps the tardy budget positive whenever there are at least `m` edges.
The scheduling gadget and its proof are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks

open Finset
open DensestKSubgraph (DensestKSubgraphFeasible DensestKSubgraphInstance)

private def arcs (w : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.flatMap fun p =>
    [(p.1.1, w + 2 + p.2), (p.1.2, w + 2 + p.2), (w, w + 2 + p.2)]

private def gadget (w : ℕ) (es : List (ℕ × ℕ)) (k m : ℕ) :
    SequencingToMinimizeTardyTasksInstance :=
  (List.replicate (w + 2) (1, 1) ++ List.replicate es.length (1, k + 1 + m),
    arcs w es, w + 2 + es.length - (m + 1))

private def edgeId (w : ℕ) (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : ℕ :=
  w + 2 + es.idxOf e

variable {w n k m : ℕ} {es : List (ℕ × ℕ)}

private theorem mem_arcs (hd : es.Nodup) {x y : ℕ} :
    (x, y) ∈ arcs w es ↔
      ∃ e ∈ es, y = edgeId w es e ∧ (x = e.1 ∨ x = e.2 ∨ x = w) := by
  rw [arcs, List.mem_flatMap]
  constructor
  · rintro ⟨⟨e, j⟩, hj, h⟩
    have hj' : es[j]? = some e := List.mem_zipIdx_iff_getElem?.mp hj
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj'
    refine ⟨es[j], List.getElem_mem hlt, ?_⟩
    simp only [edgeId, hd.idxOf_getElem j hlt]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    tauto
  · rintro ⟨e, he, rfl, h⟩
    refine ⟨(e, es.idxOf e), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_idxOf he), ?_⟩
    simpa [edgeId] using h

private theorem arc_bounds (hw : n ≤ w) (hg : DensestKSubgraph.WellFormed (n, es, k, m))
    {x y : ℕ} (h : (x, y) ∈ arcs w es) :
    x < w + 2 ∧ w + 2 ≤ y ∧ y < w + 2 + es.length := by
  obtain ⟨e, he, rfl, hx⟩ := (mem_arcs (es := es) hg.1).mp h
  have hu : e.1 < n := (hg.2 e he).1
  have hv : e.2 < n := (hg.2 e he).2.1
  have : es.idxOf e < es.length := List.idxOf_lt_length_of_mem he
  unfold edgeId
  omega

private theorem task_count : (gadget w es k m).1.length = w + 2 + es.length := by
  simp [gadget]

private theorem task_data (j : Task (gadget w es k m)) :
    (gadget w es k m).1.get j = (1, if j.val < w + 2 then 1 else k + 1 + m) := by
  obtain ⟨j, hj⟩ := j
  simp only [gadget] at hj ⊢
  rw [List.get_eq_getElem]
  by_cases h : j < w + 2
  · rw [ite_eq_left h, List.getElem_append_left (by simpa using h), List.getElem_replicate]
  · rw [ite_eq_right h, List.getElem_append_right (by simpa using le_of_not_gt h),
      List.getElem_replicate]

private theorem unit_length (j : Task (gadget w es k m)) : length (gadget w es k m) j = 1 := by
  rw [length, task_data]

private theorem wellFormed_gadget (hw : n ≤ w)
    (hg : DensestKSubgraph.WellFormed (n, es, k, m)) (hm : m ≤ es.length) :
    WellFormed (gadget w es k m) := by
  refine ⟨?_, show 0 < w + 2 + es.length - (m + 1) by omega, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h | h <;>
      obtain rfl := (List.mem_replicate.mp h).2 <;> simp
  · rw [task_count]
    exact Nat.sub_le _ _
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, _, hy⟩ := arc_bounds hw hg h
    rw [task_count]
    exact ⟨hx.trans_le (Nat.le_add_right _ _), hy⟩
  · refine @IsStrictOrder.mk _ _ ⟨fun a h => ?_⟩ ⟨fun a b c hab hbc => ?_⟩
    · obtain ⟨hl, hr, _⟩ := arc_bounds hw hg h
      exact hl.not_ge hr
    · exact False.elim ((arc_bounds hw hg hbc).1.not_ge (arc_bounds hw hg hab).2.1)

/-! ### Counting slots by task index -/

private def timely (w k m : ℕ) (σ : ℕ → ℕ) (j : ℕ) : Prop :=
  σ j < if j < w + 2 then 1 else k + 1 + m

open Classical in
private theorem task_partition (σ : ℕ → ℕ) :
    (univ.filter fun j : Task (gadget w es k m) =>
      deadline (gadget w es k m) j < σ j.val + length (gadget w es k m) j).card +
      ((range (w + 2 + es.length)).filter (timely w k m σ)).card = w + 2 + es.length := by
  let i := gadget w es k m
  let late (j : Task i) := deadline i j < σ j.val + length i j
  have h (j : Task i) : ¬late j ↔ timely w k m σ j.val := by
    simp only [late, i, deadline, task_data, unit_length, timely]
    omega
  have he : (univ.filter fun j : Task i => ¬late j).image Fin.val =
      (range (w + 2 + es.length)).filter (timely w k m σ) := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, h]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨task_count ▸ j.isLt, hj⟩
    · rintro ⟨hx, ht⟩
      exact ⟨⟨x, by rw [show i.1.length = _ from task_count]; exact hx⟩, ht, rfl⟩
  rw [← he, card_image_of_injective _ Fin.val_injective, card_filter_add_card_filter_not,
    card_univ, Fintype.card_fin, task_count]

open Classical in
private theorem schedule_iff (hw : n ≤ w) (hg : DensestKSubgraph.WellFormed (n, es, k, m))
    (hp : 0 < (gadget w es k m).2.2) :
    SequencingToMinimizeTardyTasksFeasible (gadget w es k m) ↔
      ∃ σ : ℕ → ℕ, Set.InjOn σ ↑(range (w + 2 + es.length)) ∧
        (∀ x y, (x, y) ∈ arcs w es → σ x < σ y) ∧
        m + 1 ≤ ((range (w + 2 + es.length)).filter (timely w k m σ)).card := by
  let i := gadget w es k m
  have hi : i.1.length = w + 2 + es.length := task_count
  change 0 < w + 2 + es.length - (m + 1) at hp
  constructor
  · rintro ⟨s, hs, hprec, hlate⟩
    let σ (x : ℕ) := if h : x < i.1.length then s ⟨x, h⟩ else 0
    have hσ (j : Task i) : σ j.val = s j := dite_eq_left j.isLt
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro x hx y hy he
      have hx' : x < i.1.length := hi.symm ▸ mem_range.mp hx
      have hy' : y < i.1.length := hi.symm ▸ mem_range.mp hy
      simp only [σ, dite_eq_left hx', dite_eq_left hy'] at he
      exact congrArg Fin.val (hs.1 he)
    · intro x y h
      obtain ⟨hx, _, hy⟩ := arc_bounds hw hg h
      let a : Task i := ⟨x, by omega⟩
      let b : Task i := ⟨y, by omega⟩
      change σ a.val < σ b.val
      rw [hσ, hσ]
      simpa only [unit_length, Nat.succ_le_iff] using hprec a b h
    · have h := task_partition (w := w) (es := es) (k := k) (m := m) σ
      simp only [hσ] at h
      change _ ≤ w + 2 + es.length - (m + 1) at hlate
      omega
  · rintro ⟨σ, hinj, hprec, ht⟩
    have hm (a : Task i) : a.val ∈ range (w + 2 + es.length) :=
      mem_range.mpr (by rw [← hi]; exact a.isLt)
    refine ⟨fun a => σ a.val, ⟨fun a b he => Fin.ext (hinj (hm a) (hm b) he), ?_⟩, ?_, ?_⟩
    · intro a b hab
      rw [unit_length]
      exact hab
    · intro a b h
      rw [unit_length]
      exact hprec _ _ h
    · have h := task_partition (w := w) (es := es) (k := k) (m := m) σ
      exact Nat.le_sub_of_add_le ((Nat.add_le_add_left ht _).trans h.le)

/-! ### From a dense vertex set to a schedule -/

-- Put the vertex block A and the edge block B in consecutive slots. All other tasks
-- keep their relative order, shifted past the deadline; idle time there is harmless.
private theorem schedule_blocks (hw : n ≤ w) (hg : DensestKSubgraph.WellFormed (n, es, k, m))
    (hp : 0 < (gadget w es k m).2.2) (A B : Finset ℕ)
    (ha : A.card = k + 1) (hb : B.card = m) (hv : ∀ x ∈ A, x < w + 2)
    (he : ∀ y ∈ B, w + 2 ≤ y ∧ y < w + 2 + es.length)
    (hclosed : ∀ x y, (x, y) ∈ arcs w es → y ∈ B → x ∈ A) :
    SequencingToMinimizeTardyTasksFeasible (gadget w es k m) := by
  classical
  let f := equivFinOfCardEq ha
  let g := equivFinOfCardEq hb
  let σ (x : ℕ) := if h : x ∈ A then (f ⟨x, h⟩).val
    else if h : x ∈ B then k + 1 + (g ⟨x, h⟩).val else k + 1 + m + x
  have hA (x) (hx : x ∈ A) : σ x < k + 1 := by
    rw [show σ x = _ from dite_eq_left hx]
    exact (f ⟨x, hx⟩).isLt
  have hB (x) (hx : x ∈ B) : k + 1 ≤ σ x ∧ σ x < k + 1 + m := by
    have hxa : x ∉ A := fun h => (hv x h).not_ge (he x hx).1
    simp only [σ, dite_eq_right hxa, dite_eq_left hx]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (g ⟨x, hx⟩).isLt _⟩
  refine (schedule_iff hw hg hp).mpr ⟨σ, ?_, ?_, ?_⟩
  · intro x _ y _ hxy
    unfold σ at hxy
    split_ifs at hxy <;> try omega
    · exact congrArg Subtype.val (f.injective (Fin.ext hxy))
    · exact congrArg Subtype.val (g.injective (Fin.ext (Nat.add_left_cancel hxy)))
  · intro x y h
    obtain ⟨hx, hy, _⟩ := arc_bounds hw hg h
    have hya : y ∉ A := fun ha => (hv y ha).not_ge hy
    have hxb : x ∉ B := fun hb => hx.not_ge (he x hb).1
    by_cases hyb : y ∈ B
    · exact (hA x (hclosed x y h hyb)).trans_le (hB y hyb).1
    have hsy : σ y = k + 1 + m + y := by simp [σ, hya, hyb]
    by_cases hxa : x ∈ A
    · exact (hA x hxa).trans_le (by omega)
    · simp only [hsy, σ, dite_eq_right hxa, dite_eq_right hxb]
      omega
  · obtain ⟨a, ha0⟩ := f.surjective ⟨0, by omega⟩
    have ha' := hv a.val a.property
    have hne : a.val ∉ B := fun h => ha'.not_ge (he _ h).1
    have hsub : insert a.val B ⊆ (range (w + 2 + es.length)).filter (timely w k m σ) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega), by
          simp [timely, ha', σ, a.property, ha0]⟩
      · obtain ⟨hl, hr⟩ := he x hx
        exact mem_filter.mpr ⟨mem_range.mpr hr, by
          simpa only [timely, ite_eq_right hl.not_gt] using (hB x hx).2⟩
    simpa only [card_insert_of_notMem hne, hb] using card_le_card hsub

private theorem schedule_of_dense (hw : n ≤ w)
    (hg : DensestKSubgraph.WellFormed (n, es, k, m))
    (hd : DensestKSubgraphFeasible (n, es, k, m)) :
    WellFormed (gadget w es k m) ∧ SequencingToMinimizeTardyTasksFeasible (gadget w es k m) := by
  obtain ⟨S, hs, hc, fs, hsub, hm, hf⟩ := hd
  change fs.Sublist es at hsub
  change m ≤ fs.length at hm
  change S.card = k at hc
  have hwell := wellFormed_gadget hw hg (hm.trans hsub.length_le)
  have hsw (x) (hx : x ∈ S) : x < w := lt_of_lt_of_le (hs x hx) hw
  have hnot : w ∉ S := fun h => (hsw w h).false
  have hcard : (fs.toFinset.image (edgeId w es)).card = fs.length := by
    rw [card_image_of_injOn, List.toFinset_card_of_nodup (hg.1.sublist hsub)]
    intro e he e' _ heq
    exact (List.idxOf_inj (hsub.subset (List.mem_toFinset.mp he))).mp (Nat.add_left_cancel heq)
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (hm.trans hcard.ge)
  refine ⟨hwell, schedule_blocks hw hg hwell.2.1 (insert w S) B
    (by rw [card_insert_of_notMem hnot, hc]) hb ?_ ?_ ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | h
    · omega
    · exact (hsw x h).trans (by omega)
  · intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp (hB hy)
    have h := List.idxOf_lt_length_of_mem (hsub.subset (List.mem_toFinset.mp he))
    unfold edgeId
    omega
  · intro x y h hy
    obtain ⟨e, he, rfl, hx⟩ := (mem_arcs (es := es) hg.1).mp h
    obtain ⟨e', he', heq⟩ := mem_image.mp (hB hy)
    have hEq : e = e' := (List.idxOf_inj he).mp (Nat.add_left_cancel heq.symm)
    subst e'
    obtain ⟨hu, hv⟩ := hf e (List.mem_toFinset.mp he')
    rcases hx with rfl | rfl | rfl <;> simp [hu, hv]

/-! ### Recovering the vertices from the early slots -/

-- If the common predecessor misses the edge deadline, there are no on-time edges. In that
-- case take no vertices yet, rather than counting a slot for the common predecessor.
private theorem dense_of_schedule (hw : n ≤ w) (hk : k ≤ n)
    (hg : DensestKSubgraph.WellFormed (n, es, k, m))
    (hwell : WellFormed (gadget w es k m))
    (hs : SequencingToMinimizeTardyTasksFeasible (gadget w es k m)) :
    DensestKSubgraphFeasible (n, es, k, m) := by
  classical
  obtain ⟨σ, hinj, hp, ht⟩ := (schedule_iff hw hg hwell.2.1).mp hs
  let U := range (w + 2 + es.length)
  let F := U.filter (timely w k m σ)
  let E := F.filter fun x => ¬x < w + 2
  have hfirst : (F.filter fun x => x < w + 2).card ≤ 1 := by
    rw [← card_range 1]
    apply card_le_card_of_injOn σ
    · intro x hx
      obtain ⟨hx, hv⟩ := mem_filter.mp hx
      exact mem_range.mpr (by simpa only [timely, ite_eq_left hv] using (mem_filter.mp hx).2)
    · exact hinj.mono (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1)
  have hmany : m ≤ E.card := by
    have hsplit := F.card_filter_add_card_filter_not (fun x => x < w + 2)
    change m + 1 ≤ F.card at ht
    unfold E
    omega
  have hE (x) (hx : x ∈ E) : x ∈ U ∧ w + 2 ≤ x ∧ σ x < k + 1 + m := by
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    obtain ⟨hu, ht⟩ := mem_filter.mp hx
    exact ⟨hu, le_of_not_gt h, by simpa only [timely, ite_eq_right h] using ht⟩
  let S := (range n).filter fun x => σ x < k + 1 + m ∧ σ w < k + 1 + m
  have hv (x) (hx : x ∈ insert w S) : x ≤ w := by
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (mem_range.mp (mem_filter.mp hx).1).le.trans hw
  have hsmall : S.card ≤ k := by
    by_cases ht' : σ w < k + 1 + m
    · have hslots : (insert w S ∪ E).card ≤ (range (k + 1 + m)).card := by
        have hsub : insert w S ∪ E ⊆ U := by
          intro x hx
          rcases mem_union.mp hx with hx | hx
          · exact mem_range.mpr (by have := hv x hx; omega)
          · exact (hE x hx).1
        refine card_le_card_of_injOn σ ?_ (hinj.mono hsub)
        intro x hx
        apply mem_range.mpr
        rcases mem_union.mp hx with hx | hx
        · rcases mem_insert.mp hx with rfl | hx
          · exact ht'
          · exact (mem_filter.mp hx).2.1
        · exact (hE x hx).2.2
      have hdis : Disjoint (insert w S) E := by
        rw [disjoint_left]
        intro x hx he
        have := hv x hx
        have := (hE x he).2.1
        omega
      have hnot : w ∉ S := fun h => hw.not_gt (mem_range.mp (mem_filter.mp h).1)
      rw [card_union_of_disjoint hdis, card_insert_of_notMem hnot, card_range] at hslots
      omega
    · simp [S, ht']
  obtain ⟨T, hST, hTn, hTk⟩ := exists_subsuperset_card_eq (filter_subset _ (range n) : S ⊆ _)
    hsmall (by simpa using hk)
  let fs := es.filter fun e => decide (e.1 ∈ T ∧ e.2 ∈ T)
  refine ⟨T, fun v hv => mem_range.mp (hTn hv), hTk, fs, List.filter_sublist, ?_,
    fun e he => of_decide_eq_true (List.mem_filter.mp he).2⟩
  have hcover : E ⊆ fs.toFinset.image (edgeId w es) := by
    intro y hy
    obtain ⟨hu, hl, ht⟩ := hE y hy
    have hu' := mem_range.mp hu
    have hj : y - (w + 2) < es.length := by omega
    let e := es[y - (w + 2)]
    have he : e ∈ es := List.getElem_mem hj
    have hd : es.Nodup := hg.1
    have hid : edgeId w es e = y := by
      rw [edgeId, hd.idxOf_getElem _ hj, Nat.add_sub_of_le hl]
    have early (x) (hx : x = e.1 ∨ x = e.2 ∨ x = w) : σ x < k + 1 + m :=
      (hp x y ((mem_arcs hd).mpr ⟨e, he, hid.symm, hx⟩)).trans ht
    have hw' := early w (Or.inr (Or.inr rfl))
    refine mem_image.mpr ⟨e, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he, ?_⟩), hid⟩
    exact decide_eq_true ⟨hST (mem_filter.mpr ⟨mem_range.mpr (hg.2 e he).1,
      early _ (Or.inl rfl), hw'⟩), hST (mem_filter.mpr ⟨mem_range.mpr (hg.2 e he).2.1,
      early _ (Or.inr (Or.inl rfl)), hw'⟩)⟩
  exact hmany.trans ((card_le_card hcover).trans (card_image_le.trans (List.toFinset_card_le fs)))

/-! ### Writing the instance in polynomial time -/

open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst)

-- Retain the original word as a unary size bound. The edge threshold alone does not
-- rule out asking for one vertex in the empty graph, so check k against n as well.
private abbrev Input := List Bool × DensestKSubgraphInstance

private def transform (p : Input) : SequencingToMinimizeTardyTasksInstance :=
  if decide (p.2.1 < p.2.2.2.1) then ([], [], 0)
  else gadget p.1.length p.2.2.1 p.2.2.2.1 p.2.2.2.2

private theorem poly_transform : PolyRaw transform := by
  have add : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := BinaryNatArith.natAdd_raw
  have sub : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) := BinaryNatArith.natSub_raw
  have hx : PolyRaw (fun p : Input => p.1) := PolyRaw.fst
  have hn : PolyRaw (fun p : Input => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have he : PolyRaw (fun p : Input => p.2.2.1) :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have hkm : PolyRaw (fun p : Input => p.2.2.2) :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd
  have hk := hkm.comp PolyRaw.fst
  have hm := hkm.comp PolyRaw.snd
  have hw := hx.comp PolyRaw.length
  have hw' := (hw.pair (PolyRaw.const 2)).comp add
  have hd := ((hk.comp PolyRaw.succ).pair hm).comp add
  have hbudget := (((hw'.pair (he.comp PolyRaw.length)).comp add).pair
    (hm.comp PolyRaw.succ)).comp sub
  have hv : PolyRaw (fun p : Input => List.replicate (p.1.length + 2) ((1, 1) : ℕ × ℕ)) := by
    have h := hx.listMap (f := fun _ _ => ((1, 1) : ℕ × ℕ)) (PolyRaw.const _)
    exact (PolyRaw.cons (PolyRaw.const (1, 1)) (PolyRaw.cons (PolyRaw.const (1, 1)) h)).congr
      fun p => by simp only [List.map_const', List.replicate_succ]
  have hj : PolyRaw (fun p : Input => List.replicate p.2.2.1.length
      ((1, p.2.2.2.1 + 1 + p.2.2.2.2) : ℕ × ℕ)) := by
    refine (he.listMap (f := fun p _ => ((1, p.2.2.2.1 + 1 + p.2.2.2.2) : ℕ × ℕ))
      ((PolyRaw.const 1).pair (PolyRaw.fst.comp hd))).congr fun _ => List.map_const'
  have ha : PolyRaw (fun p : Input => arcs p.1.length p.2.2.1) := by
    have hy : PolyRaw (fun p : Input × (ℕ × ℕ) × ℕ => p.1.1.length + 2 + p.2.2) :=
      ((PolyRaw.fst.comp hw').pair (PolyRaw.snd.comp PolyRaw.snd)).comp add
    have hu : PolyRaw (fun p : Input × (ℕ × ℕ) × ℕ => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
    exact he.listFlatMapIdx (f := fun p q =>
      [(q.1.1, p.1.length + 2 + q.2), (q.1.2, p.1.length + 2 + q.2),
        (p.1.length, p.1.length + 2 + q.2)])
      (((hu.comp PolyRaw.fst).pair hy).cons (((hu.comp PolyRaw.snd).pair hy).cons
        ((PolyRaw.fst.comp hw).pair hy).singleton))
  exact ((hn.pair hk).comp PolyRaw.natLt).ite (PolyRaw.const ([], [], 0))
    ((hv.append hj).pair (ha.pair hbudget))

private theorem transform_correct (x : List Bool) (hw : n ≤ x.length)
    (hg : DensestKSubgraph.WellFormed (n, es, k, m)) :
    DensestKSubgraphFeasible (n, es, k, m) ↔
      sequencingToMinimizeTardyTasksDec (bitEncode (transform (x, n, es, k, m))) = true := by
  simp only [sequencingToMinimizeTardyTasksDec, bitDecode_bitEncode, decide_eq_true_eq,
    transform]
  split
  · rename_i hlt
    constructor
    · rintro ⟨S, hs, hc, _⟩
      have hsub : S ⊆ range n := fun v hv => mem_range.mpr (hs v hv)
      have hle := card_le_card hsub
      rw [card_range, hc] at hle
      exact (hlt.not_ge hle).elim
    · rintro ⟨hbad, _⟩
      exact (Nat.lt_irrefl 0 hbad.2.1).elim
  · rename_i h
    exact ⟨schedule_of_dense hw hg, fun h' =>
      dense_of_schedule hw (by simpa using h) hg h'.1 h'.2⟩

/-- **CLIQUE reduces to SEQUENCING TO MINIMIZE TARDY TASKS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS2] and Section 3.2.3; Lenstra
and Rinnooy Kan (1980), Theorem 1. -/
public theorem cliqueDec_polyManyOneRed_sequencingToMinimizeTardyTasks :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.cliqueDec sequencingToMinimizeTardyTasksDec := by
  obtain ⟨F, hF, hencode⟩ := poly_transform
  have hd := isPolyTime_cliqueToDensest
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then []
    else F (delimit (bitEncode x) ++ cliqueToDensest x),
    FrameLoop.polyIte (hd.comp FrameLoop.polyIsEmpty) (polyConst [])
      ((FrameLoop.polyPack polyEncode hd).comp hF), fun x => ?_⟩
  let emit (y : List Bool) := if y.isEmpty then [] else F (delimit (bitEncode x) ++ y)
  change cliqueDec x = sequencingToMinimizeTardyTasksDec (emit (cliqueToDensest x))
  rw [cliqueDec_eq_densestKSubgraphDec, cliqueToDensest]
  cases hx : decodeKG x with
  | none => rfl
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    have hw : n ≤ x.length := by
      rw [decodeKG_eq_some_iff.mp hx]
      simp only [encodeKG, List.length_append, List.length_cons, List.length_replicate]
      omega
    dsimp only
    by_cases hb : bits.length = (pairs n).length
    · rw [ite_eq_left hb]
      let d : DensestKSubgraphInstance := (n, edgesOfBits n bits, k, k.choose 2)
      have hne : (bitEncode d).isEmpty = false := by
        change (delimit (bitEncode n) ++ bitEncode d.2).isEmpty = false
        cases bitEncode n <;> rfl
      unfold emit
      rw [hne, ite_eq_right (by decide), ← PolyRaw.encode_pair, hencode, Bool.eq_iff_iff]
      have hg := wellFormed_edges n k bits
      simpa only [DensestKSubgraph.densestKSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq,
        hg, true_and] using transform_correct x hw hg
    · rw [ite_eq_right hb]
      rfl

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeTardyTasks
