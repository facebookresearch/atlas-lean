/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Graph.Prim.Basic
import all CSLibExt.Algorithms.Lean.Graph.Prim.QueueInvariants
import CSLibExt.Algorithms.Lean.DataStructures.IndexedMinQueue
import CSLibExt.Algorithms.Lean.Graph.DirectedAdjacency
import Cslib.Algorithms.Lean.TimeM
import Mathlib.Data.Sym.Sym2

/-!
# Prim parent and extraction-history invariants

Adapted from CLRS, fourth edition, section 21.2, Prim's algorithm.
Proofs and executable code authored with Codex under Adam Kiezun's authorization.
-/

open Cslib.Algorithms.Lean

namespace Cslib.Algorithms.Lean.Prim

open Cslib.Algorithms.Lean.IndexedMinQueue

universe u

variable {W : Type u} [inst : LinearOrder W] {n : Nat}

private lemma set_parent_get (parents : Vector (Option (Fin n)) n) (v current w : Fin n) :
    (parents.set v (some current))[w] = if w = v then some current else parents[w] := by
  change (parents.set v.val (some current) v.isLt)[w.val] = _
  rw [Vector.getElem_set]
  simp only [Fin.ext_iff, eq_comm]
  rfl

-- A vertex outside the queue keeps its parent during a scan.
private lemma scan_absent_parent (weight : Sym2 (Fin n) → W) (current : Fin n)
    (vs : List (Fin n)) (state : State W n) (w : Fin n) (habs : state.queue.position[w] = none) :
    (scan weight current vs state).ret.parent[w] = state.parent[w] := by
  refine (scan_preserves weight current vs state (fun s => s.queue.position[w] = none ∧
    s.parent[w] = state.parent[w]) ⟨habs, rfl⟩ fun s v q' _ hd h => ?_).2
  have hd := decreaseKey_ret s.queue q' v _ hd
  have hwv : w ≠ v := by
    rintro rfl
    obtain ⟨i, _, hp, _⟩ := hd.1
    simp [h.1] at hp
  refine ⟨by simpa [h.1] using hd.2 w, ?_⟩
  rw [set_parent_get, ite_eq_right hwv]
  exact h.2

-- Only an extraction followed by a scan changes the state during the main loop.
private lemma loop_preserves (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (P : State W n → Prop)
    (step : ∀ (s : State W n) (q' : IndexedMinQueue W n) (entry : WithTop W ×ₗ Fin n),
      (extractMin s.queue).ret = some (entry, q') → P s →
      P (scan weight (ofLex entry).2 (graph.adjacency (ofLex entry).2)
        { s with queue := q', extracted := ofLex entry :: s.extracted }).ret)
    (fuel : Nat) (state : State W n) (h : P state) : P (loop graph weight fuel state).ret := by
  induction fuel generalizing state with
  | zero => exact h
  | succ fuel ih =>
    cases hex : (extractMin state.queue).ret with
    | none => simpa only [loop, TimeM.ret_bind, liftHeap, hex, TimeM.ret_pure] using h
    | some pair =>
      simpa only [loop, TimeM.ret_bind, liftHeap, hex] using ih _ (step state pair.2 pair.1 hex h)

private def parentHistory {n : Nat} (parents : Vector (Option (Fin n)) n)
    (seen : List (Fin n)) : Prop :=
  ∀ v p : Fin n, v ∈ seen → parents[v] = some p →
    ∃ before after : List (Fin n), seen = before ++ v :: after ∧ p ∈ after

@[no_expose] private def parentSafeCuts {W : Type u} [LE W] {n : Nat}
    (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (parents : Vector (Option (Fin n)) n) (seen : List (Fin n)) : Prop :=
  ∀ v p : Fin n, v ∈ seen → parents[v] = some p →
    ∃ before after : List (Fin n), seen = before ++ v :: after ∧ p ∈ after ∧
      ∀ u ∈ after, ∀ w : Fin n, w ∉ after → w ∈ graph.adjacency u →
        weight (Sym2.mk p v) ≤ weight (Sym2.mk u w)

-- A queued vertex has its parent edge's weight as key; a parentless non-root has key `⊤`.
private def keyed (weight : Sym2 (Fin n) → W) (root : Fin n) (s : State W n) : Prop :=
  ∀ v : Fin n, s.queue.position[v].isSome = true →
    (∀ p : Fin n, s.parent[v] = some p → queueKey s.queue v = (weight (Sym2.mk p v) : WithTop W)) ∧
      (v ≠ root → s.parent[v] = none → queueKey s.queue v = ⊤)

-- The invariant of the main loop.
private structure Inv (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (root : Fin n) (s : State W n) : Prop where
  complement : ∀ w : Fin n, s.queue.position[w].isSome = true ↔ w ∉ s.extracted.map Prod.snd
  seen : ∀ w p : Fin n, s.parent[w] = some p → p ∈ s.extracted.map Prod.snd
  edges : ∀ w p : Fin n, s.parent[w] = some p → w ∈ graph.adjacency p
  cut : ∀ u ∈ s.extracted.map Prod.snd, ∀ v : Fin n, s.queue.position[v].isSome = true →
    v ∈ graph.adjacency u → queueKey s.queue v ≤ (weight (Sym2.mk u v) : WithTop W)
  key : keyed weight root s
  safe : parentSafeCuts graph weight s.parent (s.extracted.map Prod.snd)

private lemma scan_parent_seen (weight : Sym2 (Fin n) → W) (current : Fin n) (vs : List (Fin n))
    (state : State W n) (seen : List (Fin n))
    (hp : ∀ w p : Fin n, state.parent[w] = some p → p ∈ current :: seen) :
    ∀ w p : Fin n, (scan weight current vs state).ret.parent[w] = some p →
      p ∈ current :: seen := by
  refine scan_preserves weight current vs state
    (fun s => ∀ w p : Fin n, s.parent[w] = some p → p ∈ current :: seen) hp ?_
  intro s v q' _ _ h w p hw
  rw [set_parent_get] at hw
  split at hw
  · cases hw; exact List.mem_cons_self
  · exact h w p hw

private lemma scan_parent_edges (graph : DirectedAdjacency (Fin n)) (weight : Sym2 (Fin n) → W)
    (current : Fin n) (vs : List (Fin n)) (state : State W n)
    (hadj : ∀ v ∈ vs, v ∈ graph.adjacency current)
    (hp : ∀ v p, state.parent[v] = some p → v ∈ graph.adjacency p) :
    ∀ v p, (scan weight current vs state).ret.parent[v] = some p →
      v ∈ graph.adjacency p := by
  induction vs generalizing state with
  | nil => simpa [scan] using hp
  | cons v vs ih =>
    simp only [scan, TimeM.ret_bind]
    dsimp only [TimeM.bind, liftHeap]
    obtain ⟨hv, hadj'⟩ := List.forall_mem_cons.mp hadj
    by_cases hlive : (Cslib.Algorithms.Lean.IndexedMinQueue.member state.queue v).ret = true
    · simp only [ite_eq_left hlive, TimeM.ret_bind]
      by_cases hlt : (weight (Sym2.mk current v) : WithTop W) < queueKey state.queue v
      · obtain ⟨q', hd⟩ := decrease_succeeds state.queue v
          (weight (Sym2.mk current v)) hlive hlt
        simp only [ite_eq_left hlt, TimeM.ret_bind, hd]
        refine ih _ hadj' fun w p hw => ?_
        rw [set_parent_get] at hw
        split at hw
        · cases hw; subst w; exact hv
        · exact hp w p hw
      · simpa only [ite_eq_right hlt] using ih state hadj' hp
    · simpa only [ite_eq_right hlive] using ih state hadj' hp

private lemma scan_keyed (weight : Sym2 (Fin n) → W) (root current : Fin n) (vs : List (Fin n))
    (state : State W n) (h : keyed weight root state) :
    keyed weight root (scan weight current vs state).ret := by
  refine scan_preserves weight current vs state (keyed weight root) h ?_
  intro s v q' _ hd h w hw
  have hk := decrease_queueKeys s.queue q' v _ hd
  simp only [set_parent_get]
  by_cases he : w = v
  · subst w
    simp [hk.1]
  · simpa only [ite_eq_right he, hk.2 w he] using
      h w (((decreaseKey_ret s.queue q' v _ hd).2 w).symm.trans hw)

private lemma Inv.absent {graph : DirectedAdjacency (Fin n)} {weight : Sym2 (Fin n) → W}
    {root : Fin n} {s : State W n} (h : Inv graph weight root s) {q' : IndexedMinQueue W n}
    {entry : WithTop W ×ₗ Fin n} (hex : (extractMin s.queue).ret = some (entry, q')) {v : Fin n}
    (hv : v ∈ (ofLex entry).2 :: s.extracted.map Prod.snd) : q'.position[v] = none := by
  rw [← Option.not_isSome_iff_eq_none, extraction_presence_iff s.queue q' entry hex]
  rintro ⟨hne, hpos⟩
  exact (h.complement v).mp hpos ((List.mem_cons.mp hv).resolve_left hne)

-- An extraction and the scan of the extracted vertex preserve the invariant.
private lemma Inv.step {graph : DirectedAdjacency (Fin n)} {weight : Sym2 (Fin n) → W}
    {root : Fin n} {s : State W n} (h : Inv graph weight root s) {q' : IndexedMinQueue W n}
    {entry : WithTop W ×ₗ Fin n} (hex : (extractMin s.queue).ret = some (entry, q')) :
    Inv graph weight root (scan weight (ofLex entry).2 (graph.adjacency (ofLex entry).2)
      { s with queue := q', extracted := ofLex entry :: s.extracted }).ret := by
  have hx := scan_extracted weight (ofLex entry).2 (graph.adjacency (ofLex entry).2)
    { s with queue := q', extracted := ofLex entry :: s.extracted }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [hx, List.map_cons]
  · exact extracted_step_complement graph weight s q' entry hex h.complement
  · exact scan_parent_seen weight _ _ _ _ fun w p hw => List.mem_cons_of_mem _ (h.seen w p hw)
  · exact scan_parent_edges graph weight _ _ _ (fun _ hv => hv) h.edges
  · exact scan_cut_bounds graph weight _ _ _
      (extraction_cut_bounds graph weight _ s.queue q' entry hex h.cut)
  · refine scan_keyed weight root _ _ _ fun w hw => ?_
    obtain ⟨hne, hold⟩ := (extraction_presence_iff s.queue q' entry hex w).mp hw
    simpa only [extraction_queueKeys s.queue q' entry hex w hne] using h.key w hold
  · intro v p hv hparent
    rw [scan_absent_parent weight _ _ _ v (h.absent hex hv)] at hparent
    by_cases he : v = (ofLex entry).2
    · subst v
      have hpos := extraction_present s.queue q' entry hex
      refine ⟨[], _, rfl, h.seen _ _ hparent, fun u hu w hw hadj => WithTop.coe_le_coe.mp ?_⟩
      rw [← ((h.key _ hpos).1 p hparent), heap_entry_key s.queue entry
        (MinHeap.extractMin_mem (extractMin_ret s.queue q' entry hex).1)]
      exact extraction_cut_minimum graph weight _ s.queue q' entry hex h.cut u hu w
        ((h.complement w).mpr hw) hadj
    · obtain ⟨before, after, hsplit, hpmem, hmin⟩ :=
        h.safe v p ((List.mem_cons.mp hv).resolve_left he) hparent
      exact ⟨(ofLex entry).2 :: before, after, by simp only [List.cons_append, hsplit],
        hpmem, hmin⟩

private lemma worker_spec [zero : Zero W] (graph : DirectedAdjacency (Fin n))
    (weight : Sym2 (Fin n) → W) (root : Fin n) :
    Inv graph weight root (worker graph weight root).ret ∧
      root ∈ (worker graph weight root).ret.extracted.map Prod.snd ∧
      (worker graph weight root).ret.parent[root] = none ∧
      ((∀ seen : List (Fin n), root ∈ seen → ∀ outside : Fin n, outside ∉ seen →
          ∃ u ∈ seen, ∃ v : Fin n, v ∉ seen ∧ v ∈ graph.adjacency u) →
        ∀ v ∈ (worker graph weight root).ret.extracted.map Prod.snd, v ≠ root →
          ∃ p : Fin n, (worker graph weight root).ret.parent[v] = some p) := by
  cases n with
  | zero => exact Fin.elim0 root
  | succ k =>
    obtain ⟨q', hex⟩ := initial_extract_root (W := W) graph root
    have hinit : Inv graph weight root
        ⟨(initQueue (W := W) root graph.vertices (empty (k + 1))).ret,
          Vector.replicate (k + 1) none, []⟩ := by
      refine ⟨fun w => by simpa using initQueue_full (W := W) graph root w, by simp, by simp,
        by simp, fun w _ => ⟨by simp, fun hw _ => ?_⟩, by simp [parentSafeCuts]⟩
      rw [initial_queueKey, ite_eq_right hw]
    simp only [worker, TimeM.ret_bind, loop, liftHeap, hex]
    refine loop_preserves graph weight (fun s => Inv graph weight root s ∧
      root ∈ s.extracted.map Prod.snd ∧ s.parent[root] = none ∧ (_ →
        ∀ v ∈ s.extracted.map Prod.snd, v ≠ root → ∃ p : Fin (k + 1), s.parent[v] = some p))
      ?_ k _ ⟨hinit.step hex, ?_, ?_, ?_⟩
    · rintro s q' entry hex ⟨hi, hr, hroot, ht⟩
      refine ⟨hi.step hex, ?_, ?_, fun hcross v hv hne => ?_⟩
      · rw [scan_extracted]
        exact List.mem_cons_of_mem _ hr
      · rw [scan_absent_parent weight _ _ _ root (hi.absent hex (List.mem_cons_of_mem _ hr))]
        exact hroot
      · rw [scan_extracted] at hv
        rw [scan_absent_parent weight _ _ _ v (hi.absent hex hv)]
        by_cases he : v = (ofLex entry).2
        · subst v
          rw [← Option.ne_none_iff_exists']
          intro hnone
          have hpos := extraction_present s.queue q' entry hex
          obtain ⟨u, hu, v, hv, hadj⟩ := hcross _ hr _ ((hi.complement _).mp hpos)
          have hle := extraction_cut_minimum graph weight _ s.queue q' entry hex hi.cut u hu v
            ((hi.complement v).mpr hv) hadj
          rw [← heap_entry_key s.queue entry (MinHeap.extractMin_mem (extractMin_ret s.queue q'
            entry hex).1), (hi.key _ hpos).2 hne hnone] at hle
          exact absurd (WithTop.coe_lt_top _) hle.not_gt
        · exact ht hcross v ((List.mem_cons.mp hv).resolve_left he) hne
    · rw [scan_extracted]
      simp
    · rw [scan_absent_parent weight _ _ _ root (hinit.absent hex (by simp))]
      simp
    · intro _ v hv hne
      rw [scan_extracted] at hv
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
      exact absurd hv hne

private lemma prim_root_parent [Zero W] {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Sym2 (Fin n) → W) (root : Fin n) :
    (worker graph weight root).ret.parent[root] = none :=
  (worker_spec graph weight root).2.2.1

private lemma history_rank (parents : Vector (Option (Fin n)) n)
    (seen : List (Fin n)) (hn : seen.Nodup) (hh : parentHistory parents seen)
    (v p : Fin n) (hv : v ∈ seen) (hp : parents[v] = some p) :
    seen.length - seen.idxOf p < seen.length - seen.idxOf v := by
  obtain ⟨before, after, rfl, hpmem⟩ := hh v p hv hp
  obtain ⟨-, hva, hdisj⟩ := List.nodup_append.mp hn
  have hvnot : v ∉ before := fun hmem => hdisj v hmem v (by simp) rfl
  have hpnot : p ∉ before := fun hmem => hdisj p hmem p (List.mem_cons_of_mem v hpmem) rfl
  have hvp : v ≠ p := fun h => (List.nodup_cons.mp hva).1 (h ▸ hpmem)
  have hbound := List.idxOf_lt_length_of_mem hpmem
  rw [List.idxOf_append_of_notMem hvnot, List.idxOf_append_of_notMem hpnot,
    List.idxOf_cons_self, List.idxOf_cons_ne after hvp]
  simp only [List.length_append, List.length_cons]
  omega

private lemma prim_parent_rank [Zero W] {n : Nat} (graph : DirectedAdjacency (Fin n))
    (weight : Sym2 (Fin n) → W) (root : Fin n)
    (v p : Fin n) (hp : (worker graph weight root).ret.parent[v] = some p) :
    (worker graph weight root).ret.extracted.length -
        ((worker graph weight root).ret.extracted.map Prod.snd).idxOf p <
      (worker graph weight root).ret.extracted.length -
        ((worker graph weight root).ret.extracted.map Prod.snd).idxOf v := by
  have h := prim_extracted_once graph weight root
  simpa only [List.length_map] using history_rank _ _ h.1 (fun v p hv hp =>
    let ⟨before, after, hsplit, hpmem, _⟩ := (worker_spec graph weight root).1.safe v p hv hp
    ⟨before, after, hsplit, hpmem⟩) v p (h.2 v) hp

end Cslib.Algorithms.Lean.Prim
