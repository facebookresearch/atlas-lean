/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarpAugmentationBound
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Equivalence between the bitstring max-flow instance and Edmonds-Karp on residual matrices
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal

open Cslib.Algorithms.Lean EdmondsKarp DirectedAdjacency BreadthFirstSearch
open scoped BigOperators

abbrev FlowInst := ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ

def WellFormedInst (i : FlowInst) : Prop :=
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) ∧
  i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧ i.2.2.1 ≠ i.2.2.2.1

theorem WellFormedInst_iff (i : FlowInst) :
    WellFormedInst i ↔
      (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) ∧
      i.2.2.1 < i.1 ∧ i.2.2.2.1 < i.1 ∧ i.2.2.1 ≠ i.2.2.2.1 := by rfl

def HasFlow (i : FlowInst) : Prop :=
  ∃ flow : List ℕ, flow.length = i.2.1.length ∧
    (∀ j < i.2.1.length, flow.getD j 0 ≤ (i.2.1.getD j (0, 0, 0)).2.2) ∧
    (∀ v < i.1, v ≠ i.2.2.1 → v ≠ i.2.2.2.1 →
      (Finset.range i.2.1.length).sum (fun j =>
        if (i.2.1.getD j (0, 0, 0)).2.1 = v then flow.getD j 0 else 0) =
      (Finset.range i.2.1.length).sum (fun j =>
        if (i.2.1.getD j (0, 0, 0)).1 = v then flow.getD j 0 else 0)) ∧
    (Finset.range i.2.1.length).sum (fun j =>
      if (i.2.1.getD j (0, 0, 0)).1 = i.2.2.1 then flow.getD j 0 else 0) -
    (Finset.range i.2.1.length).sum (fun j =>
      if (i.2.1.getD j (0, 0, 0)).2.1 = i.2.2.1 then flow.getD j 0 else 0) ≥
        i.2.2.2.2

theorem HasFlow_iff (i : FlowInst) :
    HasFlow i ↔
      ∃ flow : List ℕ, flow.length = i.2.1.length ∧
        (∀ j < i.2.1.length, flow.getD j 0 ≤ (i.2.1.getD j (0, 0, 0)).2.2) ∧
        (∀ v < i.1, v ≠ i.2.2.1 → v ≠ i.2.2.2.1 →
          (Finset.range i.2.1.length).sum (fun j =>
            if (i.2.1.getD j (0, 0, 0)).2.1 = v then flow.getD j 0 else 0) =
          (Finset.range i.2.1.length).sum (fun j =>
            if (i.2.1.getD j (0, 0, 0)).1 = v then flow.getD j 0 else 0)) ∧
        (Finset.range i.2.1.length).sum (fun j =>
          if (i.2.1.getD j (0, 0, 0)).1 = i.2.2.1 then flow.getD j 0 else 0) -
        (Finset.range i.2.1.length).sum (fun j =>
          if (i.2.1.getD j (0, 0, 0)).2.1 = i.2.2.1 then flow.getD j 0 else 0) ≥
            i.2.2.2.2 := by rfl

/-! ### Active vertex compression -/

def addIfNew (vs : List ℕ) (v : ℕ) : List ℕ :=
  if v ∈ vs then vs else vs ++ [v]

theorem addIfNew_eq (vs : List ℕ) (v : ℕ) :
    addIfNew vs v = if v ∈ vs then vs else vs ++ [v] := by rfl

def activeVerts (E : List (ℕ × ℕ × ℕ)) (s t : ℕ) : List ℕ :=
  E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) [s, t]

theorem activeVerts_eq (E : List (ℕ × ℕ × ℕ)) (s t : ℕ) :
    activeVerts E s t = E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) [s, t] := by rfl

private theorem addIfNew_prefix (vs : List ℕ) (v : ℕ) : vs <+: addIfNew vs v := by
  unfold addIfNew
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

private theorem addIfNew_length_le (vs : List ℕ) (v : ℕ) :
    (addIfNew vs v).length ≤ vs.length + 1 := by
  unfold addIfNew
  split
  · omega
  · simp

private theorem addIfNew_nodup {vs : List ℕ} (h : vs.Nodup) (v : ℕ) :
    (addIfNew vs v).Nodup := by
  unfold addIfNew
  split
  · exact h
  · next hnot =>
    rw [List.nodup_append]
    exact ⟨h, List.nodup_singleton v, fun a ha b hb => by
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun he => hnot (he ▸ ha)⟩

private theorem mem_addIfNew_iff (vs : List ℕ) (v x : ℕ) :
    x ∈ addIfNew vs v ↔ x ∈ vs ∨ x = v := by
  unfold addIfNew
  split
  · next h =>
    constructor
    · exact Or.inl
    · rintro (hx | rfl)
      · exact hx
      · exact h
  · simp

private theorem foldl_active_props (E : List (ℕ × ℕ × ℕ)) (init : List ℕ) :
    init <+: E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init ∧
    (E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init).length ≤
      init.length + 2 * E.length ∧
    (init.Nodup → (E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init).Nodup) ∧
    (∀ e ∈ E, e.1 ∈ E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init ∧
      e.2.1 ∈ E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init) ∧
    (∀ v ∈ E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init,
      v ∈ init ∨ ∃ e ∈ E, v = e.1 ∨ v = e.2.1) := by
  induction E generalizing init with
  | nil => simp
  | cons e E ih =>
    let init' := addIfNew (addIfNew init e.1) e.2.1
    obtain ⟨hpre, hlen, hnd, hmem, hsub⟩ := ih init'
    have hp1 : init <+: init' :=
      (addIfNew_prefix init e.1).trans (addIfNew_prefix _ e.2.1)
    have hl1 : init'.length ≤ init.length + 2 := by
      have h1 := addIfNew_length_le init e.1
      have h2 := addIfNew_length_le (addIfNew init e.1) e.2.1
      dsimp only [init']
      omega
    have he1 : e.1 ∈ init' :=
      (mem_addIfNew_iff _ _ _).mpr (Or.inl ((mem_addIfNew_iff _ _ _).mpr (Or.inr rfl)))
    have he2 : e.2.1 ∈ init' := (mem_addIfNew_iff _ _ _).mpr (Or.inr rfl)
    refine ⟨hp1.trans hpre, ?_, fun h => hnd (addIfNew_nodup (addIfNew_nodup h e.1) e.2.1), ?_, ?_⟩
    · simp only [List.foldl_cons, List.length_cons]
      change (E.foldl (fun vs e => addIfNew (addIfNew vs e.1) e.2.1) init').length ≤ _
      omega
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact ⟨hpre.subset he1, hpre.subset he2⟩
      · exact hmem e' he'
    · intro v hv
      rcases hsub v hv with hv' | ⟨e', he', heq⟩
      · rcases (mem_addIfNew_iff _ _ _).mp hv' with hv'' | rfl
        · rcases (mem_addIfNew_iff _ _ _).mp hv'' with h0 | rfl
          · exact Or.inl h0
          · exact Or.inr ⟨e, List.mem_cons_self, Or.inl rfl⟩
        · exact Or.inr ⟨e, List.mem_cons_self, Or.inr rfl⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', heq⟩

private theorem activeVerts_prefix (E : List (ℕ × ℕ × ℕ)) (s t : ℕ) :
    [s, t] <+: activeVerts E s t :=
  (foldl_active_props E [s, t]).1

theorem activeVerts_length_ge (E : List (ℕ × ℕ × ℕ)) (s t : ℕ) :
    2 ≤ (activeVerts E s t).length :=
  (activeVerts_prefix E s t).length_le

private theorem activeVerts_length_le (E : List (ℕ × ℕ × ℕ)) (s t : ℕ) :
    (activeVerts E s t).length ≤ 2 * E.length + 2 := by
  have := (foldl_active_props E [s, t]).2.1
  unfold activeVerts
  simp only [List.length_cons, List.length_nil] at this
  omega

private theorem activeVerts_nodup (E : List (ℕ × ℕ × ℕ)) {s t : ℕ} (hst : s ≠ t) :
    (activeVerts E s t).Nodup :=
  (foldl_active_props E [s, t]).2.2.1 (by simp [hst])

private theorem activeVerts_getElem_zero (E : List (ℕ × ℕ × ℕ)) (s t : ℕ)
    (h : 0 < (activeVerts E s t).length := by have := activeVerts_length_ge E s t; omega) :
    (activeVerts E s t)[0] = s := by
  obtain ⟨r, hr⟩ := activeVerts_prefix E s t
  simp [← hr]

private theorem activeVerts_getElem_one (E : List (ℕ × ℕ × ℕ)) (s t : ℕ)
    (h : 1 < (activeVerts E s t).length := by have := activeVerts_length_ge E s t; omega) :
    (activeVerts E s t)[1] = t := by
  obtain ⟨r, hr⟩ := activeVerts_prefix E s t
  simp [← hr]

private theorem mem_activeVerts_of_mem_edges (E : List (ℕ × ℕ × ℕ)) (s t : ℕ)
    {e : ℕ × ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ activeVerts E s t ∧ e.2.1 ∈ activeVerts E s t :=
  (foldl_active_props E [s, t]).2.2.2.1 e he

private theorem lt_of_mem_activeVerts {n s t K : ℕ} {E : List (ℕ × ℕ × ℕ)}
    (hWF : WellFormedInst (n, E, s, t, K)) {v : ℕ} (hv : v ∈ activeVerts E s t) :
    v < n := by
  rcases (foldl_active_props E [s, t]).2.2.2.2 v hv with hv0 | ⟨e, he, rfl | rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv0
    rcases hv0 with rfl | rfl
    · exact hWF.2.1
    · exact hWF.2.2.1
  · exact (hWF.1 e he).1
  · exact (hWF.1 e he).2.1

/-! ### Compressed capacity matrix and equivalence with `HasFlow` -/

def compCap (E : List (ℕ × ℕ × ℕ)) (vs : List ℕ) (u v : Fin vs.length) : ℕ :=
  (E.map fun e => if e.1 = vs[u] ∧ e.2.1 = vs[v] then e.2.2 else 0).sum

theorem compCap_eq (E : List (ℕ × ℕ × ℕ)) (vs : List ℕ) (u v : Fin vs.length) :
    compCap E vs u v = (E.map fun e => if e.1 = vs[u] ∧ e.2.1 = vs[v] then e.2.2 else 0).sum := by
  rfl

private theorem sum_range_getD {α : Type*} (l : List α) (d : α) (f : α → ℕ) :
    (Finset.range l.length).sum (fun j => f (l.getD j d)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.sum_cons, ih, add_comm]

private theorem sum_fin_ite_nodup {vs : List ℕ} (hnd : vs.Nodup) {x : ℕ} (hx : x ∈ vs) (c : ℕ) :
    (∑ w : Fin vs.length, if x = vs[w] then c else 0) = c := by
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  let w0 : Fin vs.length := ⟨k, hk⟩
  rw [Finset.sum_eq_single w0]
  · simp [w0, hkx]
  · intro w _ hne
    have hne' : x ≠ vs[w] := fun heq =>
      hne (List.nodup_iff_injective_getElem.mp hnd (heq.symm.trans hkx.symm))
    exact ite_eq_right fun h => absurd h hne'
  · intro habs
    exact absurd (Finset.mem_univ w0) habs

private theorem compCap_eq_range (E : List (ℕ × ℕ × ℕ)) (vs : List ℕ) (u v : Fin vs.length) :
    compCap E vs u v = (Finset.range E.length).sum (fun j =>
      if (E.getD j (0, 0, 0)).1 = vs[u] ∧ (E.getD j (0, 0, 0)).2.1 = vs[v]
      then (E.getD j (0, 0, 0)).2.2 else 0) :=
  (sum_range_getD E (0, 0, 0) _).symm

private theorem hasFlow_iff_edmondsKarp {n s t K : ℕ} {E : List (ℕ × ℕ × ℕ)}
    (hWF : WellFormedInst (n, E, s, t, K)) :
    let vs := activeVerts E s t
    let hV : 2 ≤ vs.length := activeVerts_length_ge E s t
    let src : Fin vs.length := ⟨0, by omega⟩
    let snk : Fin vs.length := ⟨1, by omega⟩
    HasFlow (n, E, s, t, K) ↔
      (K : ℤ) ≤ EdmondsKarp.flowValue src
        (EdmondsKarp.edmondsKarp (compCap E vs) src snk) := by
  intro vs hV src snk
  have hnd : vs.Nodup := activeVerts_nodup E hWF.2.2.2
  have hsrc : vs[src] = s := activeVerts_getElem_zero E s t
  have hsnk : vs[snk] = t := activeVerts_getElem_one E s t
  have hst : src ≠ snk := by
    intro h
    have := congrArg Fin.val h
    simp [src, snk] at this
  constructor
  · rintro ⟨flow, hlen, hcap, hcons, hval⟩
    by_cases hK0 : K = 0
    · subst hK0
      have h0 := edmondsKarp_maximal (compCap E vs) hst (zeroFlow vs.length)
        (zeroFlow_feasible (compCap E vs) src snk)
      simpa [flowValue, zeroFlow] using h0
    · let pos (u v : Fin vs.length) : ℕ :=
        (Finset.range E.length).sum fun j =>
          if (E.getD j (0, 0, 0)).1 = vs[u] ∧ (E.getD j (0, 0, 0)).2.1 = vs[v]
          then flow.getD j 0 else 0
      let g : Flow vs.length := fun u v => (pos u v : ℤ) - (pos v u : ℤ)
      have hout (u : Fin vs.length) :
          (∑ v : Fin vs.length, pos u v) = (Finset.range E.length).sum fun j =>
            if (E.getD j (0, 0, 0)).1 = vs[u] then flow.getD j 0 else 0 := by
        simp only [pos]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < E.length := Finset.mem_range.mp hj
        have hmem : E.getD j (0, 0, 0) ∈ E := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          exact List.getElem_mem hjlt
        have hv2 : (E.getD j (0, 0, 0)).2.1 ∈ vs := (mem_activeVerts_of_mem_edges E s t hmem).2
        by_cases h1 : (E.getD j (0, 0, 0)).1 = vs[u]
        · simpa only [h1, true_and, ↓reduceIte] using sum_fin_ite_nodup hnd hv2 (flow.getD j 0)
        · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hin (v : Fin vs.length) :
          (∑ u : Fin vs.length, pos u v) = (Finset.range E.length).sum fun j =>
            if (E.getD j (0, 0, 0)).2.1 = vs[v] then flow.getD j 0 else 0 := by
        simp only [pos]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < E.length := Finset.mem_range.mp hj
        have hmem : E.getD j (0, 0, 0) ∈ E := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          exact List.getElem_mem hjlt
        have hv1 : (E.getD j (0, 0, 0)).1 ∈ vs := (mem_activeVerts_of_mem_edges E s t hmem).1
        by_cases h2 : (E.getD j (0, 0, 0)).2.1 = vs[v]
        · simpa only [h2, and_true, ↓reduceIte] using sum_fin_ite_nodup hnd hv1 (flow.getD j 0)
        · simp only [h2, and_false, ↓reduceIte, Finset.sum_const_zero]
      have hfeas : IsFeasible (compCap E vs) src snk g := by
        refine ⟨fun u v => by simp [g], fun u v => ?_, fun u hus hut => ?_⟩
        · have hle : pos u v ≤ compCap E vs u v := by
            rw [compCap_eq_range]
            refine Finset.sum_le_sum fun j hj => ?_
            split
            · exact hcap j (Finset.mem_range.mp hj)
            · exact Nat.zero_le _
          simp only [g]
          omega
        · simp only [flowValue, g, Finset.sum_sub_distrib, ← Nat.cast_sum]
          rw [hout u, hin u]
          have hu_lt : vs[u] < n := lt_of_mem_activeVerts hWF (List.getElem_mem u.isLt)
          have hu_s : vs[u] ≠ s := fun heq =>
            hus (List.nodup_iff_injective_getElem.mp hnd (heq.trans hsrc.symm))
          have hu_t : vs[u] ≠ t := fun heq =>
            hut (List.nodup_iff_injective_getElem.mp hnd (heq.trans hsnk.symm))
          have hc := hcons vs[u] hu_lt hu_s hu_t
          dsimp only at hc
          omega
      have hmax := edmondsKarp_maximal (compCap E vs) hst g hfeas
      have hgv : (K : ℤ) ≤ flowValue src g := by
        simp only [flowValue, g, Finset.sum_sub_distrib, ← Nat.cast_sum]
        rw [hout src, hin src, hsrc]
        dsimp only at hval
        omega
      exact le_trans hgv hmax
  · intro hge
    let f := edmondsKarp (compCap E vs) src snk
    have hfeas : IsFeasible (compCap E vs) src snk f := edmondsKarp_feasible (compCap E vs) src snk
    let p (u v : Fin vs.length) : ℕ := (f u v).toNat
    have hp_diff (u v : Fin vs.length) : (p u v : ℤ) - (p v u : ℤ) = f u v := by
      have hsk := hfeas.1 u v
      simp only [p]
      omega
    have hp_cap (u v : Fin vs.length) : p u v ≤ compCap E vs u v := by
      have hc := hfeas.2.1 u v
      simp only [p]
      omega
    let edgeFlow (j : ℕ) : ℕ :=
      let e := E.getD j (0, 0, 0)
      let target := ∑ u : Fin vs.length, ∑ v : Fin vs.length,
        if vs[u] = e.1 ∧ vs[v] = e.2.1 then p u v else 0
      let prev := ((E.take j).map fun e' =>
        if e'.1 = e.1 ∧ e'.2.1 = e.2.1 then e'.2.2 else 0).sum
      min e.2.2 (target - prev)
    let flow : List ℕ := (List.range E.length).map edgeFlow
    have hflow_getD (j : ℕ) (hj : j < E.length) : flow.getD j 0 = edgeFlow j := by
      simp [flow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    have hpref (u v : Fin vs.length) (k : ℕ) (hk : k ≤ E.length) :
        (Finset.range k).sum (fun j =>
          if (E.getD j (0, 0, 0)).1 = vs[u] ∧ (E.getD j (0, 0, 0)).2.1 = vs[v]
          then edgeFlow j else 0) =
        min (p u v) (((E.take k).map fun e' =>
          if e'.1 = vs[u] ∧ e'.2.1 = vs[v] then e'.2.2 else 0).sum) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hklt : k < E.length := by omega
        rw [Finset.sum_range_succ, ih (by omega), List.take_succ_eq_append_getElem hklt,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
        by_cases hm : E[k].1 = vs[u] ∧ E[k].2.1 = vs[v]
        · obtain ⟨hm1, hm2⟩ := hm
          have htgt : (∑ u' : Fin vs.length, ∑ v' : Fin vs.length,
              if vs[u'] = E[k].1 ∧ vs[v'] = E[k].2.1 then p u' v' else 0) = p u v := by
            rw [Finset.sum_eq_single u]
            · rw [Finset.sum_eq_single v]
              · simp [hm1, hm2]
              · intro v' _ hne
                have hne' : vs[v'] ≠ E[k].2.1 := fun heq =>
                  hne (List.nodup_iff_injective_getElem.mp hnd (heq.trans hm2))
                exact ite_eq_right fun h => absurd h.2 hne'
              · intro h; exact absurd (Finset.mem_univ v) h
            · intro u' _ hne
              refine Finset.sum_eq_zero fun v' _ => ?_
              have hne' : vs[u'] ≠ E[k].1 := fun heq =>
                hne (List.nodup_iff_injective_getElem.mp hnd (heq.trans hm1))
              exact ite_eq_right fun h => absurd h.1 hne'
            · intro h; exact absurd (Finset.mem_univ u) h
          have hek : edgeFlow k = min E[k].2.2 (p u v - ((E.take k).map fun e' =>
              if e'.1 = vs[u] ∧ e'.2.1 = vs[v] then e'.2.2 else 0).sum) := by
            simp only [edgeFlow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt,
              Option.getD_some]
            rw [htgt, hm1, hm2]
          simp only [hm1, hm2, and_self, ↓reduceIte, hek]
          omega
        · simp only [hm, ↓reduceIte, add_zero]
    have hpair_sum (u v : Fin vs.length) :
        (Finset.range E.length).sum (fun j =>
          if (E.getD j (0, 0, 0)).1 = vs[u] ∧ (E.getD j (0, 0, 0)).2.1 = vs[v]
          then flow.getD j 0 else 0) = p u v := by
      have heq : (Finset.range E.length).sum (fun j =>
          if (E.getD j (0, 0, 0)).1 = vs[u] ∧ (E.getD j (0, 0, 0)).2.1 = vs[v]
          then flow.getD j 0 else 0) =
        (Finset.range E.length).sum (fun j =>
          if (E.getD j (0, 0, 0)).1 = vs[u] ∧ (E.getD j (0, 0, 0)).2.1 = vs[v]
          then edgeFlow j else 0) :=
        Finset.sum_congr rfl fun j hj => by rw [hflow_getD j (Finset.mem_range.mp hj)]
      rw [heq, hpref u v E.length le_rfl, List.take_length]
      exact min_eq_left (hp_cap u v)
    have hout_eq (u : Fin vs.length) :
        (Finset.range E.length).sum (fun j =>
          if (E.getD j (0, 0, 0)).1 = vs[u] then flow.getD j 0 else 0) =
        ∑ v : Fin vs.length, p u v := by
      have h1 : (∑ v : Fin vs.length, p u v) =
          ∑ v : Fin vs.length, (Finset.range E.length).sum (fun j =>
            if (E.getD j (0, 0, 0)).1 = vs[u] ∧ (E.getD j (0, 0, 0)).2.1 = vs[v]
            then flow.getD j 0 else 0) :=
        Finset.sum_congr rfl fun v _ => (hpair_sum u v).symm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < E.length := Finset.mem_range.mp hj
      have hmem : E.getD j (0, 0, 0) ∈ E := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
        exact List.getElem_mem hjlt
      have hv2 : (E.getD j (0, 0, 0)).2.1 ∈ vs := (mem_activeVerts_of_mem_edges E s t hmem).2
      by_cases h1 : (E.getD j (0, 0, 0)).1 = vs[u]
      · simpa only [h1, true_and, ↓reduceIte] using (sum_fin_ite_nodup hnd hv2 (flow.getD j 0)).symm
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hin_eq (v : Fin vs.length) :
        (Finset.range E.length).sum (fun j =>
          if (E.getD j (0, 0, 0)).2.1 = vs[v] then flow.getD j 0 else 0) =
        ∑ u : Fin vs.length, p u v := by
      have h1 : (∑ u : Fin vs.length, p u v) =
          ∑ u : Fin vs.length, (Finset.range E.length).sum (fun j =>
            if (E.getD j (0, 0, 0)).1 = vs[u] ∧ (E.getD j (0, 0, 0)).2.1 = vs[v]
            then flow.getD j 0 else 0) :=
        Finset.sum_congr rfl fun u _ => (hpair_sum u v).symm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < E.length := Finset.mem_range.mp hj
      have hmem : E.getD j (0, 0, 0) ∈ E := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
        exact List.getElem_mem hjlt
      have hv1 : (E.getD j (0, 0, 0)).1 ∈ vs := (mem_activeVerts_of_mem_edges E s t hmem).1
      by_cases h2 : (E.getD j (0, 0, 0)).2.1 = vs[v]
      · simpa only [h2, and_true, ↓reduceIte] using (sum_fin_ite_nodup hnd hv1 (flow.getD j 0)).symm
      · simp only [h2, and_false, ↓reduceIte, Finset.sum_const_zero]
    refine ⟨flow, by simp [flow], fun j hj => ?_, fun v _ hvs hvt => ?_, ?_⟩
    · rw [hflow_getD j hj]
      exact min_le_left _ _
    · by_cases hmem : v ∈ vs
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
        let u : Fin vs.length := ⟨k, hk⟩
        have hin' := hin_eq u
        have hout' := hout_eq u
        change (Finset.range E.length).sum (fun j =>
            if (E.getD j (0, 0, 0)).2.1 = vs[k] then flow.getD j 0 else 0) =
          ∑ w : Fin vs.length, p w u at hin'
        change (Finset.range E.length).sum (fun j =>
            if (E.getD j (0, 0, 0)).1 = vs[k] then flow.getD j 0 else 0) =
          ∑ w : Fin vs.length, p u w at hout'
        dsimp only
        rw [hin', hout']
        have hus : u ≠ src := fun h => by
          have hk0 : k = 0 := congrArg Fin.val h
          subst hk0
          exact hvs hsrc
        have hut : u ≠ snk := fun h => by
          have hk1 : k = 1 := congrArg Fin.val h
          subst hk1
          exact hvt hsnk
        have hc := hfeas.2.2 u hus hut
        have hdiff : ((∑ w : Fin vs.length, p u w : ℕ) : ℤ) -
            ((∑ w : Fin vs.length, p w u : ℕ) : ℤ) = 0 := by
          rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
          simpa [flowValue, hp_diff] using hc
        omega
      · have h1 : (Finset.range E.length).sum (fun j =>
            if (E.getD j (0, 0, 0)).2.1 = v then flow.getD j 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : j < E.length := Finset.mem_range.mp hj
          have hm : E.getD j (0, 0, 0) ∈ E := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
            exact List.getElem_mem hjlt
          have hne : (E.getD j (0, 0, 0)).2.1 ≠ v := fun heq =>
            hmem (heq ▸ (mem_activeVerts_of_mem_edges E s t hm).2)
          exact ite_eq_right fun h => absurd h hne
        have h2 : (Finset.range E.length).sum (fun j =>
            if (E.getD j (0, 0, 0)).1 = v then flow.getD j 0 else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : j < E.length := Finset.mem_range.mp hj
          have hm : E.getD j (0, 0, 0) ∈ E := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
            exact List.getElem_mem hjlt
          have hne : (E.getD j (0, 0, 0)).1 ≠ v := fun heq =>
            hmem (heq ▸ (mem_activeVerts_of_mem_edges E s t hm).1)
          exact ite_eq_right fun h => absurd h hne
        dsimp only
        rw [h1, h2]
    · have hout' := hout_eq src
      have hin' := hin_eq src
      rw [hsrc] at hout' hin'
      dsimp only
      rw [hout', hin']
      have hdiff : ((∑ w : Fin vs.length, p src w : ℕ) : ℤ) -
          ((∑ w : Fin vs.length, p w src : ℕ) : ℤ) =
          flowValue src (edmondsKarp (compCap E vs) src snk) := by
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        simp [flowValue, hp_diff, f]
      omega

/-! ### Stopping `EdmondsKarp.step` after at most `(V^3 - V) / 4` iterations -/

private theorem run_eq_iterate_step {V : ℕ} (cap : Fin V → Fin V → ℕ)
    {src snk : Fin V} (hst : src ≠ snk) (k : ℕ) (f : Flow V) :
    EdmondsKarp.run cap src snk k f = (EdmondsKarp.step cap src snk)^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [EdmondsKarp.run, EdmondsKarp.step, hst, ↓reduceIte]
    cases hp : shortestPath (residualGraph cap f) src snk with
    | none =>
      have hfix : EdmondsKarp.step cap src snk f = f := by simp [EdmondsKarp.step, hp]
      rw [Function.iterate_fixed hfix]
    | some path =>
      exact ih _

private theorem step_fixed_of_not_reachable {V : ℕ} (cap : Fin V → Fin V → ℕ)
    {src snk : Fin V} {f : Flow V}
    (h : ¬ (residualGraph cap f).Reachable src snk) :
    EdmondsKarp.step cap src snk f = f := by
  have hp := (shortestPath_eq_none_iff_not_reachable _ _ _).mpr h
  simp [EdmondsKarp.step, hp]

theorem iterate_step_eq_edmondsKarp {V : ℕ} (cap : Fin V → Fin V → ℕ)
    {src snk : Fin V} (hst : src ≠ snk) {T : ℕ} (hT : (V ^ 3 - V) / 4 ≤ T) :
    (EdmondsKarp.step cap src snk)^[T] (zeroFlow V) =
      EdmondsKarp.edmondsKarp cap src snk := by
  obtain ⟨i, hi, hnot⟩ := exists_not_reachable_iterate_step (capacity := cap) hst (zeroFlow V)
  have hfix1 : EdmondsKarp.step cap src snk ((EdmondsKarp.step cap src snk)^[i] (zeroFlow V)) =
      (EdmondsKarp.step cap src snk)^[i] (zeroFlow V) :=
    step_fixed_of_not_reachable cap hnot
  let C := sourceCapacity cap src + 1
  have hek : edmondsKarp cap src snk = (EdmondsKarp.step cap src snk)^[C] (zeroFlow V) := by
    simp only [edmondsKarp, hst, ↓reduceIte, C]
    exact run_eq_iterate_step cap hst C (zeroFlow V)
  have hfix2 : EdmondsKarp.step cap src snk ((EdmondsKarp.step cap src snk)^[C] (zeroFlow V)) =
      (EdmondsKarp.step cap src snk)^[C] (zeroFlow V) := by
    rw [← hek]
    exact step_fixed_of_not_reachable cap (edmondsKarp_no_augmenting_path cap hst)
  have hconst1 : ∀ m, i ≤ m →
      (EdmondsKarp.step cap src snk)^[m] (zeroFlow V) =
        (EdmondsKarp.step cap src snk)^[i] (zeroFlow V) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hfix1]
  have hconst2 : ∀ m, C ≤ m →
      (EdmondsKarp.step cap src snk)^[m] (zeroFlow V) =
        (EdmondsKarp.step cap src snk)^[C] (zeroFlow V) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hfix2]
  rw [hek, hconst1 T (le_trans hi hT), ← hconst1 (max i C) (le_max_left _ _),
    hconst2 (max i C) (le_max_right _ _)]

private theorem iterate_step_feasible {V : ℕ} (cap : Fin V → Fin V → ℕ)
    (src snk : Fin V) (k : ℕ) :
    IsFeasible cap src snk ((EdmondsKarp.step cap src snk)^[k] (zeroFlow V)) := by
  induction k with
  | zero => exact zeroFlow_feasible cap src snk
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set f := (EdmondsKarp.step cap src snk)^[k] (zeroFlow V)
    unfold EdmondsKarp.step
    cases hp : shortestPath (residualGraph cap f) src snk with
    | none => exact ih
    | some path =>
      exact augment_pathBottleneck_feasible cap src snk f ih path (shortestPath_sound hp).1

/-! ### Natural-number residual-matrix representation of `EdmondsKarp.step` -/

abbrev ResMat (V : ℕ) := Fin V → Fin V → ℕ

def resOf {V : ℕ} (cap : Fin V → Fin V → ℕ) (f : Flow V) : ResMat V :=
  fun u v => ((cap u v : ℤ) - f u v).toNat

private theorem resOf_zeroFlow {V : ℕ} (cap : Fin V → Fin V → ℕ) :
    resOf cap (zeroFlow V) = cap := by
  funext u v
  simp [resOf, zeroFlow]

private theorem resOf_cast {V : ℕ} {cap : Fin V → Fin V → ℕ} {src snk : Fin V} {f : Flow V}
    (hf : IsFeasible cap src snk f) (u v : Fin V) :
    (resOf cap f u v : ℤ) = residualAmount cap f u v := by
  have hle := hf.2.1 u v
  simp only [resOf, residualAmount]
  omega

private theorem resOf_le_add {V : ℕ} {cap : Fin V → Fin V → ℕ} {src snk : Fin V} {f : Flow V}
    (hf : IsFeasible cap src snk f) (u v : Fin V) :
    resOf cap f u v ≤ cap u v + cap v u := by
  have hb := hf.capacity_bounds u v
  simp only [resOf]
  omega

private theorem residualGraph_edge_iff_resOf {V : ℕ} {cap : Fin V → Fin V → ℕ} {src snk : Fin V}
    {f : Flow V} (hf : IsFeasible cap src snk f) (u v : Fin V) :
    (residualGraph cap f).Edge u v ↔ 0 < resOf cap f u v := by
  rw [residualGraph_edge_iff]
  have hle := hf.2.1 u v
  simp only [resOf]
  omega

def distInit (V : ℕ) (snk : Fin V) (u : Fin V) : ℕ :=
  if u = snk then 0 else V

theorem distInit_eq (V : ℕ) (snk u : Fin V) :
    distInit V snk u = if u = snk then 0 else V := by rfl

def distRound (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (u : Fin V) : ℕ :=
  (List.finRange V).foldl
    (fun best w => if 0 < R u w ∧ d w < V then min best (d w + 1) else best) (d u)

theorem distRound_eq (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (u : Fin V) :
    distRound V R d u = (List.finRange V).foldl
      (fun best w => if 0 < R u w ∧ d w < V then min best (d w + 1) else best) (d u) := by rfl

def distTable (V : ℕ) (snk : Fin V) (R : ResMat V) : Fin V → ℕ :=
  (distRound V R)^[V] (distInit V snk)

theorem distTable_eq (V : ℕ) (snk : Fin V) (R : ResMat V) :
    distTable V snk R = (distRound V R)^[V] (distInit V snk) := by rfl

private theorem foldl_min_le_init {α : Type*} (l : List α) (g : α → ℕ → ℕ)
    (hg : ∀ a x, g a x ≤ x) (init : ℕ) :
    l.foldl (fun x a => g a x) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans (ih (g a init)) (hg a init)

theorem distRound_le (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (u : Fin V) :
    distRound V R d u ≤ d u :=
  foldl_min_le_init (List.finRange V) _
    (fun w x => by split <;> [exact min_le_left _ _; exact le_rfl]) (d u)

private theorem distRound_le_step (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (u w : Fin V)
    (he : 0 < R u w) (hw : d w < V) :
    distRound V R d u ≤ d w + 1 := by
  have aux : ∀ (l : List (Fin V)) (init : ℕ), w ∈ l →
      l.foldl (fun best v => if 0 < R u v ∧ d v < V then min best (d v + 1) else best) init ≤
        d w + 1 := by
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons a l ih =>
      intro init hm
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · have h1 := foldl_min_le_init l
          (fun v best => if 0 < R u v ∧ d v < V then min best (d v + 1) else best)
          (fun v x => by split <;> [exact min_le_left _ _; exact le_rfl])
          (if 0 < R u w ∧ d w < V then min init (d w + 1) else init)
        simp only [he, hw, and_self, ↓reduceIte] at h1 ⊢
        exact le_trans h1 (min_le_right _ _)
      · exact ih _ hm'
  exact aux (List.finRange V) (d u) (List.mem_finRange w)

private theorem distRound_cases (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (u : Fin V) :
    distRound V R d u = d u ∨
      ∃ w : Fin V, 0 < R u w ∧ d w < V ∧ distRound V R d u = d w + 1 := by
  have aux : ∀ (l : List (Fin V)) (init : ℕ),
      l.foldl (fun best v => if 0 < R u v ∧ d v < V then min best (d v + 1) else best) init =
        init ∨
      ∃ w ∈ l, 0 < R u w ∧ d w < V ∧
        l.foldl (fun best v => if 0 < R u v ∧ d v < V then min best (d v + 1) else best) init =
          d w + 1 := by
    intro l
    induction l with
    | nil => intro init; exact Or.inl rfl
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons]
      set nxt := if 0 < R u a ∧ d a < V then min init (d a + 1) else init
      rcases ih nxt with h | ⟨w, hw, hr, hd, heq⟩
      · rw [h]
        by_cases ha : 0 < R u a ∧ d a < V
        · simp only [nxt, ha, and_self, ↓reduceIte]
          by_cases hle : init ≤ d a + 1
          · exact Or.inl (min_eq_left hle)
          · exact Or.inr ⟨a, List.mem_cons_self, ha.1, ha.2, min_eq_right (by omega)⟩
        · exact Or.inl (by simp [nxt, ha])
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hr, hd, heq⟩
  rcases aux (List.finRange V) (d u) with h | ⟨w, -, hr, hd, heq⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, hr, hd, heq⟩

private theorem distTable_sound_complete {V : ℕ} {cap : Fin V → Fin V → ℕ} {src snk : Fin V}
    {f : Flow V} (hf : IsFeasible cap src snk f) (r : ℕ) (u : Fin V) :
    ((distRound V (resOf cap f))^[r] (distInit V snk) u ≤ V) ∧
    (((distRound V (resOf cap f))^[r] (distInit V snk) u < V) →
      (residualGraph cap f).Walk ((distRound V (resOf cap f))^[r] (distInit V snk) u) u snk) ∧
    (∀ k ≤ r, k < V → (residualGraph cap f).Walk k u snk →
      (distRound V (resOf cap f))^[r] (distInit V snk) u ≤ k) := by
  induction r generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, distInit]
    refine ⟨by split <;> omega, ?_, ?_⟩
    · intro hlt
      by_cases hus : u = snk
      · subst hus
        simp
      · simp [hus] at hlt
    · intro k hk _ hw
      obtain rfl : k = 0 := by omega
      have hus : u = snk := DirectedAdjacency.walk_zero_iff.mp hw
      simp [hus]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    set d := (distRound V (resOf cap f))^[r] (distInit V snk)
    have hle_prev := distRound_le V (resOf cap f) d u
    refine ⟨le_trans hle_prev (ih u).1, ?_, ?_⟩
    · intro hlt
      rcases distRound_cases V (resOf cap f) d u with heq | ⟨w, hrew, hdw, heq⟩
      · rw [heq] at hlt ⊢
        exact (ih u).2.1 hlt
      · rw [heq]
        have hedge : (residualGraph cap f).Edge u w :=
          (residualGraph_edge_iff_resOf hf u w).mpr hrew
        exact DirectedAdjacency.walk_succ_iff.mpr ⟨w, hedge, (ih w).2.1 hdw⟩
    · intro k hk hkV hw
      by_cases hkr : k ≤ r
      · exact le_trans hle_prev ((ih u).2.2 k hkr hkV hw)
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨w, hedge, hw'⟩ := DirectedAdjacency.walk_succ_iff.mp hw
        have hrew : 0 < resOf cap f u w := (residualGraph_edge_iff_resOf hf u w).mp hedge
        have hdw : d w ≤ k' := (ih w).2.2 k' (by omega) (by omega) hw'
        exact le_trans (distRound_le_step V (resOf cap f) d u w hrew (by omega)) (by omega)

private theorem distTable_eq_bfs {V : ℕ} {cap : Fin V → Fin V → ℕ} {src snk : Fin V}
    {f : Flow V} (hf : IsFeasible cap src snk f) (u : Fin V) :
    (bfs (residualGraph cap f).transpose snk).distance u =
      if distTable V snk (resOf cap f) u < V then some (distTable V snk (resOf cap f) u)
      else none := by
  set d := distTable V snk (resOf cap f) u
  have hspec := distTable_sound_complete hf V u
  change d ≤ V ∧ (d < V → (residualGraph cap f).Walk d u snk) ∧
    (∀ k ≤ V, k < V → (residualGraph cap f).Walk k u snk → d ≤ k) at hspec
  by_cases hlt : d < V
  · simp only [hlt, ↓reduceIte]
    apply (distance_eq_some_iff_shortest _ _ _ _).mpr
    refine ⟨DirectedAdjacency.walk_transpose_iff.mpr (hspec.2.1 hlt), ?_⟩
    intro shorter hw
    have hw' : (residualGraph cap f).Walk shorter u snk :=
      DirectedAdjacency.walk_transpose_iff.mp hw
    by_cases hs : shorter < V
    · exact hspec.2.2 shorter (by omega) hs hw'
    · omega
  · simp only [hlt, ↓reduceIte]
    cases hbfs : (bfs (residualGraph cap f).transpose snk).distance u with
    | none => rfl
    | some k =>
      exfalso
      have hreach : (residualGraph cap f).Reachable u snk :=
        DirectedAdjacency.reachable_transpose_iff.mp
          ((distance_present_iff_reachable _ _ _).mp ⟨k, hbfs⟩)
      obtain ⟨p, hp⟩ := (shortestPath_present_iff_reachable (residualGraph cap f) u snk).mpr hreach
      obtain ⟨hP, dist, _, hplen⟩ := shortestPath_sound hp
      have hlenV : p.length ≤ V := length_le_of_shortestPath hp
      have hw : (residualGraph cap f).Walk dist u snk := hP.1.relatesInSteps hplen
      have hdle : d ≤ dist := hspec.2.2 dist (by omega) (by omega) hw
      omega

def nextVert (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (rem : ℕ) (cur : Fin V) : Fin V :=
  ((List.finRange V).find? fun w => decide (0 < R cur w ∧ d w = rem)).getD cur

theorem nextVert_eq (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (rem : ℕ) (cur : Fin V) :
    nextVert V R d rem cur =
      ((List.finRange V).find? fun w => decide (0 < R cur w ∧ d w = rem)).getD cur := by rfl

def pathFromRes (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) : ℕ → Fin V → List (Fin V)
  | 0, cur => [cur]
  | rem + 1, cur => cur :: pathFromRes V R d rem (nextVert V R d rem cur)

theorem pathFromRes_zero (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (cur : Fin V) :
    pathFromRes V R d 0 cur = [cur] := by rfl

theorem pathFromRes_succ (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (rem : ℕ) (cur : Fin V) :
    pathFromRes V R d (rem + 1) cur =
      cur :: pathFromRes V R d rem (nextVert V R d rem cur) := by rfl

def pathIterStep (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) :
    Fin V × ℕ × List (Fin V) → Fin V × ℕ × List (Fin V)
  | (cur, 0, p) => (cur, 0, p)
  | (cur, rem + 1, p) =>
    let nxt := nextVert V R d rem cur
    (nxt, rem, p ++ [nxt])

theorem pathIterStep_succ (V : ℕ) (R : ResMat V) (d : Fin V → ℕ) (cur : Fin V) (rem : ℕ)
    (p : List (Fin V)) :
    pathIterStep V R d (cur, rem + 1, p) =
      (nextVert V R d rem cur, rem, p ++ [nextVert V R d rem cur]) := by rfl

theorem pathIterStep_iterate (V : ℕ) (R : ResMat V) (d : Fin V → ℕ)
    (rem : ℕ) (cur : Fin V) (p : List (Fin V)) :
    ((pathIterStep V R d)^[rem] (cur, rem, p)).2.2 =
      p ++ (pathFromRes V R d rem cur).tail := by
  induction rem generalizing cur p with
  | zero => simp [pathFromRes]
  | succ rem ih =>
    rw [Function.iterate_succ_apply]
    simp only [pathIterStep, ih, pathFromRes, List.tail_cons]
    cases rem with
    | zero => simp [pathFromRes]
    | succ rem' => simp [pathFromRes]

private theorem pathFromDistances_eq_pathFromRes {V : ℕ} {cap : Fin V → Fin V → ℕ}
    {src snk : Fin V} {f : Flow V} (hf : IsFeasible cap src snk f) :
    ∀ (rem : ℕ) (cur : Fin V) (path : List (Fin V)), rem < V →
      pathFromDistances (residualGraph cap f)
        (bfs (residualGraph cap f).transpose snk).distance snk rem cur = some path →
      path = pathFromRes V (resOf cap f) (distTable V snk (resOf cap f)) rem cur
  | 0, cur, path, _, h => by
    simp only [pathFromDistances] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst path
      rfl
    · simp at h
  | rem + 1, cur, path, hlt, h => by
    simp only [pathFromDistances] at h
    have hadj : (residualGraph cap f).adjacency cur =
        (List.finRange V).filter fun v => decide (f cur v < (cap cur v : ℤ)) := rfl
    rw [hadj, List.find?_filter] at h
    have hpred : (fun w : Fin V => decide (decide (f cur w < (cap cur w : ℤ)) = true ∧
        ((bfs (residualGraph cap f).transpose snk).distance w == some rem) = true)) =
      (fun w : Fin V => decide (0 < resOf cap f cur w ∧
        distTable V snk (resOf cap f) w = rem)) := by
      funext w
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq,
        distTable_eq_bfs hf w]
      have hedge : f cur w < (cap cur w : ℤ) ↔ 0 < resOf cap f cur w := by
        rw [← residualGraph_edge_iff, residualGraph_edge_iff_resOf hf]
      rw [hedge]
      constructor
      · rintro ⟨h1, h2⟩
        split at h2
        · exact ⟨h1, Option.some.inj h2⟩
        · simp at h2
      · rintro ⟨h1, h2⟩
        have hremV : rem < V := by omega
        simp [h1, h2, hremV]
    rw [hpred] at h
    cases hfind : (List.finRange V).find?
        (fun w => decide (0 < resOf cap f cur w ∧ distTable V snk (resOf cap f) w = rem)) with
    | none =>
      rw [hfind] at h
      simp at h
    | some nxt =>
      rw [hfind] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨tail, htail, rfl⟩ := h
      have hnxt : nextVert V (resOf cap f) (distTable V snk (resOf cap f)) rem cur = nxt := by
        unfold nextVert
        rw [hfind]
        rfl
      rw [pathFromRes, hnxt,
        pathFromDistances_eq_pathFromRes hf rem nxt tail (by omega) htail]

def resBottleneck {V : ℕ} (R : ResMat V) : List (Fin V) → ℕ
  | [] | [_] => 0
  | [u, v] => R u v
  | u :: v :: w :: rest => min (R u v) (resBottleneck R (v :: w :: rest))

theorem resBottleneck_pair {V : ℕ} (R : ResMat V) (u v : Fin V) :
    resBottleneck R [u, v] = R u v := by rfl

theorem resBottleneck_cons_cons_cons {V : ℕ} (R : ResMat V) (u v w : Fin V) (rest : List (Fin V)) :
    resBottleneck R (u :: v :: w :: rest) = min (R u v) (resBottleneck R (v :: w :: rest)) := by
  rfl

private theorem resBottleneck_cast {V : ℕ} {cap : Fin V → Fin V → ℕ} {src snk : Fin V} {f : Flow V}
    (hf : IsFeasible cap src snk f) :
    ∀ p : List (Fin V), (resBottleneck (resOf cap f) p : ℤ) = pathBottleneck cap f p
  | [] => rfl
  | [_] => rfl
  | [u, v] => resOf_cast hf u v
  | u :: v :: w :: rest => by
    have h1 := resOf_cast hf u v
    have h2 := resBottleneck_cast hf (v :: w :: rest)
    simp only [resBottleneck, pathBottleneck, ← h1, ← h2]
    omega

def resUpdate {V : ℕ} (R : ResMat V) (p : List (Fin V)) (b : ℕ) : ResMat V :=
  fun u v =>
    if (u, v) ∈ pathEdges p then R u v - b
    else if (v, u) ∈ pathEdges p then R u v + b
    else R u v

theorem resUpdate_eq {V : ℕ} (R : ResMat V) (p : List (Fin V)) (b : ℕ) (u v : Fin V) :
    resUpdate R p b u v =
      if (u, v) ∈ pathEdges p then R u v - b
      else if (v, u) ∈ pathEdges p then R u v + b
      else R u v := by rfl

def resStep (V : ℕ) (src snk : Fin V) (R : ResMat V) : ResMat V :=
  let d := distTable V snk R
  if d src < V then
    let p := pathFromRes V R d (d src) src
    resUpdate R p (resBottleneck R p)
  else R

theorem resStep_eq (V : ℕ) (src snk : Fin V) (R : ResMat V) :
    resStep V src snk R =
      let d := distTable V snk R
      if d src < V then
        let p := pathFromRes V R d (d src) src
        resUpdate R p (resBottleneck R p)
      else R := by rfl

private theorem edgeDelta_neg_one_of_rev {V : Type*} [DecidableEq V] {p : List V}
    (hnd : p.Nodup) {u v : V} (h : (v, u) ∈ pathEdges p) :
    edgeDelta p u v = -1 := by
  have h1 := edgeDelta_eq_one_of_mem hnd h
  rw [edgeDelta_swap p v u, h1]

private theorem edgeDelta_zero_of_neither {V : Type*} [DecidableEq V] {p : List V}
    (hnd : p.Nodup) {u v : V} (h1 : (u, v) ∉ pathEdges p) (h2 : (v, u) ∉ pathEdges p) :
    edgeDelta p u v = 0 := by
  induction p with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      have hnd' := List.nodup_cons.mp hnd
      have hxy : ¬ (u = x ∧ v = y) := fun ⟨hu, hv⟩ => h1 (by simp [pathEdges, hu, hv])
      have hyx : ¬ (u = y ∧ v = x) := fun ⟨hu, hv⟩ => h2 (by simp [pathEdges, hu, hv])
      have h1' : (u, v) ∉ pathEdges (y :: l) := fun hm => h1 (by simp [pathEdges, hm])
      have h2' : (v, u) ∉ pathEdges (y :: l) := fun hm => h2 (by simp [pathEdges, hm])
      simp only [edgeDelta, localDelta, hxy, hyx, ↓reduceIte, sub_self, zero_add]
      exact ih hnd'.2 h1' h2'

private theorem resBottleneck_le_of_mem {V : ℕ} (R : ResMat V) :
    ∀ {p : List (Fin V)} {u v : Fin V}, (u, v) ∈ pathEdges p → resBottleneck R p ≤ R u v
  | [], _, _, h => by simp [pathEdges] at h
  | [_], _, _, h => by simp [pathEdges] at h
  | [x, y], u, v, h => by
    simp only [pathEdges, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact le_rfl
  | x :: y :: z :: rest, u, v, h => by
    change (u, v) ∈ (x, y) :: pathEdges (y :: z :: rest) at h
    rcases List.mem_cons.mp h with heq | h'
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (resBottleneck_le_of_mem R h')

theorem resStep_resOf {V : ℕ} {cap : Fin V → Fin V → ℕ} {src snk : Fin V}
    {f : Flow V} (hf : IsFeasible cap src snk f) :
    resStep V src snk (resOf cap f) = resOf cap (EdmondsKarp.step cap src snk f) := by
  unfold resStep EdmondsKarp.step shortestPath
  dsimp only
  have hbfs := distTable_eq_bfs hf src
  rw [hbfs]
  by_cases hlt : distTable V snk (resOf cap f) src < V
  · simp only [hlt, ↓reduceIte]
    have hreach : (residualGraph cap f).Reachable src snk := by
      have hd : (bfs (residualGraph cap f).transpose snk).distance src =
          some (distTable V snk (resOf cap f) src) := by simp [hbfs, hlt]
      exact DirectedAdjacency.reachable_transpose_iff.mp
        ((distance_present_iff_reachable _ _ _).mp ⟨_, hd⟩)
    obtain ⟨p, hp⟩ := (shortestPath_present_iff_reachable (residualGraph cap f) src snk).mpr hreach
    have hp' : pathFromDistances (residualGraph cap f)
        (bfs (residualGraph cap f).transpose snk).distance snk
        (distTable V snk (resOf cap f) src) src = some p := by
      simp only [shortestPath, hbfs, hlt, ↓reduceIte] at hp
      exact hp
    rw [hp']
    have hpeq := pathFromDistances_eq_pathFromRes hf _ src p hlt hp'
    subst p
    set q := pathFromRes V (resOf cap f) (distTable V snk (resOf cap f))
      (distTable V snk (resOf cap f) src) src
    have hnd : q.Nodup := (shortestPath_sound hp).1.2
    funext u v
    dsimp only
    have hrc := resOf_cast hf u v
    have hbc := resBottleneck_cast hf q
    change resUpdate (resOf cap f) q (resBottleneck (resOf cap f) q) u v =
      resOf cap (augment f q (pathBottleneck cap f q)) u v
    rw [← hbc]
    unfold resUpdate resOf augment
    simp only [resOf, residualAmount] at hrc ⊢
    by_cases h1 : (u, v) ∈ pathEdges q
    · simp only [h1, ↓reduceIte]
      rw [edgeDelta_eq_one_of_mem hnd h1]
      have hble := resBottleneck_le_of_mem (resOf cap f) h1
      simp only [resOf] at hble
      omega
    · by_cases h2 : (v, u) ∈ pathEdges q
      · simp only [h1, h2, ↓reduceIte]
        rw [edgeDelta_neg_one_of_rev hnd h2]
        omega
      · simp only [h1, h2, ↓reduceIte]
        rw [edgeDelta_zero_of_neither hnd h1 h2]
        omega
  · simp [hlt]

theorem iterate_resStep_cap {V : ℕ} (cap : Fin V → Fin V → ℕ)
    (src snk : Fin V) (k : ℕ) :
    (resStep V src snk)^[k] cap =
      resOf cap ((EdmondsKarp.step cap src snk)^[k] (zeroFlow V)) := by
  induction k with
  | zero => exact (resOf_zeroFlow cap).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact resStep_resOf (iterate_step_feasible cap src snk k)

theorem iterate_resStep_le_add {V : ℕ} (cap : Fin V → Fin V → ℕ)
    (src snk : Fin V) (k : ℕ) (u v : Fin V) :
    (resStep V src snk)^[k] cap u v ≤ cap u v + cap v u := by
  rw [iterate_resStep_cap]
  exact resOf_le_add (iterate_step_feasible cap src snk k) u v

theorem hasFlow_iff_resStep {n s t K : ℕ} {E : List (ℕ × ℕ × ℕ)}
    (hWF : WellFormedInst (n, E, s, t, K)) :
    let vs := activeVerts E s t
    let hV : 2 ≤ vs.length := activeVerts_length_ge E s t
    let src : Fin vs.length := ⟨0, by omega⟩
    let snk : Fin vs.length := ⟨1, by omega⟩
    let cap := compCap E vs
    let Rfinal := (resStep vs.length src snk)^[vs.length ^ 3] cap
    HasFlow (n, E, s, t, K) ↔
      K + (∑ v : Fin vs.length, Rfinal src v) ≤ ∑ v : Fin vs.length, cap src v := by
  intro vs hV src snk cap Rfinal
  have hst : src ≠ snk := by
    intro h; have := congrArg Fin.val h; simp [src, snk] at this
  have hiff := hasFlow_iff_edmondsKarp hWF
  dsimp only at hiff
  rw [hiff]
  have hT : (vs.length ^ 3 - vs.length) / 4 ≤ vs.length ^ 3 := by omega
  have hek : (EdmondsKarp.step cap src snk)^[vs.length ^ 3] (zeroFlow vs.length) =
      edmondsKarp cap src snk :=
    iterate_step_eq_edmondsKarp cap hst hT
  have hR : Rfinal = resOf cap (edmondsKarp cap src snk) := by
    dsimp only [Rfinal]
    rw [iterate_resStep_cap, hek]
  have hfeas := edmondsKarp_feasible cap src snk
  have hsum : (∑ v : Fin vs.length, (Rfinal src v : ℤ)) =
      (∑ v : Fin vs.length, (cap src v : ℤ)) - flowValue src (edmondsKarp cap src snk) := by
    rw [hR, flowValue, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact resOf_cast hfeas src v
  rw [← Nat.cast_sum, ← Nat.cast_sum] at hsum
  dsimp only [cap, src, snk, vs] at hsum ⊢
  omega

end MetaMathlibExt.Complexity.KeyTheorems.MaxFlowInP.Internal
