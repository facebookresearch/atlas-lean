/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Sym2

/-!
# SAT reduces to CONNECTED OUTERPLANAR SUBGRAPH

This module proves that SAT has a polynomial-time many-one reduction to CONNECTED OUTERPLANAR
SUBGRAPH (`satDec_polyManyOneRed_connectedOuterplanarSubgraph`). The reduction goes through
undirected HAMILTONIAN PATH: a graph on `n` vertices is sent to the graph with one more vertex,
joined to all the others, and to the bound `2 * n - 1` on the number of edges. The reduction and
its proof are derived here; `CSLibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraphDefs`
cites the sources of the problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph

open Cslib.Complexity.Karp (edgeGraph)
open MathlibExt.GraphTheory.BookThicknessOfSubdivisionsWanted (HasBookEmbedding)

/-! ### Outerplanar graphs with the most edges -/

-- At most `2 * N - 3` pairwise noncrossing chords join the points `0, …, N - 1`. Charge `2 * i + 2`
-- to the shortest chord going right from `i`, and `2 * m + 1` to any other chord, where `m` is the
-- right end of the next shorter chord going right from the same point. The charges lie between `2`
-- and `2 * N - 2`, and none is used twice.
private theorem card_chords_le {N : ℕ} {s : Finset (ℕ × ℕ)} (hN : 2 ≤ N)
    (hs : ∀ e ∈ s, e.1 < e.2 ∧ e.2 < N)
    (hc : ∀ e ∈ s, ∀ f ∈ s, ¬(e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)) : s.card + 3 ≤ 2 * N := by
  classical
  let P (e : ℕ × ℕ) : Prop := ∃ m < e.2, (e.1, m) ∈ s
  let g (e : ℕ × ℕ) : ℕ := Nat.findGreatest (fun m => (e.1, m) ∈ s) (e.2 - 1)
  have hg (e : ℕ × ℕ) (hp : P e) : (e.1, g e) ∈ s ∧ e.1 < g e ∧ g e < e.2 := by
    obtain ⟨m, hm, hms⟩ := hp
    have : g e ≤ e.2 - 1 := Nat.findGreatest_le _
    have h : (e.1, g e) ∈ s := Nat.findGreatest_spec (P := fun m => (e.1, m) ∈ s)
      (show m ≤ e.2 - 1 by omega) hms
    exact ⟨h, (hs _ h).1, by omega⟩
  let c (e : ℕ × ℕ) : ℕ := if P e then 2 * g e + 1 else 2 * e.1 + 2
  have h₁ {e f : ℕ × ℕ} (he : e ∈ s) (h : c e = c f) : e.1 ≤ f.1 := by
    dsimp only [c] at h
    split_ifs at h with hp hq hq <;> try omega
    have := hg e hp
    have := hg f hq
    have := hc _ this.1 e he
    dsimp only at this
    omega
  have h₂ {e f : ℕ × ℕ} (he : e ∈ s) (h : c e = c f) (h' : e.1 = f.1) : f.2 ≤ e.2 := by
    by_contra! hlt
    have hef : (f.1, e.2) ∈ s := h' ▸ he
    have hq : P f := ⟨e.2, hlt, hef⟩
    have : e.2 ≤ g f := Nat.le_findGreatest (P := fun m => (f.1, m) ∈ s) (by omega) hef
    dsimp only [c] at h
    rw [ite_eq_left hq] at h
    split_ifs at h with hp
    · have := hg e hp
      omega
    · omega
  have := Finset.card_le_card_of_injOn (s := s) (t := Finset.Ico 2 (2 * N - 1)) c
    (fun e he => by
      have := hs e he
      refine Finset.mem_coe.mpr (Finset.mem_Ico.mpr ?_)
      dsimp only [c]
      split_ifs with hp
      · have := hg e hp
        omega
      · omega)
    (fun e he f hf h => by
      have h' := (h₁ he h).antisymm (h₁ hf h.symm)
      exact Prod.ext h' ((h₂ hf h.symm h'.symm).antisymm (h₂ he h h')))
  rw [Nat.card_Ico] at this
  omega

-- With that many chords, every side of the polygon is one of them: adding a side crosses nothing.
private theorem side_mem {N : ℕ} {s : Finset (ℕ × ℕ)} (hN : 2 ≤ N)
    (hs : ∀ e ∈ s, e.1 < e.2 ∧ e.2 < N)
    (hc : ∀ e ∈ s, ∀ f ∈ s, ¬(e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)) (hcard : 2 * N ≤ s.card + 3)
    {i j : ℕ} (hij : i < j) (hj : j < N) (h : j = i + 1 ∨ i = 0 ∧ j + 1 = N) : (i, j) ∈ s := by
  by_contra hn
  have := card_chords_le (s := insert (i, j) s) hN
    ((Finset.forall_mem_insert _ _ _).mpr ⟨⟨hij, hj⟩, hs⟩)
    ((Finset.forall_mem_insert _ _ _).mpr
      ⟨(Finset.forall_mem_insert _ _ _).mpr ⟨by omega, fun f hf => by have := hs f hf; omega⟩,
        fun e he => (Finset.forall_mem_insert _ _ _).mpr
          ⟨by have := hs e he; omega, hc e he⟩⟩)
  rw [Finset.card_insert_of_notMem hn] at this
  omega

-- An outerplanar graph with `n + 1` vertices and at least `2 * n - 1` edges has a closed walk
-- through all its vertices: follow the spine of a one-page book embedding.
private theorem exists_closed_order {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin (n + 1))}
    (hb : HasBookEmbedding (G.induce G.support) 1) (hcard : n + n ≤ Nat.card G.edgeSet + 1) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i, G.Adj (σ i) (σ (i + 1)) := by
  classical
  obtain ⟨pos, hpos, col, hcol⟩ := hb
  -- Number the vertices in spine order; the isolated ones may go anywhere.
  let p (v : Fin (n + 1)) : ℕ := if h : v ∈ G.support then pos ⟨v, h⟩ else 0
  let σ := Tuple.sort p
  let r (v : Fin (n + 1)) : ℕ := (σ.symm v).val
  have hr : Function.Injective r := Fin.val_injective.comp σ.symm.injective
  have hlt {u v : Fin (n + 1)} (hu : u ∈ G.support) (hv : v ∈ G.support) (h : r u < r v) :
      pos ⟨u, hu⟩ < pos ⟨v, hv⟩ := by
    have hle : p u ≤ p v := by
      simpa [σ] using Tuple.monotone_sort p (show σ.symm u ≤ σ.symm v from h.le)
    simp only [p, hu, hv, dite_true] at hle
    exact hle.lt_of_ne fun he => h.ne (congrArg r (congrArg Subtype.val (hpos he)))
  have hcross {a b c d : Fin (n + 1)} (hab : G.Adj a b) (hcd : G.Adj c d) :
      ¬(r a < r c ∧ r c < r b ∧ r b < r d) := fun ⟨h₁, h₂, h₃⟩ => by
    have ha : a ∈ G.support := ⟨b, hab⟩
    have hb : b ∈ G.support := ⟨a, hab.symm⟩
    have hc : c ∈ G.support := ⟨d, hcd⟩
    have hd : d ∈ G.support := ⟨c, hcd.symm⟩
    exact hcol ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩ ⟨s(⟨c, hc⟩, ⟨d, hd⟩), hcd⟩
      ⟨_, _, _, _, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _,
        fun he => hab.ne (congrArg Subtype.val he), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _,
        fun he => hcd.ne (congrArg Subtype.val he),
        Or.inl ⟨hlt ha hc h₁, hlt hc hb h₂, hlt hb hd h₃⟩⟩ (Subsingleton.elim _ _)
  -- Read each edge as a chord between two numbers.
  let s := G.edgeFinset.image fun e => ((e.map r).inf, (e.map r).sup)
  have hs {i j : ℕ} (h : (i, j) ∈ s) : ∃ u v, G.Adj u v ∧ r u = i ∧ r v = j ∧ i < j := by
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      simp only [Sym2.map_mk, Sym2.inf_mk, Sym2.sup_mk, Prod.mk.injEq] at heq
      rcases lt_or_gt_of_ne (hr.ne hadj.ne) with h | h
      · exact ⟨u, v, hadj, by omega, by omega, by omega⟩
      · exact ⟨v, u, hadj.symm, by omega, by omega, by omega⟩
  have hscard : s.card = Nat.card G.edgeSet := by
    rw [Finset.card_image_of_injective _ fun e f h => ?_, Nat.card_eq_fintype_card,
      SimpleGraph.edgeFinset_card]
    exact Sym2.map.injective hr (Sym2.inf_eq_inf_and_sup_eq_sup.mp (Prod.mk.inj h))
  have side {i j : Fin (n + 1)} (hij : i < j)
      (h : j.val = i.val + 1 ∨ i.val = 0 ∧ j.val + 1 = n + 1) : G.Adj (σ i) (σ j) := by
    obtain ⟨u, v, hadj, hu, hv, -⟩ := hs (side_mem (s := s) (by omega)
      (fun e he => by
        obtain ⟨u, v, -, hu, hv, h⟩ := hs he
        exact ⟨h, hv ▸ (σ.symm v).isLt⟩)
      (fun e he f hf h => by
        obtain ⟨a, b, hab, ha, hb, -⟩ := hs he
        obtain ⟨c, d, hcd, hc, hd, -⟩ := hs hf
        exact hcross hab hcd (by rwa [ha, hb, hc, hd]))
      (by omega) hij j.isLt h)
    rwa [← Fin.ext hu, ← Fin.ext hv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine ⟨σ, fun i => ?_⟩
  have hi := Fin.val_add_one i
  split_ifs at hi with h
  · subst h
    exact (side (Fin.lt_def.mpr (by rw [hi, Fin.val_last]; exact hn))
      (.inr ⟨hi, by rw [Fin.val_last]⟩)).symm
  · exact side (Fin.lt_def.mpr (by omega)) (.inl hi)

/-! ### Adding an apex -/

open HamiltonianPathUndirected (HamiltonianPathUndirectedFeasible)

private abbrev Edges := List (ℕ × ℕ)

-- Edges joining the apex `n` to the vertices below `n`. The bound `m` keeps the list polynomial in
-- the length of the input; it leaves edges out only when `n` is too large for a Hamiltonian path.
private def spokes (m n : ℕ) : Edges := ((List.range m).filter (· < n)).map (·, n)

private def cone (m n : ℕ) (es : Edges) : ConnectedOuterplanarSubgraphInstance :=
  (n + 1, spokes m n ++ es, n + n - 1)

private theorem mem_spokes {m n u v : ℕ} : (u, v) ∈ spokes m n ↔ u < m ∧ u < n ∧ v = n := by
  simp [spokes, and_assoc, eq_comm]

private theorem nodup_spokes (m n : ℕ) : (spokes m n).Nodup :=
  (List.nodup_range.filter _).map fun _ _ h => congrArg Prod.fst h

private theorem length_spokes (m n : ℕ) : (spokes m n).length = min m n := by
  have h := (List.perm_ext_iff_of_nodup (nodup_spokes m n) (l₂ := (List.range (min m n)).map (·, n))
    (List.nodup_range.map fun _ _ h => congrArg Prod.fst h)).mpr fun ⟨u, v⟩ => by
      simp [mem_spokes, and_assoc, eq_comm]
  simpa using h.length_eq

private theorem wellFormed_cone_iff {m n : ℕ} {es : Edges} (hm : es.length < m) :
    WellFormed (cone m n es) ↔
      HamiltonianPathUndirected.WellFormed (n, es) ∧ n ≤ es.length + 1 := by
  have hl := length_spokes m n
  simp only [WellFormed, HamiltonianPathUndirected.WellFormed, cone, List.length_append]
  constructor
  · rintro ⟨⟨hd, he⟩, h₀, hK⟩
    refine ⟨⟨by omega, hd.of_append_right, fun e hes => ?_⟩, by omega⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he e (List.mem_append_right _ hes)
    simp only [List.mem_append, mem_spokes, not_or] at h₄
    refine ⟨by omega, ?_, h₃, h₄.2⟩
    by_contra h
    exact List.disjoint_of_nodup_append hd (mem_spokes.mpr ⟨by omega, by omega, by omega⟩) hes
  · rintro ⟨⟨h₀, hd, he⟩, hn⟩
    refine ⟨⟨(nodup_spokes m n).append hd ?_, ?_⟩, by omega, by omega⟩
    · rintro ⟨u, v⟩ hs hes
      have := (mem_spokes.mp hs).2.2
      have := (he _ hes).2.1
      omega
    · rintro ⟨u, v⟩ h
      simp only [List.mem_append, mem_spokes] at h ⊢
      rcases h with h | h
      · refine ⟨by omega, by omega, by omega, ?_⟩
        rintro (h' | h')
        · omega
        · have := (he _ h').1
          omega
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := he _ h
        exact ⟨by omega, by omega, h₃, by rintro (h' | h') <;> [omega; exact h₄ h']⟩

/-! ### A Hamiltonian path and the apex span a fan -/

-- The edges joining labels at consecutive places of the list `l`.
private def pathEdges (l : List ℕ) (es : Edges) : Edges :=
  es.filter fun e => l.idxOf e.1 + 1 = l.idxOf e.2 ∨ l.idxOf e.2 + 1 = l.idxOf e.1

private theorem path_labels {n : ℕ} {es : Edges} (h : HamiltonianPathUndirectedFeasible (n, es)) :
    ∃ l : List ℕ, l.length = n ∧ (∀ v, v ∈ l ↔ v < n) ∧ n ≤ (pathEdges l es).length + 1 := by
  obtain ⟨p, hd, hl, hm, ha⟩ := h
  dsimp only at hl
  have hd' : (p.map Fin.val).Nodup := hd.map Fin.val_injective
  refine ⟨p.map Fin.val, by simpa, fun v => ⟨fun hv => ?_, fun hv =>
    List.mem_map.mpr ⟨⟨v, hv⟩, hm _, rfl⟩⟩, ?_⟩
  · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact w.isLt
  -- Each place `j < n - 1` is the smaller place of some edge.
  have hsub : List.range (n - 1) ⊆ (pathEdges (p.map Fin.val) es).map
      fun e => min ((p.map Fin.val).idxOf e.1) ((p.map Fin.val).idxOf e.2) := by
    intro j hj
    have hj' : j + 1 < p.length := by
      have := List.mem_range.mp hj
      omega
    have h₀ := hd'.idxOf_getElem j (by simpa using Nat.lt_of_succ_lt hj')
    have h₁ := hd'.idxOf_getElem (j + 1) (by simpa using hj')
    rw [List.getElem_map] at h₀ h₁
    rcases (ha j hj').2 with he | he <;>
      exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨he, by simp [h₀, h₁]⟩, by simp [h₀, h₁]⟩
  have := List.nodup_range.length_le_of_subset hsub
  simp only [List.length_range, List.length_map] at this
  omega

private theorem feasible_cone {m n : ℕ} {es : Edges} (h₀ : 0 < n) (hm : n ≤ m)
    (h : HamiltonianPathUndirectedFeasible (n, es)) :
    ConnectedOuterplanarSubgraphFeasible (cone m n es) := by
  obtain ⟨l, hl, hmem, hlen⟩ := path_labels h
  -- The spine: the path in order, then the apex.
  have hle (v : ℕ) : l.idxOf v ≤ n := hl ▸ List.idxOf_le_length
  have hapex : l.idxOf n = n := by
    rw [List.idxOf_eq_length fun hv => ((hmem n).mp hv).false, hl]
  let H := edgeGraph (n + 1) (spokes m n ++ pathEdges l es)
  have hadj {u v : Fin (n + 1)} (huv : H.Adj u v) : l.idxOf u.val = n ∨ l.idxOf v.val = n ∨
      l.idxOf u.val + 1 = l.idxOf v.val ∨ l.idxOf v.val + 1 = l.idxOf u.val := by
    have aux {a b : ℕ} (hab : (a, b) ∈ spokes m n ++ pathEdges l es) : l.idxOf b = n ∨
        l.idxOf a + 1 = l.idxOf b ∨ l.idxOf b + 1 = l.idxOf a := by
      rcases List.mem_append.mp hab with hab | hab
      · exact .inl ((mem_spokes.mp hab).2.2 ▸ hapex)
      · exact .inr (by simpa using (List.mem_filter.mp hab).2)
    rcases huv.2 with huv | huv <;> have := aux huv <;> omega
  have hspoke {v : Fin (n + 1)} (hv : v ≠ Fin.last n) : H.Adj (Fin.last n) v := by
    have : v.val < n := Fin.val_lt_last hv
    exact ⟨hv.symm, .inr (List.mem_append_left _ (mem_spokes.mpr ⟨by omega, this, rfl⟩))⟩
  refine ⟨spokes m n ++ pathEdges l es,
    (List.Sublist.refl _).append List.filter_sublist, ?_, ?_, ?_⟩
  · have := length_spokes m n
    simp only [cone, List.length_append]
    omega
  · have hz : Fin.last n ∈ H.support := ⟨0, hspoke (Fin.ne_of_val_ne h₀.ne)⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨_, hz⟩, fun v => ?_⟩
    by_cases hv : v = ⟨_, hz⟩
    · exact hv ▸ .refl _
    · exact SimpleGraph.Adj.reachable (hspoke fun h => hv (Subtype.ext h))
  · refine ⟨fun v => l.idxOf v.1.val, fun u v huv => Subtype.ext (Fin.ext ?_), fun _ => 0, ?_⟩
    · have hu : u.1.val < n + 1 := u.1.isLt
      have hv : v.1.val < n + 1 := v.1.isLt
      dsimp only at huv
      by_cases hu' : u.1.val < n
      · exact (List.idxOf_inj ((hmem _).mpr hu')).mp huv
      by_cases hv' : v.1.val < n
      · exact ((List.idxOf_inj ((hmem _).mpr hv')).mp huv.symm).symm
      · omega
    · rintro e₁ e₂ ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, h⟩
      have h₁ := e₁.2
      have h₂ := e₂.2
      rw [(Sym2.mem_and_mem_iff hvw).mp ⟨hv, hw⟩] at h₁
      rw [(Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩] at h₂
      have h₁ := hadj (u := v.1) (v := w.1) h₁
      have h₂ := hadj (u := x.1) (v := y.1) h₂
      have := hle v.1
      have := hle w.1
      have := hle x.1
      have := hle y.1
      dsimp only at h
      omega

/-! ### A largest outerplanar subgraph gives a Hamiltonian path -/

private theorem path_of_feasible_cone {m n : ℕ} {es : Edges} (hw : WellFormed (cone m n es))
    (h : ConnectedOuterplanarSubgraphFeasible (cone m n es)) :
    HamiltonianPathUndirectedFeasible (n, es) := by
  obtain ⟨⟨hd, he⟩, h₀, -⟩ := hw
  obtain ⟨fs, hs, hK, -, hb⟩ := h
  dsimp only [cone] at *
  have hcard := TreeMinorContainment.card_edgeSet_edgeGraph (n := n + 1) (hd.sublist hs) fun e hf =>
    have h := he e (hs.subset hf)
    ⟨h.1, h.2.1, h.2.2.1, fun h' => h.2.2.2 (hs.subset h')⟩
  obtain ⟨σ, hσ⟩ := exists_closed_order (by omega) hb (by omega)
  -- Follow the closed walk from the vertex after the apex.
  let k := σ.symm (Fin.last n)
  have hlt (t : Fin n) : (σ (k + t.succ)).val < n := Fin.val_lt_last fun h =>
    t.succ_ne_zero (add_eq_left.mp (σ.eq_symm_apply.mpr h))
  have hinj : Function.Injective fun t : Fin n => (⟨σ (k + t.succ), hlt t⟩ : Fin n) := fun t u h =>
    Fin.succ_injective _ (add_left_cancel (σ.injective (Fin.ext (Fin.mk.inj h))))
  refine ⟨List.ofFn fun t : Fin n => (⟨σ (k + t.succ), hlt t⟩ : Fin n), List.nodup_ofFn.mpr hinj,
    List.length_ofFn, fun u => List.mem_ofFn.mpr (Finite.surjective_of_injective hinj u),
    fun j hj => ?_⟩
  have hj' : j + 1 < n := by simpa using hj
  have old {a b : ℕ} (hab : (a, b) ∈ fs) (hb : b < n) : (a, b) ∈ es :=
    (List.mem_append.mp (hs.subset hab)).resolve_left fun h => hb.ne (mem_spokes.mp h).2.2
  have step := hσ (k + Fin.castSucc ⟨j + 1, hj'⟩)
  rw [add_assoc, Fin.coeSucc_eq_succ] at step
  simp only [List.getElem_ofFn]
  exact ⟨fun h => step.ne (Fin.ext (Fin.mk.inj h)),
    step.2.imp (old · (hlt _)) (old · (hlt _))⟩

private theorem cone_correct {m n : ℕ} {es : Edges} (hm : es.length < m) :
    HamiltonianPathUndirected.WellFormed (n, es) ∧ HamiltonianPathUndirectedFeasible (n, es) ↔
      WellFormed (cone m n es) ∧ ConnectedOuterplanarSubgraphFeasible (cone m n es) := by
  constructor
  · rintro ⟨hw, h⟩
    obtain ⟨l, -, -, hl⟩ := path_labels h
    have hn : n ≤ es.length + 1 := hl.trans (Nat.succ_le_succ (List.length_filter_le _ _))
    exact ⟨(wellFormed_cone_iff hm).mpr ⟨hw, hn⟩, feasible_cone hw.1 (by omega) h⟩
  · rintro ⟨hw, h⟩
    exact ⟨((wellFormed_cone_iff hm).mp hw).1, path_of_feasible_cone hw h⟩

/-! ### Writing the target instance -/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance hamiltonianPathUndirectedDec)

private abbrev Bits := List Bool

-- The number of vertices of the input graph.
private def order (x : Bits) : ℕ := decodeNat (firstFrame x)

private def spokeBits (x : Bits) (i : ℕ) : Bits :=
  if i < order x then delimit (bitEncode (i, order x)) else []

-- The edges of the input are copied as they stand, canonically encoded or not.
private def coneBits (x : Bits) : Bits :=
  delimit (bitEncode (order x + 1)) ++
    (delimit ((List.range (x.length + 1)).flatMap (spokeBits x) ++ afterFrame x) ++
      bitEncode (order x + order x - 1))

private def reduce (x : Bits) : Bits :=
  if (bitDecode (α := HamiltonianPathUndirectedInstance) x).isSome then coneBits x else []

private theorem polyReduce : IsPolyTime reduce := by
  have hn : IsPolyTime order := polyFirstFrame.comp PolyTime.bitsNat
  have hi := PolyTime.pair (polyFirstFrame.comp PolyTime.length) (polyAfterFrame.comp hn)
  have hs : IsPolyTime fun s => spokeBits (afterFrame s) (firstFrame s).length := by
    simpa [spokeBits, Function.comp_def] using
      polyIte (hi.comp BinaryNatArith.isPolyTime_natLt) ((hi.comp polyEncode).comp polyDelimit)
        (polyConst [])
  have hr := polyFlatMapRange ((PolyCount.length PolyTime.polyId).add (.const 1)) hs
  have hK := ((PolyTime.pair hn hn).comp PolyTime.natAdd).comp PolyTime.pred
  exact polyIte
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) _
      PolyTime.polyId)
    (polyPack ((PolyTime.comp2 hn (PolyTime.const 1) PolyTime.natAdd).comp polyEncode)
      (polyPack (polyAppend hr polyAfterFrame) (hK.comp polyEncode)))
    (polyConst [])

private theorem decode_coneBits {x : Bits} {n : ℕ} {es : Edges}
    (h : bitDecode x = some (n, es)) :
    bitDecode (coneBits x) = some (cone (x.length + 1) n es) := by
  obtain ⟨hn, hes⟩ := decode_pair_fields h
  have hn : order x = n := Option.some.inj hn
  have hs (is : List ℕ) : bitDecode (is.flatMap (spokeBits x) ++ afterFrame x) =
      some ((is.filter (· < n)).map (·, n) ++ es) := by
    induction is with
    | nil => simpa using hes
    | cons i is ih =>
      by_cases hi : i < n <;> simp [spokeBits, hn, hi, decode_list_delimit, ih]
  simp only [coneBits, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, bitDecode_bitEncode, Option.map_some, hn, hs]
  rfl

private theorem reduce_correct (x : Bits) :
    hamiltonianPathUndirectedDec x = connectedOuterplanarSubgraphDec (reduce x) := by
  cases h : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none =>
    have hnil : connectedOuterplanarSubgraphDec [] = false := rfl
    simp [hamiltonianPathUndirectedDec, reduce, h, hnil]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [hamiltonianPathUndirectedDec, connectedOuterplanarSubgraphDec, reduce, h,
      Option.isSome_some, ite_true, decode_coneBits h]
    exact decide_eq_decide.mpr
      (cone_correct (Nat.lt_succ_of_le (decoded_snd_list_length_le h)))

/-- **SAT reduces to CONNECTED OUTERPLANAR SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Yannakakis (1978), Theorem 10 and the closing remark of
Section 4 (the edge-deletion "outerplanar" problem stays NP-complete with a connectivity
requirement). Yannakakis's problem asks for a connected outerplanar spanning subgraph $(V, E')$; the
subgraph here is the one spanned by the edges in $E'$. -/
public theorem satDec_polyManyOneRed_connectedOuterplanarSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec connectedOuterplanarSubgraphDec :=
  HamiltonianPathUndirected.satDec_polyManyOneRed_hamiltonianPathUndirected.trans
    ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ConnectedOuterplanarSubgraph
