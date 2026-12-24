/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthHamiltonianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# TREEWIDTH on Hamiltonian graphs belongs to NP

Proves `treewidthHamiltonian_mem_NP`. Membership is derived here.
-/

-- A certificate is a GRAPH COLORING certificate for the edge list with as many colors as
-- vertices, a list `H` of vertices, and one row `(v, r, B)` per vertex `v`, listed in increasing
-- order of `v`: a rank `r` and a list `B` of vertices.

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Computability (decodeNat encodeNat)
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (ascending ascending_iff)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.Top (decode_nat)

/-! ### Unfolding the language -/

-- Unfolding `HamiltonianWellFormed`.
private theorem hamiltonianWellFormed_iff (i : TreewidthInstance) :
    HamiltonianWellFormed i ↔
      WellFormed i ∧ ∃ (a : Fin i.1) (p : (Graph i).Walk a a), p.IsHamiltonianCycle :=
  Iff.rfl

-- Unfolding `treewidthHamiltonianDec` on an undecodable string.
private theorem treewidthHamiltonianDec_of_none {x : List Bool}
    (hx : bitDecode (α := TreewidthInstance) x = none) : treewidthHamiltonianDec x = false := by
  simp [treewidthHamiltonianDec, hx]

-- Unfolding `treewidthHamiltonianDec` on a decodable string.
private theorem treewidthHamiltonianDec_of_some {x : List Bool} {i : TreewidthInstance}
    (hx : bitDecode (α := TreewidthInstance) x = some i) :
    treewidthHamiltonianDec x = true ↔ HamiltonianWellFormed i ∧ TreewidthFeasible i := by
  classical
  simp [treewidthHamiltonianDec, hx]

/-! ### The check on decoded data -/

-- A row `(v, r, B)`: vertex, rank, and the other vertices of its bag.
private abbrev Row := ℕ × ℕ × List ℕ

private def edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ es ∨ (v, u) ∈ es

-- The list `B` of the row at position `v`; empty past the end.
private def bagAt (R : List Row) (v : ℕ) : List ℕ := (R.getD v (0, 0, [])).2.2

-- Consecutive entries of `H`, and its last and first entries, are joined by edges.
private def Closed (es : List (ℕ × ℕ)) (H : List ℕ) : Prop :=
  H.length = (H.tail ++ [H.headD 0]).length ∧
    ∀ p ∈ H.zip (H.tail ++ [H.headD 0]), edge es p.1 p.2

-- A row's list has at most `k` entries, and is empty or contained in the vertex and list of a
-- row of smaller rank.
private def RowOK (R : List Row) (k : ℕ) (r : Row) : Prop :=
  r.2.2.length ≤ k ∧ (r.2.2 = [] ∨ ∃ p ∈ R, p.2.1 < r.2.1 ∧ ∀ w ∈ r.2.2, w = p.1 ∨ w ∈ p.2.2)

private def Good (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) (cs : List (ℕ × ℕ)) (H : List ℕ)
    (R : List Row) : Prop :=
  GraphColoring.Verification.ok n n es cs = true ∧ R.length = n ∧
    (R = [] ∨ ascending (·.1) R (n, 0, []) = true) ∧ (∀ r ∈ R, RowOK R k r) ∧
    (∀ e ∈ es, e.2 ∈ bagAt R e.1 ∨ e.1 ∈ bagAt R e.2) ∧
    H.length = n ∧ 3 ≤ n ∧ (∀ r ∈ R, r.1 ∈ H) ∧ Closed es H

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} (u v : Fin n) :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ edge es u v :=
  Iff.rfl

-- `m` strictly increasing numbers below `m` are `0, …, m - 1`.
private theorem keys_range {R : List Row} {n : ℕ} (hl : R.length = n)
    (ha : R = [] ∨ ascending (·.1) R (n, 0, []) = true) : R.map (·.1) = List.range n := by
  rcases ha with rfl | ha
  · simp only [List.length_nil] at hl
    simp [← hl]
  obtain ⟨-, hp, hb⟩ := ascending_iff.mp ha
  have hb' : ∀ a ∈ R.map (·.1), a < n := by simpa using hb
  have hperm := (List.subperm_of_subset (hp.imp ne_of_lt) fun a ha =>
    List.mem_range.2 (hb' a ha)).perm_of_length_le (by simp [hl])
  exact hperm.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a)) hp
    List.pairwise_lt_range

-- A list of length `m` containing `0, …, m - 1` has no repetition and no larger entry.
private theorem perm_range {H : List ℕ} {m : ℕ} (hl : H.length = m) (hc : ∀ v < m, v ∈ H) :
    H.Nodup ∧ ∀ x ∈ H, x < m := by
  have hsub : Finset.range m ⊆ H.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hc v (Finset.mem_range.mp hv))
  have hle : H.toFinset.card ≤ (Finset.range m).card := by
    rw [Finset.card_range, ← hl]
    exact List.toFinset_card_le H
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  refine ⟨?_, fun x hx => Finset.mem_range.mp (heq ▸ List.mem_toFinset.mpr hx)⟩
  have hcard : H.toFinset.card = H.length := by rw [← heq, Finset.card_range, hl]
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp hcard

private theorem closed_iff {es : List (ℕ × ℕ)} (a : ℕ) (t : List ℕ) :
    Closed es (a :: t) ↔ (a :: t ++ [a]).IsChain (edge es) := by
  rw [List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
  simp only [Closed, List.tail_cons, List.headD_cons]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun h => h₂ _ h⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, fun p hp => h₂ hp⟩⟩

/-! ### Soundness -/

private theorem edge_lt {n K : ℕ} {es : List (ℕ × ℕ)} (hwf : WellFormed (n, es, K)) {u v : ℕ}
    (h : edge es u v) : u < n ∧ v < n ∧ u ≠ v := by
  rcases h with h | h
  · exact ⟨(hwf.2 _ h).1, (hwf.2 _ h).2.1, (hwf.2 _ h).2.2.1⟩
  · exact ⟨(hwf.2 _ h).2.1, (hwf.2 _ h).1, fun e => (hwf.2 _ h).2.2.1 e.symm⟩

private theorem ham_sound {n k : ℕ} {es : List (ℕ × ℕ)} (hwf : WellFormed (n, es, k))
    {H : List ℕ} (hl : H.length = n) (h3 : 3 ≤ n) (hc : ∀ v < n, v ∈ H) (hcl : Closed es H) :
    ∃ (a : Fin n) (p : (Graph (n, es, k)).Walk a a), p.IsHamiltonianCycle := by
  classical
  obtain ⟨hnd, hlt⟩ := perm_range hl hc
  have hn0 : 0 < n := by omega
  let f : ℕ → Fin n := fun v => if h : v < n then ⟨v, h⟩ else ⟨0, hn0⟩
  have hf : ∀ v (h : v < n), f v = ⟨v, h⟩ := fun v h => by simp [f, h]
  have hne : H ≠ [] := by
    intro h
    rw [h, List.length_nil] at hl
    omega
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hchain := (closed_iff a t).mp hcl
  have hadj : ∀ u v, edge es u v → (Graph (n, es, k)).Adj (f u) (f v) := by
    intro u v h
    obtain ⟨hu, hv, hne⟩ := edge_lt hwf h
    rw [hf u hu, hf v hv, graph_adj]
    exact ⟨fun e => hne (congrArg Fin.val e), h⟩
  have hperm : (t ++ [a]).Perm (a :: t) := List.perm_append_singleton a t
  have hG := SimpleGraph.IsHamiltonian.of_cyclic_list (Graph (n, es, k)) ((a :: t ++ [a]).map f)
    (by simp) (by simp) ((List.isChain_map f).mpr (hchain.imp fun _ _ h => hadj _ _ h)) ?_ ?_ ?_
  · exact hG (by simp only [Fintype.card_fin]; omega)
  · rw [List.cons_append, List.map_cons, List.tail_cons]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hperm.nodup_iff.mpr hnd)
    have hx' := hlt x (hperm.subset hx)
    have hy' := hlt y (hperm.subset hy)
    rw [hf x hx', hf y hy'] at hxy
    exact congrArg Fin.val hxy
  · intro v
    rw [List.cons_append, List.map_cons, List.tail_cons]
    exact List.mem_map.mpr ⟨v.val, hperm.symm.subset (hc v.val v.2), by rw [hf v.val v.2]⟩
  · simp only [List.length_map, List.length_cons, List.length_append, List.length_nil] at hl ⊢
    omega

private theorem good_sound {n k : ℕ} {es cs : List (ℕ × ℕ)} {H : List ℕ} {R : List Row}
    (h : Good n es k cs H R) : HamiltonianWellFormed (n, es, k) ∧ TreewidthFeasible (n, es, k) := by
  classical
  obtain ⟨hok, hRl, hasc, hrow, hedge, hHl, h3, hcov, hcl⟩ := h
  have hwf : WellFormed (n, es, k) := (GraphColoring.Verification.sound hok).1
  have hkeys := keys_range hRl hasc
  have hkey : ∀ v (hv : v < n), (R[v]'(hRl ▸ hv)).1 = v := fun v hv => by
    have := congrArg (·[v]?) hkeys
    simp only [List.getElem?_map, List.getElem?_eq_getElem (hRl ▸ hv : v < R.length),
      List.getElem?_range hv, Option.map_some, Option.some.injEq] at this
    exact this
  have hmemR : ∀ v (hv : v < n), R[v]'(hRl ▸ hv) ∈ R := fun v hv => List.getElem_mem _
  refine ⟨(hamiltonianWellFormed_iff _).mpr ⟨hwf, ham_sound hwf hHl h3 (fun v hv => ?_) hcl⟩, ?_⟩
  · have := hcov _ (hmemR v hv)
    rwa [hkey v hv] at this
  · let d : Fin n → ℕ := fun u => (R[u.val]'(hRl ▸ u.2)).2.1
    let B : Fin n → Finset (Fin n) := fun u =>
      Finset.univ.filter fun w => w.val ∈ (R[u.val]'(hRl ▸ u.2)).2.2
    have hB : ∀ u w, w ∈ B u ↔ w.val ∈ (R[u.val]'(hRl ▸ u.2)).2.2 := fun u w => by simp [B]
    have hbag : ∀ u : Fin n, bagAt R u.val = (R[u.val]'(hRl ▸ u.2)).2.2 := fun u => by
      rw [bagAt, List.getD_eq_getElem]
    refine treewidthAtMost_of_rankedBags d B (fun u => ?_) (fun u v huv => ?_) (fun u => ?_)
    · refine le_trans ?_ ((List.toFinset_card_le _).trans (hrow _ (hmemR u u.2)).1)
      exact Finset.card_le_card_of_injOn Fin.val
        (fun w hw => List.mem_toFinset.mpr ((hB u w).mp hw)) (fun _ _ _ _ h => Fin.ext h)
    · rw [graph_adj] at huv
      have side : ∀ x y : Fin n, (x.val, y.val) ∈ es → y ∈ B x ∨ x ∈ B y := by
        intro x y hxy
        rcases hedge _ hxy with h | h
        · exact Or.inl ((hB x y).mpr (hbag x ▸ h))
        · exact Or.inr ((hB y x).mpr (hbag y ▸ h))
      rcases huv.2 with h | h
      · exact side u v h
      · exact (side v u h).symm
    · rcases (hrow _ (hmemR u u.2)).2 with h | ⟨p, hp, hlt, hsub⟩
      · left
        ext w
        simp [hB, h]
      · right
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjn : j < n := hRl ▸ hj
        refine ⟨⟨j, hjn⟩, hlt, fun w hw => ?_⟩
        rcases hsub _ ((hB u w).mp hw) with h | h
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (h.trans (hkey j hjn))))
        · exact Finset.mem_insert_of_mem ((hB _ w).mpr h)

/-! ### Completeness -/

-- The endpoints of the edges, with repetitions.
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem length_ends (es : List (ℕ × ℕ)) : (ends es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [ends] at ih ⊢; omega

-- The vertices after the start of a Hamiltonian cycle, read as numbers.
private theorem ham_complete {n k : ℕ} {es : List (ℕ × ℕ)} {a : Fin n}
    {p : (Graph (n, es, k)).Walk a a} (hp : p.IsHamiltonianCycle) :
    ∃ H : List ℕ, H.length = n ∧ 3 ≤ n ∧ (∀ v : Fin n, v.val ∈ H) ∧ Closed es H ∧
      H.length ≤ 2 * es.length := by
  classical
  have hnil := hp.isCycle.not_nil
  have hlen : p.length = n := by simpa using hp.length_eq
  have h3 : 3 ≤ n := hlen ▸ hp.isCycle.three_le_length
  have hTs : p.tail.support = p.support.tail := p.support_tail_of_not_nil hnil
  have hmem : ∀ v, v ∈ p.support.tail := fun v => hTs ▸ hp.isHamiltonian_tail.mem_support v
  have hnd : p.support.tail.Nodup := hTs ▸ hp.isHamiltonian_tail.isPath.support_nodup
  have hTl : p.support.tail.length = n := by
    rw [List.length_tail, SimpleGraph.Walk.length_support, hlen, Nat.add_sub_cancel]
  have hchain : (a :: p.support.tail).IsChain (Graph (n, es, k)).Adj := by
    rw [p.cons_tail_support]
    exact p.isChain_adj_support
  have hlast : (a :: p.support.tail).getLast? = some a := by
    rw [p.cons_tail_support, List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
  obtain ⟨t0, t', hT⟩ := List.exists_cons_of_ne_nil (show p.support.tail ≠ [] by
    intro h; rw [h, List.length_nil] at hTl; omega)
  rw [hT] at hchain hlast hmem hnd hTl
  -- The cycle closed at its first vertex after `a`.
  have hchain' : (t0 :: t' ++ [t0]).IsChain (Graph (n, es, k)).Adj := by
    obtain ⟨hat, ht⟩ := List.isChain_cons_cons.mp hchain
    refine List.isChain_append.mpr ⟨ht, List.isChain_singleton _, fun x hx y hy => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hx' : x = a := by
      rw [List.getLast?_cons_cons] at hlast
      rw [hlast] at hx
      exact (Option.some.inj hx).symm
    rw [hx']
    exact hat
  have hedge : ∀ u v : Fin n, (Graph (n, es, k)).Adj u v → edge es u.val v.val :=
    fun u v h => ((graph_adj u v).mp h).2
  refine ⟨(t0 :: t').map Fin.val, by simpa using hTl, h3, fun v => List.mem_map_of_mem (hmem v),
    ?_, ?_⟩
  · rw [List.map_cons, closed_iff]
    have := (List.isChain_map Fin.val).mpr (hchain'.imp fun _ _ h => hedge _ _ h)
    simpa using this
  · have hsub : (t0 :: t').map Fin.val ⊆ ends es := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hadj : ∃ w, (Graph (n, es, k)).Adj u w := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        have hl : i + 1 < (t0 :: t' ++ [t0]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢
          omega
        have := List.isChain_iff_getElem.mp hchain' i hl
        rw [List.getElem_append_left hi] at this
        exact ⟨_, this⟩
      obtain ⟨w, hw⟩ := hadj
      rcases ((graph_adj u w).mp hw).2 with h | h
      · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
      · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    rw [← length_ends]
    exact List.Nodup.length_le_of_subset (hnd.map Fin.val_injective) hsub

private theorem good_complete {n k : ℕ} {es : List (ℕ × ℕ)}
    (hw : HamiltonianWellFormed (n, es, k)) (hf : TreewidthFeasible (n, es, k)) :
    ∃ cs H R, Good n es k cs H R ∧ n ≤ 2 * es.length ∧ cs.length = es.length ∧
      (∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) ∧ R.length = n ∧
      (∀ v ∈ H, v < n) ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.length ≤ n ∧ ∀ w ∈ r.2.2, w < n := by
  classical
  obtain ⟨hwf, a, p, hp⟩ := (hamiltonianWellFormed_iff _).mp hw
  obtain ⟨H, hHl, h3, hHc, hcl, hHle⟩ := ham_complete hp
  obtain ⟨d, B, hd, hBk, hBe, hBp⟩ := TreewidthAtMost.rankedBags hf
  have hgc : GraphColoring.WellFormed (n, es, n) := hwf
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have := (Cslib.Complexity.Karp.edgeGraph n es).selfColoring.colorable
    rwa [Fintype.card_fin] at this
  obtain ⟨cs, hok, hcsl, hcsb⟩ := GraphColoring.Verification.complete hgc hcol
  let row : Fin n → Row := fun v => (v.val, d v, (B v).toList.map Fin.val)
  let R : List Row := List.ofFn row
  have hRl : R.length = n := List.length_ofFn
  have hmemR : ∀ r ∈ R, ∃ v, r = row v := fun r hr => by
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨v, rfl⟩
  have hbag : ∀ v : Fin n, bagAt R v.val = (B v).toList.map Fin.val := fun v => by
    rw [bagAt, List.getD_eq_getElem _ _ (by simp [R]), List.getElem_ofFn]
  have hmemB : ∀ v w : Fin n, w.val ∈ (B v).toList.map Fin.val ↔ w ∈ B v := fun v w => by
    simp only [List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨x, hx, he⟩ => Fin.ext he ▸ hx, fun h => ⟨w, h, rfl⟩⟩
  have hHlt := (perm_range hHl fun v hv => hHc ⟨v, hv⟩).2
  refine ⟨cs, H, R, ⟨hok, hRl, ?_, ?_, ?_, hHl, h3, ?_, hcl⟩,
    by have h1 : H.length = n := hHl; omega, hcsl,
    hcsb, hRl, hHlt,
    ?_⟩
  · right
    refine ascending_iff.mpr ⟨fun h => ?_, ?_, ?_⟩
    · have := congrArg List.length h
      simp only [hRl, List.length_nil] at this
      omega
    · have : R.map (·.1) = List.range n := by
        apply List.ext_getElem (by simp [hRl])
        intro i h₁ h₂
        simp [R, row]
      rw [this]
      exact List.pairwise_lt_range
    · intro r hr
      obtain ⟨v, rfl⟩ := hmemR r hr
      exact v.2
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    refine ⟨by simpa [row] using hBk v, ?_⟩
    rcases hBp v with h | ⟨q, hq, hsub⟩
    · left
      simp [row, h]
    · right
      refine ⟨row q, List.mem_ofFn.mpr ⟨q, rfl⟩, hq, fun w hw => ?_⟩
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      rcases Finset.mem_insert.mp (hsub (Finset.mem_toList.mp hw')) with h | h
      · left; rw [h]
      · right; exact (hmemB q w').mpr h
  · intro e he
    obtain ⟨h1, h2, hne, -⟩ := hwf.2 e he
    have hadj : (Graph (n, es, k)).Adj ⟨e.1, h1⟩ ⟨e.2, h2⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    rw [hbag ⟨e.1, h1⟩, hbag ⟨e.2, h2⟩]
    rcases hBe _ _ hadj with h | h
    · exact Or.inl ((hmemB _ ⟨e.2, h2⟩).mpr h)
    · exact Or.inr ((hmemB _ ⟨e.1, h1⟩).mpr h)
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    exact hHc v
  · intro r hr
    obtain ⟨v, rfl⟩ := hmemR r hr
    refine ⟨v.2, hd v, ?_, ?_⟩
    · simpa [row] using Finset.card_le_univ (B v)
    · intro w hw
      obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
      exact w'.2

/-! ### The check on raw bit strings

Numbers are compared after decoding, so noncanonical payloads are read correctly. In each loop
the first argument is the context and the second the current frame. -/

-- The number `v` occurs in the list of numbers `S`.
private def inNats (S v : Bits) : Bool := anyF (fun a b => decide (decodeNat a = decodeNat b)) v S

-- The numbers `u` and `v` are joined by an edge of `E`.
private def joinRaw (E u v : Bits) : Bool :=
  MaximumLeafSpanningTree.inListRaw E (delimit u ++ v) ||
    MaximumLeafSpanningTree.inListRaw E (delimit v ++ u)

-- The context is the row `ρ`, the frame `q` a candidate parent row.
private def parentRaw (ρ q : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame q)) < decodeNat (firstFrame (afterFrame ρ))) &&
    allF (fun q w => decide (decodeNat w = decodeNat (firstFrame q)) ||
      inNats (afterFrame (afterFrame q)) w) q (afterFrame (afterFrame ρ))

-- The context is `delimit K ++ R`, the frame a row.
private def rowRaw (c ρ : Bits) : Bool :=
  !frameLt (firstFrame c) (afterFrame (afterFrame ρ)) &&
    (!frameLt [] (afterFrame (afterFrame ρ)) || anyF parentRaw ρ (afterFrame c))

-- The context is the rows `R`, the frame an edge.
private def edgeRaw (R e : Bits) : Bool :=
  inNats (afterFrame (afterFrame (frameAt (firstFrame e) R))) (afterFrame e) ||
    inNats (afterFrame (afterFrame (frameAt (afterFrame e) R))) (firstFrame e)

-- The context is the cycle `H`, the frame a row.
private def onCycleRaw (H ρ : Bits) : Bool := inNats H (firstFrame ρ)

private def keyRaw (_c ρ σ : Bits) : Bool :=
  decide (decodeNat (firstFrame ρ) < decodeNat (firstFrame σ))

-- The raw row `(n, 0, [])` of a raw `n`, placed after the last row.
private def lastRow (N : Bits) : Bits := delimit N ++ bitEncode ((0, []) : ℕ × List ℕ)

private def check (N E K C H R : Bits) : Bool :=
  (bitDecode (α := List (ℕ × ℕ)) C).isSome && (bitDecode (α := List ℕ) H).isSome &&
    (bitDecode (α := List Row) R).isSome &&
    GraphColoring.Verification.gcCheck (MaximumLeafSpanningTree.gcInst N E) C &&
    frameCountEq N R &&
    (!frameLt [] R || all2 keyRaw [] R (afterFrame R ++ delimit (lastRow N))) &&
    allF rowRaw (delimit K ++ R) R && allF edgeRaw R E && frameCountEq N H &&
    !decide (decodeNat N < decodeNat (bitEncode (3 : ℕ))) && allF onCycleRaw H R &&
    all2 joinRaw E H (afterFrame H ++ delimit (firstFrame H))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := TreewidthInstance) q.1).isSome &&
    check (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (afterFrame (afterFrame q.2))

/-! ### The raw check reads the decoded data -/

private theorem of_decode {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private theorem inNats_eq {S : Bits} {ss : List ℕ} (hS : bitDecode S = some ss) (v : Bits) :
    inNats S v = decide (decodeNat v ∈ ss) := by
  rw [inNats, anyF_decode (Q := fun a => decide (decodeNat v = a)) hS fun b a hb => by
    rw [of_decode hb]]
  rw [Bool.eq_iff_iff]
  simp

private theorem inList_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (u v : Bits) :
    MaximumLeafSpanningTree.inListRaw E (delimit u ++ v) =
      decide ((decodeNat u, decodeNat v) ∈ es) := by
  rw [MaximumLeafSpanningTree.inListRaw, anyF_decode
    (Q := fun q => decide ((decodeNat u, decodeNat v) = q)) hE fun f q hf => by
      obtain ⟨h1, h2⟩ := decode_pair_fields hf
      rw [Bool.eq_iff_iff]
      simp [MaximumLeafSpanningTree.pairEqRaw, of_decode h1, of_decode h2, Prod.ext_iff]]
  rw [Bool.eq_iff_iff]
  simp

open Classical in
private theorem joinRaw_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (u v : Bits) : joinRaw E u v = decide (edge es (decodeNat u) (decodeNat v)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [joinRaw, inList_eq hE, edge]

private theorem row_parts {ρ : Bits} {r : Row} (h : bitDecode ρ = some r) :
    decodeNat (firstFrame ρ) = r.1 ∧ decodeNat (firstFrame (afterFrame ρ)) = r.2.1 ∧
      bitDecode (afterFrame (afterFrame ρ)) = some r.2.2 := by
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h21, h22⟩ := decode_pair_fields h2
  exact ⟨of_decode h1, of_decode h21, h22⟩

private theorem bagAt_frame {R : Bits} {rs : List Row} (hR : bitDecode R = some rs) (j : Bits) :
    bitDecode (afterFrame (afterFrame (frameAt j R))) = some (bagAt rs (decodeNat j)) := by
  by_cases hj : decodeNat j < rs.length
  · rw [bagAt, List.getD_eq_getElem _ _ hj]
    exact (row_parts (frameAt_decode hR hj)).2.2
  · have hnil : frameAt j R = [] := by
      change (undelimitBlocks R).bind (List.mapM bitDecode) = some rs at hR
      obtain ⟨L, hL, hm⟩ := Option.bind_eq_some_iff.mp hR
      simp only [frameAt, hL]
      exact List.getD_eq_default _ _
        ((List.mapM_eq_some_iff_forall₂.mp hm).length_eq ▸ not_lt.mp hj)
    rw [hnil, bagAt, List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

open Classical in
private theorem parentRaw_eq {ρ q : Bits} {r p : Row} (hρ : bitDecode ρ = some r)
    (hq : bitDecode q = some p) :
    parentRaw ρ q = decide (p.2.1 < r.2.1 ∧ ∀ w ∈ r.2.2, w = p.1 ∨ w ∈ p.2.2) := by
  obtain ⟨-, hr2, hr3⟩ := row_parts hρ
  obtain ⟨hp1, hp2, hp3⟩ := row_parts hq
  rw [parentRaw, allF_decode (Q := fun w => decide (w = p.1 ∨ w ∈ p.2.2)) hr3 fun b w hb => by
    rw [Bool.eq_iff_iff]
    simp [inNats_eq hp3, of_decode hb, hp1]]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [hr2, hp2]

open Classical in
private theorem rowRaw_eq {K R ρ : Bits} {rs : List Row} {r : Row} (hR : bitDecode R = some rs)
    (hρ : bitDecode ρ = some r) :
    rowRaw (delimit K ++ R) ρ = decide (RowOK rs (decodeNat K) r) := by
  obtain ⟨-, -, hr3⟩ := row_parts hρ
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit]
  rw [frameLt_decode hr3, frameLt_decode hr3, anyF_decode
    (Q := fun p => decide (p.2.1 < r.2.1 ∧ ∀ w ∈ r.2.2, w = p.1 ∨ w ∈ p.2.2)) hR
    fun q p hq => parentRaw_eq hρ hq]
  have h0 : decodeNat ([] : Bits) = 0 := rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [RowOK, h0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.any_eq_true, not_lt, Nat.le_zero,
    List.length_eq_zero_iff]

private theorem edgeRaw_eq {R e : Bits} {rs : List Row} {p : ℕ × ℕ} (hR : bitDecode R = some rs)
    (he : bitDecode e = some p) :
    edgeRaw R e = decide (p.2 ∈ bagAt rs p.1 ∨ p.1 ∈ bagAt rs p.2) := by
  obtain ⟨h1, h2⟩ := decode_pair_fields he
  rw [Bool.eq_iff_iff]
  simp [edgeRaw, inNats_eq (bagAt_frame hR _), of_decode h1, of_decode h2]

private theorem headD_frame {H : Bits} {hs : List ℕ} (hH : bitDecode H = some hs) :
    decodeNat (firstFrame H) = hs.headD 0 := by
  rw [decode_list_nat] at hH
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hH
  rw [blocks_decode_sound hb]
  cases bs with
  | nil => rfl
  | cons b bs => simp [firstFrame_delimit]

private theorem decode_lastRow (N : Bits) :
    bitDecode (α := Row) (lastRow N) = some (decodeNat N, 0, []) := by
  simp only [lastRow, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, decode_nat]
  rfl

private theorem check_iff {N E K C H R : Bits} {es cs : List (ℕ × ℕ)} {hs : List ℕ}
    {rs : List Row} (hE : bitDecode E = some es) (hC : bitDecode C = some cs)
    (hH : bitDecode H = some hs) (hR : bitDecode R = some rs) :
    check N E K C H R = true ↔ Good (decodeNat N) es (decodeNat K) cs hs rs := by
  classical
  have h0 : decodeNat ([] : Bits) = 0 := rfl
  have hg := MaximumLeafSpanningTree.gcCheck_eq (decode_nat N) hE hC
  have hasc : (!frameLt [] R || all2 keyRaw [] R (afterFrame R ++ delimit (lastRow N))) = true ↔
      rs = [] ∨ ascending (·.1) rs (decodeNat N, 0, []) = true := by
    rw [frameLt_decode hR, all2_decode hR (MaximumLeafSpanningTree.decode_shift hR
      (decode_lastRow N)) fun x y a b hx hy => by
        rw [keyRaw, (row_parts hx).1, (row_parts hy).1]]
    simp only [h0, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      Nat.le_zero, List.length_eq_zero_iff]
    rfl
  have hrow : allF rowRaw (delimit K ++ R) R = true ↔ ∀ r ∈ rs, RowOK rs (decodeNat K) r := by
    rw [allF_decode hR fun ρ r hρ => rowRaw_eq (K := K) hR hρ]
    simp
  have hedge : allF edgeRaw R E = true ↔ ∀ e ∈ es, e.2 ∈ bagAt rs e.1 ∨ e.1 ∈ bagAt rs e.2 := by
    rw [allF_decode hE fun e p he => edgeRaw_eq hR he]
    simp
  have hon : allF onCycleRaw H R = true ↔ ∀ r ∈ rs, r.1 ∈ hs := by
    rw [allF_decode hR fun ρ r hρ => by rw [onCycleRaw, inNats_eq hH, (row_parts hρ).1]]
    simp
  have hcl : all2 joinRaw E H (afterFrame H ++ delimit (firstFrame H)) = true ↔ Closed es hs := by
    have hs' : bitDecode (α := ℕ) (firstFrame H) = some (hs.headD 0) := by
      rw [decode_nat, headD_frame hH]
    rw [all2_decode hH (MaximumLeafSpanningTree.decode_shift hH hs')
      (Q := fun a b => decide (edge es a b)) fun x y a b hx hy => by
        rw [joinRaw_eq hE, of_decode hx, of_decode hy]]
    simp [Closed]
  unfold check Good
  rw [hC, hH, hR, hg, frameCountEq_decode hR, frameCountEq_decode hH]
  have h3 : decodeNat (bitEncode (3 : ℕ)) = 3 := Computability.decode_encodeNat 3
  simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hasc, hrow,
    hedge, hon, hcl, and_assoc, h3, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]

/-! ### The verifier is polynomial-time -/

section Poly

variable {X Y Z : Bits → Bits}

private theorem polyInNats (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => inNats (X s) (Y s) :=
  polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) hY hX

private theorem polyJoin (hX : IsPolyTime X) (hY : IsPolyTime Y) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => joinRaw (X s) (Y s) (Z s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hp : IsPolyTime fun s => MaximumLeafSpanningTree.pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (f.comp f) (a.comp f)) (polyNatEq (f.comp a) (a.comp a))
  exact combine Bool.or (polyAnyF hp (polyPack hY hZ) hX) (polyAnyF hp (polyPack hZ hY) hX)

private theorem polyRowRaw : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hin : IsPolyTime fun s => (decide (decodeNat (afterFrame s) =
      decodeNat (firstFrame (firstFrame s))) || inNats (afterFrame (afterFrame (firstFrame s)))
        (afterFrame s)) :=
    combine Bool.or (polyNatEq a (f.comp f)) (polyInNats ((f.comp a).comp a) a)
  have hpar : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt ((a.comp a).comp f) ((f.comp a).comp f))
      (polyAllF hin a ((f.comp a).comp a))
  exact combine Bool.and (polyNotB (polyFrameLt (f.comp f) ((a.comp a).comp a)))
    (combine Bool.or (polyNotB (polyFrameLt (polyConst []) ((a.comp a).comp a)))
      (polyAnyF hpar a (f.comp a)))

private theorem polyEdgeRaw : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  exact combine Bool.or
    (polyInNats (((polyFrameAt (a.comp f) f).comp a).comp a) (a.comp a))
    (polyInNats (((polyFrameAt (a.comp a) f).comp a).comp a) (a.comp f))

private theorem polyCheck {N E K C H R : Bits → Bits} (hN : IsPolyTime N) (hE : IsPolyTime E)
    (hK : IsPolyTime K) (hC : IsPolyTime C) (hH : IsPolyTime H) (hR : IsPolyTime R) :
    IsPolyTime fun s => check (N s) (E s) (K s) (C s) (H s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn := polyDecodable_nat
  have hd := combine Bool.and (combine Bool.and
    (polyDecodable_list (polyDecodable_prod hn hn) _ hC) (polyDecodable_list hn _ hH))
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hn)))
      _ hR)
  have hgc := (polyPair (polyAppend (polyAppend (hN.comp polyDelimit) (hE.comp polyDelimit)) hN)
    hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hkey : IsPolyTime fun s => keyRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)
  have hasc := combine Bool.or (polyNotB (polyFrameLt (polyConst []) hR))
    (polyAll2 hkey (polyConst []) hR (polyAppend (hR.comp a)
      ((polyPack hN (polyConst (bitEncode ((0, []) : ℕ × List ℕ)))).comp polyDelimit)))
  have hon : IsPolyTime fun s => onCycleRaw (firstFrame s) (afterFrame s) :=
    polyInNats f (a.comp f)
  have hjoin : IsPolyTime fun s => joinRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyJoin f (a.comp f) (a.comp a)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hd hgc)
    (polyFrameCountEq hN hR)) hasc) (polyAllF polyRowRaw (polyPack hK hR) hR))
    (polyAllF polyEdgeRaw hR hE)) (polyFrameCountEq hN hH))
    (polyNotB (polyNatLt hN (polyConst (bitEncode (3 : ℕ))))))
    (polyAllF hon hH hR))
    (polyAll2 hjoin hE hH (polyAppend (hH.comp a) ((hH.comp f).comp polyDelimit)))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have hn := polyDecodable_nat
  have hd : PolyDecodable TreewidthInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)
  have h := combine Bool.and (hd _ x) (polyCheck (x.comp f) ((x.comp a).comp f)
    ((x.comp a).comp a) (w.comp f) ((w.comp a).comp f) ((w.comp a).comp a))
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w
    from rfl, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

end Poly

/-! ### The certificate bound and membership -/

private noncomputable def bound : Polynomial ℕ := Polynomial.C 400 * (Polynomial.X + 1) ^ 3

-- A number has at most as many bits as its value.
private theorem bits_le (a : ℕ) : (bitEncode a).length ≤ a := by
  rw [BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem cert_size {L n : ℕ} {es cs : List (ℕ × ℕ)} {H : List ℕ} {R : List Row}
    (hL : es.length ≤ L) (hn : n ≤ 2 * es.length) (hcsl : cs.length = es.length)
    (hcsb : ∀ c ∈ cs, c.1 < 2 * es.length ∧ c.2 < 2 * es.length) (hHl : H.length = n)
    (hHb : ∀ v ∈ H, v < n) (hRl : R.length = n)
    (hRb : ∀ r ∈ R, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.length ≤ n ∧ ∀ w ∈ r.2.2, w < n) :
    (delimit (bitEncode cs) ++ (delimit (bitEncode H) ++ bitEncode R)).length ≤ bound.eval L := by
  have hC := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcsb
  have hHe := MaximumLeafSpanningTree.length_encode_list_le H (B := n) fun v hv =>
    (bits_le v).trans (hHb v hv).le
  have hrow : ∀ r ∈ R, (bitEncode r).length ≤ 5 * (n + 1) ^ 2 := by
    intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := hRb r hr
    have hB := MaximumLeafSpanningTree.length_encode_list_le r.2.2 (B := n) fun w hw =>
      (bits_le w).trans (h4 w hw).le
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
    simp only [List.length_append, length_delimit]
    have := bits_le r.1
    have := bits_le r.2.1
    have : r.2.2.length * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ h3
    nlinarith
  have hRe := MaximumLeafSpanningTree.length_encode_list_le R hrow
  rw [hcsl] at hC
  rw [hHl] at hHe
  rw [hRl] at hRe
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hn' : n + 1 ≤ 2 * (L + 1) := by omega
  have h1 : es.length * (6 * (2 * es.length) + 3) ≤ 15 * (L + 1) ^ 2 := by nlinarith
  have h2 : n * (2 * n + 1) ≤ 2 * (n + 1) ^ 2 := by nlinarith
  have h3 : n * (2 * (5 * (n + 1) ^ 2) + 1) ≤ 11 * (n + 1) ^ 3 := by nlinarith
  have h4 : (n + 1) ^ 3 ≤ 8 * (L + 1) ^ 3 := by
    calc (n + 1) ^ 3 ≤ (2 * (L + 1)) ^ 3 := Nat.pow_le_pow_left hn' 3
      _ = 8 * (L + 1) ^ 3 := by ring
  have h5 : (n + 1) ^ 2 ≤ 4 * (L + 1) ^ 2 := by
    calc (n + 1) ^ 2 ≤ (2 * (L + 1)) ^ 2 := Nat.pow_le_pow_left hn' 2
      _ = 4 * (L + 1) ^ 2 := by ring
  nlinarith [Nat.one_le_pow 2 (L + 1) (by omega), Nat.one_le_pow 3 (L + 1) (by omega),
    Nat.pow_le_pow_right (show 1 ≤ L + 1 by omega) (show 2 ≤ 3 by omega)]

private theorem check_decodes {N E K C H R : Bits} (h : check N E K C H R = true) :
    (bitDecode (α := List (ℕ × ℕ)) C).isSome ∧ (bitDecode (α := List ℕ) H).isSome ∧
      (bitDecode (α := List Row) R).isSome := by
  unfold check at h
  simp only [Bool.and_eq_true] at h
  tauto

/-- **TREEWIDTH on Hamiltonian graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem treewidthHamiltonian_mem_NP :
    treewidthHamiltonianDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TreewidthInstance) x with
  | none => simp [treewidthHamiltonianDec_of_none hx, verify, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    obtain ⟨N, t, rfl, hN, ht⟩ := decoded_pair_parts hx
    obtain ⟨E, K, rfl, hE, hK⟩ := decoded_pair_parts ht
    obtain rfl : decodeNat N = n := of_decode hN
    obtain rfl : decodeNat K = k := of_decode hK
    rw [treewidthHamiltonianDec_of_some hx]
    simp only [verify, hx, Option.isSome_some, Bool.true_and, firstFrame_delimit,
      afterFrame_delimit]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, H, R, hgood, hn, hcsl, hcsb, hRl, hHb, hRb⟩ := good_complete hw hf
      refine ⟨delimit (bitEncode cs) ++ (delimit (bitEncode H) ++ bitEncode R),
        cert_size ?_ hn hcsl hcsb hgood.2.2.2.2.2.1 hHb hRl hRb, ?_⟩
      · have := decoded_list_length_le hE
        simp only [List.length_append, length_delimit]
        omega
      · simpa only [firstFrame_delimit, afterFrame_delimit] using
          (check_iff (N := N) (K := K) hE (bitDecode_bitEncode cs) (bitDecode_bitEncode H)
            (bitDecode_bitEncode R)).mpr hgood
    · rintro ⟨w, -, hc⟩
      obtain ⟨hC, hH, hR⟩ := check_decodes hc
      obtain ⟨cs, hC⟩ := Option.isSome_iff_exists.mp hC
      obtain ⟨hs, hH⟩ := Option.isSome_iff_exists.mp hH
      obtain ⟨rs, hR⟩ := Option.isSome_iff_exists.mp hR
      exact good_sound ((check_iff hE hC hH hR).mp hc)

end MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian
