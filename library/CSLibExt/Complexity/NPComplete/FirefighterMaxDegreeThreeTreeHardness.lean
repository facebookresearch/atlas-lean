/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree.Internal.DistributionTime
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseSATInNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# SAT reduces to FIREFIGHTER on trees of maximum degree three

This module proves `satDec_polyManyOneRed_firefighterMaxDegreeThreeTree`.

Source:
S. Finbow, A. King, G. MacGillivray and R. Rizzi, "The firefighter problem for graphs of
maximum degree three", Discrete Mathematics 307 (2007), 2094-2105,
doi:10.1016/j.disc.2005.12.053.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding

/-! ### Fire on a rooted tree given by parents and levels -/

section Rooted

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n} {par : Fin n → Fin n} {lev : Fin n → ℕ}

-- A rooted tree presented by a parent map and levels: every edge joins a vertex to its parent,
-- one level up.
private structure Rooted (G : SimpleGraph (Fin n)) (r : Fin n) (par : Fin n → Fin n)
    (lev : Fin n → ℕ) : Prop where
  lev_root : lev r = 0
  par_adj : ∀ v, v ≠ r → G.Adj (par v) v
  lev_par : ∀ v, v ≠ r → lev v = lev (par v) + 1
  adj : ∀ u v, G.Adj u v → (v ≠ r ∧ u = par v) ∨ (u ≠ r ∧ v = par u)

variable {d : List (Fin n)}

private theorem mem_take_mono {l : List (Fin n)} {a b : ℕ} {x : Fin n} (hab : a ≤ b)
    (hx : x ∈ l.take a) : x ∈ l.take b := by
  have : l.take a = (l.take b).take a := by rw [List.take_take, min_eq_left hab]
  rw [this] at hx
  exact List.mem_of_mem_take hx

private theorem burning_mono {t t' : ℕ} {v : Fin n} (h : Burning G r d t v) (ht : t ≤ t') :
    Burning G r d t' v := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ t' _ ih => exact .inl ih

private theorem burning_root (t : ℕ) : Burning G r d t r :=
  burning_mono (t := 0) (by simp [Burning]) (Nat.zero_le t)

private theorem Rooted.ne_root {h : Rooted G r par lev} {v : Fin n} (hv : 0 < lev v) : v ≠ r := by
  rintro rfl
  rw [h.lev_root] at hv
  exact lt_irrefl 0 hv

private theorem Rooted.eq_root (h : Rooted G r par lev) {v : Fin n} (hv : lev v = 0) : v = r := by
  by_contra hne
  have := h.lev_par v hne
  omega

private theorem Rooted.lev_le (h : Rooted G r par lev) {t : ℕ} {v : Fin n}
    (hb : Burning G r d t v) : lev v ≤ t := by
  induction t generalizing v with
  | zero =>
    have : v = r := hb
    subst this
    rw [h.lev_root]
  | succ t ih =>
    rcases hb with hb | ⟨_, u, hu, ha⟩
    · exact (ih hb).trans (Nat.le_succ t)
    · have hu' := ih hu
      rcases h.adj u v ha with ⟨hv, rfl⟩ | ⟨hu₀, rfl⟩
      · rw [h.lev_par v hv]
        omega
      · have := h.lev_par u hu₀
        omega

private theorem Rooted.par_burning (h : Rooted G r par lev) {t : ℕ} {v : Fin n}
    (hb : Burning G r d t v) (hv : v ≠ r) : Burning G r d t (par v) := by
  induction t generalizing v with
  | zero => exact absurd hb hv
  | succ t ih =>
    rcases hb with hb | ⟨_, u, hu, ha⟩
    · exact .inl (ih hb hv)
    · rcases h.adj u v ha with ⟨_, rfl⟩ | ⟨hu₀, rfl⟩
      · exact .inl hu
      · exact .inl (ih (ih hu hu₀) hv)

private theorem Rooted.burning_lev (h : Rooted G r par lev) {t : ℕ} {v : Fin n}
    (hb : Burning G r d t v) : Burning G r d (lev v) v := by
  induction t generalizing v with
  | zero =>
    have : v = r := hb
    subst this
    rw [h.lev_root]
    exact hb
  | succ t ih =>
    rcases hb with hb | ⟨hv, u, hu, ha⟩
    · exact ih hb
    · by_cases hr : v = r
      · subst hr
        exact burning_root _
      have hp : Burning G r d t (par v) := by
        rcases h.adj u v ha with ⟨_, rfl⟩ | ⟨hu₀, rfl⟩
        · exact hu
        · exact h.par_burning (h.par_burning hu hu₀) hr
      have hl : lev v ≤ t + 1 := h.lev_le (.inr ⟨hv, u, hu, ha⟩)
      rw [h.lev_par v hr]
      refine .inr ⟨fun hm => hv (mem_take_mono ?_ hm), par v, ih hp, h.par_adj v hr⟩
      rw [← h.lev_par v hr]
      exact hl

open Classical in
-- The vertices outside `B` with a neighbour in `B`.
private noncomputable def bdry (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => v ∉ B ∧ ∃ u ∈ B, G.Adj u v

private theorem mem_bdry {B : Finset (Fin n)} {v : Fin n} :
    v ∈ bdry G B ↔ v ∉ B ∧ ∃ u ∈ B, G.Adj u v := by
  classical
  simp [bdry]

-- Fire under a strategy that defends every boundary vertex of `B` by the time its level is
-- reached, and nothing in `B`.
private theorem Rooted.burning_iff (h : Rooted G r par lev) {B : Finset (Fin n)} (hr : r ∈ B)
    (hB : ∀ v ∈ B, v ≠ r → par v ∈ B) (hd : ∀ v ∈ bdry G B, v ∈ d.take (lev v))
    (hout : ∀ x ∈ d, x ∉ B) (t : ℕ) (v : Fin n) :
    Burning G r d t v ↔ v ∈ B ∧ lev v ≤ t := by
  induction t generalizing v with
  | zero =>
    constructor
    · intro hb
      have : v = r := hb
      subst this
      exact ⟨hr, by rw [h.lev_root]⟩
    · rintro ⟨-, hl⟩
      exact h.eq_root (Nat.le_zero.mp hl)
  | succ t ih =>
    constructor
    · rintro (hb | ⟨hv, u, hu, ha⟩)
      · obtain ⟨h₁, h₂⟩ := (ih v).mp hb
        exact ⟨h₁, h₂.trans (Nat.le_succ t)⟩
      · obtain ⟨hu₁, hu₂⟩ := (ih u).mp hu
        have hl : lev v ≤ t + 1 := by
          rcases h.adj u v ha with ⟨hv', rfl⟩ | ⟨hu₀, rfl⟩
          · rw [h.lev_par v hv']
            omega
          · have := h.lev_par u hu₀
            omega
        refine ⟨?_, hl⟩
        by_contra hvB
        exact hv (mem_take_mono hl (hd v (mem_bdry.mpr ⟨hvB, u, hu₁, ha⟩)))
    · rintro ⟨hvB, hl⟩
      rcases Nat.lt_or_ge (lev v) (t + 1) with hlt | hge
      · exact .inl ((ih v).mpr ⟨hvB, Nat.lt_succ_iff.mp hlt⟩)
      · have hv : v ≠ r := h.ne_root (by omega)
        have hlp := h.lev_par v hv
        refine .inr ⟨fun hm => hout v (List.mem_of_mem_take hm) hvB, par v,
          (ih (par v)).mpr ⟨hB v hvB hv, by omega⟩, h.par_adj v hv⟩

-- In a list sorted by level, a vertex lies among the first `lev v` entries when no level
-- `t` has more than `t` entries at level at most `t`.
private theorem mem_take_of_sorted {L : List (Fin n)} (hs : L.Pairwise fun a b => lev a ≤ lev b)
    (hn : L.Nodup) (hall : ∀ t, (L.toFinset.filter fun v => lev v ≤ t).card ≤ t) {v : Fin n}
    (hv : v ∈ L) : v ∈ L.take (lev v) := by
  classical
  by_contra hnot
  have hlen : lev v ≤ L.length := by
    by_contra hlt
    exact hnot (by rw [List.take_of_length_le (by omega)]; exact hv)
  have hdrop : v ∈ L.drop (lev v) := by
    rw [← List.take_append_drop (lev v) L, List.mem_append] at hv
    exact hv.resolve_left hnot
  have hpre : ∀ x ∈ L.take (lev v), lev x ≤ lev v := by
    intro x hx
    rw [← List.take_append_drop (lev v) L, List.pairwise_append] at hs
    exact hs.2.2 x hx v hdrop
  have hsub : insert v (L.take (lev v)).toFinset ⊆ L.toFinset.filter fun x => lev x ≤ lev v := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, le_rfl⟩
    · have hx' := List.mem_toFinset.mp hx
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_take hx'), hpre x hx'⟩
  have hcard := (Finset.card_le_card hsub).trans (hall (lev v))
  rw [Finset.card_insert_of_notMem (fun hm => hnot (List.mem_toFinset.mp hm)),
    List.toFinset_card_of_nodup ((hn.sublist (List.take_sublist _ _))), List.length_take,
    min_eq_left hlen] at hcard
  omega

open Classical in
/-- A burned set gives a strategy: an upward-closed set `B` containing the root, with a vertex
outside it and at most `t` boundary vertices at level at most `t` for every `t`, burns exactly
under the strategy defending its boundary by levels. -/
private theorem Rooted.strategy (h : Rooted G r par lev) {B : Finset (Fin n)} (hr : r ∈ B)
    (hB : ∀ v ∈ B, v ≠ r → par v ∈ B) {z : Fin n} (hz : z ∉ B)
    (hall : ∀ t, ((bdry G B).filter fun v => lev v ≤ t).card ≤ t) :
    ∃ d : List (Fin n), (∀ t (ht : t < d.length), ¬ Burning G r d t d[t]) ∧
      (∀ u v, Burning G r d d.length u → G.Adj u v → Burning G r d d.length v ∨ v ∈ d) ∧
      (Finset.univ.filter fun v => Burning G r d d.length v) = B := by
  classical
  let le : Fin n → Fin n → Bool := fun a b => decide (lev a ≤ lev b)
  let L := (bdry G B).toList.mergeSort le
  have hperm : L.Perm (bdry G B).toList := List.mergeSort_perm _ _
  have hsorted : L.Pairwise fun a b => lev a ≤ lev b := by
    have := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega)
      (bdry G B).toList
    exact this.imp fun hab => by simpa [le] using hab
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmemL : ∀ v, v ∈ L ↔ v ∈ bdry G B := fun v => by rw [hperm.mem_iff, Finset.mem_toList]
  have hLfin : L.toFinset = bdry G B := by
    ext v
    rw [List.mem_toFinset, hmemL]
  let m := Finset.univ.sup lev
  let d := L ++ List.replicate m z
  have htakeL : ∀ v ∈ bdry G B, v ∈ d.take (lev v) := by
    intro v hv
    have hv' := mem_take_of_sorted hsorted hnodup (by rw [hLfin]; exact hall) ((hmemL v).mpr hv)
    rw [List.take_append]
    exact List.mem_append_left _ hv'
  have hout : ∀ x ∈ d, x ∉ B := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (mem_bdry.mp ((hmemL x).mp hx)).1
    · rw [List.eq_of_mem_replicate hx]
      exact hz
  have hiff := h.burning_iff hr hB htakeL hout
  have hlev : ∀ v, lev v ≤ d.length := fun v =>
    (Finset.le_sup (Finset.mem_univ v)).trans (by simp [d, m])
  refine ⟨d, fun t ht hb => hout _ (List.getElem_mem ht) ((hiff t _).mp hb).1, ?_, ?_⟩
  · intro u v hu ha
    by_cases hv : v ∈ B
    · exact .inl ((hiff _ v).mpr ⟨hv, hlev v⟩)
    · refine .inr (List.mem_of_mem_take (htakeL v (mem_bdry.mpr ⟨hv, u, ((hiff _ u).mp hu).1,
        ha⟩)))
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, hlev v⟩⟩

open Classical in
/-- A strategy gives a burned set: the vertices burning at the end contain the root, are closed
upwards and have at most `t` boundary vertices at level at most `t` for every `t`. -/
private theorem Rooted.burned (h : Rooted G r par lev) {d : List (Fin n)}
    (stop : ∀ u v, Burning G r d d.length u → G.Adj u v → Burning G r d d.length v ∨ v ∈ d) :
    let B := Finset.univ.filter fun v => Burning G r d d.length v
    r ∈ B ∧ (∀ v ∈ B, v ≠ r → par v ∈ B) ∧
      ∀ t, ((bdry G B).filter fun v => lev v ≤ t).card ≤ t := by
  classical
  intro B
  have hmem : ∀ v, v ∈ B ↔ Burning G r d d.length v := fun v => by simp [B]
  have hup : ∀ v ∈ B, v ≠ r → par v ∈ B := fun v hv hr =>
    (hmem _).mpr (h.par_burning ((hmem v).mp hv) hr)
  refine ⟨(hmem r).mpr (burning_root _), hup, fun t => ?_⟩
  have key : ∀ v ∈ bdry G B, v ∈ d.take (lev v) := by
    intro v hv
    obtain ⟨hvB, u, hu, ha⟩ := mem_bdry.mp hv
    rcases h.adj u v ha with ⟨hv₀, rfl⟩ | ⟨hu₀, rfl⟩
    · have hub := (hmem _).mp hu
      have hl := h.lev_le hub
      have hlv := h.lev_par v hv₀
      rcases Nat.lt_or_ge (lev (par v)) d.length with hlt | hge
      · by_contra hnot
        apply hvB
        refine (hmem v).mpr (burning_mono (t := lev (par v) + 1) (.inr ⟨?_, par v,
          h.burning_lev hub, ha⟩) (by omega))
        rwa [← hlv]
      · rcases stop _ v hub ha with hb | hd
        · exact absurd ((hmem v).mpr hb) hvB
        · rw [List.take_of_length_le (by omega)]
          exact hd
    · exact absurd (hup _ hu hu₀) hvB
  calc ((bdry G B).filter fun v => lev v ≤ t).card ≤ (d.take t).toFinset.card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨hv₁, hv₂⟩ := Finset.mem_filter.mp hv
        exact List.mem_toFinset.mpr (mem_take_mono hv₂ (key v hv₁))
    _ ≤ (d.take t).length := List.toFinset_card_le _
    _ ≤ t := List.length_take_le _ _

end Rooted

/-! ### Trees given by a list of parents -/

section Parents

-- The edges of the tree on `n + 1` vertices in which vertex `w + 1` has parent `p w`.
private def parentEdges (n : ℕ) (p : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun w => (p w, w + 1)

-- Levels: the root `0` is at level `0`, and `w + 1` one level below its parent `p w ≤ w`.
private def levOf (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => if p w ≤ w then levOf p (p w) + 1 else 0
termination_by v => v
decreasing_by omega

variable {n k : ℕ} {p : ℕ → ℕ}

private theorem mem_parentEdges {a b : ℕ} :
    (a, b) ∈ parentEdges n p ↔ ∃ w < n, p w = a ∧ w + 1 = b := by
  simp [parentEdges, List.mem_map, List.mem_range]

-- The parent of a vertex of the tree of `p` (the root is its own parent).
private def parOf (n : ℕ) (p : ℕ → ℕ) (hp : ∀ w < n, p w ≤ w) (v : Fin (n + 1)) :
    Fin (n + 1) :=
  if h : v.val = 0 then v else ⟨p (v.val - 1), by have := hp (v.val - 1) (by omega); omega⟩

private theorem adj_parents (hp : ∀ w < n, p w ≤ w) (u v : Fin (n + 1)) :
    (Graph (n + 1, parentEdges n p, 0, k)).Adj u v ↔
      (∃ w < n, p w = u.val ∧ w + 1 = v.val) ∨ (∃ w < n, p w = v.val ∧ w + 1 = u.val) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_parentEdges]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun huv => ?_, h⟩
    subst huv
    rcases h with ⟨w, hw, h₁, h₂⟩ | ⟨w, hw, h₁, h₂⟩ <;> have := hp w hw <;> omega

private theorem rooted_parents (hp : ∀ w < n, p w ≤ w) :
    Rooted (Graph (n + 1, parentEdges n p, 0, k)) ⟨0, by omega⟩ (parOf n p hp)
      (fun v => levOf p v.val) where
  lev_root := by simp [levOf]
  par_adj v hv := by
    have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
    rw [adj_parents hp]
    refine .inl ⟨v.val - 1, by omega, ?_, by omega⟩
    simp [parOf, hv']
  lev_par v hv := by
    have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
    obtain ⟨w, hw⟩ : ∃ w, v.val = w + 1 := ⟨v.val - 1, by omega⟩
    have hpw := hp w (by omega)
    simp only [parOf, hw, Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceDIte]
    rw [levOf, ite_eq_left_iff.mpr (fun h => absurd hpw h)]
  adj u v h := by
    rw [adj_parents hp] at h
    rcases h with ⟨w, hw, h₁, h₂⟩ | ⟨w, hw, h₁, h₂⟩
    · refine .inl ⟨fun h => by rw [h] at h₂; simp at h₂, Fin.ext ?_⟩
      simp [parOf, show v.val ≠ 0 by omega, show v.val - 1 = w by omega, h₁]
    · refine .inr ⟨fun h => by rw [h] at h₂; simp at h₂, Fin.ext ?_⟩
      simp [parOf, show u.val ≠ 0 by omega, show u.val - 1 = w by omega, h₁]

private theorem edges_parents (hp : ∀ w < n, p w ≤ w) :
    (parentEdges n p).Nodup ∧ ∀ e ∈ parentEdges n p, e.1 < n + 1 ∧ e.2 < n + 1 ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ parentEdges n p := by
  refine ⟨List.Nodup.map (fun a b h => by simpa using congrArg Prod.snd h) List.nodup_range, ?_⟩
  rintro ⟨a, b⟩ he
  obtain ⟨w, hw, rfl, rfl⟩ := mem_parentEdges.mp he
  have := hp w hw
  refine ⟨by omega, by omega, by omega, fun h => ?_⟩
  obtain ⟨w', hw', h₁, h₂⟩ := mem_parentEdges.mp h
  have := hp w' hw'
  omega

private theorem reach_parents (hp : ∀ w < n, p w ≤ w) (v : Fin (n + 1)) :
    (Graph (n + 1, parentEdges n p, 0, k)).Reachable ⟨0, by omega⟩ v := by
  obtain ⟨m, hm⟩ := v
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rfl
    | succ w =>
      have hw : w < n := by simpa using hm
      have hpw := hp w hw
      have hpn : p w < n + 1 := by omega
      refine (ih (p w) (by omega) hpn).trans (SimpleGraph.Adj.reachable ?_)
      exact (adj_parents hp _ _).mpr (.inl ⟨w, hw, rfl, rfl⟩)

private theorem card_edges_parents (hp : ∀ w < n, p w ≤ w) :
    Nat.card (Graph (n + 1, parentEdges n p, 0, k)).edgeSet = n := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  conv_rhs => rw [← Finset.card_range n]
  symm
  refine Finset.card_bij (fun w hw =>
    s((⟨p w, by have h₁ := Finset.mem_range.mp hw; have := hp w h₁; omega⟩ : Fin (n + 1)),
      (⟨w + 1, by have := Finset.mem_range.mp hw; omega⟩ : Fin (n + 1)))) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, adj_parents hp]
    exact .inl ⟨w, Finset.mem_range.mp hw, rfl, rfl⟩
  · intro w₁ hw₁ w₂ hw₂ h
    have h₁ := hp w₁ (Finset.mem_range.mp hw₁)
    have h₂ := hp w₂ (Finset.mem_range.mp hw₂)
    simp only [Sym2.eq_iff, Fin.mk.injEq] at h
    omega
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, adj_parents hp] at he
      rcases he with ⟨w, hw, h₁, h₂⟩ | ⟨w, hw, h₁, h₂⟩
      · exact ⟨w, Finset.mem_range.mpr hw, Sym2.eq_iff.mpr (.inl ⟨Fin.ext h₁, Fin.ext h₂⟩)⟩
      · exact ⟨w, Finset.mem_range.mpr hw, Sym2.eq_iff.mpr (.inr ⟨Fin.ext h₁, Fin.ext h₂⟩)⟩

open Classical in
private theorem degree_parents (hp : ∀ w < n, p w ≤ w)
    (hdeg : ∀ v < n + 1, ((Finset.range n).filter fun w => p w = v).card +
      (if v = 0 then 0 else 1) ≤ 3) (v : Fin (n + 1)) :
    (Graph (n + 1, parentEdges n p, 0, k)).degree v ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let C : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun u => u.val ≠ 0 ∧ p (u.val - 1) = v.val
  let P : Finset (Fin (n + 1)) := if v.val = 0 then ∅ else {parOf n p hp v}
  have hsub : (Graph (n + 1, parentEdges n p, 0, k)).neighborFinset v ⊆ C ∪ P := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset, adj_parents hp] at hu
    rcases hu with ⟨w, hw, h₁, h₂⟩ | ⟨w, hw, h₁, h₂⟩
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩)
      rw [show u.val - 1 = w by omega]
      exact h₁
    · have hv0 : v.val ≠ 0 := by omega
      refine Finset.mem_union_right _ ?_
      simp only [P, hv0, ↓reduceIte, Finset.mem_singleton]
      ext
      simp [parOf, hv0, show v.val - 1 = w by omega, h₁]
  have hC : C.card ≤ ((Finset.range n).filter fun w => p w = v.val).card := by
    refine Finset.card_le_card_of_injOn (fun u => u.val - 1) (fun u hu => ?_)
      (fun a ha b hb h => ?_)
    · obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change u.val - 1 < n; omega), h₂⟩
    · have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      exact Fin.ext (by simp only at h; omega)
  have hP : P.card = if v.val = 0 then 0 else 1 := by
    simp only [P]
    split_ifs <;> simp
  calc ((Graph (n + 1, parentEdges n p, 0, k)).neighborFinset v).card ≤ (C ∪ P).card :=
        Finset.card_le_card hsub
    _ ≤ C.card + P.card := Finset.card_union_le _ _
    _ ≤ 3 := by rw [hP]; have := hdeg v.val v.isLt; omega

private theorem wellFormed_parents (hp : ∀ w < n, p w ≤ w)
    (hdeg : ∀ v < n + 1, ((Finset.range n).filter fun w => p w = v).card +
      (if v = 0 then 0 else 1) ≤ 3) (hk : 0 < k) :
    WellFormed (n + 1, parentEdges n p, 0, k) := by
  have : Nonempty (Fin (n + 1)) := ⟨0⟩
  have conn : (Graph (n + 1, parentEdges n p, 0, k)).Connected :=
    ⟨fun u v => (reach_parents hp u).symm.trans (reach_parents hp v)⟩
  refine ⟨edges_parents hp, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩,
    fun v => degree_parents hp hdeg v, by simp, hk⟩
  rw [card_edges_parents hp, Nat.card_fin]

open Classical in
/-- For the tree of a parent list, a strategy burning at most `k < n + 1` vertices exists exactly
when some upward-closed set of at most `k` vertices containing the root has at most `t` boundary
vertices at level at most `t`, for every `t`. -/
private theorem feasible_parents_iff (hp : ∀ w < n, p w ≤ w) (hk : k < n + 1) :
    FirefighterFeasible (n + 1, parentEdges n p, 0, k) ↔
      ∃ B : Finset (Fin (n + 1)), (⟨0, by omega⟩ : Fin (n + 1)) ∈ B ∧
        (∀ v ∈ B, v ≠ ⟨0, by omega⟩ → parOf n p hp v ∈ B) ∧ B.card ≤ k ∧
        ∀ t, ((bdry (Graph (n + 1, parentEdges n p, 0, k)) B).filter
          fun v => levOf p v.val ≤ t).card ≤ t := by
  have hR := rooted_parents (k := k) hp
  constructor
  · rintro ⟨h0, d, legal, stop, count⟩
    obtain ⟨hr, hup, hall⟩ := hR.burned stop
    exact ⟨_, hr, hup, count, hall⟩
  · rintro ⟨B, hr, hup, hcard, hall⟩
    obtain ⟨z, hz⟩ : ∃ z, z ∉ B := by
      by_contra! h
      have := Finset.card_le_card (fun v _ => h v : (Finset.univ : Finset (Fin (n + 1))) ⊆ B)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨d, legal, stop, hB⟩ := hR.strategy hr hup hz hall
    exact ⟨by simp, d, legal, stop, by rw [hB]; exact hcard⟩

end Parents

/-! ### The gadget -/

open Construction

section Bridge

variable {n k : ℕ} {p : ℕ → ℕ} {B : ℕ → Prop} {M : Finset (Fin (n + 1))}

private theorem lev_step (hp : ∀ u, p u ≤ u) (i : ℕ) :
    levOf p (i + 1) = levOf p (p i) + 1 := by rw [levOf, ite_eq_left (hp i)]

private theorem tally_card (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    tally 0 n P = ((Finset.range n).filter P).card := by
  simp only [tally, Nat.zero_add, Finset.card_filter]

private theorem tally_shift {P : ℕ → Prop} {S : Finset (Fin (n + 1))}
    (hz : 0 ∉ S) (he : ∀ v : Fin (n + 1), v ≠ 0 → (v ∈ S ↔ P (v.val - 1))) :
    tally 0 n P = S.card := by
  classical
  rw [tally_card]
  refine Finset.card_bij (fun u hu => (⟨u + 1, Nat.succ_lt_succ (Finset.mem_range.mp
    (Finset.mem_filter.mp hu).1)⟩ : Fin (n + 1))) ?_ ?_ ?_
  · intro u hu
    rw [he _ (by intro h; have := congrArg Fin.val h; simp at this)]
    exact (Finset.mem_filter.mp hu).2
  · intro u hu v hv h; simpa using congrArg Fin.val h
  · intro v hv
    have hv' : v ≠ 0 := fun h => hz (h ▸ hv)
    have hn : v.val ≠ 0 := fun h => hv' (Fin.ext h)
    exact ⟨v.val - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (he v hv').mp hv⟩,
      Fin.ext (by simp only; omega)⟩

private theorem tally_gain (he : ∀ v : Fin (n + 1), v ∈ M ↔ B v.val) (hz : B 0) :
    tally 0 n (fun u => ¬B (u + 1)) + M.card = n + 1 := by
  have hh : tally 0 n (fun u => ¬B (u + 1)) = Mᶜ.card := by
    apply tally_shift (S := Mᶜ)
    · simpa using (he 0).mpr hz
    · intro v hv
      have hn : v.val ≠ 0 := fun h => hv (Fin.ext h)
      rw [Finset.mem_compl, he, Nat.sub_add_cancel (by omega)]
  rw [hh, Finset.card_compl_add_card, Fintype.card_fin]

private theorem par_val (hp : ∀ w < n, p w ≤ w) (v : Fin (n + 1)) (hv : v ≠ 0) :
    (parOf n p hp v).val = p (v.val - 1) := by
  simp [parOf, show v.val ≠ 0 from fun h => hv (Fin.ext h)]

private theorem up_iff (hp : ∀ w < n, p w ≤ w) (he : ∀ v : Fin (n + 1), v ∈ M ↔ B v.val) :
    (∀ v ∈ M, v ≠ 0 → parOf n p hp v ∈ M) ↔ Up p B 0 n := by
  constructor
  · intro h u _ hu hb
    let v : Fin (n + 1) := ⟨u + 1, by omega⟩
    have hn : v ≠ 0 := fun h => by have := congrArg Fin.val h; simp [v] at this
    have hh := (he _).mp (h v ((he _).mpr hb) hn)
    rw [par_val hp v hn] at hh
    exact hh
  · intro h v hv hn
    have hv' : v.val ≠ 0 := fun e => hn (Fin.ext e)
    rw [he, par_val hp v hn]
    apply h _ (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)]
    exact (he _).mp hv

private theorem tally_border (hp : ∀ u, p u ≤ u) (he : ∀ v : Fin (n + 1), v ∈ M ↔ B v.val)
    (hz : B 0) (hu : Up p B 0 n) (t : ℕ) :
    tally 0 n (Border p (levOf p) B t) =
      ((bdry (Graph (n + 1, parentEdges n p, 0, k)) M).filter
        fun v => levOf p v.val ≤ t).card := by
  let hp' : ∀ w < n, p w ≤ w := fun w _ => hp w
  have hR := rooted_parents (k := k) hp'
  have hup := (up_iff hp' he).mpr hu
  apply tally_shift
  · exact fun h => (mem_bdry.mp (Finset.mem_filter.mp h).1).1 ((he 0).mpr hz)
  · intro v hv
    have hn : v.val - 1 + 1 = v.val := Nat.sub_add_cancel (by
      have : v.val ≠ 0 := fun h => hv (Fin.ext h); omega)
    have hlev : levOf p v.val = levOf p (p (v.val - 1)) + 1 := by
      exact (congrArg (levOf p) hn).symm.trans (lev_step hp _)
    rw [Finset.mem_filter, mem_bdry, hlev, Border, hn]
    constructor
    · rintro ⟨⟨hvM, u, huM, ha⟩, hl⟩
      refine ⟨?_, fun h => hvM ((he _).mpr h), hl⟩
      rcases hR.adj u v ha with ⟨-, rfl⟩ | ⟨hne, h⟩
      · rw [← par_val hp' v hv]; exact (he _).mp huM
      · exact absurd (h ▸ hup u huM hne : v ∈ M) hvM
    · rintro ⟨h, h', hl⟩
      refine ⟨⟨fun h => h' ((he _).mp h), parOf n p hp' v, ?_, hR.par_adj v hv⟩, hl⟩
      rwa [he, par_val hp' v hv]

private theorem feasible_forest (ts : List Construction.Tree) (k : ℕ) (hk : k < mass ts + 1) :
    let p := parents (codes ts 0)
    FirefighterFeasible (mass ts + 1, parentEdges (mass ts) p, 0, k) ↔
      ∃ f a, Cuts ts f a ∧ mass ts + 1 ≤ k + a ∧ ∀ j, pref f j ≤ j := by
  classical
  intro p
  have hp : ∀ u, p u ≤ u := parents_le _
  have hb : Block p 0 (codes ts (0 - 0)) := block_all _
  rw [feasible_parents_iff (fun w _ => hp w) hk]
  constructor
  · rintro ⟨M, hz, hup, hcard, hall⟩
    let B := fun u => ∃ v ∈ M, v.val = u
    have he : ∀ v : Fin (mass ts + 1), v ∈ M ↔ B v.val := by
      intro v
      refine ⟨fun h => ⟨v, h, rfl⟩, ?_⟩
      rintro ⟨u, hu, huv⟩; exact Fin.ext huv ▸ hu
    have hz' : B 0 := (he 0).mp hz
    have hu := (up_iff (fun w _ => hp w) he).mp hup
    obtain ⟨f, a, hc, hs⟩ := scans_decode hp (lev_step hp) le_rfl hb hz' (by rw [levOf] :
      levOf p 0 = 0) hu
    refine ⟨f, a, hc, ?_, fun j => ?_⟩
    · have := tally_gain he hz'; rw [hs.gain] at this; omega
    · have hh := hall j
      rw [← tally_border hp he hz' hu, hs.cuts, Nat.sub_zero] at hh
      exact hh
  · rintro ⟨f, a, hc, ha, hh⟩
    obtain ⟨B, hB, hs⟩ := scans_encode hp (lev_step hp) hc le_rfl hb (B := fun _ => True)
      trivial (by rw [levOf] : levOf p 0 = 0)
    let M := Finset.univ.filter (fun v : Fin (mass ts + 1) => B v.val)
    have he : ∀ v : Fin (mass ts + 1), v ∈ M ↔ B v.val := fun v => by simp [M]
    have hz : B 0 := (hB 0 le_rfl).mp trivial
    refine ⟨M, (he 0).mpr hz, (up_iff _ he).mpr hs.up, ?_, fun t => ?_⟩
    · have := tally_gain he hz; rw [hs.gain] at this; omega
    · rw [← tally_border hp he hz hs.up, hs.cuts, Nat.sub_zero]; exact hh _

private def pack (x : Row) : FirefighterInstance :=
  let ts := x.1 :: x.2
  (mass ts + 1, parentEdges (mass ts) (parents (codes ts 0)), 0, mass ts + 1 - budget x.1)

private theorem pack_correct (x : Row) (hv : Valid x) (hl : x.2.length = 2) :
    WellFormed (pack x) ∧ FirefighterFeasible (pack x) ↔ Win x := by
  classical
  let ts := x.1 :: x.2
  let p := parents (codes ts 0)
  have hq : 0 < budget x.1 := by
    have hn := hv.2.1
    cases he : x.1 with
    | nil => contradiction
    | fork l r => simp
  have hb : Bounded x.1 ts := by
    intro t ht
    rcases List.mem_cons.mp ht with h | h
    · rw [h]; exact hv.1.self
    · exact (hv.2.2.1 _ h).1
  change WellFormed (pack x) ∧
      FirefighterFeasible (mass ts + 1, parentEdges (mass ts) p, 0, mass ts + 1 - budget x.1) ↔
    Covers x.1 ts ∅
  have hf := feasible_forest ts (mass ts + 1 - budget x.1) (by omega)
  dsimp only at hf
  rw [hf, ← priced_iff hb]
  constructor
  · rintro ⟨hw, f, a, hc, ha, hh⟩
    have hk : 0 < mass ts + 1 - budget x.1 := hw.2.2.2.2
    exact ⟨f, a, hc, by omega, hh⟩
  · rintro ⟨f, a, hc, ha, hh⟩
    have hp : ∀ u, p u ≤ u := parents_le _
    have hblock : Block p 0 (codes ts (0 - 0)) := block_all _
    obtain ⟨B, _, hs⟩ := scans_encode hp (lev_step hp) hc le_rfl hblock (B := fun _ => True)
      trivial (by rw [levOf] : levOf p 0 = 0)
    have hm : a ≤ mass ts := by
      rw [← hs.gain, tally_card]
      exact (Finset.card_filter_le _ _).trans (by simp)
    refine ⟨wellFormed_parents (fun w _ => hp w) ?_ (by change 0 < mass ts + 1 - budget x.1; omega),
      f, a, hc, by omega, hh⟩
    intro v _
    have hd := hblock.degrees le_rfl v
    rw [tally_card, show ts.length = 3 by simp [ts, hl]] at hd
    change ((Finset.range (mass ts)).filter fun w => p w = v).card + _ ≤ 3
    split_ifs at * <;> omega

end Bridge

private theorem polyPackRow : PolyRaw (fun w => pack (reduceRow w)) := by
  have hc := Raw.output.comp PolyRaw.fst
  have hb := Raw.output.comp PolyRaw.snd
  have hn := hc.comp PolyRaw.length
  have hn' := hn.comp PolyRaw.succ
  have hedges : PolyRaw (fun l : List ℕ => parentEdges l.length (parents l)) := by
    have hi : PolyRaw (fun p : List ℕ × ℕ => p.2) := PolyRaw.snd
    have hw : PolyRaw (fun p : List ℕ × ℕ => p.1[p.2]?.getD 0) := Raw.lookup 0
    exact PolyRaw.listMap (f := fun l i => (parents l i, i + 1)) PolyRaw.rangeLength
      ((hi.natSub hw).pair (hi.comp PolyRaw.succ))
  refine (hn'.pair ((hc.comp hedges).pair ((PolyRaw.const 0).pair (hn'.natSub hb)))).congr ?_
  intro w
  simp only [codes_length, pack]

/-! ### The reduction -/

/-- **SAT reduces to FIREFIGHTER on trees of maximum degree three.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Finbow, King, MacGillivray and Rizzi (2007). -/
public theorem satDec_polyManyOneRed_firefighterMaxDegreeThreeTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec firefighterMaxDegreeThreeTreeDec := by
  let f := fun w => pack (reduceRow w)
  have hf : PolyRaw f := polyPackRow
  refine (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    MetaMathlibExt.cook_levin_SAT_np_complete.1).trans
    ⟨fun w => bitEncode (f w), (PolyRaw.isPolyTime hf).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun w => ?_⟩
  simp only [firefighterMaxDegreeThreeTreeDec, bitDecode_bitEncode, denseSatDec]
  obtain ⟨hv, hl, he⟩ := row_spec w
  exact decide_eq_decide.mpr (he.symm.trans (pack_correct _ hv hl).symm)

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree
