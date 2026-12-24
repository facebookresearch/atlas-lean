/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DominatingSetPlanarCubicDefs
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Gadgets
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.Correctness
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.EmitGrid
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SAT reduces to DOMINATING SET on planar cubic graphs

Use the partial grid produced from dense SAT, with its explicit embedding into the integer
lattice. Replacing each site by eight blocks of seven vertices makes the graph cubic.
Every dominating set uses at least sixteen vertices per site. After charging cap roots
to their parents, the sites with more than two core picks dominate the original graph.
Conversely, each site in a dominating set costs just one extra vertex. Both the graph and
its budget are constructed on the canonical encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarCubic

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DenseSAT
open DominatingSet DominatingSetPartialGrid.Gadgets DominatingSetPartialGrid.Construction
open DominatingSetPartialGrid.Correctness DominatingSetPartialGrid.PadDense
open DominatingSetPartialGrid.EmitGrid

/-! ### A uniform cubic replacement for a grid site

Block zero is a path with a chord. Each of its seven spare incidences has a cap, a
seven-cycle with three chords. Along a grid edge we switch two core-to-cap edges to
a core-to-core and a cap-to-cap edge. In particular, an occupied incidence still has
its own cap, so the vertex count and the extra budget are independent of the edges.
-/

private abbrev Cell := Fin 8 × Fin 7
private abbrev Site (i : DominatingSetInstance) := Fin i.1
private abbrev Vertex (i : DominatingSetInstance) := Site i × Cell

private def pieces (b : Fin 8) : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6)] ++
    if b = 0 then [(0, 4)] else [(6, 0), (1, 3), (2, 5), (4, 6)]

private def inside (b : Fin 8) (j k : Fin 7) : Bool :=
  decide ((j, k) ∈ pieces b ∨ (k, j) ∈ pieces b)

-- West, south, east, north, then the three permanently capped incidences.
private def owner (d : Fin 7) : Fin 7 := ![0, 3, 6, 6, 1, 2, 5] d

private def tip (d : Fin 7) (s : Bool) : Cell := if s then (0, owner d) else (d.succ, 0)

private def bearing (a b : ℤ × ℤ) : Fin 7 :=
  if b.1 < a.1 then 0 else if b.2 < a.2 then 1 else if a.1 < b.1 then 2 else 3

private def direction (n u v : ℕ) := bearing (gridCoord n u) (gridCoord n v)

variable {i : DominatingSetInstance} {n : ℕ}

private def OnGrid (n : ℕ) (i : DominatingSetInstance) : Prop :=
  ∀ ⦃u v : Site i⦄, (Graph i).Adj u v → isGridEdge (gridCoord n u) (gridCoord n v)

private def Uses (n : ℕ) (i : DominatingSetInstance) (v : Site i) (d : Fin 7) : Prop :=
  ∃ w : Site i, (Graph i).Adj v w ∧ direction n v w = d

private def Joins (n : ℕ) (i : DominatingSetInstance) (v : Site i) (d : Fin 7) (s : Bool)
    (w : Site i) (q : Cell) : Prop :=
  (v = w ∧ ¬Uses n i v d ∧ q = tip d (!s)) ∨
  ((Graph i).Adj v w ∧ direction n v w = d ∧ q = tip (direction n w v) s)

private def Linked (n : ℕ) (i : DominatingSetInstance) (v : Site i) (p : Cell)
    (w : Site i) (q : Cell) : Prop :=
  (v = w ∧ p.1 = q.1 ∧ inside p.1 p.2 q.2) ∨
    ∃ d s, p = tip d s ∧ Joins n i v d s w q

private theorem linked_symm {v w : Site i} {p q : Cell} (h : Linked n i v p w q) :
    Linked n i w q v p := by
  rcases h with ⟨rfl, he, ha⟩ | ⟨d, s, rfl, (⟨rfl, hn, rfl⟩ | ⟨ha, rfl, rfl⟩)⟩
  · exact .inl ⟨rfl, he.symm, by simpa [inside, he, or_comm] using ha⟩
  · exact .inr ⟨d, !s, rfl, .inl ⟨rfl, hn, by simp⟩⟩
  · exact .inr ⟨_, s, rfl, .inr ⟨ha.symm, rfl, rfl⟩⟩

private theorem linked_ne {v w : Site i} {p q : Cell} (h : Linked n i v p w q) :
    (v, p) ≠ (w, q) := by
  rintro he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rcases h with ⟨_, _, ha⟩ | ⟨d, s, rfl, (⟨_, _, he⟩ | ⟨ha, _⟩)⟩
  · exact (show ∀ b j, inside b j j ≠ true by decide) _ _ ha
  · exact (show ∀ d s, tip d s ≠ tip d (!s) by decide) _ _ he
  · exact ha.ne rfl

private def label (i : DominatingSetInstance) : Vertex i ≃ Fin (i.1 * 56) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private def edgeTest (n : ℕ) (i : DominatingSetInstance) (x y : ℕ) : Prop :=
  ∃ a : Fin (i.1 * 56), ∃ b : Fin (i.1 * 56), a.val = x ∧ b.val = y ∧
    Linked n i ((label i).symm a).1 ((label i).symm a).2
      ((label i).symm b).1 ((label i).symm b).2

open Classical in
private noncomputable abbrev expand (n : ℕ) (i : DominatingSetInstance) : DominatingSetInstance :=
  let vs := List.range (i.1 * 56)
  (i.1 * 56, (vs ×ˢ vs).filter fun e => decide (e.1 < e.2 ∧ edgeTest n i e.1 e.2),
    16 * i.1 + i.2.2)

private theorem edge_mem {x y : ℕ} : (x, y) ∈ (expand n i).2.1 ↔
    x < i.1 * 56 ∧ y < i.1 * 56 ∧ x < y ∧ edgeTest n i x y := by
  simp [List.mem_product, and_assoc]

private theorem expand_simple (n : ℕ) (i : DominatingSetInstance) :
    DominatingSet.WellFormed (expand n i) := by
  refine ⟨List.Nodup.filter _ (List.nodup_range.product List.nodup_range), ?_⟩
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy, hxy, _⟩ := edge_mem.mp h
  exact ⟨hx, hy, hxy.ne, fun h' => hxy.not_ge (edge_mem.mp h').2.2.1.le⟩

private theorem label_adj {v w : Site i} {p q : Cell} :
    (Graph (expand n i)).Adj (label i (v, p)) (label i (w, q)) ↔ Linked n i v p w q := by
  have test (a b : Vertex i) : edgeTest n i (label i a) (label i b) ↔
      Linked n i a.1 a.2 b.1 b.2 := by
    simp [edgeTest, ← Fin.ext_iff]
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, edge_mem, edge_mem,
    test, test]
  constructor
  · rintro ⟨_, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
    · exact h
    · exact linked_symm h
  · intro h
    have hne := (label i).injective.ne (linked_ne h)
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with he | he
    · exact .inl ⟨Fin.isLt _, Fin.isLt _, he, h⟩
    · exact .inr ⟨Fin.isLt _, Fin.isLt _, he, linked_symm h⟩

/-! ### Degree -/

private theorem bearing_unique {a b c : ℤ × ℤ} (hb : isGridEdge a b) (hc : isGridEdge a c)
    (he : bearing a b = bearing a c) : b = c := by
  simp only [isGridEdge, decide_eq_true_eq] at hb hc
  unfold bearing at he
  split_ifs at he <;> first | contradiction | exact Prod.ext (by omega) (by omega)

private theorem joins_unique (hg : OnGrid n i) (v : Site i) (d : Fin 7) (s : Bool) :
    ∃! z : Vertex i, Joins n i v d s z.1 z.2 := by
  by_cases h : Uses n i v d
  · obtain ⟨w, ha, rfl⟩ := h
    refine ⟨(w, tip (direction n w v) s), .inr ⟨ha, rfl, rfl⟩, ?_⟩
    rintro ⟨u, q⟩ h
    change Joins n i v _ s u q at h
    rcases h with ⟨_, hn, _⟩ | ⟨hu, he, rfl⟩
    · exact (hn ⟨w, ha, rfl⟩).elim
    · have : u = w := Fin.ext (gridCoord_injective n (bearing_unique (hg hu) (hg ha) he))
      subst u
      rfl
  · refine ⟨(v, tip d (!s)), .inl ⟨rfl, h, rfl⟩, ?_⟩
    rintro ⟨w, q⟩ hw
    change Joins n i v d s w q at hw
    rcases hw with ⟨rfl, _, rfl⟩ | ⟨ha, he, _⟩
    · rfl
    · exact (h ⟨w, ha, he⟩).elim

private def slots (p : Cell) := Finset.univ.filter fun e : Fin 7 × Bool => p = tip e.1 e.2

private def internalNb (p : Cell) := Finset.univ.filter fun k : Fin 7 => inside p.1 p.2 k

private theorem local_degree : ∀ p, (internalNb p).card + (slots p).card = 3 := by decide +kernel

private theorem join_inj {v w : Site i} {p q : Cell} {d e : Fin 7} {s t : Bool}
    (hp : p = tip d s) (hp' : p = tip e t) (h : Joins n i v d s w q)
    (h' : Joins n i v e t w q) : (d, s) = (e, t) := by
  rcases h with ⟨rfl, _, hq⟩ | ⟨ha, rfl, hq⟩ <;>
    rcases h' with ⟨he, _, hq'⟩ | ⟨hb, he, hq'⟩
  · exact (show ∀ d e s t, tip d s = tip e t → tip d (!s) = tip e (!t) →
      (d, s) = (e, t) by decide) _ _ _ _ (hp.symm.trans hp') (hq.symm.trans hq')
  · exact (hb.ne rfl).elim
  · exact (ha.ne he).elim
  · subst e
    exact (show ∀ d s t, tip d s = tip d t → ∀ j : Fin 7, (j, s) = (j, t) by decide)
      _ _ _ (hq.symm.trans hq') _

open Classical in
private theorem cubic (hg : OnGrid n i) : (Graph (expand n i)).IsRegularOfDegree 3 := by
  intro x
  obtain ⟨⟨v, p⟩, rfl⟩ := (label i).surjective x
  have ex (a : Fin 7 × Bool) : ∃ z : Vertex i, Joins n i v a.1 a.2 z.1 z.2 ∧
      ∀ y : Vertex i, Joins n i v a.1 a.2 y.1 y.2 → y = z := joins_unique hg v a.1 a.2
  choose f hf hu using ex
  let a := fun k : Fin 7 => label i (v, p.1, k)
  let b := fun e : Fin 7 × Bool => label i (f e)
  have hs : ∀ e, e ∈ slots p ↔ p = tip e.1 e.2 := by simp [slots]
  have hi : ∀ k, k ∈ internalNb p ↔ inside p.1 p.2 k := by simp [internalNb]
  have hb : Set.InjOn b ↑(slots p) := by
    intro e he g hg' heq
    have hfg : f e = f g := (label i).injective heq
    have h := hf e
    rw [hfg] at h
    exact join_inj ((hs e).mp he) ((hs g).mp hg') h (hf g)
  have hd : Disjoint ((internalNb p).image a) ((slots p).image b) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hy'
    have h := hf e
    rw [show f e = (v, p.1, k) from (label i).injective heq] at h
    obtain ⟨d, s⟩ := e
    have hp := (hs (d, s)).mp he
    rcases h with ⟨_, _, hq⟩ | ⟨ha, _⟩
    · have hne : ∀ d s, (tip d s).1 ≠ (tip d (!s)).1 := by decide
      have hpk := congrArg Prod.fst hq
      exact hne d s ((congrArg Prod.fst hp).symm.trans hpk)
    · exact ha.ne rfl
  have hn : (Graph (expand n i)).neighborFinset (label i (v, p)) =
      (internalNb p).image a ∪ (slots p).image b := by
    ext y
    obtain ⟨⟨w, q⟩, rfl⟩ := (label i).surjective y
    rw [SimpleGraph.mem_neighborFinset, label_adj, Finset.mem_union]
    constructor
    · rintro (⟨rfl, h, hj⟩ | ⟨d, s, hp, hj⟩)
      · exact .inl (Finset.mem_image.mpr ⟨q.2, (hi _).mpr hj, by simp [a, h]⟩)
      · exact .inr (Finset.mem_image.mpr ⟨(d, s), (hs _).mpr hp,
          congrArg (label i) (hu (d, s) (w, q) hj).symm⟩)
    · rintro (h | h)
      · obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
        have h' : (v, p.1, k) = (w, q) := (label i).injective he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact .inl ⟨rfl, rfl, (hi k).mp hk⟩
      · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
        have h := hf e
        rw [show f e = (w, q) from (label i).injective heq] at h
        exact .inr ⟨_, _, (hs _).mp he, h⟩
  have ha : Function.Injective a := fun _ _ h =>
    (Prod.mk.inj (Prod.mk.inj ((label i).injective h)).2).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ ha, Finset.card_image_iff.mpr hb, local_degree]

/-! ### Domination

The three ports dominate the core. With only two picks one can leave any given port
uncovered, but one cannot cover the entire core or select a port while covering all
nonports. Each cap needs two picks even if its root is covered from outside, and a
third if the root itself is selected.
-/

private abbrev Picks := Finset (Fin 7)

private abbrev Covered (b : Fin 8) (S : Picks) (j : Fin 7) : Prop :=
  j ∈ S ∨ ∃ k ∈ S, inside b j k

private def ports : Picks := {0, 3, 6}

private def omitOne (j : Fin 7) : Picks :=
  if j = 0 then {2, 5} else if j = 3 then {1, 5} else {1, 4}

private theorem at_port (n u v : ℕ) : owner (direction n u v) ∈ ports := by
  unfold direction bearing
  split_ifs <;> decide

private theorem core_upper : ports.card = 3 ∧ (∀ j, Covered 0 ports j) ∧
    ∀ j ∈ ports, (omitOne j).card = 2 ∧ ∀ k, k ≠ j → Covered 0 (omitOne j) k := by
  decide +kernel

private theorem cap_upper : ∀ d : Fin 7, ∀ j, Covered d.succ {1, 4} j := by decide +kernel

private theorem core_lower : ∀ S : Picks, (∀ j, j ∉ ports → Covered 0 S j) →
    2 ≤ S.card ∧ (S.card ≤ 2 → (∀ j ∈ ports, j ∉ S) ∧ ∃ j, ¬Covered 0 S j) := by
  decide +kernel

private theorem cap_lower : ∀ S : Picks, (∀ j, j ≠ 0 → Covered 1 S j) →
    2 + (if 0 ∈ S then 1 else 0) ≤ S.card := by decide +kernel

private abbrev Selection (i : DominatingSetInstance) := Site i → Fin 8 → Picks

private def Covers (n : ℕ) (i : DominatingSetInstance) (S : Selection i) : Prop :=
  ∀ v b j, j ∈ S v b ∨ ∃ w c k, k ∈ S w c ∧ Linked n i v (b, j) w (c, k)

private theorem count_picks (A : Finset (Fin (i.1 * 56))) (S : Selection i)
    (h : ∀ v b j, label i (v, b, j) ∈ A ↔ j ∈ S v b) :
    A.card = ∑ v, ∑ b, (S v b).card := by
  have eq (α : Type) [Fintype α] [DecidableEq α] (s : Finset α) :
      s.card = ∑ j : α, if j ∈ s then 1 else 0 := by simp
  rw [eq, ← (label i).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [h, ← eq]

private theorem covers_iff : DominatingSetFeasible (expand n i) ↔
    ∃ S : Selection i, (∑ v, ∑ b, (S v b).card) ≤ 16 * i.1 + i.2.2 ∧ Covers n i S := by
  constructor
  · rintro ⟨A, hc, hd⟩
    let S : Selection i := fun v b => Finset.univ.filter fun j => label i (v, b, j) ∈ A
    have he : ∀ v b j, label i (v, b, j) ∈ A ↔ j ∈ S v b := by simp [S]
    refine ⟨S, (count_picks A S he).symm.le.trans hc, fun v b j => ?_⟩
    rcases hd (label i (v, b, j)) with h | ⟨y, hy, ha⟩
    · exact .inl ((he _ _ _).mp h)
    · obtain ⟨⟨w, c, k⟩, rfl⟩ := (label i).surjective y
      exact .inr ⟨w, c, k, (he _ _ _).mp hy, label_adj.mp ha.symm⟩
  · rintro ⟨S, hc, hd⟩
    let A := Finset.univ.filter fun x =>
      ((label i).symm x).2.2 ∈ S ((label i).symm x).1 ((label i).symm x).2.1
    have he : ∀ v b j, label i (v, b, j) ∈ A ↔ j ∈ S v b := by simp [A]
    refine ⟨A, (count_picks A S he).le.trans hc, fun x => ?_⟩
    obtain ⟨⟨v, b, j⟩, rfl⟩ := (label i).surjective x
    rcases hd v b j with h | ⟨w, c, k, hk, ha⟩
    · exact .inl ((he _ _ _).mpr h)
    · exact .inr ⟨_, (he _ _ _).mpr hk, (label_adj.mpr ha).symm⟩

private theorem cost (D : Finset (Site i)) :
    (∑ v : Site i, (16 + if v ∈ D then 1 else 0)) = 16 * i.1 + D.card := by
  simp [Finset.sum_add_distrib, Nat.mul_comm]

private theorem expand_forward (n : ℕ) (h : DominatingSetFeasible i) :
    DominatingSetFeasible (expand n i) := by
  classical
  obtain ⟨D, hc, hd⟩ := h
  have near (v : Site i) : ∃ w ∈ D, v ∈ D ∨ (Graph i).Adj v w := by
    rcases hd v with h | ⟨w, hw, ha⟩
    · exact ⟨v, h, .inl h⟩
    · exact ⟨w, hw, .inr ha.symm⟩
  choose f hf ha using near
  let miss := fun v : Site i => owner (direction n v (f v))
  let S : Selection i := fun v b => if b = 0 then
      (if v ∈ D then ports else omitOne (miss v)) else {1, 4}
  have hm (v) := core_upper.2.2 (miss v) (at_port _ _ _)
  refine covers_iff.mpr ⟨S, ?_, fun v b j => ?_⟩
  · refine le_trans ?_ (Nat.add_le_add_left hc (16 * i.1))
    rw [← cost D]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Fin.sum_univ_succ]
    by_cases hv : v ∈ D <;> simp [S, hv, core_upper.1, (hm v).1]
  · suffices Covered b (S v b) j ∨ (b = 0 ∧ v ∉ D ∧ j = miss v) by
      rcases this with (h | ⟨k, hk, hj⟩) | ⟨rfl, hv, rfl⟩
      · exact .inl h
      · exact .inr ⟨v, b, k, hk, .inl ⟨rfl, rfl, hj⟩⟩
      · refine .inr ⟨f v, 0, owner (direction n (f v) v), ?_,
          .inr ⟨direction n v (f v), true, rfl, .inr ⟨(ha v).resolve_left hv, rfl, rfl⟩⟩⟩
        simpa [S, hf v] using at_port n (f v) v
    cases b using Fin.cases with
    | zero =>
      by_cases hv : v ∈ D
      · exact .inl (by simpa [S, hv] using core_upper.2.1 j)
      by_cases hj : j = miss v
      · exact .inr ⟨rfl, hv, hj⟩
      · exact .inl (by simpa [S, hv] using (hm v).2 j hj)
    | succ d => exact .inl (by simpa [S] using cap_upper d j)

-- A cap using its root pays for adding its parent to the core selection.
private def charged (S : Selection i) (v : Site i) : Picks :=
  S v 0 ∪ (Finset.univ.filter fun d : Fin 7 => 0 ∈ S v d.succ).image owner

private theorem block_cover {S : Selection i} (hd : Covers n i S) (v : Site i)
    (b : Fin 8) (j : Fin 7) :
    Covered b (S v b) j ∨ ∃ d s w c k, (b, j) = tip d s ∧ k ∈ S w c ∧ Joins n i v d s w (c, k) := by
  rcases hd v b j with h | ⟨w, c, k, hk, (⟨rfl, he, hj⟩ | ⟨d, s, hp, h⟩)⟩
  · exact .inl (.inl h)
  · change b = c at he
    subst c
    exact .inl (.inr ⟨k, hk, hj⟩)
  · exact .inr ⟨d, s, w, c, k, hp, hk, h⟩

private theorem core_cover {S : Selection i} (hd : Covers n i S) (v : Site i) (j : Fin 7) :
    Covered 0 (charged S v) j ∨ (j ∈ ports ∧ ∃ w, (Graph i).Adj v w ∧
      owner (direction n w v) ∈ charged S w) := by
  rcases block_cover hd v 0 j with (h | ⟨k, hk, hj⟩) | ⟨d, s, w, c, k, he, hk, h⟩
  · exact .inl (.inl (Finset.mem_union_left _ h))
  · exact .inl (.inr ⟨k, Finset.mem_union_left _ hk, hj⟩)
  cases s with
  | false => exact (Fin.succ_ne_zero d (Prod.mk.inj he).1.symm).elim
  | true =>
    simp only [tip, ↓reduceIte, Prod.mk.injEq, true_and] at he
    subst j
    rcases h with ⟨rfl, _, hq⟩ | ⟨ha, rfl, hq⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (c, k) = (d.succ, 0) from hq)
      exact .inl (.inl (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (c, k) = (0, owner (direction n w v)) from hq)
      exact .inr ⟨at_port _ _ _, w, ha, Finset.mem_union_left _ hk⟩

private theorem charge_cost {S : Selection i} (hd : Covers n i S) (v : Site i) :
    14 + (charged S v).card ≤ ∑ b, (S v b).card := by
  have cap (d : Fin 7) : 2 + (if 0 ∈ S v d.succ then 1 else 0) ≤ (S v d.succ).card := by
    refine cap_lower _ fun j hj => ?_
    rcases block_cover hd v d.succ j with h | ⟨e, s, w, c, k, he, _⟩
    · simpa [Covered, inside, pieces] using h
    · cases s <;> simp [tip, hj] at he
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun d _ => cap d)
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at hc
  have ht : (∑ _ : Fin 7, (2 : ℕ)) = 14 := by simp
  rw [ht] at hc
  rw [Fin.sum_univ_succ]
  unfold charged
  have hu := Finset.card_union_le (S v 0)
    ((Finset.univ.filter fun d : Fin 7 => 0 ∈ S v d.succ).image owner)
  have hi := Finset.card_image_le (f := owner)
    (s := Finset.univ.filter fun d : Fin 7 => 0 ∈ S v d.succ)
  omega

private theorem expand_backward (h : DominatingSetFeasible (expand n i)) :
    DominatingSetFeasible i := by
  obtain ⟨S, hc, hd⟩ := covers_iff.mp h
  let D := Finset.univ.filter fun v => 2 < (charged S v).card
  have mem (v) : v ∈ D ↔ 2 < (charged S v).card := by simp [D]
  have low (v) := core_lower (charged S v) (fun j hj =>
    (core_cover hd v j).resolve_right fun h => hj h.1)
  refine ⟨D, ?_, fun v => ?_⟩
  · suffices 16 * i.1 + D.card ≤ 16 * i.1 + i.2.2 by omega
    rw [← cost D]
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hc
    have := (low v).1
    have := charge_cost hd v
    simp only [mem]
    split <;> omega
  · by_cases hv : v ∈ D
    · exact .inl hv
    obtain ⟨j, hj⟩ := ((low v).2 (le_of_not_gt (mt (mem v).mpr hv))).2
    obtain ⟨_, w, ha, hw⟩ := (core_cover hd v j).resolve_left hj
    exact .inr ⟨w, (mem w).mpr (lt_of_not_ge fun h =>
      ((low w).2 h).1 _ (at_port _ _ _) hw), ha.symm⟩

/-! ### Integer templates for the straight-line drawing

The stencil contains all possible edges at a site and the two pairs of links to its east
and north. To certify that two segments are compatible, separate their bounding boxes or
use a strict half-plane test. At a common endpoint, rule out overlapping rays by checking
the determinant or the dot product. `compatible_meet` proves these tests sound over `ℝ`.
-/

private abbrev Pt := ℤ × ℤ
private abbrev Line := Pt × Pt

private def atCell (p : Cell) : Pt :=
  if p.1 = 0 then
    ![(-128, 0), (-128, -128), (-64, -128), (0, -128), (0, 0), (64, 64), (128, 128)] p.2
  else
    let d := p.1.val - 1
    let r := ([(-160, -32), (-32, -160), (160, 96), (96, 160), (-144, -128),
      (-64, -144), (80, 64)] : List Pt).getD d (0, 0)
    let u := ([(0, -1), (-1, 0), (0, -1), (-1, 0), (-1, 0), (0, -1), (1, 0)] :
      List Pt).getD d (0, 0)
    let t : Pt := ![(0, 0), (-3, 2), (-3, 5), (-1, 3), (1, 3), (3, 5), (3, 2)] p.2
    (r.1 + t.2 * u.1 - t.1 * u.2, r.2 + t.2 * u.2 + t.1 * u.1)

private def move (v : Pt) (p : Pt) : Pt := (640 * v.1 + p.1, 640 * v.2 + p.2)

private def moveLine (v : Pt) (l : Line) : Line := (move v l.1, move v l.2)

private def localLines : List Line :=
  (List.finRange 8).flatMap (fun b => (pieces b).map fun e =>
    (atCell (b, e.1), atCell (b, e.2))) ++
  (List.finRange 7).map (fun d => (atCell (tip d true), atCell (tip d false)))

private def bridges : List Line := [((128, 128), (512, 0)), ((128, 128), (0, 512)),
  ((160, 96), (480, -32)), ((96, 160), (-32, 480))]

private def stencil := localLines ++ bridges

private def orient (a b c : Pt) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private def apart (a b c d : ℤ) : Bool := decide (max a b < min c d ∨ max c d < min a b)

private def angleOK (a b c : Pt) : Bool := decide (orient a b c ≠ 0 ∨
  (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2) < 0)

private def compatible (e f : Line) : Bool :=
  let a := e.1
  let b := e.2
  let c := f.1
  let d := f.2
  apart a.1 b.1 c.1 d.1 || apart a.2 b.2 c.2 d.2 ||
  decide (0 < orient a b c * orient a b d) || decide (0 < orient c d a * orient c d b) ||
  (a == c && (b == d || angleOK a b d)) || (a == d && angleOK a b c) ||
  (b == c && angleOK b a d) || (b == d && angleOK b a c)

private theorem points_ok : ∀ p : Cell, (-165 ≤ (atCell p).1 ∧ (atCell p).1 ≤ 165 ∧
    -165 ≤ (atCell p).2 ∧ (atCell p).2 ≤ 165) ∧ ∀ q, atCell p = atCell q → p = q := by
  decide +kernel

private theorem bounds_ok : ∀ e ∈ stencil, ∀ p ∈ [e.1, e.2],
    -165 ≤ p.1 ∧ p.1 ≤ 512 ∧ -165 ≤ p.2 ∧ p.2 ≤ 512 := by decide +kernel

set_option maxHeartbeats 8000000 in
-- The kernel checks all 88 × 88 pairs of segments, including the four outgoing links.
private theorem same_ok : ∀ e ∈ stencil, ∀ f ∈ stencil, compatible e f := by decide +kernel

set_option maxHeartbeats 2000000 in
-- Check the four outgoing links against all segments at each possible neighboring offset.
private theorem nearby_ok : ∀ v ∈ ([(1, 0), (0, 1), (1, -1), (1, 1)] : List Pt),
    ∀ e ∈ bridges, ∀ f ∈ stencil, compatible e (moveLine v f) := by decide +kernel

-- Only comparisons at the origin and at four neighboring offsets require the table.
private theorem local_bound {e : Line} (he : e ∈ localLines) :
    ∀ p ∈ [e.1, e.2], -165 ≤ p.1 ∧ p.1 ≤ 165 ∧ -165 ≤ p.2 ∧ p.2 ≤ 165 := by
  exact (show ∀ l ∈ localLines, ∀ p ∈ [l.1, l.2],
    -165 ≤ p.1 ∧ p.1 ≤ 165 ∧ -165 ≤ p.2 ∧ p.2 ≤ 165 by decide +kernel) _ he

private theorem east_ok {v : Pt} (hv : 0 < v.1 ∨ v.1 = 0 ∧ 0 ≤ v.2)
    {e f : Line} (he : e ∈ stencil) (hf : f ∈ stencil) : compatible e (moveLine v f) := by
  by_cases h : v = (0, 0)
  · simpa [h, moveLine, move] using same_ok e he f hf
  rw [Prod.ext_iff] at h
  have h1 := bounds_ok e he _ (List.mem_cons_self ..)
  have h2 := bounds_ok e he e.2 (by simp)
  have h3 := bounds_ok f hf _ (List.mem_cons_self ..)
  have h4 := bounds_ok f hf f.2 (by simp)
  by_cases hm : v ∈ ([(1, 0), (0, 1), (1, -1), (1, 1)] : List Pt)
  · rcases List.mem_append.mp he with hl | hb
    · have h5 := local_bound hl _ (List.mem_cons_self ..)
      have h6 := local_bound hl e.2 (by simp)
      simp only [compatible, Bool.or_eq_true, moveLine, move]
      left; left; left; left; left; left
      simp [apart, max_lt_iff, lt_min_iff]
      omega
    · exact nearby_ok v hm e hb f hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hm
    simp only [compatible, Bool.or_eq_true, moveLine, move]
    left; left; left; left; left; left
    simp [apart, max_lt_iff, lt_min_iff]
    omega

private theorem translated (v : Pt) (e f : Line) (h : compatible e f) :
    compatible (moveLine v e) (moveLine v f) := by
  have orient_eq (a b c : Pt) : orient (move v a) (move v b) (move v c) = orient a b c := by
    simp [orient, move]
  have angle_eq (a b c : Pt) : angleOK (move v a) (move v b) (move v c) = angleOK a b c := by
    simp only [angleOK, move, orient, add_sub_add_left_eq_sub]
    congr 1
  have beq_eq (a b : Pt) : (move v a == move v b) = (a == b) := by
    rw [Bool.eq_iff_iff]
    simp [move, Prod.ext_iff]
  have apart_eq (x a b c d : ℤ) : apart (x + a) (x + b) (x + c) (x + d) = apart a b c d := by
    simp [apart, max_lt_iff, lt_min_iff]
  simp only [compatible, moveLine, orient_eq, angle_eq, beq_eq]
  simpa only [compatible, move, apart_eq] using h

open SimpleGraph

private noncomputable def plane (a : Pt) : ℝ × ℝ := (a.1, a.2)

private theorem flip_seg {a b p : ℝ × ℝ} (h : p ∈ Segment a b) : p ∈ Segment b a := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

private theorem not_apart {x : ℝ} {a b c d : ℤ} {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : x = a + s * (b - (a : ℝ)))
    (hx' : x = c + t * (d - (c : ℝ))) : apart a b c d ≠ true := by
  have bounds (a b : ℤ) (s : ℝ) (h : 0 ≤ s) (h' : s ≤ 1) :
      ↑(min a b) ≤ a + s * (b - (a : ℝ)) ∧ a + s * (b - (a : ℝ)) ≤ ↑(max a b) := by
    push_cast
    rcases le_total (a : ℝ) b with hab | hab
    · rw [min_eq_left hab, max_eq_right hab]
      constructor <;> nlinarith
    · rw [min_eq_right hab, max_eq_left hab]
      constructor <;> nlinarith
  have ha := bounds a b s hs hs'
  have hc := bounds c d t ht ht'
  rw [← hx] at ha
  rw [← hx'] at hc
  intro h
  rcases of_decide_eq_true (show decide (max a b < min c d ∨ max c d < min a b) from h) with h | h
  · exact (not_lt_of_ge (hc.1.trans ha.2)) (by exact_mod_cast h)
  · exact (not_lt_of_ge (ha.1.trans hc.2)) (by exact_mod_cast h)

private theorem not_separated {a b c d : Pt} {p : ℝ × ℝ} (hp : p ∈ Segment (plane a) (plane b))
    (hq : p ∈ Segment (plane c) (plane d)) : ¬0 < orient a b c * orient a b d := by
  obtain ⟨s, _, _, hx, hy⟩ := hp
  obtain ⟨t, ht, ht', hx', hy'⟩ := hq
  have he : (1 - t) * (orient a b c : ℝ) + t * (orient a b d : ℝ) = 0 := by
    dsimp only [plane] at hx hy hx' hy'
    unfold orient
    push_cast
    linear_combination (b.1 - (a.1 : ℝ)) * (hy - hy') - (b.2 - (a.2 : ℝ)) * (hx - hx')
  intro h
  have hr : 0 < (orient a b c : ℝ) * (orient a b d : ℝ) := by exact_mod_cast h
  rcases mul_pos_iff.mp hr with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · rcases eq_or_lt_of_le ht with h0 | h0
    · subst t; simp [hc.ne'] at he
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hc.le)
        (mul_pos h0 hd)).ne' he
  · rcases eq_or_lt_of_le ht with h0 | h0
    · subst t; simp [hc.ne] at he
    · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') hc.le)
        (mul_neg_of_pos_of_neg h0 hd)).ne he

private theorem angle_meet {a b c : Pt} {p : ℝ × ℝ} (h : angleOK a b c)
    (hp : p ∈ Segment (plane a) (plane b)) (hq : p ∈ Segment (plane a) (plane c)) :
    p = plane a := by
  obtain ⟨s, hs, _, hx, hy⟩ := hp
  obtain ⟨t, ht, _, hx', hy'⟩ := hq
  rcases eq_or_lt_of_le hs with h0 | hs
  · subst s; exact Prod.ext (by simpa using hx) (by simpa using hy)
  dsimp only [plane] at hx hy hx' hy'
  have h1 := hx.symm.trans hx'
  have h2 := hy.symm.trans hy'
  simp only [angleOK, decide_eq_true_eq] at h
  rcases h with h | h
  · have hz : s * (orient a b c : ℝ) = 0 := by
      unfold orient
      push_cast
      linear_combination (c.2 - (a.2 : ℝ)) * h1 - (c.1 - (a.1 : ℝ)) * h2
    exact (h (by exact_mod_cast (mul_eq_zero.mp hz).resolve_left hs.ne')).elim
  · have hh : (b.1 - (a.1 : ℝ)) * (c.1 - (a.1 : ℝ)) +
        (b.2 - (a.2 : ℝ)) * (c.2 - (a.2 : ℝ)) < 0 := by exact_mod_cast h
    have hz : s * ((b.1 - (a.1 : ℝ)) * (c.1 - (a.1 : ℝ)) +
        (b.2 - (a.2 : ℝ)) * (c.2 - (a.2 : ℝ))) =
        t * ((c.1 - (a.1 : ℝ)) ^ 2 + (c.2 - (a.2 : ℝ)) ^ 2) := by
      linear_combination (c.1 - (a.1 : ℝ)) * h1 + (c.2 - (a.2 : ℝ)) * h2
    exact ((mul_neg_of_pos_of_neg hs hh).not_ge (hz.symm ▸ mul_nonneg ht
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))).elim

private def GoodMeet (a b c d : Pt) : Prop :=
  ({plane a, plane b} : Set (ℝ × ℝ)) ≠ {plane c, plane d} →
    Segment (plane a) (plane b) ∩ Segment (plane c) (plane d) ⊆
      ({plane a, plane b} : Set (ℝ × ℝ)) ∩ {plane c, plane d}

private theorem compatible_meet {a b c d : Pt} (h : compatible (a, b) (c, d)) :
    GoodMeet a b c d := by
  intro hne p hp
  obtain ⟨hp, hq⟩ := hp
  simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc] at h
  rcases h with h | h | h | h | ⟨rfl, rfl | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨s, hs, hs', hx, _⟩ := hp
    obtain ⟨t, ht, ht', hx', _⟩ := hq
    exact (not_apart hs hs' ht ht' hx hx' h).elim
  · obtain ⟨s, hs, hs', _, hy⟩ := hp
    obtain ⟨t, ht, ht', _, hy'⟩ := hq
    exact (not_apart hs hs' ht ht' hy hy' h).elim
  · exact (not_separated hp hq h).elim
  · exact (not_separated hq hp h).elim
  · exact (hne rfl).elim
  · simp [angle_meet h hp hq]
  · simp [angle_meet h hp (flip_seg hq)]
  · simp [angle_meet h (flip_seg hp) hq]
  · simp [angle_meet h (flip_seg hp) (flip_seg hq)]

private def Trace (a b : Pt) : Prop := ∃ v e, e ∈ stencil ∧ (a, b) = moveLine v e

private def Traced (a b : Pt) : Prop := Trace a b ∨ Trace b a

private theorem local_trace (v : Pt) {a b : Pt} (h : (a, b) ∈ localLines) :
    Trace (move v a) (move v b) :=
  ⟨v, _, List.mem_append_left _ h, rfl⟩

private theorem bridge_trace (u v : Pt) (s : Bool) (h : isGridEdge u v) :
    Traced (move u (atCell (tip (bearing u v) s))) (move v (atCell (tip (bearing v u) s))) := by
  simp only [isGridEdge, decide_eq_true_eq] at h
  have hx (u v : Pt) (h1 : u.1 + 1 = v.1) (h2 : u.2 = v.2) :
      Trace (move u (atCell (tip (bearing u v) s))) (move v (atCell (tip (bearing v u) s))) := by
    rw [show bearing u v = 2 by simp [bearing, h2, ← h1],
      show bearing v u = 0 by simp [bearing, ← h1]]
    refine ⟨u, if s then ((128, 128), (512, 0)) else ((160, 96), (480, -32)),
      List.mem_append_right _ (by cases s <;> decide), ?_⟩
    cases s
    · change (move u (160, 96), move v (-160, -32)) = (move u (160, 96), move u (480, -32))
      simp [move, ← h1]
      omega
    · change (move u (128, 128), move v (-128, 0)) = (move u (128, 128), move u (512, 0))
      simp [move, ← h1]
      omega
  have hy (u v : Pt) (h1 : u.1 = v.1) (h2 : u.2 + 1 = v.2) :
      Trace (move u (atCell (tip (bearing u v) s))) (move v (atCell (tip (bearing v u) s))) := by
    rw [show bearing u v = 3 by simp [bearing, h1, ← h2],
      show bearing v u = 1 by simp [bearing, h1, ← h2]]
    refine ⟨u, if s then ((128, 128), (0, 512)) else ((96, 160), (-32, 480)),
      List.mem_append_right _ (by cases s <;> decide), ?_⟩
    cases s
    · change (move u (96, 160), move v (-32, -160)) = (move u (96, 160), move u (-32, 480))
      simp [move, ← h1]
      omega
    · change (move u (128, 128), move v (0, -128)) = (move u (128, 128), move u (0, 512))
      simp [move, ← h1]
      omega
  rcases lt_trichotomy u.1 v.1 with hl | he | hg
  · exact .inl (hx _ _ (by omega) (by omega))
  · by_cases hl : u.2 < v.2
    · exact .inl (hy _ _ he (by omega))
    · exact .inr (hy _ _ he.symm (by omega))
  · exact .inr (hx _ _ (by omega) (by omega))

private def locate (n : ℕ) (i : DominatingSetInstance) (x : Vertex i) :=
  move (gridCoord n x.1) (atCell x.2)

private theorem trace_edge (hg : OnGrid n i) {v w : Site i} {p q : Cell} (h : Linked n i v p w q) :
    Traced (locate n i (v, p)) (locate n i (w, q)) := by
  rcases h with ⟨rfl, he, ha⟩ | ⟨d, s, rfl, (⟨rfl, _, rfl⟩ | ⟨ha, rfl, rfl⟩)⟩
  · obtain ⟨b, j⟩ := p
    obtain ⟨c, k⟩ := q
    change b = c at he
    subst c
    have ht (x y : Fin 7) (h : (x, y) ∈ pieces b) :
        Trace (locate n i (v, b, x)) (locate n i (v, b, y)) := by
      apply local_trace
      exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨b, by simp, List.mem_map.mpr ⟨(x, y), h, rfl⟩⟩)
    exact (of_decide_eq_true ha).imp (ht j k) (ht k j)
  · have ht : Trace (locate n i (v, tip d true)) (locate n i (v, tip d false)) :=
      local_trace _ (List.mem_append_right _ (List.mem_map.mpr ⟨d, by simp, rfl⟩))
    cases s
    · exact .inr ht
    · exact .inl ht
  · exact bridge_trace _ _ _ (hg ha)

private theorem locate_inj (n : ℕ) (i : DominatingSetInstance) :
    Function.Injective (locate n i) := by
  rintro ⟨v, p⟩ ⟨w, q⟩ h
  simp only [locate, move, Prod.mk.injEq] at h
  have hp := (points_ok p).1
  have hq := (points_ok q).1
  have he : gridCoord n v = gridCoord n w := Prod.ext (by omega) (by omega)
  have h' : v = w := Fin.ext (gridCoord_injective _ he)
  subst w
  exact Prod.ext rfl ((points_ok p).2 q (Prod.ext (by omega) (by omega)))

private theorem meet_swap {a b c d : Pt} (h : GoodMeet a b c d) : GoodMeet c d a b := fun hn _ hp =>
  And.symm (h (Ne.symm hn) (And.symm hp))

private theorem meet_flip {a b c d : Pt} (h : GoodMeet a b c d) : GoodMeet b a c d := by
  intro hn p hp
  rw [Set.pair_comm] at hn
  rw [Set.pair_comm]
  exact h hn ⟨flip_seg hp.1, hp.2⟩

private theorem traces_meet {a b c d : Pt} (h : Trace a b) (k : Trace c d) : GoodMeet a b c d := by
  have aux (u v : Pt) (e f : Line) (he : e ∈ stencil) (hf : f ∈ stencil)
      (hu : u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2) :
      GoodMeet (move u e.1) (move u e.2) (move v f.1) (move v f.2) := by
    let r := (v.1 - u.1, v.2 - u.2)
    have hr : 0 < r.1 ∨ r.1 = 0 ∧ 0 ≤ r.2 := by dsimp [r]; omega
    have heq : moveLine u (moveLine r f) = moveLine v f := by
      simp only [moveLine, move, r, Prod.mk.injEq]
      omega
    have hok := translated u _ _ (east_ok hr he hf)
    rw [heq] at hok
    exact compatible_meet hok
  obtain ⟨u, e, he, heq⟩ := h
  obtain ⟨v, f, hf, hfq⟩ := k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfq
  by_cases hu : u.1 < v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2
  · exact aux u v e f he hf hu
  · exact meet_swap (aux v u f e hf he (by omega))

private theorem planar (hg : OnGrid n i) : (Graph (expand n i)).IsPlanar := by
  let f := fun x => plane (locate n i ((label i).symm x))
  have hi : Function.Injective f := by
    intro x y h
    apply (label i).symm.injective
    apply locate_inj n i
    simpa [f, plane, Prod.ext_iff] using h
  refine .inr ⟨f, hi, fun _ _ ha => hi.ne ha.ne, ?_⟩
  intro v w x y h k hn
  have he {v w} (ht : (Graph (expand n i)).Adj v w) :
      Traced (locate n i ((label i).symm v)) (locate n i ((label i).symm w)) := by
    obtain ⟨⟨u, p⟩, rfl⟩ := (label i).surjective v
    obtain ⟨⟨z, q⟩, rfl⟩ := (label i).surjective w
    simpa only [Equiv.symm_apply_apply] using trace_edge hg (label_adj.mp ht)
  have hn' : ({f v, f w} : Set (ℝ × ℝ)) ≠ {f x, f y} := by
    intro hs
    apply hn
    ext a
    have hh := Set.ext_iff.mp hs (f a)
    simpa [hi.eq_iff] using hh
  rcases he h with h' | h' <;> rcases he k with k' | k'
  · exact traces_meet h' k' hn'
  · exact meet_swap (meet_flip (traces_meet k' h')) hn'
  · exact meet_flip (traces_meet h' k') hn'
  · exact meet_flip (meet_swap (meet_flip (traces_meet k' h'))) hn'

/-! ### Testing adjacency on encodings -/

section
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

open Classical in
private def Test (P : α → Prop) := PolyRaw fun a => decide (P a)

variable {P Q : α → Prop} {x y : α → ℕ}

private theorem Test.iff (h : Test P) (he : ∀ a, P a ↔ Q a) : Test Q :=
  PolyRaw.congr h fun a => decide_eq_decide.mpr (he a)

private theorem Test.and (h : Test P) (k : Test Q) : Test (fun a => P a ∧ Q a) := by
  unfold Test at *
  exact (PolyRaw.boolOp (· && ·) h k).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem Test.or (h : Test P) (k : Test Q) : Test (fun a => P a ∨ Q a) := by
  unfold Test at *
  exact (PolyRaw.boolOp (· || ·) h k).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem Test.not (h : Test P) : Test (fun a => ¬P a) := by
  unfold Test at *
  exact (PolyRaw.boolOp (fun b _ => !b) h h).congr fun a => by rw [Bool.eq_iff_iff]; simp

private theorem Test.eq (hx : PolyRaw x) (hy : PolyRaw y) : Test fun a => x a = y a :=
  ((hx.pair hy).comp PolyRaw.natEq).congr fun _ => decide_eq_decide.mpr Iff.rfl

private theorem Test.lt (hx : PolyRaw x) (hy : PolyRaw y) : Test fun a => x a < y a :=
  ((hx.pair hy).comp PolyRaw.natLt).congr fun _ => decide_eq_decide.mpr Iff.rfl

private theorem Test.finite {ι : Type} [Finite ι] {R : α → ι → Prop}
    (h : ∀ j, Test fun a => R a j) : Test fun a => ∃ j, R a j := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Test (fun a => ∃ j ∈ s, R a j) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Test, PolyRaw.const]
  | @insert j s _ ih => exact ((h j).or ih).iff fun _ => by simp

private theorem Test.filter {l : α → List β} {R : α → β → Prop} (hl : PolyRaw l)
    (h : Test fun z : α × β => R z.1 z.2) [∀ a, DecidablePred (R a)] :
    PolyRaw fun a => (l a).filter fun b => decide (R a b) := by
  classical
  have he : PolyRaw (fun z : α × β => if R z.1 z.2 then [z.2] else []) := by
    unfold Test at h
    exact (PolyRaw.ite h (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil).congr fun _ => by simp
  refine (PolyRaw.listFlatMap (f := fun a b => if R a b then [b] else []) hl he).congr ?_
  intro a
  induction l a with
  | nil => rfl
  | cons b l ih => by_cases hb : R a b <;> simp [hb, ih]

private theorem Test.existsList {l : α → List β} {R : α → β → Prop} (hl : PolyRaw l)
    (h : Test fun z : α × β => R z.1 z.2) : Test fun a => ∃ b ∈ l a, R a b := by
  classical
  have hf := Test.filter (R := R) hl h
  exact (Test.eq (hf.comp PolyRaw.length) (PolyRaw.const 0)).not.iff fun _ => by
    simp [List.filter_eq_nil_iff]

private theorem polyRem (hx : PolyRaw x) (hy : PolyRaw y) : PolyRaw fun a => x a % y a :=
  (hx.pair hy).comp BinaryNatArith.natMod_raw

private theorem Test.bounded {r : α → ℕ} (hr : PolyRaw r) (hl : PolyRaw fun a => List.range (r a))
    (hp : ∀ a, 0 < r a) {R : ∀ a, Fin (r a) → Prop}
    (h : ∀ {δ : Type} [BitstringEncoding δ] {f : δ → α} (_hf : PolyRaw f)
      (j : ∀ z, Fin (r (f z))), (PolyRaw fun z => (j z).val) → Test fun z => R (f z) (j z)) :
    Test fun a => ∃ j, R a j := by
  have hh := h (δ := α × ℕ) PolyRaw.fst (fun z => ⟨z.2 % r z.1, Nat.mod_lt _ (hp _)⟩)
    (polyRem PolyRaw.snd (PolyRaw.fst.comp hr))
  refine (Test.existsList (R := fun a k => R a ⟨k % r a, Nat.mod_lt _ (hp _)⟩) hl hh).iff ?_
  intro a
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨_, hk⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, List.mem_range.mpr j.isLt, by simpa [Nat.mod_eq_of_lt j.isLt] using hj⟩

private theorem polyTable {r : ℕ} (f : ℕ → β) (hx : PolyRaw x) (hr : ∀ a, x a < r) :
    PolyRaw fun a => f (x a) := by
  induction r generalizing x with
  | zero => exact (PolyRaw.const (f 0)).congr fun a => (Nat.not_lt_zero _ (hr a)).elim
  | succ r ih =>
    by_cases h : r = 0
    · exact (PolyRaw.const (f 0)).congr fun a => congrArg f (by have := hr a; omega)
    have ht := ih (polyRem hx (PolyRaw.const r)) (fun a => Nat.mod_lt _ (by omega))
    refine (PolyRaw.ite ((hx.pair (PolyRaw.const r)).comp PolyRaw.natEq)
      (PolyRaw.const (f r)) ht).congr fun a => ?_
    have := hr a
    by_cases he : x a = r
    · simp [he]
    · simp [he, Nat.mod_eq_of_lt (show x a < r by omega)]

end

section
variable {α : Type} [BitstringEncoding α] {N U V : α → ℕ}

private def shifted (n v : ℕ) := ((gridCoord n v).1.toNat, ((gridCoord n v).2 + 6).toNat)

private theorem shifted_cast (n v : ℕ) : ((shifted n v).1 : ℤ) = (gridCoord n v).1 ∧
    ((shifted n v).2 : ℤ) = (gridCoord n v).2 + 6 := by
  have hv := varCoord_bounds ⟨v % varV, Nat.mod_lt _ (by decide)⟩
  have ht := tileCoord_bounds ⟨(v - n * varV) % tileV, Nat.mod_lt _ (by decide)⟩
  have h₁ := Int.natCast_nonneg (v / varV)
  have h₂ := Int.natCast_nonneg (((v - n * varV) / tileV) % (2 * n))
  have h₃ := Int.natCast_nonneg (((v - n * varV) / tileV) / (2 * n))
  simp only [shifted, gridCoord, tileW, tileH] at hv ht ⊢
  split <;> omega

private theorem polyShifted (hn : PolyRaw N) (hv : PolyRaw V) :
    PolyRaw fun a => shifted (N a) (V a) := by
  have hl := hn.natMul (PolyRaw.const varV)
  have hr := polyRem hv (PolyRaw.const varV)
  have hu := (hv.natDiv (PolyRaw.const varV)).natMul (PolyRaw.const 32)
  have hx := polyTable (r := varV) (fun k => (varCoord k).1.toNat) hr
    (fun _ => Nat.mod_lt _ (by decide))
  have hy := polyTable (r := varV) (fun k => ((varCoord k).2 + 6).toNat) hr
    (fun _ => Nat.mod_lt _ (by decide))
  have ht := (hv.natSub hl).natDiv (PolyRaw.const tileV)
  have hs := polyRem (hv.natSub hl) (PolyRaw.const tileV)
  have hw := (PolyRaw.const 2).natMul hn
  have hc := (polyRem ht hw).natMul (PolyRaw.const 16)
  have hi := (ht.natDiv hw).natMul (PolyRaw.const 12)
  have hx' := polyTable (r := tileV) (fun k => (tileCoord k).1.toNat) hs
    (fun _ => Nat.mod_lt _ (by decide))
  have hy' := polyTable (r := tileV) (fun k => ((tileCoord k).2 + 6).toNat) hs
    (fun _ => Nat.mod_lt _ (by decide))
  refine (PolyRaw.ite ((hv.pair hl).comp PolyRaw.natLt) ((hu.natAdd hx).pair hy)
    ((hc.natAdd hx').pair (hi.natAdd hy'))).congr fun a => ?_
  have hb := varCoord_bounds ⟨V a % varV, Nat.mod_lt _ (by decide)⟩
  have hb' := tileCoord_bounds ⟨(V a - N a * varV) % tileV, Nat.mod_lt _ (by decide)⟩
  have offset (j k : ℕ) (x : ℤ) (hx : 0 ≤ x) :
      j * k + x.toNat = ((k : ℤ) * j + x).toNat := by
    rw [Int.toNat_add (by positivity) hx, mul_comm j, ← Nat.cast_mul, Int.toNat_natCast]
  simp only [shifted, gridCoord, decide_eq_true_eq]
  split
  · exact Prod.ext (offset _ (2 * tileW) _ hb.1) rfl
  · refine Prod.ext (offset _ tileW _ hb'.1) ?_
    dsimp only
    rw [add_assoc]
    exact offset _ tileH _ (add_nonneg hb'.2.2.1 (by decide))

private theorem polyDir (hn : PolyRaw N) (hu : PolyRaw U) (hv : PolyRaw V) :
    PolyRaw fun a => (direction (N a) (U a) (V a)).val := by
  have h := polyShifted hn hu
  have k := polyShifted hn hv
  have hx := h.comp PolyRaw.fst
  have hy := h.comp PolyRaw.snd
  have kx := k.comp PolyRaw.fst
  have ky := k.comp PolyRaw.snd
  refine (PolyRaw.ite ((kx.pair hx).comp PolyRaw.natLt) (PolyRaw.const 0)
    (PolyRaw.ite ((ky.pair hy).comp PolyRaw.natLt) (PolyRaw.const 1)
      (PolyRaw.ite ((hx.pair kx).comp PolyRaw.natLt) (PolyRaw.const 2)
        (PolyRaw.const 3)))).congr fun a => ?_
  have h1 := shifted_cast (N a) (U a)
  have h2 := shifted_cast (N a) (V a)
  simp only [decide_eq_true_eq, direction, bearing]
  split_ifs <;> first | rfl | omega

variable {I : α → DominatingSetInstance} {u v : ∀ a, Site (I a)}

private theorem polySourceAdj (hi : PolyRaw I) (hu : PolyRaw fun a => (u a).val)
    (hv : PolyRaw fun a => (v a).val) : Test fun a => (Graph (I a)).Adj (u a) (v a) := by
  have he := (hi.comp PolyRaw.snd).comp PolyRaw.fst
  have mem {x y : α → ℕ} (hx : PolyRaw x) (hy : PolyRaw y) :
      Test fun a => (x a, y a) ∈ (I a).2.1 := by
    refine (Test.existsList (R := fun a e => x a = e.1 ∧ y a = e.2) he ?_).iff ?_
    · exact (Test.eq (PolyRaw.fst.comp hx) (PolyRaw.snd.comp PolyRaw.fst)).and
        (Test.eq (PolyRaw.fst.comp hy) (PolyRaw.snd.comp PolyRaw.snd))
    · intro a
      simp [← Prod.mk.injEq]
  refine ((Test.eq hu hv).not.and ((mem hu hv).or (mem hv hu))).iff fun a => ?_
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

private abbrev PolyCell (p : α → Cell) :=
  (PolyRaw fun a => (p a).1.val) ∧ (PolyRaw fun a => (p a).2.val)

private theorem PolyCell.eq {p : α → Cell} (hp : PolyCell p) (c : Cell) : Test fun a => p a = c :=
  ((Test.eq hp.1 (PolyRaw.const c.1.val)).and
    (Test.eq hp.2 (PolyRaw.const c.2.val))).iff fun _ => by simp [Prod.ext_iff, Fin.ext_iff]

private theorem PolyCell.lookup {p : α → Cell} (hp : PolyCell p) {R : α → Cell → Prop}
    (h : ∀ c, Test fun a => R a c) : Test fun a => R a (p a) := by
  exact (Test.finite (R := fun a c => p a = c ∧ R a c) fun c =>
    (hp.eq c).and (h c)).iff fun _ => by simp

private theorem polyLinked (hi : PolyRaw I) (hn : PolyRaw N) (hpos : ∀ a, 0 < (I a).1)
    (hr : PolyRaw fun a => List.range (I a).1) (hu : PolyRaw fun a => (u a).val)
    (hv : PolyRaw fun a => (v a).val) {p q : α → Cell} (hp : PolyCell p) (hq : PolyCell q) :
    Test fun a => Linked (N a) (I a) (u a) (p a) (v a) (q a) := by
  have eq : Test fun a => u a = v a := (Test.eq hu hv).iff fun _ => Fin.ext_iff.symm
  have loc : Test fun a => (p a).1 = (q a).1 ∧ inside (p a).1 (p a).2 (q a).2 := by
    refine hp.lookup (R := fun a c => c.1 = (q a).1 ∧ inside c.1 c.2 (q a).2) fun c => ?_
    refine hq.lookup (R := fun _ e => c.1 = e.1 ∧ inside c.1 c.2 e.2) fun e => ?_
    exact PolyRaw.const _
  apply Test.or (eq.and loc)
  apply Test.finite
  intro d
  apply Test.finite
  intro s
  apply Test.and (hp.eq (tip d s))
  have used : Test fun a => Uses (N a) (I a) (u a) d := by
    refine Test.bounded (hi.comp PolyRaw.fst) hr hpos
      (R := fun a w => (Graph (I a)).Adj (u a) w ∧ direction (N a) (u a) w = d) ?_
    intro δ _ f hf w hw
    refine (polySourceAdj (u := fun z => u (f z)) (v := w) (hf.comp hi) (hf.comp hu) hw).and ?_
    exact (Test.eq (polyDir (hf.comp hn) (hf.comp hu) hw) (PolyRaw.const d.val)).iff
      fun _ => Fin.ext_iff.symm
  apply Test.or (eq.and (used.not.and (hq.eq (tip d (!s)))))
  apply Test.and (polySourceAdj (u := u) (v := v) hi hu hv)
  apply Test.and ((Test.eq (polyDir hn hu hv) (PolyRaw.const d.val)).iff
    (Q := fun a => direction (N a) (u a) (v a) = d) fun _ => Fin.ext_iff.symm)
  refine (Test.finite (R := fun a e => direction (N a) (v a) (u a) = e ∧ q a = tip e s)
    (fun e => Test.and ?_ (hq.eq _))).iff fun _ => by simp
  exact (Test.eq (polyDir hn hv hu) (PolyRaw.const e.val)).iff fun _ => Fin.ext_iff.symm

end

section
variable {α : Type} [BitstringEncoding α] {I : α → DominatingSetInstance} {N X Y : α → ℕ}

private theorem polyUnlabel (x : ∀ a, Fin ((I a).1 * 56)) (hx : PolyRaw fun a => (x a).val) :
    (PolyRaw fun a => ((label (I a)).symm (x a)).1.val) ∧
    PolyCell (fun a => ((label (I a)).symm (x a)).2) := by
  have h := polyRem hx (PolyRaw.const 56)
  exact ⟨hx.natDiv (PolyRaw.const 56), h.natDiv (PolyRaw.const 7), polyRem h (PolyRaw.const 7)⟩

private theorem polyEdgeTest (hi : PolyRaw I) (hn : PolyRaw N) (hpos : ∀ a, 0 < (I a).1)
    (hr : PolyRaw fun a => List.range (I a).1)
    (hl : PolyRaw fun a => List.range ((I a).1 * 56)) (hx : PolyRaw X) (hy : PolyRaw Y) :
    Test fun a => edgeTest (N a) (I a) (X a) (Y a) := by
  have hsize := (hi.comp PolyRaw.fst).natMul (PolyRaw.const 56)
  have hp (a) : 0 < (I a).1 * 56 := Nat.mul_pos (hpos a) (by decide)
  unfold edgeTest
  apply Test.bounded hsize hl hp
  intro δ _ f hf x h₁
  apply Test.bounded (hf.comp hsize) (hf.comp hl) (fun z => hp (f z))
  intro ε _ g hg y h₂
  have hk := hg.comp hf
  obtain ⟨hu, hc⟩ := polyUnlabel (I := fun a => I (f (g a))) (fun a => x (g a)) (hg.comp h₁)
  obtain ⟨hv, hd⟩ := polyUnlabel (I := fun a => I (f (g a))) y h₂
  refine (Test.eq (hg.comp h₁) (hk.comp hx)).and ((Test.eq h₂ (hk.comp hy)).and ?_)
  exact polyLinked (u := fun a => ((label (I (f (g a)))).symm (x (g a))).1)
    (v := fun a => ((label (I (f (g a)))).symm (y a)).1)
    (hk.comp hi) (hk.comp hn) (fun a => hpos _) (hk.comp hr) hu hv hc hd

private theorem polyExpand (hi : PolyRaw I) (hn : PolyRaw N) (hpos : ∀ a, 0 < (I a).1)
    (hr : PolyRaw fun a => List.range (I a).1)
    (hl : PolyRaw fun a => List.range ((I a).1 * 56)) :
    PolyRaw fun a => expand (N a) (I a) := by
  classical
  have hv := hi.comp PolyRaw.fst
  have he : PolyRaw fun a =>
      List.range ((I a).1 * 56) ×ˢ List.range ((I a).1 * 56) := by
    exact PolyRaw.listFlatMap (f := fun a j => (List.range ((I a).1 * 56)).map fun k => (j, k))
      hl (PolyRaw.listMap (f := fun z k => (z.2, k)) (PolyRaw.fst.comp hl)
        ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))
  refine (hv.natMul (PolyRaw.const 56)).pair (PolyRaw.pair ?_
    (((PolyRaw.const 16).natMul hv).natAdd ((hi.comp PolyRaw.snd).comp PolyRaw.snd)))
  refine Test.filter (R := fun a e => e.1 < e.2 ∧ edgeTest (N a) (I a) e.1 e.2) he ?_
  exact (Test.lt (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)).and
    (polyEdgeTest (PolyRaw.fst.comp hi) (PolyRaw.fst.comp hn) (fun a => hpos a.1)
      (PolyRaw.fst.comp hr) (PolyRaw.fst.comp hl) (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.snd.comp PolyRaw.snd))

end

/- `gridInstance_isContained` hides the witness. We need the particular map `gridCoord`,
since it also computes the directions used by the reduction. The coordinate calculations
below follow `DominatingSetPartialGrid.Construction`. -/
private theorem cubic_var_pos (n j r : ℕ) (hj : j < n) (hr : r < varV) :
    gridCoord n (varBase j + r) =
      (2 * (tileW : ℤ) * j + (varCoord r).1, (varCoord r).2) := by
  have hlt : varBase j + r < n * varV := by
    unfold varBase varV at *
    omega
  rw [gridCoord, ite_eq_left hlt]
  simp only [varBase, Nat.mul_comm j varV, Nat.mul_add_div (by decide : 0 < varV),
    Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem cubic_tile_pos (n i c r : ℕ) (hc : c < 2 * n) (hr : r < tileV) :
    gridCoord n (tileBase n i c + r) =
      ((tileW : ℤ) * c + (tileCoord r).1, (tileH : ℤ) * i + (tileCoord r).2) := by
  have hge : ¬tileBase n i c + r < n * varV := by unfold tileBase; omega
  have hs : tileBase n i c + r - n * varV = tileV * (2 * n * i + c) + r := by
    rw [tileBase, Nat.mul_comm i (2 * n), Nat.mul_comm _ tileV, Nat.add_assoc,
      Nat.add_sub_cancel_left]
  rw [gridCoord, ite_eq_right hge]
  simp only [hs, Nat.mul_add_div (by decide : 0 < tileV), Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega : 0 < 2 * n),
    Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]

private theorem cubic_step {m n : ℕ} {bits : List Bool} {u v : ℕ}
    (huv : (u, v) ∈ gridEdges m n bits) :
    isGridEdge (gridCoord n u) (gridCoord n v) := by
  rcases (mem_gridEdges_iff m n bits (u, v)).mp huv with ⟨j, hj, h⟩ | ⟨i, _, c, hc, h⟩
  · simp only [varBlockEdges, List.mem_cons, List.mem_reverse, shiftEdges, List.mem_map] at h
    rcases h with h | h | ⟨e, he, h⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · have ht : n * varV + 2 * j * tileV + tileV = tileBase n 0 (2 * j + 1) := by
        unfold tileBase; ring
      rw [ht, cubic_var_pos n j _ hj (by decide),
        cubic_tile_pos n 0 (2 * j + 1) _ (by omega) (by decide)]
      simp only [varCoord_ports.2, tileCoord_ports.2.2.1, isGridEdge, decide_eq_true_eq,
        tileW, tileH]
      push_cast
      omega
    · have ht : n * varV + 2 * j * tileV = tileBase n 0 (2 * j) := by simp [tileBase]
      rw [ht, cubic_var_pos n j _ hj (by decide),
        cubic_tile_pos n 0 (2 * j) _ (by omega) (by decide)]
      simp only [varCoord_ports.1, tileCoord_ports.2.2.1, isGridEdge, decide_eq_true_eq,
        tileW, tileH]
      push_cast
      omega
    · obtain ⟨h1, h2, hgrid⟩ := varEdges_valid e he
      rw [cubic_var_pos n j _ hj (h1.trans h2), cubic_var_pos n j _ hj h2]
      simpa [isGridEdge] using hgrid
  · rcases (mem_tileBlockEdges_iff m n i c _ (u, v)).mp h with
      ⟨e, he, h⟩ | ⟨hcn, h⟩ | ⟨_, h⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · obtain ⟨h1, h2, hgrid⟩ := tileAllEdges_valid e (mem_tileAllEdges_of_config he)
      rw [cubic_tile_pos n i c _ hc (h1.trans h2), cubic_tile_pos n i c _ hc h2]
      simpa [isGridEdge] using hgrid
    · have ht : tileBase n i c + tileV = tileBase n i (c + 1) := by unfold tileBase; ring
      rw [ht, cubic_tile_pos n i c _ hc (by decide),
        cubic_tile_pos n i (c + 1) _ hcn (by decide)]
      simp only [tileCoord_ports.1, tileCoord_ports.2.1, isGridEdge, decide_eq_true_eq, tileW]
      push_cast
      omega
    · rw [cubic_tile_pos n i c _ hc (by decide), cubic_tile_pos n (i + 1) c _ hc (by decide)]
      simp only [tileCoord_ports.2.2.1, tileCoord_ports.2.2.2, isGridEdge, decide_eq_true_eq, tileH]
      push_cast
      omega

private theorem cubic_grid (m n : ℕ) (bits : List Bool) : OnGrid n (gridInstance m n bits) := by
  intro u v h
  rcases h.2 with h | h
  · exact cubic_step (m := m) (bits := bits) h
  · have hr := cubic_step (m := m) (n := n) (bits := bits) (u := v.val) (v := u.val) h
    simp only [isGridEdge, decide_eq_true_eq] at hr ⊢
    omega

/-! ### Feeding the cubic construction with dense CNF instances -/

private def sourceGrid (w : List Bool) : DominatingSetInstance :=
  if (decodeCNF w).isEmpty then trivialYesInstance else
    gridInstance (decodeCNF w).length (w.length / 2) (paddedBits (w.length / 2) (decodeCNF w))

private theorem source_data (w : List Bool) :
    DominatingSetPartialGrid.WellFormed (sourceGrid w) ∧
    (DominatingSetFeasible (sourceGrid w) ↔ ∃ a, cnfSat (decodeCNF w) a) ∧
    emitGrid (padDense w) = bitEncode (sourceGrid w) := by
  by_cases h : decodeCNF w = []
  · simp only [sourceGrid, h, List.isEmpty_nil, ↓reduceIte]
    exact ⟨trivialYes_wellFormed,
      ⟨fun _ => ⟨[], fun _ hc => by simp at hc⟩, fun _ => trivialYes_feasible⟩,
      by simp [padDense, h, emitGrid, parseHeader_nil]⟩
  · have he : (decodeCNF w).isEmpty = false := by simp [h]
    obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length he
    simp only [sourceGrid, he, Bool.false_eq_true, ↓reduceIte]
    exact ⟨gridInstance_wellFormed hm hn _,
      gridInstance_feasible_iff hm hn (decodeCNF_clause_length_le w),
      by simp [padDense, h, emitGrid, parseHeader_padded hn hm]⟩

private theorem padded_poly : IsPolyTime (padDense ∘ StreamScan.unframeBits) :=
  (StreamScan.polyBlocks [] (fun b => [b]) (fun _ => [])).comp isPolyTime_padDense

private theorem source_poly : PolyRaw sourceGrid := by
  refine ⟨_, padded_poly.comp isPolyTime_emitGrid, fun w => ?_⟩
  simpa only [Function.comp_apply, StreamScan.unframeBits_encode] using (source_data w).2.2

-- The padded word contains one bit per tile and a unary variable count. The bound is
-- on the generated grids, not on the value of a binary vertex count in arbitrary input.
private theorem source_range (k : ℕ) : PolyRaw fun w => List.range ((sourceGrid w).1 * k) := by
  obtain ⟨q, hq⟩ := padded_poly.length_bound
  refine PolyRaw.range ((source_poly.comp PolyRaw.fst).natMul (PolyRaw.const k))
    ((1 + q * Polynomial.C 87) * Polynomial.C k) fun w => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C]
  apply Nat.mul_le_mul_right
  have h := hq (bitEncode w)
  rw [Function.comp_apply, StreamScan.unframeBits_encode] at h
  have hlen (φ : CNF) (n : ℕ) (hb : ∀ c ∈ φ, c.length ≤ n) :
      (paddedBits n φ).length = φ.length * (2 * n) := by
    unfold paddedBits
    induction φ with
    | nil => simp
    | cons c cs ih =>
      rw [List.flatMap_cons, List.length_append, length_padClause (hb _ (by simp)),
        ih (fun _ hc => hb _ (List.mem_cons_of_mem _ hc)), List.length_cons, Nat.succ_mul cs.length,
        add_comm]
  by_cases he : decodeCNF w = []
  · simp [sourceGrid, he, trivialYesInstance]
  · simp [padDense, he, hlen _ _ (decodeCNF_clause_length_le w)] at h
    simp [sourceGrid, he, gridInstance, totalVerts, varV, tileV]
    omega

private theorem source_onGrid (w : List Bool) : OnGrid (w.length / 2) (sourceGrid w) := by
  unfold sourceGrid
  split
  · intro u v h
    exact (h.ne (Subsingleton.elim (α := Fin 1) u v)).elim
  · exact cubic_grid _ _ _

private noncomputable def reduce (w : List Bool) : List Bool :=
  bitEncode (expand (w.length / 2) (sourceGrid w))

private theorem reduce_poly : IsPolyTime reduce := by
  have hr : PolyRaw fun w => List.range (sourceGrid w).1 := by simpa using source_range 1
  have h := polyExpand source_poly (PolyRaw.length.natDiv (PolyRaw.const 2))
    (fun w => (source_data w).1.2.1.trans_le (source_data w).1.2.2.1) hr (source_range 56)
  exact h.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem reduce_correct (w : List Bool) :
    denseSatDec w = dominatingSetPlanarCubicDec (reduce w) := by
  classical
  obtain ⟨hw, hf, _⟩ := source_data w
  have hg := source_onGrid w
  have hreg := cubic hg
  have hok : WellFormed (expand (w.length / 2) (sourceGrid w)) := by
    have h₁ := hw.2.1
    have h₂ := hw.2.2.1
    exact ⟨⟨expand_simple _ _, Nat.add_pos_right _ h₁,
      show 16 * (sourceGrid w).1 + (sourceGrid w).2.2 ≤ (sourceGrid w).1 * 56 by omega,
      planar hg, fun v => (hreg v).le⟩, hreg⟩
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, dominatingSetPlanarCubicDec, reduce, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨fun h => ⟨hok, expand_forward _ (hf.mpr h)⟩, fun h => hf.mp (expand_backward h.2)⟩

/-- **SAT reduces to DOMINATING SET on planar cubic graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1984), DOMINATING SET [GT2] (Garey and Johnson,
unpublished; Kikuno and Kakuda, manuscript). -/
public theorem satDec_polyManyOneRed_dominatingSetPlanarCubic :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetPlanarCubicDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard Cslib.CookLevin.satDec
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.1).trans
      ⟨reduce, reduce_poly, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPlanarCubic
