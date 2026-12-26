/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegularDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Hardness of maximum leaf spanning tree on four-regular graphs

`satDec_polyManyOneRed_maximumLeafSpanningTreeFourRegular` reduces monotone 3-SAT after
adding a common reference literal to each clause. Requiring both truth values in every row
then recovers satisfiability, up to complementing the assignment.

A cap on a pair of ports forces at least three internal vertices, including one of the ports.
At equality, every vertex outside the caps and their ports is a leaf. These vertices can thus
express constraints on which ports are selected: at least one neighbor must be internal.
One switch per occurrence carries its truth value. Two more connect either choice to a ring.
Each row therefore uses 12 switches of eight vertices, four implication checks, and two clause
checks. Asking for 66 leaves among these 102 vertices per row makes the bound tight globally.

The occurrence cycles follow the idea of `BoundedOccurrenceThreeSatHardness`. The edge-count
and sublist arguments adapt `MinimumCycleBasisSpanningTreeMemNP` to nonzero leaf bounds.
The raw list lookup uses the frame argument of `NumericalMatchingWithTargetSums`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular

open SimpleGraph MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding Cslib.Logic.LegacyPL
open MaximumLeafSpanningTree (MaximumLeafSpanningTreeFeasible MaximumLeafSpanningTreeInstance)
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec MonotoneThreeSatFeasible)

noncomputable section

/-! ### Leaves and connected domination -/

variable {V : Type} {n : ℕ}

-- Connectivity expressed by closure under a single edge, restricted to the chosen vertices.
private structure Core (G : SimpleGraph V) (D : V → Prop) : Prop where
  dom : ∀ x, D x ∨ ∃ y, G.Adj x y ∧ D y
  conn : ∀ U : V → Prop, (∀ x y, D x → D y → G.Adj x y → U x → U y) →
    ∀ x y, D x → D y → U x → U y

open Classical in
private def cost [Fintype V] (D : V → Prop) : ℕ := ∑ x, if D x then 1 else 0

private lemma spread {G : SimpleGraph V} (hc : G.Connected) (U : V → Prop)
    (h : ∀ x y, G.Adj x y → U x → U y) (x y : V) (hx : U x) : U y := by
  have hr := (reachable_iff_reflTransGen x y).mp (hc.preconnected x y)
  induction hr with
  | refl => exact hx
  | tail _ e ih => exact h _ _ e ih

private lemma core_of_leaves [Fintype V] {G H : SimpleGraph V} (hV : 2 < Fintype.card V)
    (hc : H.Connected) (hle : H ≤ G) (D : V → Prop)
    (hl : ∀ x, ¬D x → ∃! y, H.Adj x y) : Core G D := by
  classical
  have unique {x y z} (h : ¬D x) (a : H.Adj x y) (b : H.Adj x z) := (hl x h).unique a b
  have other {x y} (h : ¬D x) (e : H.Adj x y) : D y := by
    by_contra hy
    have hall := spread hc (fun z => z = x ∨ z = y) (by
      rintro a b hab (rfl | rfl)
      · exact .inr (unique h hab e)
      · exact .inl (unique hy hab e.symm)) x
    have hsub : (Finset.univ : Finset V) ⊆ {x, y} := fun z _ => by
      simpa using hall z (.inl rfl)
    have := Finset.card_le_card hsub
    have := Finset.card_insert_le x ({y} : Finset V)
    simp only [Finset.card_univ, Finset.card_singleton] at *
    omega
  constructor
  · intro x
    by_cases hx : D x
    · exact .inl hx
    obtain ⟨y, e, -⟩ := hl x hx
    exact .inr ⟨y, hle e, other hx e⟩
  · intro U step x y dx dy ux
    let W (z : V) := (D z ∧ U z) ∨ (¬D z ∧ ∃ a, H.Adj z a ∧ U a)
    have h := spread hc W (by
      rintro a b e (⟨da, ua⟩ | ⟨ha, c, ec, uc⟩)
      · by_cases db : D b
        · exact .inl ⟨db, step a b da db (hle e) ua⟩
        · exact .inr ⟨db, a, e.symm, ua⟩
      · exact .inl ⟨other ha e, unique ha ec e ▸ uc⟩) x y (.inl ⟨dx, ux⟩)
    exact (h.resolve_right fun t => t.1 dy).2

private lemma tree_of_core [Nonempty V] {G : SimpleGraph V} {D : V → Prop} (h : Core G D) :
    ∃ T ≤ G, T.IsTree ∧ ∀ x, ¬D x → ∀ y z, T.Adj x y → T.Adj x z → y = z := by
  have hsel (x : V) : ∃ y, D y ∧ (D x ∨ G.Adj x y) := by
    rcases h.dom x with dx | ⟨y, e, dy⟩
    · exact ⟨x, dx, .inl dx⟩
    · exact ⟨y, dy, .inr e⟩
  choose f df hf using hsel
  let H := SimpleGraph.fromRel fun x y => G.Adj x y ∧ D y ∧ (D x ∨ f x = y)
  have le : H ≤ G := by
    intro x y e
    rcases (fromRel_adj _ _ _).mp e with ⟨-, e | e⟩
    · exact e.1
    · exact e.1.symm
  have conn : H.Connected := by
    refine ⟨fun x y => ?_⟩
    have link (z : V) : ∃ a, D a ∧ H.Reachable z a := by
      rcases hf z with dz | e
      · exact ⟨z, dz, .refl _⟩
      · exact ⟨_, df z, Adj.reachable ((fromRel_adj _ _ _).mpr
          ⟨e.ne, .inl ⟨e, df z, .inr rfl⟩⟩)⟩
    obtain ⟨a, da, ha⟩ := link x
    obtain ⟨b, db, hb⟩ := link y
    exact (h.conn (H.Reachable x) (fun u v du dv e hu => hu.trans (Adj.reachable
      ((fromRel_adj _ _ _).mpr ⟨e.ne, .inl ⟨e, dv, .inl du⟩⟩))) a b da db ha).trans hb.symm
  obtain ⟨T, ht, tree⟩ := conn.exists_isTree_le
  refine ⟨T, ht.trans le, tree, fun x hx y z ey ez => ?_⟩
  have eq (w) (e : T.Adj x w) : f x = w := by
    rcases (fromRel_adj _ _ _).mp (ht e) with ⟨-, h | h⟩
    · exact h.2.2.resolve_left hx
    · exact (hx h.2.1).elim
  exact (eq y ey).symm.trans (eq z ez)

private abbrev Edges := List (ℕ × ℕ)

private def Ordered (n : ℕ) (E : Edges) := E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n

private lemma length_tree {E : Edges} (h : Ordered n E) (ht : (edgeGraph n E).IsTree) :
    E.length = n - 1 := by
  classical
  have ends (e) (he : e ∈ E.toFinset) := h.2 e (List.mem_toFinset.mp he)
  have eq : E.toFinset.card = (edgeGraph n E).edgeFinset.card := by
    refine Finset.card_bij (fun e he =>
      s(⟨e.1, (ends e he).1.trans (ends e he).2⟩, ⟨e.2, (ends e he).2⟩)) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset, mem_edgeSet, edgeGraph, fromRel_adj]
      exact ⟨fun f => (ends e he).1.ne (congrArg Fin.val f), .inl (List.mem_toFinset.mp he)⟩
    · intro a ha b hb he
      have := (ends a ha).1
      have := (ends b hb).1
      simp only [Sym2.eq_iff, Fin.mk.injEq] at he
      exact Prod.ext (by omega) (by omega)
    · intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet, edgeGraph, fromRel_adj]
        rintro ⟨-, he | he⟩
        · exact ⟨_, List.mem_toFinset.mpr he, rfl⟩
        · exact ⟨_, List.mem_toFinset.mpr he, Sym2.eq_swap⟩
  rw [List.toFinset_card_of_nodup h.1, edgeFinset_card] at eq
  have := ht.ncard_edgeSet_add_one
  change Nat.card (edgeGraph n E).edgeSet + 1 = Nat.card (Fin n) at this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

private lemma feasible_iff_core [Fintype V] {G : SimpleGraph V} {E : Edges} (hn : 2 < n)
    (ho : Ordered n E) (e : G ≃g edgeGraph n E) (K : ℕ) :
    MaximumLeafSpanningTreeFeasible (n, E, K) ↔ ∃ D, Core G D ∧ cost D + K ≤ n := by
  classical
  have hcard : Fintype.card V = n := (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin _)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · rintro ⟨T, hs, -, -, hc, L, hk, hl⟩
    let H := (edgeGraph n T).comap e
    let f : H ≃g edgeGraph n T := ⟨e.toEquiv, Iff.rfl⟩
    have le : H ≤ G := by
      intro a b h
      apply e.map_adj_iff.mp
      obtain ⟨hne, h'⟩ := (fromRel_adj _ _ _).mp (f.map_adj_iff.mpr h)
      exact (fromRel_adj _ _ _).mpr ⟨hne, h'.imp (fun t => hs.subset t) (fun t => hs.subset t)⟩
    let D (x : V) := e x ∉ L
    refine ⟨D, core_of_leaves (by omega) (f.connected_iff.mpr hc) le D ?_, ?_⟩
    · intro x hx
      obtain ⟨p, -, hp⟩ := hl (e x) (not_not.mp hx)
      have hx' (y) (hy : H.Adj x y) : (e x).val ≠ (e y).val ∧
          ((e x).val, (e y).val) = p ∨ (e x).val ≠ (e y).val ∧ ((e y).val, (e x).val) = p := by
        obtain ⟨hne, hy' | hy'⟩ := (fromRel_adj _ _ _).mp (f.map_adj_iff.mpr hy)
        · exact .inl ⟨fun he => hne (Fin.ext he), hp _ ⟨hy', .inl rfl⟩⟩
        · exact .inr ⟨fun he => hne (Fin.ext he), hp _ ⟨hy', .inr rfl⟩⟩
      obtain ⟨y, hy⟩ := (f.connected_iff.mpr hc).preconnected.exists_adj_of_nontrivial x
      refine ⟨y, hy, fun z hz => e.injective (Fin.ext ?_)⟩
      have := hx' y hy
      have := hx' z hz
      simp only [Prod.ext_iff] at *
      omega
    · have heq : cost D = Lᶜ.card := by
        refine (show cost D = (Finset.univ.filter D).card by
          simp only [Finset.card_filter, cost]
          exact Finset.sum_congr rfl fun a _ => by by_cases h : D a <;> simp [h]).trans ?_
        exact Finset.card_bij (fun x _ => e x) (by simp [D])
          (fun _ _ _ _ h => e.injective h) (by
            intro b hb
            obtain ⟨a, rfl⟩ := e.surjective b
            exact ⟨a, by simpa [D] using hb, rfl⟩)
      rw [heq, Finset.card_compl, Fintype.card_fin]
      have := L.card_le_univ
      simp only [Fintype.card_fin] at this
      change K ≤ L.card at hk
      omega
  · rintro ⟨D, h, hk⟩
    obtain ⟨S, le, tree, hl⟩ := tree_of_core h
    let H := S.comap e.symm
    let f : H ≃g S := ⟨e.symm.toEquiv, Iff.rfl⟩
    have sub : H ≤ edgeGraph n E := by
      intro a b ha
      exact e.symm.map_adj_iff.mp (le (f.map_adj_iff.mpr ha))
    let T := E.filter fun p => decide (∃ a b : Fin n, a.val = p.1 ∧ b.val = p.2 ∧ H.Adj a b)
    have hs : T.Sublist E := List.filter_sublist
    have ot : Ordered n T := ⟨ho.1.sublist hs, fun p hp => ho.2 p (hs.subset hp)⟩
    have ht (a b : Fin n) : (a.val, b.val) ∈ T ↔ (a.val, b.val) ∈ E ∧ H.Adj a b := by
      simp only [T, List.mem_filter, decide_eq_true_eq, ← Fin.ext_iff]
      simp
    have he : edgeGraph n T = H := by
      ext a b
      rw [edgeGraph, fromRel_adj, ht, ht]
      constructor
      · rintro ⟨-, ha | ha⟩
        · exact ha.2
        · exact ha.2.symm
      · intro ha
        obtain ⟨hne, hm⟩ := (fromRel_adj _ _ _).mp (sub ha)
        exact ⟨hne, hm.imp (fun t => ⟨t, ha⟩) (fun t => ⟨t, ha.symm⟩)⟩
    have htree : H.IsTree := f.isTree_iff.mpr tree
    let L := (Finset.univ.filter D).map e.toEquiv.toEmbedding
    refine ⟨T, hs, ot.1, length_tree ot (by rwa [he]), he.symm ▸ htree.connected, Lᶜ, ?_, ?_⟩
    · change K ≤ Lᶜ.card
      rw [Finset.card_compl, Fintype.card_fin, show L.card = cost D by
        simp only [L, Finset.card_map, Finset.card_filter, cost]]
      omega
    · intro a ha
      have da : ¬D (e.symm a) := fun hda => Finset.mem_compl.mp ha
        (Finset.mem_map.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda⟩,
          e.apply_symm_apply a⟩)
      have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [Fintype.card_fin]; omega)
      obtain ⟨b, hb⟩ := htree.connected.preconnected.exists_adj_of_nontrivial a
      have uniq (z) (hz : H.Adj a z) : z = b :=
        f.injective (hl _ da _ _ (f.map_adj_iff.mpr hz) (f.map_adj_iff.mpr hb))
      have ends (p : ℕ × ℕ) (hp : p ∈ T) (hap : p.1 = a.val ∨ p.2 = a.val) :
          p.1 = min a.val b.val ∧ p.2 = max a.val b.val := by
        obtain ⟨hlt, hlt'⟩ := ot.2 p hp
        let u : Fin n := ⟨p.1, hlt.trans hlt'⟩
        let v : Fin n := ⟨p.2, hlt'⟩
        have huv := ((ht u v).mp hp).2
        rcases hap with h | h
        · have := congrArg Fin.val (uniq v ((show u = a from Fin.ext h) ▸ huv))
          change p.2 = b.val at this
          omega
        · have := congrArg Fin.val (uniq u ((show v = a from Fin.ext h) ▸ huv.symm))
          change p.1 = b.val at this
          omega
      have hmem : ∃ p ∈ T, p.1 = a.val ∨ p.2 = a.val := by
        rw [← he, edgeGraph, fromRel_adj] at hb
        rcases hb.2 with ha | ha
        · exact ⟨_, ha, .inl rfl⟩
        · exact ⟨_, ha, .inr rfl⟩
      obtain ⟨p, hp, hap⟩ := hmem
      refine ⟨p, ⟨hp, hap⟩, fun q hq => ?_⟩
      have h1 := ends p hp hap
      have h2 := ends q hq.1 hq.2
      exact Prod.ext (h2.1.trans h1.1.symm) (h2.2.trans h1.2.symm)

/-! ### A cycle through each fiber of a labelling -/

private abbrev Pos (m : ℕ) := Fin m × Fin 4

variable {m : ℕ}

private def idx (p : Pos m) : ℕ := p.2.val + 4 * p.1.val

private lemma idx_inj : Function.Injective (idx (m := m)) := by
  intro a b h
  unfold idx at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private def score (p q : Pos m) :=
  if idx p < idx q then idx q else 4 * m + idx q

private def Next (key : Pos m → ℕ) (p q : Pos m) :=
  key q = key p ∧ ∀ r, key r = key p → score p q ≤ score p r

private lemma idx_lt (p : Pos m) : idx p < 4 * m := by unfold idx; omega

private lemma next_exists (key : Pos m → ℕ) (p : Pos m) : ∃ q, Next key p q := by
  let s := Finset.univ.filter fun q => key q = key p
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image s (score p) ⟨p, by simp [s]⟩
  exact ⟨q, (Finset.mem_filter.mp hq).2, fun r hr => hmin r (by simp [s, hr])⟩

private lemma next_unique {key : Pos m → ℕ} {p q r : Pos m} (h : Next key p q)
    (h' : Next key p r) : q = r := by
  have eq := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
  have := idx_lt q
  have := idx_lt r
  unfold score at eq
  apply idx_inj
  split_ifs at eq <;> omega

private lemma prev_unique {key : Pos m → ℕ} {p q r : Pos m} (h : Next key p r)
    (h' : Next key q r) : p = q := by
  have a := h.2 q (h'.1.symm.trans h.1)
  have b := h'.2 p (h.1.symm.trans h'.1)
  have := idx_lt p
  have := idx_lt q
  have := idx_lt r
  unfold score at a b
  apply idx_inj
  split_ifs at a b <;> omega

private def cycle (key : Pos m → ℕ) : Equiv.Perm (Pos m) :=
  let f := fun p => (next_exists key p).choose
  have hi : Function.Injective f := by
    intro p q he
    have hp : Next key p (f p) := (next_exists key p).choose_spec
    rw [he] at hp
    exact prev_unique hp (next_exists key q).choose_spec
  Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩

private lemma next_cycle (key : Pos m → ℕ) (p : Pos m) : Next key p (cycle key p) :=
  (next_exists key p).choose_spec

private lemma fiber_constant {α : Type} (key : Pos m → ℕ) (b : Pos m → α)
    (h : ∀ p, b p = b (cycle key p)) {p q} (he : key p = key q) : b p = b q := by
  have up (d : ℕ) (u v : Pos m) (huv : key u = key v) (hlo : idx u ≤ idx v)
      (hd : idx v - idx u ≤ d) : b u = b v := by
    induction d generalizing u with
    | zero => rw [show u = v from idx_inj (by omega)]
    | succ d ih =>
      by_cases eq : idx u = idx v
      · rw [idx_inj eq]
      have hs := next_cycle key u
      have hle := hs.2 v huv.symm
      have := idx_lt v
      unfold score at hle
      rw [ite_eq_left (show idx u < idx v by omega)] at hle
      split at hle
      · exact (h u).trans (ih _ (hs.1.trans huv) hle (by omega))
      · omega
  rcases le_total (idx p) (idx q) with hle | hle
  · exact up _ _ _ he hle le_rfl
  · exact (up _ _ _ he.symm hle le_rfl).symm

private lemma perm_closed {α : Type} [Finite α] (f : Equiv.Perm α) (U : α → Prop)
    (h : ∀ x, U x → U (f x)) (x : α) : U x ↔ U (f x) := by
  classical
  let _ := Fintype.ofFinite α
  let g (y : α) : ℕ := if U y then 1 else 0
  have le (y) (_ : y ∈ Finset.univ) : g y ≤ g (f y) := by
    by_cases hy : U y <;> simp [g, hy, h y]
  have he := (Finset.sum_eq_sum_iff_of_le le).mp (Equiv.sum_comp f g).symm x (Finset.mem_univ _)
  exact ⟨h x, fun hf => by simpa [g, hf] using he⟩

/-! ### The graph -/

-- Each clause has four positions, the last occupied by a common reference literal. At each
-- position there is a truth switch (none) and two switches (some b) on a connecting ring.
private abbrev Kind := Option Bool
private abbrev Cell := Fin 6 ⊕ Bool
private abbrev Tag := (Fin 4 × Kind × Cell) ⊕ Fin 4 ⊕ Bool
private abbrev Vertex (m : ℕ) := Fin m × Tag

private def node (p : Pos m) (k : Kind) (c : Cell) : Vertex m :=
  (p.1, .inl (p.2, k, c))

private abbrev cap (p : Pos m) (k : Kind) (a : Fin 6) := node p k (.inl a)
private abbrev port (p : Pos m) (k : Kind) (b : Bool) := node p k (.inr b)
private abbrev rail (p : Pos m) (b : Bool) := port p (some b) true
private def link (p : Pos m) : Vertex m := (p.1, .inr (.inl p.2))
private def clause (i : Fin m) (b : Bool) : Vertex m := (i, .inr (.inr b))

-- Vertices 1 to 5 form a complete graph minus 12. Vertex 0 joins 1, 2 and the ports.
private def inside : Fin 6 → List Cell
  | 0 => [.inl 1, .inl 2, .inr false, .inr true]
  | 1 => [.inl 0, .inl 3, .inl 4, .inl 5]
  | 2 => [.inl 0, .inl 3, .inl 4, .inl 5]
  | 3 => [.inl 1, .inl 2, .inl 4, .inl 5]
  | 4 => [.inl 1, .inl 2, .inl 3, .inl 5]
  | 5 => [.inl 1, .inl 2, .inl 3, .inl 4]

private abbrev ringNext (m : ℕ) := cycle (fun _ : Pos m => 0)

private lemma ring_ne (p : Pos m) : ringNext m p ≠ p := by
  have aux : ∃ q : Pos m, q ≠ p := by
    by_cases h : p.2 = 0
    · exact ⟨(p.1, 1), by simp [Prod.ext_iff, h]⟩
    · exact ⟨(p.1, 0), fun e => h (congrArg Prod.snd e.symm)⟩
  obtain ⟨q, hq⟩ := aux
  have h := (next_cycle (fun _ : Pos m => 0) p).2 q rfl
  change score p (ringNext m p) ≤ score p q at h
  intro eq
  rw [eq] at h
  have := idx_lt q
  have hne := mt (@idx_inj m q p) hq
  unfold score at h
  split_ifs at h <;> omega

private abbrev Label (m : ℕ) := Pos m → ℕ × Bool
private abbrev forward (l : Label m) := cycle (fun p => (l p).1)
private def flip (a b : Bool) : Bool := a == b

-- Read the lists as undirected neighborhoods. The unused ring ports make cliques of four.
-- Implication checks form squares and each of the two clause checks sees four truth ports.
private def neighbors (l : Label m) : Vertex m → List (Vertex m)
  | (i, .inl (j, k, .inl a)) => (inside a).map (node (i, j) k)
  | (i, .inl (j, none, .inr b)) =>
    let p := (i, j)
    [cap p none 0, rail p b, link (if b then (forward l).symm p else p),
      clause i (flip (l p).2 b)]
  | (i, .inl (j, some b, .inr false)) =>
    cap (i, j) (some b) 0 :: ((List.finRange 4).erase j).map fun a => port (i, a) (some b) false
  | (i, .inl (j, some false, .inr true)) =>
    let p := (i, j)
    [cap p (some false) 0, port p none false, rail p true, rail ((ringNext m).symm p) true]
  | (i, .inl (j, some true, .inr true)) =>
    let p := (i, j)
    [cap p (some true) 0, port p none true, rail p false, rail (ringNext m p) false]
  | (i, .inr (.inl j)) =>
    let p := (i, j)
    [port p none false, port (forward l p) none true, link (i, j + 1), link (i, j - 1)]
  | (i, .inr (.inr b)) =>
    (List.finRange 4).map fun j => port (i, j) none (flip (l (i, j)).2 b)

private lemma mem_erase4 (j k : Fin 4) : k ∈ (List.finRange 4).erase j ↔ k ≠ j := by
  revert j k; decide

private lemma neighbors_symm (l : Label m) (x y : Vertex m) (h : y ∈ neighbors l x) :
    x ∈ neighbors l y := by
  rcases x with ⟨i, ⟨j, k, a | b⟩ | j | b⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    rcases c with d | d
    · have hs : ∀ a d, Sum.inl d ∈ inside a → Sum.inl a ∈ inside d := by decide
      exact List.mem_map.mpr ⟨_, hs a d hc, rfl⟩
    · have hs : ∀ a d, Sum.inr d ∈ inside a → a = 0 := by decide
      rw [hs a d hc]
      cases k with
      | none => exact .head _
      | some b => cases b <;> cases d <;> exact .head _
  · cases k with
    | none =>
      simp only [neighbors, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact List.mem_map.mpr ⟨.inr b, by cases b <;> decide, rfl⟩
      · cases b <;> exact .tail _ (.head _)
      · cases b
        · exact .head _
        · simp [neighbors, link, port, node]
      · exact List.mem_map.mpr ⟨j, List.mem_finRange _, by simp [flip, port, node]⟩
    | some b' =>
      cases b
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_map.mpr ⟨.inr false, by decide, rfl⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        exact .tail _ (List.mem_map.mpr ⟨j, (mem_erase4 _ _).mpr ((mem_erase4 _ _).mp ha).symm,
          rfl⟩)
      · cases b' <;> simp only [neighbors, List.mem_cons, List.not_mem_nil, or_false] at h <;>
          rcases h with rfl | rfl | rfl | rfl
        all_goals first
          | exact List.mem_map.mpr ⟨.inr true, by decide, rfl⟩
          | exact .tail _ (.head _)
          | exact .tail _ (.tail _ (.head _))
          | simp [rail, port, node, neighbors]
  · simp only [neighbors, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact .tail _ (.tail _ (.head _))
    · simp [port, node, neighbors, link]
    · simp [link, neighbors]
    · simp [link, neighbors]
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
    simp [port, node, neighbors, clause, flip]

private def graph (l : Label m) : SimpleGraph (Vertex m) where
  Adj x y := y ∈ neighbors l x
  symm := ⟨fun x y => neighbors_symm l x y⟩
  loopless := by
    constructor
    rintro ⟨i, ⟨j, k, a | b⟩ | j | b⟩
    · have h : ∀ a, Sum.inl a ∉ inside a := by decide
      simp [neighbors, node, h]
    · cases k with
      | none => simp [neighbors, port, cap, rail, link, clause, node]
      | some c => cases b <;> cases c <;> simp [neighbors, cap, port, rail, node, mem_erase4]
    · have h : ∀ j : Fin 4, j ≠ j - 1 := by decide
      simp [neighbors, port, node, link, h]
    · simp [neighbors, port, node]

private lemma neighbors_four (l : Label m) (x : Vertex m) :
    (neighbors l x).Nodup ∧ (neighbors l x).length = 4 := by
  rcases x with ⟨i, ⟨j, k, a | b⟩ | j | b⟩
  · have h : ∀ a, (inside a).Nodup ∧ (inside a).length = 4 := by decide
    exact ⟨(h a).1.map (fun _ _ he => by simpa [node] using he), by simp [neighbors, (h a).2]⟩
  · cases k with
    | none => simp [neighbors, cap, rail, port, link, clause, node]
    | some c =>
      cases b
      · have h : ∀ j : Fin 4, ((List.finRange 4).erase j).Nodup ∧
            ((List.finRange 4).erase j).length = 3 := by decide
        refine ⟨List.nodup_cons.mpr ⟨by simp [port, cap, node], (h j).1.map ?_⟩,
          by simp [neighbors, (h j).2]⟩
        intro a b he
        simpa [port, node] using he
      · have h := (ring_ne (i, j)).symm
        have h' : (i, j) ≠ (ringNext m).symm (i, j) := fun he => ring_ne (i, j)
          ((ringNext m).eq_symm_apply.mp he)
        simp only [Ne, Prod.ext_iff, not_and] at h h'
        cases c
        · simpa [neighbors, cap, port, rail, node, not_and] using h'
        · simpa [neighbors, cap, port, rail, node, not_and] using h
  · have h : ∀ j : Fin 4, j + 1 ≠ j - 1 := by decide
    simp [neighbors, port, node, link, h]
  · refine ⟨(List.nodup_finRange _).map ?_, by simp [neighbors]⟩
    intro a b he
    simp only [port, node, Prod.mk.injEq, Sum.inl.injEq] at he
    exact he.2.1

open Classical in
private lemma regular (l : Label m) : (graph l).IsRegularOfDegree 4 := by
  intro x
  have eq : (graph l).neighborFinset x = (neighbors l x).toFinset := by
    ext y
    rw [mem_neighborFinset, List.mem_toFinset]
    rfl
  rw [← card_neighborFinset_eq_degree, eq, List.toFinset_card_of_nodup (neighbors_four l x).1]
  exact (neighbors_four l x).2

/-! ### Equality in the internal vertex bound -/

-- A nonempty proper subset of a connected set has an edge leaving it. Apply this to the
-- six cap vertices: the only exit is through vertex 0 and one of the two ports.
private lemma forced {l : Label m} {D : Vertex m → Prop} (h : Core (graph l) D)
    (p : Pos m) (k : Kind) :
    (∃ a, a ≠ 0 ∧ D (cap p k a)) ∧ D (cap p k 0) ∧ ∃ b, D (port p k b) := by
  have deep (r : Kind) : ∃ a, a ≠ 0 ∧ D (cap p r a) := by
    rcases h.dom (cap p r 3) with d | ⟨y, e, d⟩
    · exact ⟨3, by decide, d⟩
    change y ∈ (inside 3).map (node p r) at e
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp e
    have aux : ∀ c ∈ inside 3, ∃ a : Fin 6, a ≠ 0 ∧ c = .inl a := by decide
    obtain ⟨a, ha, rfl⟩ := aux c hc
    exact ⟨a, ha, d⟩
  refine ⟨deep k, ?_⟩
  obtain ⟨a, -, da⟩ := deep k
  obtain ⟨r, hr⟩ : ∃ r : Kind, r ≠ k := by
    cases k with
    | none => exact ⟨some false, by simp⟩
    | some _ => exact ⟨none, by simp⟩
  obtain ⟨b, -, db⟩ := deep r
  by_contra hn
  have stay := h.conn (fun x => ∃ t, x = cap p k t) (by
    rintro _ y dx dy e ⟨t, rfl⟩
    change y ∈ (inside t).map (node p k) at e
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp e
    rcases c with u | u
    · exact ⟨u, rfl⟩
    · have aux : ∀ t u, Sum.inr u ∈ inside t → t = 0 := by decide
      rw [aux _ _ hc] at dx
      exact (hn ⟨dx, u, dy⟩).elim) _ _ da db ⟨a, rfl⟩
  obtain ⟨t, ht⟩ := stay
  simp [cap, node, hr] at ht

private def picks (a : Pos m → Kind → Fin 6) (b : Pos m → Kind → Bool) : Vertex m → Prop
  | (i, .inl (j, k, .inl t)) => t = 0 ∨ t = a (i, j) k
  | (i, .inl (j, k, .inr t)) => t = b (i, j) k
  | (_, .inr _) => False

private lemma picks_cost (a : Pos m → Kind → Fin 6) (b : Pos m → Kind → Bool)
    (ha : ∀ p k, a p k ≠ 0) : cost (picks a b) = m * 36 := by
  classical
  have small (p : Pos m) (k : Kind) :
      (∑ c : Cell, if picks a b (node p k c) then 1 else 0) = (3 : ℕ) := by
    have count : ∀ t : Fin 6, t ≠ 0 → ∀ u : Bool,
        (∑ i : Fin 6, if i = 0 ∨ i = t then 1 else 0) +
          (∑ i : Bool, if i = u then 1 else 0) = (3 : ℕ) := by decide
    rw [Fintype.sum_sum_type]
    convert count _ (ha p k) (b p k) using 1
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
    · by_cases he : i = 0 ∨ i = a p k
      · rw [ite_eq_left (show picks a b (node p k (.inl i)) from he), ite_eq_left he]
      · rw [ite_eq_right (show ¬picks a b (node p k (.inl i)) from he), ite_eq_right he]
    · by_cases he : i = b p k
      · rw [ite_eq_left (show picks a b (node p k (.inr i)) from he), ite_eq_left he]
      · rw [ite_eq_right (show ¬picks a b (node p k (.inr i)) from he), ite_eq_right he]
  unfold cost
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr (s₂ := Finset.univ) (g := fun _ => 36) rfl ?_).trans (by simp)
  intro i _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have zero : (∑ t : Fin 4 ⊕ Bool, if picks a b (i, .inr t) then 1 else 0) = (0 : ℕ) := by
    simp [picks]
  rw [zero, add_zero]
  have each (j : Fin 4) : (∑ x : Kind × Cell,
      if picks a b (i, .inl (j, x)) then 1 else 0) = (9 : ℕ) := by
    rw [Fintype.sum_prod_type]
    change (∑ k : Kind, ∑ c : Cell, if picks a b (node (i, j) k c) then 1 else 0) = _
    simp [small, Kind]
  simp [each]

private def Consistent (l : Label m) : Prop :=
  ∃ v : ℕ → Bool, ∀ i : Fin m, ∀ b : Bool, ∃ j : Fin 4,
    v (l (i, j)).1 = flip (l (i, j)).2 b

private lemma read_choices {l : Label m} {D : Vertex m → Prop} (h : Core (graph l) D)
    (bound : cost D ≤ m * 36) : Consistent l := by
  classical
  choose a ha da using fun p k => (forced h p k).1
  choose b db using fun p k => (forced h p k).2.2
  have sub : ∀ x, picks a b x → D x := by
    rintro ⟨i, ⟨j, k, t | t⟩ | u⟩ hx
    · rcases (show t = 0 ∨ t = a (i, j) k from hx) with rfl | rfl
      · exact (forced h (i, j) k).2.1
      · exact da (i, j) k
    · rw [show t = b (i, j) k from hx]
      exact db (i, j) k
    · exact False.elim hx
  have le (x) (_ : x ∈ Finset.univ) : (if picks a b x then 1 else 0) ≤
      (if D x then 1 else 0 : ℕ) := by
    by_cases hx : picks a b x <;> simp [hx, sub x]
  have eq : cost (picks a b) = cost D := le_antisymm (Finset.sum_le_sum le)
    (bound.trans_eq (picks_cost _ _ ha).symm)
  have only (x) (dx : D x) : picks a b x := by
    have := (Finset.sum_eq_sum_iff_of_le le).mp eq x (Finset.mem_univ _)
    simpa [dx] using this
  let U (p : Pos m) := b p none = true
  have imp (p : Pos m) : U p → U (forward l p) := by
    intro hp
    rcases h.dom (link p) with d | ⟨y, e, d⟩
    · exact False.elim (only _ d)
    change y ∈ neighbors l (link p) at e
    simp only [link, neighbors, List.mem_cons, List.not_mem_nil, or_false] at e
    have ht := only _ d
    rcases e with rfl | rfl | rfl | rfl
    · exact (Bool.false_ne_true ((show false = b p none from ht).trans hp)).elim
    · exact (show true = b (forward l p) none from ht).symm
    · exact False.elim ht
    · exact False.elim ht
  let v (r : ℕ) := decide (∃ p, (l p).1 = r ∧ U p)
  have val (p) : v (l p).1 = b p none := by
    apply Bool.eq_iff_iff.mpr
    rw [show v (l p).1 = true ↔ _ from decide_eq_true_iff]
    constructor
    · rintro ⟨q, eq, hq⟩
      have hc := fiber_constant (fun p => (l p).1) U (fun p =>
        propext (perm_closed (forward l) U imp p)) (p := q) (q := p) eq
      exact hc.mp hq
    · exact fun hp => ⟨p, rfl, hp⟩
  refine ⟨v, fun i t => ?_⟩
  rcases h.dom (clause i t) with d | ⟨y, e, d⟩
  · exact False.elim (only _ d)
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp e
  exact ⟨j, (val _).trans (show flip (l (i, j)).2 t = b (i, j) none from only _ d).symm⟩

private lemma realize {l : Label m} (sat : Consistent l) :
    ∃ D, Core (graph l) D ∧ cost D ≤ m * 36 := by
  obtain ⟨v, hv⟩ := sat
  let B (p : Pos m) (k : Kind) := if k = none then v (l p).1 else true
  let D := picks (fun _ _ => 1) B
  have d0 (p k) : D (cap p k 0) := .inl rfl
  have d1 (p k) : D (cap p k 1) := .inr rfl
  have db (p k) : D (port p k (B p k)) := rfl
  have dr (p b) : D (rail p b) := rfl
  refine ⟨D, ⟨?_, ?_⟩, (picks_cost _ _ (fun _ _ => by decide)).le⟩
  · rintro ⟨i, ⟨j, k, a | b⟩ | j | b⟩
    · have aux : ∀ a, a = 0 ∨ a = 1 ∨ .inl 0 ∈ inside a ∨ .inl 1 ∈ inside a := by decide
      rcases aux a with rfl | rfl | ha | ha
      · exact .inl (d0 (i, j) k)
      · exact .inl (d1 (i, j) k)
      · exact .inr ⟨_, List.mem_map.mpr ⟨_, ha, rfl⟩, d0 (i, j) k⟩
      · exact .inr ⟨_, List.mem_map.mpr ⟨_, ha, rfl⟩, d1 (i, j) k⟩
    · refine .inr ⟨_, Adj.symm ?_, d0 (i, j) k⟩
      exact List.mem_map.mpr ⟨.inr b, by cases b <;> decide, rfl⟩
    · have same : B (forward l (i, j)) none = B (i, j) none := by
        have hh : (l (forward l (i, j))).1 = (l (i, j)).1 :=
          (next_cycle (fun p => (l p).1) (i, j)).1
        simp [B, hh]
      cases h : B (i, j) none with
      | false => exact .inr ⟨_, List.Mem.head _, h.symm⟩
      | true => exact .inr ⟨_, List.Mem.tail _ (.head _), (same.trans h).symm⟩
    · obtain ⟨j, hj⟩ := hv i b
      exact .inr ⟨_, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩, hj.symm⟩
  · intro U step x y dx dy ux
    have along {a b} (da : D a) (db' : D b) (e : (graph l).Adj a b) : U a = U b :=
      propext ⟨step _ _ da db' e, step _ _ db' da e.symm⟩
    have across (p) : U (rail p false) = U (rail p true) :=
      along (dr _ _) (dr _ _) (List.Mem.tail _ (.tail _ (.head _)))
    have next (p) : U (rail p false) = U (rail (ringNext m p) false) :=
      (across p).trans (along (dr _ _) (dr _ _)
        (List.Mem.tail _ (.tail _ (.tail _ (.head _)))))
    have onRing (p b) : U (rail p b) = U (rail p false) := by
      cases b
      · rfl
      · exact (across p).symm
    have atPort (p k) : U (port p k (B p k)) = U (rail p false) := by
      cases k with
      | some b => exact onRing p b
      | none => exact (along (db p none) (dr p (B p none))
          (List.Mem.tail _ (.head _))).trans (onRing p _)
    have atZero (p k) : U (cap p k 0) = U (rail p false) := by
      refine (along (d0 p k) (db p k) ?_).trans (atPort p k)
      exact List.mem_map.mpr ⟨.inr (B p k), by cases B p k <;> decide, rfl⟩
    have on (z) (dz : D z) : ∃ p, U z = U (rail p false) := by
      rcases z with ⟨i, ⟨j, k, a | b⟩ | u⟩
      · refine ⟨(i, j), ?_⟩
        rcases (show a = 0 ∨ a = 1 from dz) with rfl | rfl
        · exact atZero (i, j) k
        · exact (along (d1 (i, j) k) (d0 (i, j) k) (List.Mem.head _)).trans (atZero _ _)
      · rw [show b = B (i, j) k from dz]
        exact ⟨_, atPort (i, j) k⟩
      · exact False.elim dz
    obtain ⟨p, hp⟩ := on x dx
    obtain ⟨q, hq⟩ := on y dy
    exact (hp.trans ((fiber_constant (fun _ : Pos m => 0) (fun t => U (rail t false)) next
      (p := p) (q := q) rfl).trans hq.symm)).mp ux

/-! ### Numbering and edge lists -/

private def tagNum : Tag ≃ Fin 102 := Fintype.equivFinOfCardEq (by
  simp [Tag, Kind, Cell, Fintype.card_sum, Fintype.card_prod])

private def number (m : ℕ) : Vertex m ≃ Fin (m * 102) :=
  (Equiv.prodCongr (Equiv.refl _) tagNum).trans finProdFinEquiv

private def code (x : Vertex m) := (number m x).val

private lemma code_inj : Function.Injective (code (m := m)) := fun _ _ h =>
  (number m).injective (Fin.ext h)

private def vertices (m : ℕ) : List (Vertex m) :=
  List.finRange m ×ˢ (Finset.univ : Finset Tag).toList

private def row (l : Label m) (x : Vertex m) : Edges :=
  ((neighbors l x).map code).map fun y => (code x, y)

private def edges (l : Label m) : Edges :=
  ((vertices m).flatMap (row l)).filter fun e => decide (e.1 < e.2)

private lemma mem_row (l : Label m) (x : Vertex m) (e : ℕ × ℕ) :
    e ∈ row l x ↔ ∃ y, (graph l).Adj x y ∧ (code x, code y) = e := by
  simp [row, graph]

private lemma mem_edges (l : Label m) (e : ℕ × ℕ) : e ∈ edges l ↔
    (∃ x y, (graph l).Adj x y ∧ (code x, code y) = e) ∧ e.1 < e.2 := by
  simp only [edges, List.mem_filter, List.mem_flatMap, mem_row, decide_eq_true_eq]
  simp [vertices]

private lemma ordered_edges (l : Label m) : Ordered (m * 102) (edges l) := by
  have hv : (vertices m).Nodup := (List.nodup_finRange m).product (Finset.nodup_toList _)
  constructor
  · apply List.Nodup.filter
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => ((neighbors_four l x).1.map code_inj).map (fun _ _ h =>
      (Prod.mk.inj h).2), hv.imp ?_⟩
    intro x y hne e hx hy
    obtain ⟨u, -, rfl⟩ := (mem_row _ _ _).mp hx
    obtain ⟨w, -, eq⟩ := (mem_row _ _ _).mp hy
    exact hne (code_inj (Prod.mk.inj eq).1.symm)
  · intro e he
    obtain ⟨⟨x, y, -, rfl⟩, hlt⟩ := (mem_edges l e).mp he
    exact ⟨hlt, (number m y).isLt⟩

private def relabel (l : Label m) : graph l ≃g edgeGraph (m * 102) (edges l) where
  toEquiv := number m
  map_rel_iff' := by
    intro x y
    rw [edgeGraph, fromRel_adj, mem_edges, mem_edges]
    constructor
    · rintro ⟨-, ⟨⟨u, v, huv, eq⟩, -⟩ | ⟨⟨u, v, huv, eq⟩, -⟩⟩
      · rwa [← show u = x from code_inj (Prod.mk.inj eq).1,
          ← show v = y from code_inj (Prod.mk.inj eq).2]
      · rw [← show u = y from code_inj (Prod.mk.inj eq).1,
          ← show v = x from code_inj (Prod.mk.inj eq).2]
        exact huv.symm
    · intro h
      have ne := (number m).injective.ne h.ne
      refine ⟨ne, ?_⟩
      rcases lt_or_gt_of_ne (show code x ≠ code y from code_inj.ne h.ne) with hlt | hlt
      · exact .inl ⟨⟨x, y, h, rfl⟩, hlt⟩
      · exact .inr ⟨⟨y, x, h.symm, rfl⟩, hlt⟩

private def instanceOf (l : Label m) : MaximumLeafSpanningTreeInstance :=
  (m * 102, edges l, m * 66)

private lemma instance_correct (l : Label m) (hm : 0 < m) :
    WellFormed (instanceOf l) ∧ MaximumLeafSpanningTreeFeasible (instanceOf l) ↔ Consistent l := by
  classical
  have ho := ordered_edges l
  unfold instanceOf
  rw [feasible_iff_core (by omega) ho (relabel l)]
  constructor
  · rintro ⟨-, D, hd, h⟩
    exact read_choices hd (by omega)
  · intro h
    obtain ⟨D, hd, hD⟩ := realize h
    refine ⟨⟨⟨by change 0 < m * 102; omega, ho.1, ?_⟩, ?_, by change 0 < m * 66; omega,
      by change m * 66 ≤ m * 102; omega⟩, D, hd, by omega⟩
    · intro e he
      obtain ⟨hlt, hu⟩ := ho.2 e he
      exact ⟨hlt.trans hu, hu, hlt.ne, fun hm => hlt.asymm (ho.2 _ hm).1⟩
    · intro x
      obtain ⟨a, rfl⟩ := (relabel l).surjective x
      exact ((relabel l).degree_eq a).trans (regular l a)

/-! ### Adding a reference literal -/

-- The fourth literal of each row is the same positive variable 0. Complementing all
-- variables preserves the two checks, so the reference can always be read as false.
private def pad (φ : CNF) : CNF := [(0, true), (0, false), (0, true)] :: φ

private def entry (c : CNFClause) (j : Fin 4) : ℕ × Bool :=
  if j.val = 3 then (0, true) else
    let l := c.getD j.val (0, false)
    (l.1 + 1, l.2)

private def labels (φ : CNF) : Label φ.length := fun p => entry (φ.get p.1) p.2

private lemma entry_mem {c : CNFClause} (hc : c.length = 3) {t : ℕ × Bool} (ht : t ∈ c) :
    ∃ j, entry c j = (t.1 + 1, t.2) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  exact ⟨⟨j, by omega⟩, by simp [entry, show j ≠ 3 by omega, List.getD_eq_getElem?_getD, hj]⟩

private lemma padded_correct (i : MonotoneThreeSatInstance) (hw : MonotoneThreeSat.WellFormed i) :
    Consistent (labels (pad i.2)) ↔ MonotoneThreeSatFeasible i := by
  constructor
  · rintro ⟨v, hv⟩
    let f (n : ℕ) := flip (v (n + 1)) (!v 0)
    refine ⟨List.ofFn (fun j : Fin i.1 => f j.val), by simp, ?_⟩
    intro c hc
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (show c ∈ pad i.2 from .tail _ hc)
    obtain ⟨j, hj⟩ := hv k (!v 0)
    change v (entry ((pad i.2).get k) j).1 = flip (entry ((pad i.2).get k) j).2 (!v 0) at hj
    rw [hk] at hj
    have h3 := (hw _ hc).1
    by_cases eq : j.val = 3
    · simp [entry, eq, flip] at hj
    have hlt : j.val < c.length := by omega
    simp [entry, eq, List.getD_eq_getElem?_getD, hlt] at hj
    have hmem := List.getElem_mem (l := c) hlt
    have hb := (hw _ hc).2.1 _ hmem
    refine ⟨_, hmem, ?_⟩
    simp [List.getD_eq_getElem?_getD, hb, f, hj, flip]
  · rintro ⟨a, -, ha⟩
    let v (n : ℕ) := if n = 0 then false else a.getD (n - 1) false
    refine ⟨v, fun k b => ?_⟩
    cases b
    · exact ⟨3, rfl⟩
    let c := (pad i.2).get k
    have hc : c ∈ pad i.2 := List.get_mem _ _
    have hsat : ∃ t ∈ c, v (t.1 + 1) = t.2 := by
      rcases List.mem_cons.mp hc with he | h
      · rw [he]
        cases ht : v (0 + 1) with
        | false => exact ⟨(0, false), by simp, ht⟩
        | true => exact ⟨(0, true), by simp, ht⟩
      · obtain ⟨t, ht, he⟩ := ha c h
        exact ⟨t, ht, by simpa [v] using he⟩
    have h3 : c.length = 3 := by
      rcases List.mem_cons.mp hc with he | h
      · rw [he]; rfl
      · exact (hw _ h).1
    obtain ⟨t, ht, he⟩ := hsat
    obtain ⟨j, hj⟩ := entry_mem h3 ht
    refine ⟨j, ?_⟩
    change v (entry c j).1 = flip (entry c j).2 true
    simp [hj, he, flip]

/-! ### Polynomial time on the actual encoding -/

open Computability FrameLoop StreamScan

section Compilation

variable {I A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private lemma rawGet (d : B) : PolyRaw (fun p : List B × ℕ => p.1.getD p.2 d) := by
  refine ⟨fun s => if frameLt (afterFrame s) (firstFrame s) then
    frameAt (afterFrame s) (firstFrame s) else bitEncode d,
    polyIte (polyFrameLt polyAfterFrame polyFirstFrame) (polyFrameAt polyAfterFrame polyFirstFrame)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst _), ?_⟩
  rintro ⟨l, j⟩
  have hb : undelimitBlocks (bitEncode l) = some (l.map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  simp only [PolyRaw.encode_pair, firstFrame_delimit, afterFrame_delimit, PolyRaw.encode_nat,
    frameLt, frameAt, hb, decode_encodeNat, List.length_map]
  by_cases hj : j < l.length <;> simp [hj]

private lemma rawFilter {xs : A → List B} {p : A → B → Bool} (hx : PolyRaw xs)
    (hp : PolyRaw (fun z : A × B => p z.1 z.2)) :
    PolyRaw (fun a => (xs a).filter (p a)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hx
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  induction xs a with
  | nil => rfl
  | cons b bs ih => cases he : p a b <;> simp [he, ih]

-- The input to a row operation consists of the formula and indices known to be in range.
-- Keep the bounds in the indexing type I, not as extra bits or promises on the language.
private def Computes (src : I → A) (out : I → B) : Prop :=
  ∃ f : A → B, PolyRaw f ∧ ∀ i, f (src i) = out i

namespace Computes

variable {src : I → A} {u : I → B} {v : I → C}

private lemma const (b : B) : Computes src (fun _ => b) := ⟨_, PolyRaw.const b, fun _ => rfl⟩

private lemma comp (hu : Computes src u) {f : B → C} (hf : PolyRaw f) :
    Computes src (fun i => f (u i)) := by
  obtain ⟨g, hg, he⟩ := hu
  exact ⟨_, hg.comp hf, fun i => congrArg f (he i)⟩

private lemma pair (hu : Computes src u) (hv : Computes src v) :
    Computes src (fun i => (u i, v i)) := by
  obtain ⟨f, hf, he⟩ := hu
  obtain ⟨g, hg, hq⟩ := hv
  exact ⟨_, hf.pair hg, fun i => Prod.ext (he i) (hq i)⟩

private lemma congr (hu : Computes src u) {w : I → B} (h : ∀ i, u i = w i) : Computes src w :=
  funext h ▸ hu

private lemma branch {p : I → Bool} {w : I → B} (hp : Computes src p)
    (hu : Computes src u) (hw : Computes src w) :
    Computes src (fun i => if p i then u i else w i) := by
  obtain ⟨f, hf, he⟩ := hp
  obtain ⟨g, hg, hg'⟩ := hu
  obtain ⟨k, hk, hk'⟩ := hw
  exact ⟨_, PolyRaw.ite hf hg hk, fun i => by rw [he, hg', hk']⟩

private lemma cons {xs : I → List B} (hu : Computes src u) (hx : Computes src xs) :
    Computes src (fun i => u i :: xs i) := by
  obtain ⟨f, hf, he⟩ := hu
  obtain ⟨g, hg, hq⟩ := hx
  exact ⟨_, hf.cons hg, fun i => by rw [he, hq]⟩

private lemma mapFixed {T : Type} (xs : List T) (f : I → T → B)
    (h : ∀ t, Computes src (fun i => f i t)) : Computes src (fun i => xs.map (f i)) := by
  induction xs with
  | nil => exact const []
  | cons x xs ih => exact (h x).cons ih

private lemma flatFixed {T : Type} (xs : List T) (f : I → T → List B)
    (h : ∀ t, Computes src (fun i => f i t)) : Computes src (fun i => xs.flatMap (f i)) := by
  induction xs with
  | nil => exact const []
  | cons x xs ih => exact ((h x).pair ih).comp (PolyRaw.append PolyRaw.fst PolyRaw.snd)

private lemma lift {T : I → Type} (enc : ∀ i, T i → C) (hu : Computes src u) :
    Computes (fun z : Σ i, T i => (src z.1, enc z.1 z.2)) (fun z => u z.1) := by
  obtain ⟨f, hf, he⟩ := hu
  exact ⟨_, PolyRaw.fst.comp hf, fun z => he z.1⟩

private lemma collect {T : I → Type} (xs : ∀ i, List (T i)) (enc : ∀ i, T i → B)
    (p : ∀ i, T i → Prop) [∀ i, DecidablePred (p i)]
    (hx : Computes src (fun i => (xs i).map (enc i)))
    (hp : Computes (fun z : Σ i, T i => (src z.1, enc z.1 z.2))
      (fun z => decide (p z.1 z.2))) :
    Computes src (fun i => ((xs i).filter fun t => decide (p i t)).map (enc i)) := by
  obtain ⟨f, hf, he⟩ := hx
  obtain ⟨g, hg, hq⟩ := hp
  refine ⟨_, rawFilter (p := fun a b => g (a, b)) hf hg, fun i => ?_⟩
  rw [he, List.filter_map]
  have eq : (fun b => g (src i, b)) ∘ enc i = fun t => decide (p i t) :=
    funext fun t => hq ⟨i, t⟩
  rw [eq]

private lemma add {x y : I → ℕ} (hx : Computes src x) (hy : Computes src y) :
    Computes src (fun i => x i + y i) :=
  (hx.pair hy).comp (PolyRaw.natAdd PolyRaw.fst PolyRaw.snd)

private lemma mul {x y : I → ℕ} (hx : Computes src x) (hy : Computes src y) :
    Computes src (fun i => x i * y i) :=
  (hx.pair hy).comp (PolyRaw.natMul PolyRaw.fst PolyRaw.snd)

end Computes

private def coord (p : Pos m) := (p.1.val, p.2.val)

private def positions (m : ℕ) : List (Pos m) := List.finRange m ×ˢ List.finRange 4

private lemma all_positions (p : Pos m) : p ∈ positions m := by cases p; simp [positions]

private lemma rawPositions : PolyRaw (fun φ : CNF => (positions φ.length).map coord) := by
  refine (PolyRaw.listFlatMap (h := fun φ : CNF => List.range φ.length)
    (f := fun _ i => (List.range 4).map fun j => (i, j)) PolyRaw.rangeLength
    (PolyRaw.listMap (h := fun _ : CNF × ℕ => List.range 4) (f := fun z j => (z.2, j))
      (PolyRaw.const _) (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd))).congr ?_
  intro φ
  rw [← List.map_coe_finRange_eq_range, ← List.map_coe_finRange_eq_range]
  change _ = ((List.finRange φ.length).flatMap fun i =>
    (List.finRange 4).map (Prod.mk i)).map coord
  simp only [List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

variable {src : I → A} {φ : I → CNF} {p q : ∀ i, Pos (φ i).length}

private lemma calcLabel (hf : Computes src φ) (hp : Computes src (fun i => coord (p i))) :
    Computes src (fun i => labels (φ i) (p i)) := by
  have hc := (hf.pair (hp.comp PolyRaw.fst)).comp (rawGet [])
  have hj := hp.comp PolyRaw.snd
  have ht := (hc.pair hj).comp (rawGet (0, false))
  have hz := (hj.pair (.const 3)).comp PolyRaw.natEq
  refine (hz.branch (.const (0, true)) (((ht.comp PolyRaw.fst).comp PolyRaw.succ).pair
    (ht.comp PolyRaw.snd))).congr ?_
  intro i
  by_cases he : (p i).2.val = 3 <;> simp [labels, entry, coord, he]

private def keys (r : Bool) (φ : CNF) (p : Pos φ.length) :=
  if r then (labels φ p).1 else 0

private lemma calcKey (r : Bool) (hf : Computes src φ) (hp : Computes src (fun i => coord (p i))) :
    Computes src (fun i => keys r (φ i) (p i)) := by
  cases r
  · exact .const 0
  · exact (calcLabel hf hp).comp PolyRaw.fst

private lemma calcScore (hf : Computes src φ) (hp : Computes src (fun i => coord (p i)))
    (hq : Computes src (fun i => coord (q i))) : Computes src (fun i => score (p i) (q i)) := by
  have x := (hp.comp PolyRaw.snd).add ((Computes.const 4).mul (hp.comp PolyRaw.fst))
  have y := (hq.comp PolyRaw.snd).add ((Computes.const 4).mul (hq.comp PolyRaw.fst))
  exact (((x.pair y).comp PolyRaw.natLt).branch y
    (((Computes.const 4).mul (hf.comp PolyRaw.length)).add y)).congr fun i => by
      by_cases he : idx (p i) < idx (q i) <;> unfold idx at he <;> simp [coord, idx, score, he]

open Classical in
private lemma calcNext (r : Bool) (hf : Computes src φ) (hp : Computes src (fun i => coord (p i)))
    (hq : Computes src (fun i => coord (q i))) :
    Computes src (fun i => decide (Next (keys r (φ i)) (p i) (q i))) := by
  let key := fun i => keys r (φ i)
  let bad := fun i (x : Pos (φ i).length) =>
    key i x = key i (p i) ∧ score (p i) x < score (p i) (q i)
  have hx := hf.comp rawPositions
  have cnt : Computes src fun i =>
      ((positions (φ i).length).filter fun x => decide (bad i x)).map coord := by
    refine Computes.collect (fun i => positions (φ i).length) (fun _ => coord) bad hx ?_
    let T := fun i => Pos (φ i).length
    let enc := fun i (x : T i) => coord x
    have ht : Computes (fun z : Σ i, T i => (src z.1, coord z.2)) (fun z => coord z.2) :=
      ⟨_, PolyRaw.snd, fun _ => rfl⟩
    have hf' := hf.lift enc
    have hp' := hp.lift enc
    have eq := ((calcKey r hf' ht).pair (calcKey r hf' hp')).comp PolyRaw.natEq
    have lt := ((calcScore hf' hp' ht).pair ((calcScore hf hp hq).lift enc)).comp PolyRaw.natLt
    exact ((eq.pair lt).comp (PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd)).congr
      fun z => by simp [bad, key]
  have same := ((calcKey r hf hq).pair (calcKey r hf hp)).comp PolyRaw.natEq
  have empty := ((cnt.comp PolyRaw.length).pair (.const 0)).comp PolyRaw.natEq
  refine ((same.pair empty).comp (PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd)).congr ?_
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [Next, bad, key, List.filter_eq_nil_iff, all_positions]

-- Search the occurrence list, never the binary range of variable names. The direction flag
-- chooses a successor or a predecessor. The ring uses the constant labelling.
private def move (r rev : Bool) (φ : CNF) : Equiv.Perm (Pos φ.length) :=
  if rev then (cycle (keys r φ)).symm else cycle (keys r φ)

private lemma calcMove (r rev : Bool) (hf : Computes src φ)
    (hp : Computes src (fun i => coord (p i))) :
    Computes src (fun i => coord (move r rev (φ i) (p i))) := by
  let target := fun i => move r rev (φ i) (p i)
  have selected : Computes src (fun i =>
      ((positions (φ i).length).filter fun x => decide (x = target i)).map coord) := by
    refine Computes.collect (fun i => positions (φ i).length) (fun _ => coord)
      (fun i x => x = target i) (hf.comp rawPositions) ?_
    let T := fun i => Pos (φ i).length
    let enc := fun i (x : T i) => coord x
    have ht : Computes (fun z : Σ i, T i => (src z.1, coord z.2)) (fun z => coord z.2) :=
      ⟨_, PolyRaw.snd, fun _ => rfl⟩
    cases rev
    · refine (calcNext r (hf.lift enc) (hp.lift enc) ht).congr ?_
      intro z
      apply decide_eq_decide.mpr
      change Next _ _ _ ↔ z.2 = cycle (keys r (φ z.1)) (p z.1)
      exact ⟨fun h => next_unique h (next_cycle _ _), fun e => e.symm ▸ next_cycle _ _⟩
    · refine (calcNext r (hf.lift enc) ht (hp.lift enc)).congr ?_
      intro z
      apply decide_eq_decide.mpr
      change Next _ _ _ ↔ z.2 = (cycle (keys r (φ z.1))).symm (p z.1)
      rw [Equiv.eq_symm_apply]
      exact ⟨fun h => next_unique (next_cycle _ _) h, fun e => e ▸ next_cycle _ _⟩
  refine ((selected.pair (.const 0)).comp (rawGet (0, 0))).congr ?_
  intro i
  let xs := (positions (φ i).length).filter fun x => decide (x = target i)
  have hm : target i ∈ xs := by simp [xs, all_positions]
  have he : ∀ x ∈ xs, x = target i := fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  have first {T : Type} (x : T) (ys : List T) (g : T → ℕ × ℕ) (hx : x ∈ ys)
      (hy : ∀ y ∈ ys, y = x) : (ys.map g).getD 0 (0, 0) = g x := by
    cases ys with
    | nil => simp at hx
    | cons y ys => rw [hy y (.head _)]; rfl
  exact first (target i) xs coord hm he

private lemma atPosition (tag : Fin 4 → Tag) (hp : Computes src (fun i => coord (p i))) :
    Computes src (fun i => code ((p i).1, tag (p i).2)) := by
  let table := List.ofFn fun j => (tagNum (tag j)).val
  have t := ((Computes.const table).pair (hp.comp PolyRaw.snd)).comp (rawGet 0)
  refine (t.add ((Computes.const 102).mul (hp.comp PolyRaw.fst))).congr fun i => ?_
  change table.getD (p i).2.val 0 + _ = (tagNum (tag (p i).2)).val + _
  rw [List.getD_eq_getElem table _ (by simp [table])]
  simp only [table, List.getElem_ofFn, Fin.eta, coord]
  rfl

private lemma calcNeighbors {z : ∀ i, Fin (φ i).length} (hf : Computes src φ)
    (hz : Computes src (fun i => (z i).val)) (t : Tag) :
    Computes src (fun i => (neighbors (labels (φ i)) (z i, t)).map code) := by
  have fixed (u : Tag) : Computes src (fun i => code (z i, u)) :=
    (Computes.const (tagNum u).val).add ((Computes.const 102).mul hz)
  have point (j : Fin 4) : Computes src (fun i => coord (z i, j)) := hz.pair (.const j.val)
  have bit (j : Fin 4) (b : Bool) (tag : Bool → Tag) : Computes src
      (fun i => code (z i, tag (flip (labels (φ i) (z i, j)).2 b))) := by
    have hs := (calcLabel (p := fun i => (z i, j)) hf (point j)).comp PolyRaw.snd
    exact (hs.branch (fixed (tag (flip true b))) (fixed (tag (flip false b)))).congr
      fun i => by cases (labels (φ i) (z i, j)).2 <;> rfl
  have mv (j : Fin 4) (r rev : Bool) (tag : Fin 4 → Tag) := atPosition
    (p := fun i => move r rev (φ i) (z i, j)) tag
    (calcMove (p := fun i => (z i, j)) r rev hf (point j))
  rcases t with ⟨j, k, a | b⟩ | j | b
  · simp only [neighbors, List.map_map]
    exact Computes.mapFixed (inside a) (fun i c => code (node (z i, j) k c))
      (fun c => fixed (.inl (j, k, c)))
  · cases k with
    | none =>
      have check := bit j b (fun d => .inr (.inr d))
      have test : Computes src fun i => code (link (if b then (forward (labels (φ i))).symm
          (z i, j) else (z i, j))) := by
        cases b
        · exact fixed (.inr (.inl j))
        · exact mv j true true (fun a => .inr (.inl a))
      exact (fixed (.inl (j, none, .inl 0))).cons
        ((fixed (.inl (j, some b, .inr true))).cons (test.cons (check.cons (.const []))))
    | some c =>
      cases b
      · simp only [neighbors, List.map_cons, List.map_map]
        exact (fixed (.inl (j, some c, .inl 0))).cons (Computes.mapFixed _
          (fun i a => code (port (z i, a) (some c) false))
          (fun a => fixed (.inl (a, some c, .inr false))))
      · have tail (d : Bool) := (fixed (.inl (j, some d, .inl 0))).cons
          ((fixed (.inl (j, none, .inr d))).cons ((fixed (.inl (j, some (!d), .inr true))).cons
            ((mv j false (!d) (fun a => .inl (a, some (!d), .inr true))).cons (.const []))))
        cases c
        · exact tail false
        · exact tail true
  · exact (fixed (.inl (j, none, .inr false))).cons
      ((mv j true false (fun a => .inl (a, none, .inr true))).cons
        ((fixed (.inr (.inl (j + 1)))).cons ((fixed (.inr (.inl (j - 1)))).cons (.const []))))
  · simp only [neighbors, List.map_map]
    exact Computes.mapFixed (List.finRange 4) (fun i j => code
      (port (z i, j) none (flip (labels (φ i) (z i, j)).2 b)))
        (fun j => bit j b (fun d => .inl (j, none, .inr d)))

private lemma rawEdges : PolyRaw (fun φ : CNF => edges (labels φ)) := by
  let X := Σ φ : CNF, Fin φ.length
  let inp := fun x : X => (x.1, x.2.val)
  have hf : Computes inp (fun x => x.1) := ⟨_, PolyRaw.fst, fun _ => rfl⟩
  have hz : Computes inp (fun x => x.2.val) := ⟨_, PolyRaw.snd, fun _ => rfl⟩
  have hr (t : Tag) : Computes inp (fun x => row (labels x.1) (x.2, t)) := by
    have u : Computes inp (fun x => code (x.2, t)) :=
      (Computes.const (tagNum t).val).add ((Computes.const 102).mul hz)
    obtain ⟨f, h, he⟩ := u.pair (calcNeighbors (z := fun x => x.2) hf hz t)
    have hm : PolyRaw (fun p : ℕ × List ℕ => p.2.map fun a => (p.1, a)) :=
      PolyRaw.listMap (h := fun p : ℕ × List ℕ => p.2) (f := fun p a => (p.1, a)) PolyRaw.snd
        (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.fst) PolyRaw.snd)
    exact ⟨_, h.comp hm, fun x => by dsimp only; rw [he]; rfl⟩
  obtain ⟨f, h, he⟩ := Computes.flatFixed (Finset.univ : Finset Tag).toList
    (fun x : X => fun t => row (labels x.1) (x.2, t)) hr
  have hall := PolyRaw.listFlatMap (h := fun φ : CNF => List.range φ.length)
    (f := fun φ j => f (φ, j)) PolyRaw.rangeLength h
  refine (rawFilter (p := fun _ (e : ℕ × ℕ) => decide (e.1 < e.2)) hall
    (PolyRaw.snd.comp PolyRaw.natLt)).congr fun φ => ?_
  unfold edges
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  change _ = ((List.finRange φ.length).flatMap fun i =>
    (Finset.univ : Finset Tag).toList.map (Prod.mk i)).flatMap _
  rw [List.flatMap_assoc]
  exact List.flatMap_congr fun i _ => by rw [List.flatMap_map]; exact he ⟨φ, i⟩

private lemma rawAll {xs : A → List B} {p : A → B → Bool} (hx : PolyRaw xs)
    (hp : PolyRaw (fun z : A × B => p z.1 z.2)) :
    PolyRaw (fun a => (xs a).all (p a)) := by
  have hn := rawFilter (p := fun a b => !p a b) hx (PolyRaw.boolOp (fun x _ => !x) hp hp)
  refine ((PolyRaw.pair (hn.comp PolyRaw.length) (PolyRaw.const 0)).comp PolyRaw.natEq).congr
    fun a => Bool.eq_iff_iff.mpr ?_
  simp [List.filter_eq_nil_iff]

end Compilation

private def valid (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun c => decide (c.length = 3) && c.all (fun l => decide (l.1 < i.1)) &&
    (c.all Prod.snd || c.all fun l => !l.2)

private lemma valid_iff (i : MonotoneThreeSatInstance) :
    valid i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [valid, MonotoneThreeSat.WellFormed, and_assoc]

private lemma rawValid : PolyRaw valid := by
  let T := MonotoneThreeSatInstance × CNFClause
  have hc : PolyRaw (fun z : T => z.2) := PolyRaw.snd
  have hl := (PolyRaw.pair (hc.comp PolyRaw.length) (PolyRaw.const 3)).comp PolyRaw.natEq
  have hb := rawAll (p := fun z l => decide (l.1 < z.1.1)) hc
    ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt)
  have hs : PolyRaw (fun z : T × (ℕ × Bool) => z.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have ht := rawAll (p := fun _ l => l.2) hc hs
  have hf := rawAll (p := fun _ l => !l.2) hc (PolyRaw.boolOp (fun x _ => !x) hs hs)
  exact rawAll (xs := fun i : MonotoneThreeSatInstance => i.2)
    (p := fun i c => decide (c.length = 3) && c.all (fun l => decide (l.1 < i.1)) &&
      (c.all Prod.snd || c.all fun l => !l.2)) PolyRaw.snd
    (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hl hb) (PolyRaw.boolOp (· || ·) ht hf))

private def reject : MaximumLeafSpanningTreeInstance := (0, [], 0)

private def reduce (i : MonotoneThreeSatInstance) : MaximumLeafSpanningTreeInstance :=
  if valid i then instanceOf (labels (pad i.2)) else reject

private lemma rawReduce : PolyRaw reduce := by
  have hp : PolyRaw (fun i : MonotoneThreeSatInstance => pad i.2) :=
    PolyRaw.cons (PolyRaw.const _) PolyRaw.snd
  have hm := hp.comp PolyRaw.length
  exact PolyRaw.ite rawValid
    (PolyRaw.pair (PolyRaw.natMul hm (PolyRaw.const 102))
      (PolyRaw.pair (hp.comp rawEdges) (PolyRaw.natMul hm (PolyRaw.const 66))))
    (PolyRaw.const reject)

private lemma reduce_correct (i : MonotoneThreeSatInstance) :
    MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i ↔
      WellFormed (reduce i) ∧ MaximumLeafSpanningTreeFeasible (reduce i) := by
  by_cases hw : valid i = true
  · rw [reduce, ite_eq_left hw, instance_correct _ (by simp [pad]), padded_correct i
      ((valid_iff i).mp hw)]
    exact and_iff_right ((valid_iff i).mp hw)
  · simp [reduce, hw, ← valid_iff, reject, WellFormed, MaximumLeafSpanningTree.WellFormed]

/-- **SAT reduces to MAXIMUM LEAF SPANNING TREE on 4-regular graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND2]; Reich (2016). -/
public theorem satDec_polyManyOneRed_maximumLeafSpanningTreeFourRegular :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumLeafSpanningTreeFourRegularDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim reject reduce),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
          (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))) rawReduce reject).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp [monotoneThreeSatDec, maximumLeafSpanningTreeFourRegularDec, hx, bitDecode_bitEncode,
      reject, WellFormed, MaximumLeafSpanningTree.WellFormed]
  | some i =>
    simp only [monotoneThreeSatDec, maximumLeafSpanningTreeFourRegularDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_correct i)

end

end MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTreeFourRegular
