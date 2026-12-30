/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuitDefs
import CSLibExt.Complexity.NPComplete.ExactHittingSetSatDecPolyManyOneRedExactHittingSet
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# A two-rail construction for directed Hamiltonian circuits

First reduce SAT to exact hitting set. A rectangular array has one column for each element
and one row for each set. A column carries a bit indicating membership in the hitting set.
Each row accumulates a count, starting at zero and ending at one, with overflow forbidden.
Alternating the direction of consecutive rows lets the vertical connections occupy two
noncrossing pages. `Tile.groups` gives the exact-one constraints inside each cell.

The middle path at each station can be traversed in either direction. This chooses which of
its two rails visits the clause contacts. Outside the rails, consecutive contacts of each
clause are joined in reverse cyclic order. A single visit splices the clause into the tour.
No visit leaves a separate circuit; two visits cut off part of a rail (`Book.avoid_pair`).
`Board.graph_count` relates these tours to the row counts. The drawing is only a witness of
planarity: the reduction emits a vertex count and a list of arcs, not coordinates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit

open HamiltonianCycleDirected (DAdj HamiltonianCycleDirectedFeasible)

/-! ### Tours on labelled vertices -/

section Labels

variable {α : Type} [DecidableEq α]

private def Tour (v : List α) (e : List (α × α)) : Prop :=
  ∃ f : α → α, (∀ x ∈ v, f x ∈ v ∧ (x, f x) ∈ e) ∧
    (∀ x ∈ v, ∀ y ∈ v, f x = f y → x = y) ∧
    ∀ c : α → Prop, (∀ x ∈ v, c x ↔ c (f x)) → ∀ x ∈ v, ∀ y ∈ v, c x ↔ c y

private def number (v : List α) (e : List (α × α)) :
    PlanarDegreeTwoDirectedHamiltonianCircuitInstance :=
  (v.length, (e.map fun a => (v.idxOf a.1, v.idxOf a.2)).dedup)

private theorem arc_number {v : List α} {e : List (α × α)} {x y : α}
    (hx : x ∈ v) (hy : y ∈ v) :
    (v.idxOf x, v.idxOf y) ∈ (number v e).2 ↔ (x, y) ∈ e := by
  simp only [number, List.mem_dedup, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, he, ha, hb⟩
    rwa [(List.idxOf_inj hx).mp ha.symm, (List.idxOf_inj hy).mp hb.symm]
  · exact fun h => ⟨x, y, h, rfl, rfl⟩

private theorem get_idx {v : List α} (hv : v.Nodup) (i : ℕ) (hi : i < v.length) :
    v.idxOf v[i] = i := by
  have h := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  exact congrArg Fin.val (List.nodup_iff_injective_get.mp hv
    (a₁ := ⟨_, h⟩) (a₂ := ⟨i, hi⟩) (List.getElem_idxOf h))

private theorem tour_number {v : List α} {e : List (α × α)} (hv : v.Nodup) (hne : v ≠ []) :
    Tour v e ↔ HamiltonianCycleDirectedFeasible (number v e) := by
  classical
  let s := v.toFinset
  have hs : s.card = v.length := List.toFinset_card_of_nodup hv
  have hm (x : α) : x ∈ s ↔ x ∈ v := List.mem_toFinset
  constructor
  · rintro ⟨f, hf, hi, hc⟩
    have hmap : Set.MapsTo f (s : Set α) s := fun x hx => (hm _).2 (hf x ((hm _).1 hx)).1
    have hinj : Set.InjOn f (s : Set α) := fun x hx y hy => hi x ((hm _).1 hx) y ((hm _).1 hy)
    let p := Equiv.Perm.ofSubtype
      ((s.finite_toSet.injOn_iff_bijOn_of_mapsTo hmap).mp hinj |>.equiv)
    have hp (x) (hx : x ∈ v) : p x = f x := by
      have hx' : x ∈ (s : Set α) := (hm _).2 hx
      rw [show p = _ from rfl, Equiv.Perm.ofSubtype_apply_of_mem _ hx']
      rfl
    have hcy : p.IsCycleOn (s : Set α) := by
      constructor
      · apply (s.finite_toSet.injOn_iff_bijOn_of_mapsTo _).mp (p.injective.injOn)
        intro x hx
        rw [hp x ((hm _).1 hx)]
        exact hmap hx
      · intro x hx y hy
        exact (hc (p.SameCycle x) (fun z hz => by
          rw [← hp z hz, Equiv.Perm.sameCycle_apply_right]) x ((hm _).1 hx) y
          ((hm _).1 hy)).mp ⟨0, by simp⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    have ha' := (hm a).2 ha
    have hpv (j : ℕ) : (p ^ j) a ∈ v := by
      induction j with
      | zero => simpa using ha
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hp _ ih]
        exact (hf _ ih).1
    let l := List.ofFn fun j : Fin s.card => v.idxOf ((p ^ (j : ℕ)) a)
    have hg (j : ℕ) (hj : j < v.length) : l.getD j 0 = v.idxOf ((p ^ j) a) := by
      rw [List.getD_eq_getElem _ _ (by simpa [l, hs]), List.getElem_ofFn]
    refine ⟨l, List.nodup_ofFn.mpr ?_, by simp [l, number, hs], ?_, ?_⟩
    · intro i j hij
      exact Fin.ext (hcy.injOn_pow_apply ha' i.isLt j.isLt ((List.idxOf_inj (hpv i)).mp hij))
    · intro j hj
      change j < v.length at hj
      obtain ⟨k, hk, hk'⟩ := hcy.exists_pow_eq ha' ((hm _).2 (List.getElem_mem hj))
      exact List.mem_ofFn.mpr ⟨⟨k, hk⟩, by dsimp; rw [hk', get_idx hv]⟩
    · intro j hj
      change j < v.length at hj
      change DAdj _ (l.getD j 0) (l.getD ((j + 1) % v.length) 0)
      have hpow : (p ^ ((j + 1) % v.length)) a = f ((p ^ j) a) := by
        rw [← hp _ (hpv j), ← Equiv.Perm.mul_apply, ← pow_succ',
          hcy.pow_apply_eq_pow_apply ha', hs]
        exact Nat.mod_modEq _ _
      rw [hg j hj, hg _ (Nat.mod_lt _ (by omega)), hpow, DAdj, List.contains_iff_mem,
        arc_number (hpv j) (hf _ (hpv j)).1]
      exact (hf _ (hpv j)).2
  · rintro ⟨l, hl, hlen, hall, hadj⟩
    change l.length = v.length at hlen
    have heq : (List.range v.length).toFinset = l.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        exact List.mem_toFinset.mpr (hall i (List.mem_range.mp (List.mem_toFinset.mp hi)))
      · rw [List.toFinset_card_of_nodup hl, List.toFinset_card_of_nodup List.nodup_range,
          List.length_range, hlen]
    have hmem (i : ℕ) : i ∈ l ↔ i < v.length := by
      rw [← List.mem_toFinset, ← heq, List.mem_toFinset, List.mem_range]
    let p := l.formPerm
    let f (x : α) := v.getD (p (v.idxOf x)) x
    have hix (x) (hx : x ∈ v) := (hmem _).mpr (List.idxOf_lt_length_of_mem hx)
    have hf (x) (hx : x ∈ v) : f x ∈ v ∧ v.idxOf (f x) = p (v.idxOf x) := by
      have h := (hmem _).mp (List.formPerm_apply_mem_of_mem (hix x hx))
      dsimp [f, p]
      rw [List.getD_eq_getElem _ _ h]
      exact ⟨List.getElem_mem h, get_idx hv _ h⟩
    refine ⟨f, fun x hx => ⟨(hf x hx).1, ?_⟩, ?_, ?_⟩
    · rw [← arc_number hx (hf x hx).1, (hf x hx).2]
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hix x hx)
      rw [← he, show p = l.formPerm from rfl, List.formPerm_apply_getElem _ hl _ hj]
      have hh := hadj j (show j < v.length by omega)
      change DAdj _ (l.getD j 0) (l.getD ((j + 1) % v.length) 0) at hh
      rwa [← hlen, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _
        (Nat.mod_lt _ (by omega)), DAdj, List.contains_iff_mem] at hh
    · intro x hx y hy h
      apply (List.idxOf_inj hx).mp
      apply p.injective
      rw [← (hf x hx).2, ← (hf y hy).2, h]
    · intro c hc x hx y hy
      have hcy : p.IsCycleOn (l.toFinset : Set ℕ) := by
        rw [List.coe_toFinset]; exact hl.isCycleOn_formPerm
      obtain ⟨k, _, hk⟩ := hcy.exists_pow_eq (List.mem_toFinset.mpr (hix x hx))
        (List.mem_toFinset.mpr (hix y hy))
      have hiter (n : ℕ) : ∃ z ∈ v, (c x ↔ c z) ∧ v.idxOf z = (p ^ n) (v.idxOf x) := by
        induction n with
        | zero => exact ⟨x, hx, Iff.rfl, by simp⟩
        | succ n ih =>
          obtain ⟨z, hz, hcz, he⟩ := ih
          exact ⟨f z, (hf z hz).1, hcz.trans (hc z hz), by
            rw [(hf z hz).2, he, pow_succ', Equiv.Perm.mul_apply]⟩
      obtain ⟨z, hz, hcz, he⟩ := hiter k
      rwa [← (List.idxOf_inj hz).mp (he.trans hk)]

private abbrev Point := ℝ × ℝ

private def Draws (v : List α) (e : List (α × α)) (p : α → Point) : Prop :=
  (∀ x ∈ v, ∀ y ∈ v, p x = p y → x = y) ∧
  ∀ a b, (a, b) ∈ e → ∀ c d, (c, d) ∈ e →
    ∀ z ∈ SimpleGraph.Segment (p a) (p b), z ∈ SimpleGraph.Segment (p c) (p d) →
      ({a, b} : Set α) = {c, d} ∨
      z ∈ ({p a, p b} : Set Point) ∩ {p c, p d}

private theorem seg_rev {p q z : Point} (h : z ∈ SimpleGraph.Segment p q) :
    z ∈ SimpleGraph.Segment q p := by
  obtain ⟨t, ht, hu, hx, hy⟩ := h
  exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

private theorem well_number {v : List α} {e : List (α × α)} (hv : v.Nodup) (hne : v ≠ [])
    (he : ∀ a b, (a, b) ∈ e → a ∈ v ∧ b ∈ v ∧ a ≠ b)
    (hin : ∀ b ∈ v, ∃ x y, ∀ a, (a, b) ∈ e → a = x ∨ a = y)
    (hout : ∀ a ∈ v, ∃ x y, ∀ b, (a, b) ∈ e → b = x ∨ b = y)
    {p : α → Point} (hd : Draws v e p) : WellFormed (number v e) := by
  let g := number v e
  have hdn : g.2.Nodup := List.nodup_dedup _
  have hg {i j : ℕ} (h : (i, j) ∈ g.2) :
      ∃ a ∈ v, ∃ b ∈ v, (a, b) ∈ e ∧ a ≠ b ∧ v.idxOf a = i ∧ v.idxOf b = j := by
    obtain ⟨⟨a,b⟩, hab, h'⟩ := List.mem_map.mp (List.mem_dedup.mp h)
    obtain ⟨ha,hb,hne'⟩ := he a b hab
    exact ⟨a, ha, b, hb, hab, hne', Prod.mk.inj h'⟩
  refine ⟨⟨List.length_pos_of_ne_nil hne, hdn, ?_⟩, ?_, ?_⟩
  · rintro ⟨i,j⟩ hij
    obtain ⟨a,ha,b,hb,_,hn,rfl,rfl⟩ := hg hij
    exact ⟨List.idxOf_lt_length_of_mem ha, List.idxOf_lt_length_of_mem hb,
      fun h => hn ((List.idxOf_inj ha).mp h)⟩
  · let u : Fin v.length → α := v.get
    have hu (i) : u i ∈ v := List.get_mem _ _
    have hi := List.nodup_iff_injective_get.mp hv
    have hf : Function.Injective (p ∘ u) := fun i j h => hi (hd.1 _ (hu i) _ (hu j) h)
    have hrel (i j : Fin v.length) : (i.val, j.val) ∈ g.2 ↔ (u i, u j) ∈ e := by
      rw [← arc_number (hu i) (hu j)]
      simp only [g, u, List.get_eq_getElem, get_idx hv]
    have hw (i j k l : Fin v.length) (h : (u i, u j) ∈ e) (h' : (u k, u l) ∈ e)
        (hne' : ({i,j} : Set (Fin v.length)) ≠ {k,l}) (z : Point)
        (hz : z ∈ SimpleGraph.Segment (p (u i)) (p (u j)))
        (hz' : z ∈ SimpleGraph.Segment (p (u k)) (p (u l))) :
        z ∈ ({p (u i), p (u j)} : Set Point) ∩ {p (u k), p (u l)} := by
      refine (hd.2 _ _ h _ _ h' z hz hz').resolve_left fun eq => hne' ?_
      ext m
      have hmem := Set.ext_iff.mp eq (u m)
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, u, hi.eq_iff] using hmem
    change (Cslib.Complexity.Karp.edgeGraph v.length g.2).IsPlanar
    refine Or.inr ⟨p ∘ u, hf, fun _ _ h => hf.ne h.ne, ?_⟩
    intro i j k l h h' hne' z hz
    simp only [Function.comp_apply]
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h h'
    obtain ⟨h₁, h₂⟩ := hz
    rcases h.2 with a | a <;> rcases h'.2 with b | b
    · exact hw i j k l ((hrel _ _).mp a) ((hrel _ _).mp b) hne' z h₁ h₂
    · rw [Set.pair_comm (p (u k)) (p (u l))]
      exact hw i j l k ((hrel _ _).mp a) ((hrel _ _).mp b)
        (by rwa [Set.pair_comm l k]) z h₁ (seg_rev h₂)
    · rw [Set.pair_comm (p (u i)) (p (u j))]
      exact hw j i k l ((hrel _ _).mp a) ((hrel _ _).mp b)
        (by rwa [Set.pair_comm j i]) z (seg_rev h₁) h₂
    · rw [Set.pair_comm (p (u i)) (p (u j)), Set.pair_comm (p (u k)) (p (u l))]
      exact hw j i l k ((hrel _ _).mp a) ((hrel _ _).mp b)
        (by rwa [Set.pair_comm j i, Set.pair_comm l k]) z (seg_rev h₁) (seg_rev h₂)
  · intro i hi
    change i < v.length at hi
    have hh {x : α} (h : v.idxOf x = i) : x = v[i] :=
      ((List.idxOf_inj (List.getElem_mem hi)).mp ((get_idx hv i hi).trans h.symm)).symm
    constructor
    · obtain ⟨x,y,hxy⟩ := hin _ (List.getElem_mem hi)
      suffices g.2.filter (fun a => a.2 = i) ⊆ [(v.idxOf x,i),(v.idxOf y,i)] from
        ((hdn.filter _).subperm this).length_le
      rintro ⟨a,b⟩ hab
      obtain ⟨hab,h⟩ := List.mem_filter.mp hab
      obtain ⟨u,_,w,_,hew,_,rfl,rfl⟩ := hg hab
      have hh' : v.idxOf w = i := of_decide_eq_true h
      rw [hh hh'] at hew
      rcases hxy u hew with rfl | rfl <;> simp [hh']
    · obtain ⟨x,y,hxy⟩ := hout _ (List.getElem_mem hi)
      suffices g.2.filter (fun a => a.1 = i) ⊆ [(i,v.idxOf x),(i,v.idxOf y)] from
        ((hdn.filter _).subperm this).length_le
      rintro ⟨a,b⟩ hab
      obtain ⟨hab,h⟩ := List.mem_filter.mp hab
      obtain ⟨u,_,w,_,hew,_,rfl,rfl⟩ := hg hab
      have hh' : v.idxOf u = i := of_decide_eq_true h
      rw [hh hh'] at hew
      rcases hxy w hew with rfl | rfl <;> simp [hh']

end Labels

/-! ### A book of contacts

Each side is numbered in traversal order. Station `i` on one side is opposite station
`n - 1 - i` on the other. An outgoing contact is joined over the page to the incoming
contact specified by `link`. The two ends of a contact are consecutive on the rail.
-/

private structure Book where
  n : ℕ
  width : Bool → ℕ → ℕ
  link : Bool → ℕ → ℕ → ℕ × ℕ

private abbrev Vtx := ℕ × Bool × ℕ × ℕ
private abbrev Arc := Vtx × Vtx
private abbrev cap (s : Bool) (i : ℕ) : Vtx := (0, s, i, 0)
private abbrev gate (s : Bool) (i : ℕ) : Vtx := (1, s, i, 0)
private abbrev center (i : ℕ) : Vtx := (2, false, i, 0)
private abbrev send (s : Bool) (i j : ℕ) : Vtx := (3, s, i, j)
private abbrev bend (s : Bool) (i j : ℕ) : Vtx := (4, s, i, j)
private abbrev recv (s : Bool) (i j : ℕ) : Vtx := (5, s, i, j)

namespace Book

variable (B : Book)

private def rev (i : ℕ) := B.n - 1 - i
private def pos (s : Bool) (i : ℕ) := if s then B.rev i else i
private def dest (s : Bool) (i j : ℕ) :=
  if j < B.width s i then send s i j else cap s (i + 1)
private def back (s : Bool) (i j : ℕ) :=
  recv s (B.link s i j).1 (B.link s i j).2

private def stations (s : Bool) (i : ℕ) : List Vtx :=
  [cap s i, gate s i] ++ (List.range (B.width s i)).flatMap fun j =>
    [send s i j, bend s i j, recv s i j]

private def vertices : List Vtx :=
  ([cap false B.n, cap true B.n] ++ (List.range B.n).flatMap fun i =>
    center i :: (B.stations false i ++ B.stations true i)).dedup

private def localArcs (s : Bool) (i : ℕ) : List Arc :=
  [(cap s i, gate s i), (cap s i, B.dest s i 0), (gate s i, center (B.pos s i)),
    (gate s i, cap (!s) (B.rev i + 1)), (center (B.pos s i), gate s i)] ++
  (List.range (B.width s i)).flatMap fun j =>
    [(send s i j, bend s i j), (bend s i j, B.back s i j), (recv s i j, send s i j),
      (recv s i j, B.dest s i (j + 1))]

private def arcs : List Arc :=
  [(cap false B.n, cap true 0), (cap true B.n, cap false 0)] ++
  (List.range B.n).flatMap fun i => B.localArcs false i ++ B.localArcs true i

private def Valid : Prop :=
  (∀ s i, i < B.n → ∀ j, j < B.width s i → (B.link s i j).1 < B.n ∧
    (B.link s i j).2 < B.width s (B.link s i j).1) ∧
  (∀ s i, i < B.n → ∀ j, j < B.width s i → ∀ k, k < B.n → ∀ l, l < B.width s k →
    B.link s i j = B.link s k l → i = k ∧ j = l)

private theorem rev_lt {i : ℕ} (hi : i < B.n) : B.rev i < B.n := by unfold rev; omega

private theorem rev_rev {i : ℕ} (hi : i < B.n) : B.rev (B.rev i) = i := by unfold rev; omega

private theorem pos_rev {i : ℕ} (s) (hi : i < B.n) : B.pos (!s) (B.rev i) = B.pos s i := by
  cases s <;> simp [pos, B.rev_rev hi]

private theorem pos_lt {i : ℕ} (s) (hi : i < B.n) : B.pos s i < B.n := by
  cases s <;> simp [pos, hi, B.rev_lt hi]

private theorem pos_pos {i : ℕ} (s) (hi : i < B.n) : B.pos s (B.pos s i) = i := by
  cases s <;> simp [pos, B.rev_rev hi]

private theorem mem_v {x : Vtx} : x ∈ B.vertices ↔
    (∃ s i, i ≤ B.n ∧ x = cap s i) ∨ (∃ s i, i < B.n ∧ x = gate s i) ∨
    (∃ i, i < B.n ∧ x = center i) ∨ (∃ s i j, i < B.n ∧ j < B.width s i ∧
      (x = send s i j ∨ x = bend s i j ∨ x = recv s i j)) := by
  have hst (s : Bool) (i : ℕ) : x ∈ B.stations s i ↔
      x = cap s i ∨ x = gate s i ∨ ∃ j, j < B.width s i ∧
      (x = send s i j ∨ x = bend s i j ∨ x = recv s i j) := by
    simp only [stations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, or_assoc]
  simp only [vertices, List.mem_dedup, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_flatMap, List.mem_range, hst]
  constructor
  · rintro ((rfl | rfl) | ⟨i, hi, h⟩)
    · exact .inl ⟨false, _, le_rfl, rfl⟩
    · exact .inl ⟨true, _, le_rfl, rfl⟩
    have hl (s) (hs : x = cap s i ∨ x = gate s i ∨ ∃ j, j < B.width s i ∧
        (x = send s i j ∨ x = bend s i j ∨ x = recv s i j)) :
        (∃ s k, k ≤ B.n ∧ x = cap s k) ∨ (∃ s k, k < B.n ∧ x = gate s k) ∨
        (∃ k, k < B.n ∧ x = center k) ∨ (∃ s k j, k < B.n ∧ j < B.width s k ∧
          (x = send s k j ∨ x = bend s k j ∨ x = recv s k j)) := by
      rcases hs with h' | h' | ⟨j,hj,h'⟩
      · exact .inl ⟨s, i, hi.le, h'⟩
      · exact .inr (.inl ⟨s, i, hi, h'⟩)
      · exact .inr (.inr (.inr ⟨s, i, j, hi, hj, h'⟩))
    exact h.elim (fun h' => .inr (.inr (.inl ⟨i, hi, h'⟩))) (fun ht =>
      ht.elim (hl false) (hl true))
  · rintro (⟨s,i,hi,rfl⟩ | ⟨s,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨s,i,j,hi,hj,h⟩)
    · rcases hi.eq_or_lt with rfl | h
      · cases s <;> exact .inl (by simp)
      · refine .inr ⟨i, h, .inr ?_⟩
        cases s <;> simp
    · refine .inr ⟨i, hi, .inr ?_⟩
      cases s <;> simp
    · exact .inr ⟨i,hi,.inl rfl⟩
    · refine .inr ⟨i,hi,.inr ?_⟩
      cases s
      · exact .inl (.inr (.inr ⟨j,hj,h⟩))
      · exact .inr (.inr (.inr ⟨j,hj,h⟩))

private theorem cap_mem (s) {i : ℕ} (hi : i ≤ B.n) : cap s i ∈ B.vertices :=
  B.mem_v.mpr (.inl ⟨s, i, hi, rfl⟩)

private theorem gate_mem (s) {i : ℕ} (hi : i < B.n) : gate s i ∈ B.vertices :=
  B.mem_v.mpr (.inr (.inl ⟨s, i, hi, rfl⟩))

private theorem center_mem {i : ℕ} (hi : i < B.n) : center i ∈ B.vertices :=
  B.mem_v.mpr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))

private theorem contact_mem {s i j} (hi : i < B.n) (hj : j < B.width s i) :
    send s i j ∈ B.vertices ∧ bend s i j ∈ B.vertices ∧ recv s i j ∈ B.vertices := by
  have h (x) (hx : x = send s i j ∨ x = bend s i j ∨ x = recv s i j) : x ∈ B.vertices :=
    B.mem_v.mpr (.inr (.inr (.inr ⟨s,i,j,hi,hj,hx⟩)))
  exact ⟨h _ (.inl rfl), h _ (.inr (.inl rfl)), h _ (.inr (.inr rfl))⟩

private theorem mem_e {x y : Vtx} : (x, y) ∈ B.arcs ↔
    (∃ s, x = cap s B.n ∧ y = cap (!s) 0) ∨
    ∃ s i, i < B.n ∧ ((x = cap s i ∧ (y = gate s i ∨ y = B.dest s i 0)) ∨
      (x = gate s i ∧ (y = center (B.pos s i) ∨ y = cap (!s) (B.rev i + 1))) ∨
      (x = center (B.pos s i) ∧ y = gate s i) ∨
      ∃ j, j < B.width s i ∧ ((x = send s i j ∧ y = bend s i j) ∨
        (x = bend s i j ∧ y = B.back s i j) ∨
        (x = recv s i j ∧ (y = send s i j ∨ y = B.dest s i (j + 1))))) := by
  have group (a b c d : Prop) : (a ∧ b ∨ a ∧ c ∨ d) ↔ (a ∧ (b ∨ c) ∨ d) := by
    rw [← or_assoc, and_or_left]
  have hpair (s : Bool) (i) : (x, y) ∈ B.localArcs s i ↔
      (x = cap s i ∧ (y = gate s i ∨ y = B.dest s i 0)) ∨
      (x = gate s i ∧ (y = center (B.pos s i) ∨ y = cap (!s) (B.rev i + 1))) ∨
      (x = center (B.pos s i) ∧ y = gate s i) ∨
      ∃ j, j < B.width s i ∧ ((x = send s i j ∧ y = bend s i j) ∨
        (x = bend s i j ∧ y = B.back s i j) ∨
        (x = recv s i j ∧ (y = send s i j ∨ y = B.dest s i (j + 1)))) := by
    simp only [localArcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range, Prod.mk.injEq, ← and_or_left, or_assoc, group]
  simp only [arcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, Prod.mk.injEq, hpair]
  constructor
  · rintro ((h | h) | ⟨i,hi,h | h⟩)
    · exact .inl ⟨false, h⟩
    · exact .inl ⟨true, h⟩
    · exact .inr ⟨false, i, hi, h⟩
    · exact .inr ⟨true, i, hi, h⟩
  · rintro (⟨s,h⟩ | ⟨s,i,hi,h⟩)
    · cases s
      · exact .inl (.inl h)
      · exact .inl (.inr h)
    · refine .inr ⟨i,hi,?_⟩
      cases s
      · exact .inl h
      · exact .inr h

/-! ### Cycle covers -/

private def on (a : ℕ → Bool) (s : Bool) (i : ℕ) : Prop := a (B.pos s i) = s

private instance instDecOn (a : ℕ → Bool) (s : Bool) (i : ℕ) : Decidable (B.on a s i) :=
  inferInstanceAs (Decidable (a (B.pos s i) = s))

private theorem on_rev (a : ℕ → Bool) (s : Bool) {i : ℕ} (hi : i < B.n) :
    B.on a (!s) (B.rev i) ↔ ¬ B.on a s i := by
  rw [on, B.pos_rev s hi, on]
  cases s <;> simp

private def step (a : ℕ → Bool) : Vtx → Vtx
  | (0,s,i,_) => if i = B.n then cap (!s) 0 else
      if B.on a s i then B.dest s i 0 else gate s i
  | (1,s,i,_) => if B.on a s i then cap (!s) (B.rev i + 1) else center (B.pos s i)
  | (2,_,i,_) => gate (a i) (B.pos (a i) i)
  | (3,s,i,j) => bend s i j
  | (4,s,i,j) => B.back s i j
  | (_,s,i,j) => if B.on a s i then B.dest s i (j+1) else send s i j

private theorem step_mem (a) {x} (hx : x ∈ B.vertices) : (x, B.step a x) ∈ B.arcs := by
  apply B.mem_e.mpr
  rcases B.mem_v.mp hx with ⟨s,i,hi,rfl⟩ | ⟨s,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ |
    ⟨s,i,j,hi,hj,rfl | rfl | rfl⟩
  · rcases hi.eq_or_lt with h | h
    · subst i; exact .inl ⟨s, rfl, by simp [cap, step]⟩
    · refine .inr ⟨s,i,h,.inl ⟨rfl,?_⟩⟩
      by_cases hs : B.on a s i <;> simp [step, cap, h.ne, hs]
  · refine .inr ⟨s,i,hi,.inr (.inl ⟨rfl,?_⟩)⟩
    by_cases hs : B.on a s i <;> simp [step, gate, hs]
  · exact .inr ⟨a i, B.pos (a i) i, B.pos_lt _ hi,
      .inr (.inr (.inl ⟨by rw [B.pos_pos _ hi], rfl⟩))⟩
  · exact .inr ⟨s,i,hi,.inr (.inr (.inr ⟨j,hj,.inl ⟨rfl,rfl⟩⟩))⟩
  · exact .inr ⟨s,i,hi,.inr (.inr (.inr ⟨j,hj,.inr (.inl ⟨rfl,rfl⟩)⟩))⟩
  · refine .inr ⟨s,i,hi,.inr (.inr (.inr ⟨j,hj,.inr (.inr ⟨rfl,?_⟩)⟩))⟩
    by_cases hs : B.on a s i <;> simp [step, recv, hs]

private theorem arc_ends (h : B.Valid) {x y} (he : (x, y) ∈ B.arcs) :
    x ∈ B.vertices ∧ y ∈ B.vertices ∧ x ≠ y := by
  have hd (s) {i} (hi : i < B.n) (j) : B.dest s i j ∈ B.vertices ∧
      cap s i ≠ B.dest s i j ∧ ∀ k, recv s i k ≠ B.dest s i j := by
    unfold dest
    split
    next hj => exact ⟨(B.contact_mem hi hj).1, by simp [cap,send], by simp [recv,send]⟩
    next => exact ⟨B.cap_mem s hi, by simp [cap], by simp [cap,recv]⟩
  rcases B.mem_e.mp he with ⟨s,rfl,rfl⟩ | ⟨s,i,hi,he⟩
  · exact ⟨B.cap_mem _ le_rfl, B.cap_mem _ (Nat.zero_le _), by cases s <;> simp [cap]⟩
  have ht := B.gate_mem s hi
  have hc := B.center_mem (B.pos_lt s hi)
  rcases he with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ | ⟨j,hj,he⟩
  · exact ⟨B.cap_mem _ hi.le, ht, by simp [cap,gate]⟩
  · exact ⟨B.cap_mem _ hi.le, (hd s hi 0).1, (hd s hi 0).2.1⟩
  · exact ⟨ht,hc,by simp [gate,center]⟩
  · exact ⟨ht,B.cap_mem _ (B.rev_lt hi),by simp [gate,cap]⟩
  · exact ⟨hc,ht,by simp [gate,center]⟩
  obtain ⟨ho,hb,hr⟩ := B.contact_mem hi hj
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩
  · exact ⟨ho,hb,by simp [send,bend]⟩
  · obtain ⟨h₁,h₂⟩ := h.1 s i hi j hj
    exact ⟨hb,(B.contact_mem h₁ h₂).2.2,by simp [bend,back,recv]⟩
  · exact ⟨hr,ho,by simp [recv,send]⟩
  · exact ⟨hr,(hd s hi (j+1)).1,(hd s hi (j+1)).2.2 j⟩

private def src (s : Bool) (i : ℕ) : ℕ → Vtx
  | 0 => cap s i
  | j+1 => recv s i j

private theorem src_mem {s i j} (hi : i < B.n) (hj : j ≤ B.width s i) :
    src s i j ∈ B.vertices := by
  cases j with
  | zero => exact B.cap_mem _ hi.le
  | succ j => exact (B.contact_mem hi hj).2.2

private theorem step_src {s i} {a : ℕ → Bool} (hi : i < B.n) (ha : B.on a s i) (j) :
    B.step a (src s i j) = B.dest s i j := by
  cases j <;> simp [src, step, cap, recv, hi.ne, ha]

private theorem step_bij (h : B.Valid) (a : ℕ → Bool) :
    Set.BijOn (B.step a) {x | x ∈ B.vertices} {x | x ∈ B.vertices} := by
  have hm : Set.MapsTo (B.step a) {x | x ∈ B.vertices} {x | x ∈ B.vertices} :=
    fun _ hx => (B.arc_ends h (B.step_mem a hx)).2.1
  apply (B.vertices.finite_toSet.surjOn_iff_bijOn_of_mapsTo hm).mp
  intro x hx
  rcases B.mem_v.mp hx with ⟨s,i,hi,rfl⟩ | ⟨s,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ |
    ⟨s,i,j,hi,hj,rfl | rfl | rfl⟩
  · cases i with
    | zero => exact ⟨cap (!s) B.n, B.cap_mem _ le_rfl, by simp [step,cap]⟩
    | succ i =>
      change i < B.n at hi
      by_cases hs : B.on a s i
      · exact ⟨src s i (B.width s i), B.src_mem hi le_rfl,
          by rw [B.step_src hi hs]; simp [dest]⟩
      · exact ⟨gate (!s) (B.rev i), B.gate_mem _ (B.rev_lt hi), by
          simp [gate,step, B.on_rev a s hi, hs, B.rev_rev hi]⟩
  · by_cases hs : B.on a s i
    · exact ⟨center (B.pos s i), B.center_mem (B.pos_lt _ hi), by
        simp [step, center, show a (B.pos s i) = s from hs, B.pos_pos _ hi]⟩
    · exact ⟨cap s i, B.cap_mem s hi.le, by simp [step,cap,hi.ne,hs]⟩
  · let s := !(a i)
    refine ⟨gate s (B.pos s i), B.gate_mem _ (B.pos_lt _ hi), ?_⟩
    have hn : ¬ B.on a s (B.pos s i) := by rw [on, B.pos_pos _ hi]; simp [s]
    simp [gate, step, hn, B.pos_pos _ hi]
  · by_cases hs : B.on a s i
    · exact ⟨src s i j, B.src_mem hi hj.le, by rw [B.step_src hi hs]; simp [dest,hj]⟩
    · exact ⟨recv s i j, (B.contact_mem hi hj).2.2, by simp [step,recv,hs]⟩
  · exact ⟨send s i j,(B.contact_mem hi hj).1,rfl⟩
  · let l := (List.range B.n).flatMap fun k =>
      (List.range (B.width s k)).map (Prod.mk k)
    have hl (p : ℕ × ℕ) : p ∈ l ↔ p.1 < B.n ∧ p.2 < B.width s p.1 := by
      obtain ⟨k,m⟩ := p
      simp [l]
    let g (p : ℕ × ℕ) := B.link s p.1 p.2
    have hm' : Set.MapsTo g {p | p ∈ l} {p | p ∈ l} := by
      intro p hp
      exact (hl _).mpr (h.1 _ _ ((hl _).mp hp).1 _ ((hl _).mp hp).2)
    have hinj : Set.InjOn g {p | p ∈ l} := by
      intro p hp q hq he
      obtain ⟨u,w⟩ := h.2 s _ ((hl _).mp hp).1 _ ((hl _).mp hp).2 _ ((hl _).mp hq).1 _
        ((hl _).mp hq).2 he
      exact Prod.ext u w
    obtain ⟨p,hp,he⟩ := ((l.finite_toSet.injOn_iff_bijOn_of_mapsTo hm').mp hinj).surjOn
      (show (i,j) ∈ {p | p ∈ l} from (hl _).mpr ⟨hi,hj⟩)
    exact ⟨bend s p.1 p.2, (B.contact_mem ((hl _).mp hp).1 ((hl _).mp hp).2).2.1,
      congrArg (fun q : ℕ × ℕ => recv s q.1 q.2) he⟩

private theorem two_steps {x y} (he : (x, y) ∈ B.arcs) :
    y = B.step (fun _ => false) x ∨ y = B.step (fun _ => true) x := by
  rcases B.mem_e.mp he with ⟨s,rfl,rfl⟩ | ⟨s,i,hi,he⟩
  · exact .inl (by simp [step,cap])
  rcases he with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ | ⟨j,hj,he⟩
  · cases s <;> simp [step,cap,hi.ne,on]
  · cases s <;> simp [step,cap,hi.ne,on]
  · cases s <;> simp [step,gate,on]
  · cases s <;> simp [step,gate,on]
  · cases s <;> simp [step,center,B.pos_pos _ hi]
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩
  · exact .inl rfl
  · exact .inl rfl
  · cases s <;> simp [step,recv,on]
  · cases s <;> simp [step,recv,on]

private theorem well_of_draws (h : B.Valid) {p : Vtx → Point} (hd : Draws B.vertices B.arcs p) :
    WellFormed (number B.vertices B.arcs) := by
  refine well_number (List.nodup_dedup _) (List.ne_nil_of_mem (B.cap_mem true le_rfl))
    (fun _ _ => B.arc_ends h) ?_ (fun x _ => ⟨_,_, fun _ => B.two_steps⟩) hd
  intro y hy
  have h₀ := B.step_bij h (fun _ => false)
  have h₁ := B.step_bij h (fun _ => true)
  obtain ⟨u,hu,heu⟩ := h₀.surjOn hy
  obtain ⟨v,hv,hev⟩ := h₁.surjOn hy
  refine ⟨u,v,?_⟩
  intro x hx
  have hm := (B.arc_ends h hx).1
  rcases B.two_steps hx with h' | h'
  · exact .inl (h₀.injOn hm hu (h'.symm.trans heu.symm))
  · exact .inr (h₁.injOn hm hv (h'.symm.trans hev.symm))

private def Connected (f : Vtx → Vtx) : Prop :=
  ∀ c : Vtx → Prop, (∀ x ∈ B.vertices, c x ↔ c (f x)) →
    ∀ x ∈ B.vertices, ∀ y ∈ B.vertices, c x ↔ c y

/-- The choices of a cycle cover along each rail cannot change partway through a station. -/
private theorem uniform {f : Vtx → Vtx}
    (hf : ∀ x ∈ B.vertices, f x ∈ B.vertices ∧ (x, f x) ∈ B.arcs)
    (hinj : ∀ x ∈ B.vertices, ∀ y ∈ B.vertices, f x = f y → x = y) :
    ∃ a, ∀ x ∈ B.vertices, f x = B.step a x := by
  have htwo x hx := B.two_steps (hf x hx).2
  let a (i : ℕ) := (f (center i)).2.1
  have hc (i) (hi : i < B.n) : f (center i) = gate (a i) (B.pos (a i) i) := by
    unfold a
    rcases htwo _ (B.center_mem hi) with h | h <;> rw [h] <;> rfl
  have hcap (s : Bool) (i) (hi : i < B.n) :
      f (cap s i) = gate s i ∨ f (cap s i) = B.dest s i 0 := by
    have h := htwo _ (B.cap_mem s hi.le)
    cases s <;> simp only [cap, step, hi.ne, on, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at h <;> first | exact h.symm | exact h
  have hgate (s : Bool) (i) (hi : i < B.n) :
      f (gate s i) = center (B.pos s i) ∨ f (gate s i) = cap (!s) (B.rev i + 1) := by
    have h := htwo _ (B.gate_mem s hi)
    cases s <;> simp only [gate, step, on, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at h <;> first | exact h.symm | exact h
  have hrecv (s : Bool) (i j) (hi : i < B.n) (hj : j < B.width s i) :
      f (recv s i j) = send s i j ∨ f (recv s i j) = B.dest s i (j + 1) := by
    have h := htwo _ (B.contact_mem hi hj).2.2
    cases s <;> simp only [recv, step, on, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at h <;> first | exact h.symm | exact h
  have hnext (s : Bool) (i j) (hi : i < B.n) (hj : j < B.width s i)
      (he : f (src s i j) = B.dest s i j) :
      f (src s i (j+1)) = B.dest s i (j+1) := by
    refine (hrecv s i j hi hj).resolve_left fun hu => ?_
    simp only [dest, hj, ↓reduceIte] at he
    have hh := hinj _ (B.src_mem hi hj.le) _ (B.contact_mem hi hj).2.2 (he.trans hu.symm)
    cases j <;> simp [src, recv, cap] at hh
  have run (s : Bool) (i j k) (hi : i < B.n) (hjk : j ≤ k) (hk : k ≤ B.width s i)
      (he : f (src s i j) = B.dest s i j) : f (src s i k) = B.dest s i k := by
    induction k, hjk using Nat.le_induction with
    | base => exact he
    | succ l _ ih => exact hnext s i l hi hk (ih (Nat.le_of_succ_le hk))
  have thru (s : Bool) (i) (hi : i < B.n) (hs : B.on a s i) (j) (hj : j ≤ B.width s i) :
      f (src s i j) = B.dest s i j := by
    refine run s i 0 j hi (Nat.zero_le _) hj ((hcap s i hi).resolve_left fun he => ?_)
    have h' := hc _ (B.pos_lt s hi)
    rw [show a (B.pos s i) = s from hs, B.pos_pos _ hi] at h'
    have hh := hinj _ (B.cap_mem s hi.le) _ (B.center_mem (B.pos_lt s hi)) (he.trans h'.symm)
    simp [cap,center] at hh
  have turn (s : Bool) (i) (hi : i < B.n) (hs : B.on a s i) :
      f (gate (!s) (B.rev i)) = center (B.pos s i) := by
    have h := hgate (!s) _ (B.rev_lt hi)
    rw [B.pos_rev s hi, Bool.not_not, B.rev_rev hi] at h
    refine h.resolve_right fun he => ?_
    have he' := thru s i hi hs _ le_rfl
    simp only [dest, lt_self_iff_false, ↓reduceIte] at he'
    have hh := hinj _ (B.src_mem hi (le_refl (B.width s i))) _ (B.gate_mem (!s) (B.rev_lt hi))
      (he'.trans he.symm)
    cases h' : B.width s i <;> rw [h'] at hh <;> simp [src,cap,gate,recv] at hh
  have exitG (s : Bool) (i) (hi : i < B.n) (hs : B.on a s i) :
      f (gate s i) = cap (!s) (B.rev i + 1) := by
    refine (hgate s i hi).resolve_left fun he => ?_
    have hh := hinj _ (B.gate_mem s hi) _ (B.gate_mem (!s) (B.rev_lt hi))
      (he.trans (turn s i hi hs).symm)
    cases s <;> simp [gate] at hh
  have off (s : Bool) (i) (hi : i < B.n) (hs : ¬B.on a s i) (j) (hj : j ≤ B.width s i) :
      f (src s i j) ≠ B.dest s i j := by
    intro he
    have he' := run s i j _ hi hj le_rfl he
    simp only [dest, lt_self_iff_false, ↓reduceIte] at he'
    have hg := exitG (!s) _ (B.rev_lt hi) ((B.on_rev a s hi).mpr hs)
    rw [Bool.not_not, B.rev_rev hi] at hg
    have hh := hinj _ (B.src_mem hi (le_refl (B.width s i))) _ (B.gate_mem (!s) (B.rev_lt hi))
      (he'.trans hg.symm)
    cases h' : B.width s i <;> rw [h'] at hh <;> simp [src,cap,gate,recv] at hh
  refine ⟨a, ?_⟩
  intro x hx
  rcases B.mem_v.mp hx with ⟨s,i,hi,rfl⟩ | ⟨s,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ |
    ⟨s,i,j,hi,hj,rfl | rfl | rfl⟩
  · rcases hi.eq_or_lt with he | he
    · subst i
      simpa [cap,step] using htwo _ (B.cap_mem s le_rfl)
    by_cases hs : B.on a s i
    · simpa [step,src,cap,hs,he.ne] using thru s i he hs 0 (Nat.zero_le _)
    · simpa [step,cap,hs,he.ne] using (hcap s i he).resolve_right (off s i he hs 0 (Nat.zero_le _))
  · by_cases hs : B.on a s i
    · simpa [step,gate,hs] using exitG s i hi hs
    · have hh := turn (!s) _ (B.rev_lt hi) ((B.on_rev a s hi).mpr hs)
      simpa [B.rev_rev hi,B.pos_rev s hi,gate,step,hs] using hh
  · exact hc i hi
  · simpa [step, send] using htwo _ (B.contact_mem hi hj).1
  · simpa [step, bend] using htwo _ (B.contact_mem hi hj).2.1
  · by_cases hs : B.on a s i
    · simpa [step,src,recv,hs] using thru s i hi hs (j+1) hj
    · simpa [step,recv,hs] using (hrecv s i j hi hj).resolve_right (off s i hi hs (j+1) hj)

private theorem tour_iff (h : B.Valid) :
    Tour B.vertices B.arcs ↔ ∃ a, B.Connected (B.step a) := by
  constructor
  · rintro ⟨f,hf,hi,hc⟩
    obtain ⟨a,ha⟩ := B.uniform hf hi
    exact ⟨a,fun c he => hc c (fun x hx => by rw [ha x hx]; exact he x hx)⟩
  · rintro ⟨a,hc⟩
    have hb := B.step_bij h a
    exact ⟨B.step a, fun x hx => ⟨hb.mapsTo hx, B.step_mem a hx⟩,
      fun _ hx _ hy => hb.injOn hx hy, hc⟩

/-! ### Splicing clause circuits into the rails -/

/-- After deleting the internal edge of each hit contact, every contact belongs to a
path joining the two ends of a hit. The formulation uses predicates constant along paths. -/
private def Spliced (a : ℕ → Bool) : Prop :=
  ∀ s (d e : ℕ → ℕ → Prop),
    (∀ i j, i < B.n → j < B.width s i → (d i j ↔ e (B.link s i j).1 (B.link s i j).2)) →
    (∀ i j, i < B.n → j < B.width s i → ¬B.on a s i → (e i j ↔ d i j)) →
    ∀ i j, i < B.n → j < B.width s i → (d i j ↔ e i j) ∧
      ∃ k l, k < B.n ∧ l < B.width s k ∧ B.on a s k ∧ (d i j ↔ d k l)

private theorem spliced_connected {a} (h : B.Spliced a) : B.Connected (B.step a) := by
  intro c hc
  have hs (s) := h s (fun i j => c (send s i j)) (fun i j => c (recv s i j))
    (fun _ _ hi hj => (hc _ (B.contact_mem hi hj).1).trans (hc _ (B.contact_mem hi hj).2.1))
    (fun _ _ hi hj ho => by simpa [step,recv,ho] using hc _ (B.contact_mem hi hj).2.2)
  have path (s : Bool) (i) (hi : i < B.n) (ho : B.on a s i) (j) (hj : j ≤ B.width s i) :
      c (cap s i) ↔ c (B.dest s i j) := by
    have hu (k) (hk : k ≤ B.width s i) : c (src s i k) ↔ c (B.dest s i k) := by
      rw [← B.step_src hi ho k]
      exact hc _ (B.src_mem hi hk)
    induction j with
    | zero => exact hu 0 (Nat.zero_le _)
    | succ j ih =>
      have hd := ih (Nat.le_of_succ_le hj)
      have hj' : j < B.width s i := hj
      simp only [dest,hj',↓reduceIte] at hd
      exact hd.trans (((hs s i j hi hj').1).trans (hu _ hj))
  have mid (s : Bool) (i) (hi : i < B.n) (ho : ¬B.on a s i) :
      (c (cap s i) ↔ c (gate s i)) ∧ (c (gate s i) ↔ c (center (B.pos s i))) ∧
      (c (center (B.pos s i)) ↔ c (gate (!s) (B.rev i))) ∧
      (c (gate (!s) (B.rev i)) ↔ c (cap s (i+1))) := by
    have ha : a (B.pos s i) = !s := by
      unfold on at ho
      cases s <;> simpa using ho
    refine ⟨?_,?_,?_,?_⟩
    · simpa [step,cap,hi.ne,ho] using hc _ (B.cap_mem s hi.le)
    · simpa [step,gate,ho] using hc _ (B.gate_mem s hi)
    · have he : B.pos (!s) (B.pos s i) = B.rev i := by cases s <;> rfl
      simpa [step,center,ha,he] using hc _ (B.center_mem (B.pos_lt s hi))
    · simpa [step,gate,B.on_rev a s hi,ho,B.rev_rev hi] using
        hc _ (B.gate_mem (!s) (B.rev_lt hi))
  have run (s) (i) (hi : i ≤ B.n) : c (cap s i) ↔ c (cap s 0) := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      have hl : i < B.n := hi
      refine Iff.trans ?_ (ih hl.le)
      by_cases ho : B.on a s i
      · simpa [dest] using (path s i hl ho _ le_rfl).symm
      · obtain ⟨u,v,w,z⟩ := mid s i hl ho
        exact (u.trans (v.trans (w.trans z))).symm
  have allcap (s) (i) (hi : i ≤ B.n) : c (cap s i) ↔ c (cap false 0) := by
    refine (run s i hi).trans ?_
    cases s
    · exact Iff.rfl
    · have hh : c (cap false B.n) ↔ c (cap true 0) := by
        simpa [step,cap] using hc _ (B.cap_mem false le_rfl)
      exact hh.symm.trans (run _ _ le_rfl)
  have hcgate (s) (i) (hi : i < B.n) : c (gate s i) ↔ c (cap false 0) := by
    by_cases ho : B.on a s i
    · have hv := hc _ (B.gate_mem s hi)
      simp only [gate,step,ho,↓reduceIte] at hv
      exact hv.trans (allcap _ _ (B.rev_lt hi))
    · exact (mid s i hi ho).1.symm.trans (allcap _ _ hi.le)
  have hsend (s) (i j) (hi : i < B.n) (hj : j < B.width s i) :
      c (send s i j) ↔ c (cap false 0) := by
    obtain ⟨k,l,hk,hl,ho,hd⟩ := (hs s i j hi hj).2
    have ht := path s k hk ho l hl.le
    simp only [dest,hl,↓reduceIte] at ht
    exact hd.trans (ht.symm.trans (allcap _ _ hk.le))
  have fixed (x) (hx : x ∈ B.vertices) : c x ↔ c (cap false 0) := by
    rcases B.mem_v.mp hx with ⟨s,i,hi,rfl⟩ | ⟨s,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ |
      ⟨s,i,j,hi,hj,rfl | rfl | rfl⟩
    · exact allcap _ _ hi
    · exact hcgate _ _ hi
    · exact (hc _ (B.center_mem hi)).trans (hcgate _ _ (B.pos_lt _ hi))
    · exact hsend s i j hi hj
    · exact (hc _ (B.contact_mem hi hj).1).symm.trans (hsend s i j hi hj)
    · exact (hs s i j hi hj).1.symm.trans (hsend s i j hi hj)
  exact fun x hx y hy => (fixed x hx).trans (fixed y hy).symm

/-- A coloring of the gaps extends over the shared path on the rail that uses it. -/
private theorem no_cut {a} (hc : B.Connected (B.step a))
    (u : Bool → ℕ → Prop) (d e : Bool → ℕ → ℕ → Prop)
    (h₀ : ∀ s, ¬u s 0) (hn : ∀ s, ¬u s B.n)
    (hw : ∀ s i j, i < B.n → j < B.width s i →
      (d s i j ↔ e s (B.link s i j).1 (B.link s i j).2))
    (ho : ∀ s i, i < B.n → ¬B.on a s i → (u s i ↔ u s (i + 1)) ∧
      ∀ j, j < B.width s i → (e s i j ↔ d s i j))
    (ha : ∀ s i, i < B.n → B.on a s i → ∀ j, j ≤ B.width s i →
      ((if j = 0 then u s i else e s i (j - 1)) ↔
        (if j < B.width s i then d s i j else u s (i + 1)))) :
    ∀ s i j, i < B.n → j < B.width s i → ¬d s i j := by
  let m (i : ℕ) := u (!(a i)) (B.pos (!(a i)) i)
  let c : Vtx → Prop
    | (0,s,i,_) => u s i
    | (1,s,i,_) => m (B.pos s i)
    | (2,_,i,_) => m i
    | (3,s,i,j) | (4,s,i,j) => d s i j
    | (_,s,i,j) => e s i j
  have hm (s) (i) (hi : i < B.n) (h : ¬ B.on a s i) : m (B.pos s i) = u s i := by
    have he : (!(a (B.pos s i))) = s := by
      unfold on at h
      cases s <;> simpa using h
    unfold m
    rw [he, B.pos_pos _ hi]
  have huv (s) (i) (hi : i < B.n) (h : B.on a s i) (j) (hj : j ≤ B.width s i) :
      c (src s i j) ↔ c (B.dest s i j) := by
    have he := ha s i hi h j hj
    unfold dest
    cases j <;> split <;> rename_i ht <;> simpa [src,recv,cap,send,c,ht] using he
  have he (x) (hx : x ∈ B.vertices) : c x ↔ c (B.step a x) := by
    rcases B.mem_v.mp hx with ⟨s,i,hi,rfl⟩ | ⟨s,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ |
      ⟨s,i,j,hi,hj,rfl | rfl | rfl⟩
    · rcases hi.eq_or_lt with he | hl
      · subst i; simp [c,cap,step,h₀,hn]
      by_cases h : B.on a s i
      · simpa [src,step,cap,hl.ne,h] using huv s i hl h 0 (Nat.zero_le _)
      · simp [cap,step,h,hl.ne,c,gate,hm s i hl h]
    · by_cases h : B.on a s i
      · have h' : ¬B.on a (!s) (B.rev i) := by rw [B.on_rev a s hi]; exact not_not.mpr h
        have he' := hm (!s) _ (B.rev_lt hi) h'
        rw [B.pos_rev s hi] at he'
        simpa [c,gate,step,h,cap,he'] using (ho (!s) _ (B.rev_lt hi) h').1
      · simp [gate,step,h,c,center]
    · simp [step,center,c,gate,B.pos_pos _ hi]
    · exact Iff.rfl
    · exact hw _ _ _ hi hj
    · by_cases h : B.on a s i
      · simpa [src,step,recv,h] using huv s i hi h (j+1) hj
      · simpa [step,recv,h,c,send] using (ho s i hi h).2 j hj
  exact fun s i j hi hj hd => h₀ false ((hc c he _ (B.contact_mem hi hj).1 _
    (B.cap_mem false (Nat.zero_le _))).mp hd)

private theorem must_hit {a} (hc : B.Connected (B.step a)) (s) (P : ℕ → ℕ → Prop)
    (hw : ∀ i j, i < B.n → j < B.width s i →
      (P i j ↔ P (B.link s i j).1 (B.link s i j).2))
    {i j} (hi : i < B.n) (hj : j < B.width s i) (hp : P i j) :
    ∃ k l, k < B.n ∧ l < B.width s k ∧ P k l ∧ B.on a s k := by
  by_contra! hh
  let d (t : Bool) (k l : ℕ) := t = s ∧ P k l
  have hcut : ∀ t k l, k < B.n → l < B.width t k → ¬d t k l := by
    apply B.no_cut hc (fun _ _ => False) d d (fun _ => id) (fun _ => id)
    · intro t k l hk hl
      by_cases ht : t = s
      · subst t; simpa [d] using hw k l hk hl
      · simp [d,ht]
    · exact fun _ _ _ _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
    · intro t k hk hon l hl
      have hd (r) (hr : r < B.width t k) : ¬ d t k r := by
        rintro ⟨rfl,hp'⟩
        exact hh k r hk hr hp' hon
      split <;> split <;> constructor <;> intro h' <;>
        first | contradiction | exact False.elim (hd _ (by omega) h')
  exact hcut _ _ _ hi hj ⟨rfl,hp⟩

private def insideOut (i j k l r t : ℕ) : Prop :=
  (i < r ∨ i = r ∧ j < t) ∧ (r < k ∨ r = k ∧ t ≤ l)

private def insideIn (i j k l r t : ℕ) : Prop :=
  (i < r ∨ i = r ∧ j ≤ t) ∧ (r < k ∨ r = k ∧ t < l)

/-- The part of a rail between two hits cannot close up under the clause wires. -/
private theorem avoid_pair {a} (hc : B.Connected (B.step a)) {s i j k l}
    (hij : j < B.width s i) (hkl : l < B.width s k) (hik : i < k) (hk : k < B.n)
    (hw : ∀ r t, r < B.n → t < B.width s r →
      (insideOut i j k l r t ↔ insideIn i j k l (B.link s r t).1 (B.link s r t).2))
    (hi : B.on a s i) (hk' : B.on a s k) : False := by
  let u (p : Bool) (r : ℕ) := p = s ∧ i < r ∧ r ≤ k
  let d (p : Bool) (r t : ℕ) := p = s ∧ insideOut i j k l r t
  let e (p : Bool) (r t : ℕ) := p = s ∧ insideIn i j k l r t
  have hn : ∀ p r t, r < B.n → t < B.width p r → ¬d p r t := by
    apply B.no_cut hc u d e
    · simp [u]
    · simp [u, not_le.mpr hk]
    · intro p r t hr ht
      by_cases hp : p = s
      · subst p; simpa [d,e] using hw r t hr ht
      · simp [d,e,hp]
    · intro p r hr ho
      by_cases hp : p = s
      · subst p
        have hri : r ≠ i := fun he => ho (he.symm ▸ hi)
        have hrk : r ≠ k := fun he => ho (he.symm ▸ hk')
        constructor
        · simp only [u,true_and]; omega
        · intro t _; simp only [d,e,insideIn,insideOut,true_and]; omega
      · simp [u,d,e,hp]
    · intro p r hr _ t ht
      by_cases hp : p = s
      · subst p
        by_cases hri : r = i
        · subst r; split <;> split <;> simp only [u,d,e,insideIn,insideOut,true_and] <;> omega
        by_cases hrk : r = k
        · subst r; split <;> split <;> simp only [u,d,e,insideIn,insideOut,true_and] <;> omega
        split <;> split <;> simp only [u,d,e,insideIn,insideOut,true_and] <;> omega
      · simp [u,d,e,hp]
  exact hn _ _ _ hk hkl ⟨rfl, Or.inl hik, Or.inr ⟨rfl,le_rfl⟩⟩

end Book

/-! ### The drawing

The horizontal and diagonal edges of a station lie in the strip between the two rails.
Outside that strip, a wire with endpoints `l,r` is the roof of an isosceles triangle. -/

private abbrev Dot := ℤ × ℤ

private def point (p : Dot) : Point := (p.1, p.2)

private theorem point_inj : Function.Injective point := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [point] using h

private def Aligned (a b c d : Dot) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private def Apart (a b c d : Dot) : Prop :=
  ∀ z ∈ SimpleGraph.Segment (point a) (point b), z ∈ SimpleGraph.Segment (point c) (point d) →
    Aligned a b c d ∨ (z = point a ∨ z = point b) ∧ (z = point c ∨ z = point d)

private theorem Apart.symm {a b c d} (h : Apart a b c d) : Apart c d a b := by
  intro z hz hw
  rcases h z hw hz with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | he
  · exact .inl (.inl ⟨rfl,rfl⟩)
  · exact .inl (.inr ⟨rfl,rfl⟩)
  · exact .inr he.symm

private theorem Apart.flip {a b c d} (h : Apart a b c d) : Apart b a c d := by
  intro z hz hw
  rcases h z (seg_rev hz) hw with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | he
  · exact .inl (.inr ⟨rfl,rfl⟩)
  · exact .inl (.inl ⟨rfl,rfl⟩)
  · exact .inr ⟨he.1.symm,he.2⟩

private theorem seg_between {a b : Dot} {z : Point}
    (hz : z ∈ SimpleGraph.Segment (point a) (point b)) :
    z = point a ∨ z = point b ∨
    ((a.1 < z.1 ∧ z.1 < b.1) ∨ (b.1 < z.1 ∧ z.1 < a.1) ∨ (a.1 = b.1 ∧ z.1 = a.1)) ∧
    ((a.2 < z.2 ∧ z.2 < b.2) ∨ (b.2 < z.2 ∧ z.2 < a.2) ∨ (a.2 = b.2 ∧ z.2 = a.2)) := by
  obtain ⟨t,ht,hu,hx,hy⟩ := hz
  simp only [point] at hx hy
  rcases ht.eq_or_lt with he | he
  · subst t; exact .inl (Prod.ext (by simpa [point] using hx) (by simpa [point] using hy))
  rcases hu.eq_or_lt with he' | he'
  · subst t; exact .inr (.inl (Prod.ext (by simpa [point] using hx) (by simpa [point] using hy)))
  have bet (x y : ℤ) (r : ℝ) (hr : r = x + t * (y - (x : ℝ))) :
      (x < r ∧ r < y) ∨ (y < r ∧ r < x) ∨ (x = y ∧ r = x) := by
    rcases lt_trichotomy (x : ℝ) y with h | h | h
    · left; constructor <;> nlinarith
    · exact .inr (.inr ⟨by exact_mod_cast h, by rw [hr,h]; ring⟩)
    · right; left; constructor <;> nlinarith
  exact .inr (.inr ⟨bet _ _ _ hx,bet _ _ _ hy⟩)

private def Between (x a b : ℤ) : Prop := a < x ∧ x < b ∨ b < x ∧ x < a

private def Hor (a b : Dot) := a.2 = b.2

private theorem horiz {a b : Dot} {z : Point} (h : Hor a b)
    (hz : z ∈ SimpleGraph.Segment (point a) (point b)) : z.2 = a.2 ∧
    (z = point a ∨ z = point b ∨ (a.1 < z.1 ∧ z.1 < b.1) ∨ (b.1 < z.1 ∧ z.1 < a.1)) := by
  unfold Hor at h
  rcases seg_between hz with rfl | rfl | ⟨hx,hy⟩
  · exact ⟨rfl,.inl rfl⟩
  · exact ⟨by simp [point,h],.inr (.inl rfl)⟩
  · have he : z.2 = a.2 := by rw [h] at hy ⊢; rcases hy with h|h|h <;> linarith
    refine ⟨he,?_⟩
    rcases hx with hx|hx|hx
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
    · exact .inl (Prod.ext hx.2 he)

private def EmptyAt (a b c : Dot) := c.2 = a.2 → ¬ Between c.1 a.1 b.1

private theorem horizontal_pair {a b c d : Dot} (h : Hor a b) (h' : Hor c d)
    (hac : EmptyAt a b c) (had : EmptyAt a b d) (hca : EmptyAt c d a) (hcb : EmptyAt c d b) :
    Apart a b c d := by
  intro z hz hw
  obtain ⟨ha,hx⟩ := horiz h hz
  obtain ⟨hc,hy⟩ := horiz h' hw
  have he : a.2 = c.2 := by exact_mod_cast ha.symm.trans hc
  unfold Hor at h h'
  have h₁ := hac he.symm
  have h₂ := had (h'.symm.trans he.symm)
  have h₃ := hca he
  have h₄ := hcb (h.symm.trans he)
  unfold Between at h₁ h₂ h₃ h₄
  have hmid {x y : Dot} (p : Dot) (hp : z = point p)
      (hne : ¬(x.1 < p.1 ∧ p.1 < y.1 ∨ y.1 < p.1 ∧ p.1 < x.1))
      (hw' : z = point x ∨ z = point y ∨ (x.1 < z.1 ∧ z.1 < y.1) ∨ (y.1 < z.1 ∧ z.1 < x.1)) :
      z = point x ∨ z = point y := by
    rcases hw' with hx|hy|ht
    · exact .inl hx
    · exact .inr hy
    · subst z; exact False.elim (hne (by simpa [point] using ht))
  rcases hx with hx|hx|hx
  · exact .inr ⟨.inl hx,hmid _ hx h₃ hy⟩
  · exact .inr ⟨.inr hx,hmid _ hx h₄ hy⟩
  rcases hy with hy|hy|hy
  · exact .inr ⟨hmid _ hy h₁ (.inr (.inr hx)),.inl hy⟩
  · exact .inr ⟨hmid _ hy h₂ (.inr (.inr hx)),.inr hy⟩
  have hor (p q : ℤ) (hp : (p : ℝ) < z.1) (hq : z.1 < q) : p < q := by
    exact_mod_cast hp.trans hq
  left
  simp only [Aligned, Prod.ext_iff]
  rcases hx with ⟨u,v⟩|⟨u,v⟩ <;> rcases hy with ⟨w,r⟩|⟨w,r⟩ <;>
    have := hor _ _ u r <;> have := hor _ _ w v <;>
    have := hor _ _ u v <;> have := hor _ _ w r <;> omega

private def InStrip (m : ℤ) (a : Dot) : Prop :=
  0 ≤ a.1 ∧ a.1 ≤ m ∧ (a.2 = -2 ∨ a.2 = 0 ∨ a.2 = 2) ∧
    (a.2 = 0 → 0 < a.1 ∧ a.1 < m)

private def Slope (a b : Dot) : Prop :=
  (a.2 = -2 ∨ a.2 = 2) ∧ b.2 = 0 ∧ a.1 % 32 = 0 ∧
    (a.1 + 2 = b.1 ∨ a.1 - 2 = b.1)

private def Shut (m : ℤ) (a b : Dot) : Prop :=
  a.1 = b.1 ∧ (a.1 = 0 ∨ a.1 = m) ∧ a.2 = -2 ∧ b.2 = 2

private def StripEdge (m : ℤ) (a b : Dot) : Prop :=
  InStrip m a ∧ InStrip m b ∧ (Hor a b ∨ Slope a b ∨ Slope b a ∨ Shut m a b ∨ Shut m b a)

private theorem sep_x {a b c d : Dot} (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (h : a.1 ≤ c.1 ∧ a.1 ≤ d.1 ∧ b.1 ≤ c.1 ∧ b.1 ≤ d.1) : Apart a b c d := by
  intro z hz hw
  have bound {x y w : Dot} (u : z ∈ SimpleGraph.Segment (point x) (point y))
      (v : w.1 ≤ x.1) (r : w.1 ≤ y.1) : w.1 ≤ z.1 := by
    have hv : (w.1 : ℝ) ≤ x.1 := by exact_mod_cast v
    have hr : (w.1 : ℝ) ≤ y.1 := by exact_mod_cast r
    rcases seg_between u with rfl|rfl|⟨hu,_⟩
    · exact hv
    · exact hr
    rcases hu with h|h|h <;> linarith
  have hu := bound hw h.1 h.2.1
  have hv := bound hw h.2.2.1 h.2.2.2
  right
  constructor
  · rcases seg_between hz with rfl|rfl|⟨ht,_⟩
    · exact .inl rfl
    · exact .inr rfl
    rcases ht with h|h|h
    · exact False.elim (not_lt_of_ge hv h.2)
    · exact False.elim (not_lt_of_ge hu h.2)
    · exact False.elim (hab h.1)
  · have h' (x : Dot) (ha : a.1 ≤ x.1) (hb : b.1 ≤ x.1) : z.1 ≤ x.1 := by
      have ha' : (a.1 : ℝ) ≤ x.1 := by exact_mod_cast ha
      have hb' : (b.1 : ℝ) ≤ x.1 := by exact_mod_cast hb
      rcases seg_between hz with rfl|rfl|⟨ht,_⟩
      · exact ha'
      · exact hb'
      rcases ht with h|h|h <;> linarith
    have hc := h' c h.1 h.2.2.1
    have hd := h' d h.2.1 h.2.2.2
    rcases seg_between hw with rfl|rfl|⟨ht,_⟩
    · exact .inl rfl
    · exact .inr rfl
    rcases ht with h|h|h
    · exact False.elim (not_lt_of_ge hc h.1)
    · exact False.elim (not_lt_of_ge hd h.1)
    · exact False.elim (hcd h.1)

private theorem slope_point {a b : Dot} {z : Point} (h : Slope a b)
    (hz : z ∈ SimpleGraph.Segment (point a) (point b)) :
    z = point a ∨ z = point b ∨ (a.2 = -2 ∧ -2 < z.2 ∧ z.2 < 0) ∨
      (a.2 = 2 ∧ 0 < z.2 ∧ z.2 < 2) := by
  rcases seg_between hz with h'|h'|⟨_,hy⟩
  · exact .inl h'
  · exact .inr (.inl h')
  rw [h.2.1] at hy
  rcases h.1 with ha|ha
  · right; right; left; refine ⟨ha,?_⟩
    rw [ha] at hy; norm_num at hy; rcases hy with h|h <;> constructor <;> linarith
  · right; right; right; refine ⟨ha,?_⟩
    rw [ha] at hy; norm_num at hy; rcases hy with h|h <;> constructor <;> linarith

private theorem slope_pair {a b c d : Dot} (h : Slope a b) (h' : Slope c d) :
    Apart a b c d := by
  by_cases he : a.1 = c.1 ∧ b.1 = d.1
  · by_cases hh : a.2 = c.2
    · exact fun _ _ _ => .inl (.inl ⟨Prod.ext he.1 hh, Prod.ext he.2 (h.2.1.trans h'.2.1.symm)⟩)
    intro z hz hw
    right
    have zero (x y : Dot) (hs : Slope x y) (hl : z ∈ SimpleGraph.Segment (point x) (point y)) :
        (x.2 = -2 → z.2 ≤ 0) ∧ (x.2 = 2 → 0 ≤ z.2) := by
      obtain ⟨t,ht,hu,_,he'⟩ := hl
      simp only [point, hs.2.1] at he'
      constructor <;> intro hy <;> rw [hy] at he' <;> norm_num at he' <;> linarith
    have hz₁ := zero _ _ h hz
    have hz₂ := zero _ _ h' hw
    have hzero : z.2 = 0 := by
      rcases h.1 with hy|hy <;> rcases h'.1 with hv|hv
      · exact (hh (hy.trans hv.symm)).elim
      · exact le_antisymm (hz₁.1 hy) (hz₂.2 hv)
      · exact le_antisymm (hz₂.1 hv) (hz₁.2 hy)
      · exact (hh (hy.trans hv.symm)).elim
    constructor
    · rcases slope_point h hz with he'|he'|he'|he' <;>
        first | exact .inl he' | exact .inr he' | linarith
    · rcases slope_point h' hw with he'|he'|he'|he' <;>
        first | exact .inl he' | exact .inr he' | linarith
  · unfold Slope at h h'
    by_cases hl : a.1 ≤ c.1 ∧ a.1 ≤ d.1 ∧ b.1 ≤ c.1 ∧ b.1 ≤ d.1
    · exact sep_x (by omega) (by omega) hl
    · exact (sep_x (a := c) (b := d) (c := a) (d := b) (by omega) (by omega) (by omega)).symm

private theorem strip_point {m : ℤ} {a b p : Dot}
    (hs : StripEdge m a b) (hp : InStrip m p) (hem : Hor a b → EmptyAt a b p)
    (hz : point p ∈ SimpleGraph.Segment (point a) (point b)) :
    point p = point a ∨ point p = point b := by
  rcases seg_between hz with h|h|⟨hx,hy⟩
  · exact .inl h
  · exact .inr h
  simp only [point, Int.cast_lt, Int.cast_inj] at hx hy
  obtain ⟨ha,hb,hu⟩ := hs
  unfold InStrip at ha hb hp
  unfold Hor EmptyAt Between at hem
  simp only [Hor, Slope, Shut] at hu
  simp only [point_inj.eq_iff, Prod.ext_iff]
  omega

private theorem shut_pair {m : ℤ} {a b c d : Dot} (h : Shut m a b) (h' : StripEdge m c d)
    (hne : c ≠ d) : Apart a b c d := by
  intro z hz hw
  have hx : z.1 = a.1 := by
    obtain ⟨t,_,_,hh,_⟩ := hz
    simpa [point,h.1] using hh
  have aux (p : Dot) (hp : InStrip m p) (he : z = point p) : z = point a ∨ z = point b := by
    have hpa : p.1 = a.1 := by rw [he] at hx; simpa [point] using hx
    rw [he,point_inj.eq_iff,point_inj.eq_iff]
    simp only [Prod.ext_iff]
    unfold InStrip at hp
    unfold Shut at h
    omega
  rcases seg_between hw with h₁|h₁|⟨hu,hv⟩
  · exact .inr ⟨aux _ h'.1 h₁,.inl h₁⟩
  · exact .inr ⟨aux _ h'.2.1 h₁,.inr h₁⟩
  rw [hx] at hu
  simp only [Int.cast_lt, Int.cast_inj] at hu
  simp only [StripEdge, InStrip, Hor, Slope, Shut] at h'
  unfold Shut at h
  have hdiff : ¬(c.1 = d.1 ∧ c.2 = d.2) := fun he => hne (Prod.ext he.1 he.2)
  left
  simp only [Aligned, Prod.ext_iff]
  omega

private theorem slope_hor {m : ℤ} {a b c d : Dot} (h : Slope a b) (h' : Hor c d)
    (he : StripEdge m a b) (he' : StripEdge m c d) (hc : Hor c d → EmptyAt c d a)
    (hd : Hor c d → EmptyAt c d b) : Apart a b c d := by
  intro z hz hw
  obtain ⟨hy,_⟩ := horiz h' hw
  rcases slope_point h hz with rfl | rfl | hu | hu
  · exact .inr ⟨.inl rfl,strip_point he' he.1 hc hw⟩
  · exact .inr ⟨.inr rfl,strip_point he' he.2.1 hd hw⟩
  · rcases he'.1.2.2.1 with hl|hl|hl <;> rw [hl] at hy <;> norm_num at hy <;> linarith
  · rcases he'.1.2.2.1 with hl|hl|hl <;> rw [hl] at hy <;> norm_num at hy <;> linarith

private theorem strip_flip {m a b} (he : StripEdge m a b) : StripEdge m b a := by
  refine ⟨he.2.1,he.1,?_⟩
  rcases he.2.2 with h|h|h|h|h
  · exact .inl (Eq.symm h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl h)))

private theorem strip_pair {m : ℤ} {a b c d : Dot} (e : StripEdge m a b)
    (f : StripEdge m c d) (hne : a ≠ b) (hne' : c ≠ d)
    (h : Hor a b → EmptyAt a b c ∧ EmptyAt a b d)
    (h' : Hor c d → EmptyAt c d a ∧ EmptyAt c d b) : Apart a b c d := by
  rcases e.2.2 with u|u|u|u|u
  · rcases f.2.2 with v|v|v|v|v
    · exact horizontal_pair u v (h u).1 (h u).2 (h' v).1 (h' v).2
    · exact (slope_hor v u f e (fun q => (h q).1) (fun q => (h q).2)).symm
    · exact (slope_hor v u (strip_flip f) e (fun q => (h q).2) (fun q => (h q).1)).flip.symm
    · exact (shut_pair v e hne).symm
    · exact (shut_pair v e hne).flip.symm
  · rcases f.2.2 with v|v|v|v|v
    · exact slope_hor u v e f (fun q => (h' q).1) (fun q => (h' q).2)
    · exact slope_pair u v
    · exact (slope_pair v u).flip.symm
    · exact (shut_pair v e hne).symm
    · exact (shut_pair v e hne).flip.symm
  · rcases f.2.2 with v|v|v|v|v
    · exact (slope_hor u v (strip_flip e) f (fun q => (h' q).2) (fun q => (h' q).1)).flip
    · exact (slope_pair u v).flip
    · exact (slope_pair u v).flip.symm.flip.symm
    · exact (shut_pair v e hne).symm
    · exact (shut_pair v e hne).flip.symm
  · exact shut_pair u f hne'
  · exact (shut_pair u f hne').flip

/-- A wire is specified by the two abscissas where it meets its page, in increasing order.
Its apex can have half-integral coordinates. -/
private def side (s : Bool) : ℤ := if s then 2 else -2

private def height (s : Bool) (z : Point) : ℝ := (if s then z.2 else -z.2) - 2

private noncomputable def roof (s : Bool) (l r : ℤ) : Point :=
  (((l : ℝ) + r) / 2, (if s then 1 else -1) * (2 + ((r : ℝ) - l) / 2))

private def Leg (s : Bool) (l r : ℤ) (a : Dot) := a.2 = side s ∧ (a.1 = l ∨ a.1 = r)

private theorem on_leg {s l r a z} (h : Leg s l r a) (hlr : l < r)
    (hz : z ∈ SimpleGraph.Segment (point a) (roof s l r)) :
    (0 ≤ height s z) ∧ (height s z = 0 → z = point a) ∧
    ((l : ℝ) ≤ z.1 - height s z) ∧ (z.1 + height s z ≤ r) ∧
    (a.1 = l → z.1 - height s z = l) ∧ (a.1 = r → z.1 + height s z = r) := by
  obtain ⟨t,ht,hu,hx,hy⟩ := hz
  have hl : (l : ℝ) < r := by exact_mod_cast hlr
  have hh : height s z = t * ((r : ℝ) - l) / 2 := by
    cases s <;> simp [point,h.1,side,roof] at hy <;> simp [height] <;> linarith
  have h₀ : 0 ≤ height s z := by rw [hh]; positivity
  have h₁ : height s z ≤ ((r : ℝ) - l) / 2 := by rw [hh]; nlinarith
  refine ⟨h₀,fun he => ?_,?_⟩
  · have ht' : t = 0 := by nlinarith
    rw [ht'] at hx hy
    exact Prod.ext (by simpa using hx) (by simpa using hy)
  simp only [point,roof] at hx
  rcases h.2 with he|he
  · have eq : z.1 - height s z = l := by rw [he] at hx; linarith
    exact ⟨eq.ge,by linarith, fun _ => eq,fun hu' => (hlr.ne (he.symm.trans hu')).elim⟩
  · have eq : z.1 + height s z = r := by rw [he] at hx; linarith
    exact ⟨by linarith,eq.le,fun hu' => (hlr.ne (hu'.symm.trans he)).elim,fun _ => eq⟩

private def Uncrossed (l r u v : ℤ) : Prop :=
  r < u ∨ v < l ∨ l < u ∧ v < r ∨ u < l ∧ r < v ∨ l = u ∧ r = v

private theorem wire_meet {s t l r u v a b z} (h : Leg s l r a) (h' : Leg t u v b)
    (hr : l < r) (hv : u < v) (hu : s = t → Uncrossed l r u v)
    (hz : z ∈ SimpleGraph.Segment (point a) (roof s l r))
    (hz' : z ∈ SimpleGraph.Segment (point b) (roof t u v)) :
    s = t ∧ l = u ∧ r = v ∧ (a = b ∨ z = roof s l r) := by
  obtain ⟨hp,_,h₁,h₂,h₃,h₄⟩ := on_leg h hr hz
  obtain ⟨hq,_,g₁,g₂,g₃,g₄⟩ := on_leg h' hv hz'
  have eq : s = t := by
    cases s <;> cases t <;> first | rfl | simp [height] at hp hq; linarith
  subst t
  obtain ⟨x,y⟩ : l = u ∧ r = v := by
    rcases hu rfl with h₀|h₀|⟨h₀,h₅⟩|⟨h₀,h₅⟩|he
    · have : (r : ℝ) < u := by exact_mod_cast h₀
      linarith
    · have : (v : ℝ) < l := by exact_mod_cast h₀
      linarith
    · have hx : (l : ℝ) < u := by exact_mod_cast h₀
      have hy : (v : ℝ) < r := by exact_mod_cast h₅
      rcases h.2 with ha|ha <;> [have := h₃ ha; have := h₄ ha] <;> linarith
    · have hx : (u : ℝ) < l := by exact_mod_cast h₀
      have hy : (r : ℝ) < v := by exact_mod_cast h₅
      rcases h'.2 with hb|hb <;> [have := g₃ hb; have := g₄ hb] <;> linarith
    · exact he
  subst u; subst v
  refine ⟨rfl,rfl,rfl,?_⟩
  by_cases he : a.1 = b.1
  · exact .inl (Prod.ext he (h.1.trans h'.1.symm))
  have eqs : z.1 - height s z = l ∧ z.1 + height s z = r := by
    rcases h.2 with ha|ha <;> rcases h'.2 with hb|hb
    · exact (he (ha.trans hb.symm)).elim
    · exact ⟨h₃ ha,g₄ hb⟩
    · exact ⟨g₃ hb,h₄ ha⟩
    · exact (he (ha.trans hb.symm)).elim
  right
  apply Prod.ext
  · simp [roof]; linarith
  · cases s <;> simp [roof,height] at eqs ⊢ <;> linarith

namespace Book

variable (B : Book)

private def axis (s : Bool) (i : ℕ) (j : ℤ) : ℤ :=
  if s then 32 * ((B.n : ℤ) - i) - j else 32 * i + j

private def dot : Vtx → Dot
  | (0,s,i,_) => (B.axis s i 0,side s)
  | (1,s,i,_) => (B.axis s i 2,0)
  | (2,_,i,_) => (32 * i + 16,0)
  | (3,s,i,j) => (B.axis s i (2 * j + 2),side s)
  | (_,s,i,j) => (B.axis s i (2 * j + 3),side s)

private def lo (s : Bool) (i j : ℕ) := min (B.dot (send s i j)).1 (B.dot (B.back s i j)).1
private def hi (s : Bool) (i j : ℕ) := max (B.dot (send s i j)).1 (B.dot (B.back s i j)).1

private noncomputable def draw (x : Vtx) : Point :=
  if x.1 = 4 then roof x.2.1 (B.lo x.2.1 x.2.2.1 x.2.2.2) (B.hi x.2.1 x.2.2.1 x.2.2.2)
  else point (B.dot x)

private def Narrow : Prop := ∀ s i, i < B.n → B.width s i ≤ 8

private def Nested : Prop :=
  ∀ s i j k l, i < B.n → j < B.width s i → k < B.n → l < B.width s k →
    Uncrossed (B.lo s i j) (B.hi s i j) (B.lo s k l) (B.hi s k l)

private def Base (x : Vtx) : Prop := x ∈ B.vertices ∧ x.1 ≠ 4

private theorem flat_eq {x : Vtx} (hx : B.Base x) : B.draw x = point (B.dot x) :=
  by simp [draw, hx.2]

private theorem shape {x : Vtx} (h : B.Narrow) (hx : B.Base x) :
    (∃ s i, i ≤ B.n ∧ x = cap s i) ∨ (∃ s i, i < B.n ∧ x = gate s i) ∨
    (∃ i, i < B.n ∧ x = center i) ∨ (∃ s i j, i < B.n ∧ j < B.width s i ∧ j < 8 ∧
      (x = send s i j ∨ x = recv s i j)) := by
  rcases B.mem_v.mp hx.1 with a|a|a|⟨s,i,j,hi,hj,ht⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  refine .inr (.inr (.inr ⟨s,i,j,hi,hj,lt_of_lt_of_le hj (h s i hi),?_⟩))
  rcases ht with h'|h'|h'
  · exact .inl h'
  · exact (hx.2 (by rw [h'])).elim
  · exact .inr h'

private theorem base_strip (h : B.Narrow) {x} (hx : B.Base x) :
    InStrip (32 * B.n) (B.dot x) := by
  rcases B.shape h hx with ⟨s,i,hi,rfl⟩ | ⟨s,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ |
    ⟨s,i,j,hi,_,hj,rfl|rfl⟩ <;> (try cases s) <;>
    simp [cap,gate,center,send,recv,dot,InStrip,axis,side] <;> omega

private theorem base_inj (h : B.Narrow) {x y} (hx : B.Base x) (hy : B.Base y)
    (he : B.dot x = B.dot y) : x = y := by
  rcases B.shape h hx with ⟨s,i,hi,rfl⟩ | ⟨s,i,hi,rfl⟩ | ⟨i,hi,rfl⟩ |
    ⟨s,i,j,hi,_,hj,rfl|rfl⟩ <;>
    rcases B.shape h hy with ⟨t,k,hk,rfl⟩ | ⟨t,k,hk,rfl⟩ | ⟨k,hk,rfl⟩ |
      ⟨t,k,l,hk,_,hl,rfl|rfl⟩ <;>
    (try cases s) <;> (try cases t) <;>
    simp [cap,gate,center,send,recv,dot,axis,side] at he ⊢ <;> omega

private theorem lo_hi (s i j) : B.lo s i j < B.hi s i j := by
  cases s <;> simp [lo,hi,dot,send,back,recv,axis] <;> omega

private theorem leg_start (s i j) : Leg s (B.lo s i j) (B.hi s i j) (B.dot (send s i j)) := by
  refine ⟨rfl,?_⟩
  unfold lo hi; omega

private theorem leg_finish (s i j) : Leg s (B.lo s i j) (B.hi s i j) (B.dot (B.back s i j)) := by
  refine ⟨rfl,?_⟩
  unfold lo hi; omega

private theorem roof_above (s i j) : 0 < height s (B.draw (bend s i j)) := by
  have hx : ((B.lo s i j : ℤ) : ℝ) < B.hi s i j := by exact_mod_cast B.lo_hi s i j
  cases s <;> simp only [height,draw,roof,Bool.false_eq_true,↓reduceIte] <;> linarith

private theorem strip_height {m : ℤ} {a : Dot} (h : InStrip m a) (s : Bool) :
    height s (point a) ≤ 0 := by
  rcases h.2.2.1 with he|he|he <;> cases s <;> norm_num [height,point,he]

private theorem unique_roof (h : B.Narrow) {s i j t k l} (h₁ : i < B.n) (h₂ : j < B.width s i)
    (h₃ : k < B.n) (h₄ : l < B.width t k)
    (he : B.draw (bend s i j) = B.draw (bend t k l)) : bend s i j = bend t k l := by
  have hu := B.roof_above s i j
  have hv := B.roof_above t k l
  rw [he] at hu
  have hst : s = t := by
    cases s <;> cases t <;>
      first | rfl | simp only [height, Bool.false_eq_true, ↓reduceIte] at hu hv; linarith
  subst t
  have hl : B.lo s i j = B.lo s k l ∧ B.hi s i j = B.hi s k l := by
    simp only [draw,↓reduceIte,roof,Prod.mk.injEq] at he
    have hx : (B.lo s i j : ℝ) = B.lo s k l ∧ (B.hi s i j : ℝ) = B.hi s k l := by
      split_ifs at he <;> constructor <;> linarith
    exact_mod_cast hx
  have hd : B.dot (send s i j) = B.dot (send s k l) := by
    cases s <;> simp [lo,hi,dot,send,back,recv,axis] at hl ⊢ <;> omega
  have hu' := B.base_inj h ⟨(B.contact_mem h₁ h₂).1,by intro htag; cases htag⟩
    ⟨(B.contact_mem h₃ h₄).1,by intro htag; cases htag⟩ hd
  simpa [send,bend] using hu'

private theorem classify (x) (hx : x ∈ B.vertices) :
    B.Base x ∨ ∃ s i j, i < B.n ∧ j < B.width s i ∧ x = bend s i j := by
  by_cases ht : x.1 = 4
  · right
    rcases B.mem_v.mp hx with ⟨s,i,_,rfl⟩ | ⟨s,i,_,rfl⟩ | ⟨i,_,rfl⟩ |
      ⟨s,i,j,hi,hj,rfl|rfl|rfl⟩ <;> cases ht
    exact ⟨s,i,j,hi,hj,rfl⟩
  · exact .inl ⟨hx,ht⟩

private theorem draw_inj (h : B.Narrow) (x) (hx : x ∈ B.vertices) (y) (hy : y ∈ B.vertices)
    (he : B.draw x = B.draw y) : x = y := by
  rcases B.classify x hx with hx'|⟨s,i,j,h₁,h₂,rfl⟩ <;>
    rcases B.classify y hy with hy'|⟨t,k,l,h₃,h₄,rfl⟩
  · rw [B.flat_eq hx',B.flat_eq hy'] at he
    exact B.base_inj h hx' hy' (point_inj he)
  · have hh := B.roof_above t k l
    rw [← he,B.flat_eq hx'] at hh
    exact (not_lt_of_ge (strip_height (B.base_strip h hx') _) hh).elim
  · have hh := B.roof_above s i j
    rw [he,B.flat_eq hy'] at hh
    exact (not_lt_of_ge (strip_height (B.base_strip h hy') _) hh).elim
  · exact B.unique_roof h h₁ h₂ h₃ h₄ he

private theorem rail_marks (h : B.Narrow) {x} (hx : B.Base x) {s}
    (he : (B.dot x).2 = side s) :
    ∃ k t, (B.dot x).1 = B.axis s k t ∧ 0 ≤ t ∧ t ≤ 17 ∧ t ≠ 1 ∧
      (t = 0 ∨ t ≤ 2 * (B.width s k : ℤ) + 1) := by
  have hs {t} : side t = side s → t = s := by cases t <;> cases s <;> simp [side]
  rcases B.shape h hx with ⟨b,i,_,rfl⟩ | ⟨b,i,_,rfl⟩ | ⟨i,_,rfl⟩ |
    ⟨b,i,j,_,hj,hj',rfl|rfl⟩
  · obtain rfl := hs (t := b) he
    exact ⟨i,0,rfl,by decide,by decide,by decide,.inl rfl⟩
  · cases s <;> simp [gate,dot,side] at he
  · cases s <;> simp [center,dot,side] at he
  · obtain rfl := hs (t := b) he
    exact ⟨i,2 * (j : ℤ) + 2,rfl,by omega,by omega,by omega,.inr (by omega)⟩
  · obtain rfl := hs (t := b) he
    exact ⟨i,2 * (j : ℤ) + 3,rfl,by omega,by omega,by omega,.inr (by omega)⟩

private theorem center_marks (h : B.Narrow) {x} (hx : B.Base x) (he : (B.dot x).2 = 0) :
    (B.dot x).1 % 32 = 2 ∨ (B.dot x).1 % 32 = 16 ∨ (B.dot x).1 % 32 = 30 := by
  rcases B.shape h hx with ⟨b,i,_,rfl⟩ | ⟨b,i,_,rfl⟩ | ⟨i,_,rfl⟩ |
    ⟨b,i,j,_,_,_,rfl|rfl⟩ <;> (try cases b) <;>
    simp [cap,gate,center,send,recv,dot,axis,side] at he ⊢

private def Clear (x y : Vtx) : Prop := StripEdge (32 * B.n) (B.dot x) (B.dot y) ∧
  ∀ p, B.Base p → Hor (B.dot x) (B.dot y) → EmptyAt (B.dot x) (B.dot y) (B.dot p)

private theorem clear_rev {x y} (h : B.Clear x y) : B.Clear y x := by
  refine ⟨strip_flip h.1,?_⟩
  intro p hp hh he ht
  apply h.2 p hp (Eq.symm hh) (he.trans hh)
  exact ht.symm

private theorem clear_link (h : B.Narrow) {s i j} (hi : i < B.n) (hj : j ≤ B.width s i) :
    B.Clear (src s i j) (B.dest s i j) := by
  have hx : B.Base (src s i j) := ⟨B.src_mem hi hj,by cases j <;> intro ht <;> cases ht⟩
  have hy : B.Base (B.dest s i j) := by
    unfold dest
    split
    next h' => exact ⟨(B.contact_mem hi h').1, by intro htag; cases htag⟩
    next => exact ⟨B.cap_mem _ hi, by intro htag; cases htag⟩
  refine ⟨⟨B.base_strip h hx,B.base_strip h hy,.inl ?_⟩,?_⟩
  · cases j <;> unfold dest <;> split <;> rfl
  intro p hp _ he
  have hs : (B.dot p).2 = side s := he.trans (by cases j <;> rfl)
  obtain ⟨k,t,ht,ht₁,ht₂,ht₃,ht₄⟩ := B.rail_marks h hp hs
  unfold Between
  rw [ht]
  have hn := h s i hi
  by_cases hik : i = k
  · subst k
    cases s <;> cases j <;> unfold dest <;> split <;>
      simp only [src,recv,send,cap,dot,axis,Bool.false_eq_true,↓reduceIte] <;> omega
  · cases s <;> cases j <;> unfold dest <;> split <;>
      simp only [src,recv,send,cap,dot,axis,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem clear_idle (h : B.Narrow) {s i j} (hi : i < B.n) (hj : j < B.width s i) :
    B.Clear (recv s i j) (send s i j) := by
  refine ⟨⟨B.base_strip h ⟨(B.contact_mem hi hj).2.2,by intro htag; cases htag⟩,
    B.base_strip h ⟨(B.contact_mem hi hj).1,by intro htag; cases htag⟩,.inl rfl⟩,?_⟩
  intro p _ _ _
  cases s <;> simp only [Between,recv,send,dot,axis,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem clear_gate (h : B.Narrow) {s i} (hi : i < B.n) :
    B.Clear (gate s i) (center (B.pos s i)) := by
  have hi' := B.pos_lt s hi
  refine ⟨⟨B.base_strip h ⟨B.gate_mem s hi,by intro htag; cases htag⟩,
    B.base_strip h ⟨B.center_mem hi',by intro htag; cases htag⟩,.inl rfl⟩,?_⟩
  intro p hp _ he
  have hm := B.center_marks h hp he
  unfold Between
  generalize (B.dot p).1 = z at hm ⊢
  cases s <;> simp [gate,center,dot,axis,pos,rev] <;> omega

private def Upright (x y : Vtx) : Prop :=
  B.Base x ∧ ∃ s i j, i < B.n ∧ j < B.width s i ∧ y = bend s i j ∧
    Leg s (B.lo s i j) (B.hi s i j) (B.dot x)

private theorem split_edge (h : B.Narrow) (hv : B.Valid) {x y} (he : (x, y) ∈ B.arcs) :
    (B.Base x ∧ B.Base y ∧ B.Clear x y) ∨ B.Upright x y ∨ B.Upright y x := by
  obtain ⟨hx,hy,_⟩ := B.arc_ends hv he
  have plain (u : x.1 ≠ 4) (v : y.1 ≠ 4) (he' : B.Clear x y) :
      (B.Base x ∧ B.Base y ∧ B.Clear x y) := ⟨⟨hx,u⟩,⟨hy,v⟩,he'⟩
  have easy (u : x.1 ≠ 4) (v : y.1 ≠ 4) (hh : ¬Hor (B.dot x) (B.dot y))
      (he' : Slope (B.dot x) (B.dot y) ∨ Slope (B.dot y) (B.dot x) ∨
        Shut (32 * B.n) (B.dot x) (B.dot y) ∨ Shut (32 * B.n) (B.dot y) (B.dot x)) :
      B.Base x ∧ B.Base y ∧ B.Clear x y :=
    plain u v ⟨⟨B.base_strip h ⟨hx,u⟩,B.base_strip h ⟨hy,v⟩,.inr he'⟩,
      fun _ _ ho => (hh ho).elim⟩
  rcases B.mem_e.mp he with ⟨s,rfl,rfl⟩ | ⟨s,i,hi,he⟩
  · left
    apply easy (by intro he; cases he) (by intro he; cases he) <;>
      cases s <;> simp [Hor,cap,dot,Slope,Shut,axis,side]
  rcases he with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ | ⟨j,hj,he⟩
  · left
    apply easy (by intro he; cases he) (by intro he; cases he)
    · cases s <;> simp [Hor,cap,gate,dot,side]
    · left; cases s <;> simp [Slope,cap,gate,dot,axis,side]
  · exact .inl (plain (by intro he; cases he) (by unfold dest; split <;> intro he <;> cases he)
      (B.clear_link h hi (Nat.zero_le (B.width s i))))
  · exact .inl (plain (by intro he; cases he) (by intro he; cases he) (B.clear_gate h hi))
  · left
    apply easy (by intro he; cases he) (by intro he; cases he)
    · cases s <;> simp [Hor,cap,gate,dot,side]
    · right; left; cases s <;> simp [Slope,cap,gate,dot,axis,side,rev] <;> omega
  · exact .inl (plain (by intro he; cases he) (by intro he; cases he)
      (B.clear_rev (B.clear_gate h hi)))
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩
  · exact .inr (.inl ⟨⟨hx,by intro he; cases he⟩,s,i,j,hi,hj,rfl,B.leg_start s i j⟩)
  · exact .inr (.inr ⟨⟨hy,by intro he; cases he⟩,s,i,j,hi,hj,rfl,B.leg_finish s i j⟩)
  · exact .inl (plain (by intro he; cases he) (by intro he; cases he) (B.clear_idle h hi hj))
  · exact .inl (plain (by intro he; cases he) (by unfold dest; split <;> intro he <;> cases he)
      (B.clear_link h hi (show j+1 ≤ B.width s i from hj)))

private def Meets (x y w v : Vtx) : Prop :=
  ∀ z ∈ SimpleGraph.Segment (B.draw x) (B.draw y), z ∈ SimpleGraph.Segment (B.draw w) (B.draw v) →
    ({x,y} : Set Vtx) = {w,v} ∨
      z ∈ ({B.draw x,B.draw y} : Set Point) ∩ {B.draw w,B.draw v}

private theorem swap_meet {x y w v} (h : B.Meets x y w v) : B.Meets w v x y := by
  intro z hz hw
  exact (h z hw hz).imp Eq.symm And.symm

private theorem reverse_meet {x y w v} (h : B.Meets x y w v) : B.Meets y x w v := by
  intro z hz hw
  rw [Set.pair_comm y x, Set.pair_comm (B.draw y) (B.draw x)]
  exact h z (seg_rev hz) hw

private theorem mixed_meet {x y w v} (hx : B.Base x) (hy : B.Base y) (h : B.Clear x y)
    (hn : B.Narrow) (g : B.Upright w v) : B.Meets x y w v := by
  obtain ⟨hw,s,i,j,_,_,rfl,hl⟩ := g
  intro z hz hv
  rw [B.flat_eq hx, B.flat_eq hy] at hz
  rw [B.flat_eq hw] at hv
  obtain ⟨hp,hzero,_⟩ := on_leg hl (B.lo_hi s i j) hv
  have hq : height s z ≤ 0 := by
    have ha := strip_height h.1.1 s
    have hb := strip_height h.1.2.1 s
    obtain ⟨t,ht,hu,_,he⟩ := hz
    cases s <;> simp only [height, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢ <;> nlinarith
  have he := hzero (le_antisymm hq hp)
  subst z
  right
  rw [B.flat_eq hx, B.flat_eq hy, B.flat_eq hw]
  exact ⟨strip_point h.1 (B.base_strip hn hw) (h.2 w hw) hz, Or.inl rfl⟩

private theorem upper_meet {x y w v} (hn : B.Narrow) (ht : B.Nested)
    (h : B.Upright x y) (g : B.Upright w v) : B.Meets x y w v := by
  obtain ⟨hx,s,i,j,hi,hj,rfl,hl⟩ := h
  obtain ⟨hw,t,k,l,hk,hl',rfl,hr⟩ := g
  intro z hz hu
  rw [B.flat_eq hx] at hz
  rw [B.flat_eq hw] at hu
  obtain ⟨rfl,hu',hv',he⟩ := wire_meet hl hr (B.lo_hi _ _ _) (B.lo_hi _ _ _)
    (fun eq => by subst t; exact ht _ _ _ _ _ hi hj hk hl') hz hu
  have hroof : B.draw (bend s i j) = B.draw (bend s k l) := by
    change roof s (B.lo s i j) (B.hi s i j) = roof s (B.lo s k l) (B.hi s k l)
    rw [hu',hv']
  rcases he with he | he
  · left; rw [B.base_inj hn hx hw he,B.unique_roof hn hi hj hk hl' hroof]
  · exact .inr ⟨Or.inr he,Or.inr (Eq.trans he hroof)⟩

private theorem drawing (h : B.Narrow) (hv : B.Valid) (ht : B.Nested) :
    Draws B.vertices B.arcs B.draw := by
  refine ⟨B.draw_inj h,?_⟩
  intro x y he w v he'
  change B.Meets x y w v
  rcases B.split_edge h hv he with ⟨hx,hy,hxy⟩|hl|hl <;>
    rcases B.split_edge h hv he' with ⟨hw,hv',hwv⟩|hr|hr
  · have hg : B.dot x ≠ B.dot y := fun eq => (B.arc_ends hv he).2.2 (B.base_inj h hx hy eq)
    have hg' : B.dot w ≠ B.dot v := fun eq => (B.arc_ends hv he').2.2 (B.base_inj h hw hv' eq)
    have hc := strip_pair hxy.1 hwv.1 hg hg' (fun hg => ⟨hxy.2 w hw hg,hxy.2 v hv' hg⟩)
      (fun hg => ⟨hwv.2 x hx hg,hwv.2 y hy hg⟩)
    intro z hz hz'
    rw [B.flat_eq hx,B.flat_eq hy] at hz
    rw [B.flat_eq hw,B.flat_eq hv'] at hz'
    rcases hc z hz hz' with (⟨a,b⟩|⟨a,b⟩)|heq
    · left; rw [B.base_inj h hx hw a,B.base_inj h hy hv' b]
    · left; rw [B.base_inj h hx hv' a,B.base_inj h hy hw b,Set.pair_comm]
    · right; rw [B.flat_eq hx,B.flat_eq hy,B.flat_eq hw,B.flat_eq hv']; exact heq
  · exact B.mixed_meet hx hy hxy h hr
  · exact B.swap_meet (B.reverse_meet (B.swap_meet (B.mixed_meet hx hy hxy h hr)))
  · exact B.swap_meet (B.mixed_meet hw hv' hwv h hl)
  · exact B.upper_meet h ht hl hr
  · exact B.swap_meet (B.reverse_meet (B.upper_meet h ht hr hl))
  · exact B.reverse_meet (B.swap_meet (B.mixed_meet hw hv' hwv h hl))
  · exact B.reverse_meet (B.upper_meet h ht hl hr)
  · exact B.reverse_meet (B.swap_meet (B.reverse_meet (B.upper_meet h ht hr hl)))

/-! ### Contact addresses

Each station reserves eight consecutive contact addresses. The even and odd positions at
an address stand for the sending and receiving ends respectively. -/

private def site (s : Bool) (p : ℕ) := p / 8 < B.n ∧ p % 8 < B.width s (p / 8)
private def next (s : Bool) (p : ℕ) :=
  8 * (B.link s (p / 8) (p % 8)).1 + (B.link s (p / 8) (p % 8)).2
private def marked (a : ℕ → Bool) (s : Bool) (p : ℕ) := B.on a s (p / 8)

private def sep (p q r t : ℕ) :=
  Uncrossed (min (2 * p) (2 * q + 1) : ℕ) (max (2 * p) (2 * q + 1) : ℕ)
    (min (2 * r) (2 * t + 1) : ℕ) (max (2 * r) (2 * t + 1) : ℕ)

private def Ordered : Prop :=
  ∀ s p q, B.site s p → B.site s q → sep p (B.next s p) q (B.next s q)

private theorem site_addr (h : B.Narrow) {s i j} (hi : i < B.n) (hj : j < B.width s i) :
    B.site s (8 * i + j) := by
  have hj' := h s i hi
  unfold site
  rwa [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
    and_iff_right hi]

private theorem next_addr (h : B.Narrow) {s i j} (hi : i < B.n) (hj : j < B.width s i) :
    B.next s (8 * i + j) = 8 * (B.link s i j).1 + (B.link s i j).2 := by
  have hj' := h s i hi
  unfold next
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

private def stretch (k : ℕ) : ℤ := 32 * (k / 16 : ℕ) + (k % 16 : ℕ) + 2

private theorem stretch_lt (p q : ℕ) (h : p < q) : stretch p < stretch q := by
  unfold stretch; omega

private theorem sep_stretch {p q r t : ℕ} (h : sep p q r t) :
    Uncrossed (min (stretch (2*p)) (stretch (2*q+1))) (max (stretch (2*p)) (stretch (2*q+1)))
      (min (stretch (2*r)) (stretch (2*t+1))) (max (stretch (2*r)) (stretch (2*t+1))) := by
  have hs : StrictMono stretch := fun i j => stretch_lt i j
  rw [← hs.monotone.map_min, ← hs.monotone.map_max, ← hs.monotone.map_min,
    ← hs.monotone.map_max]
  simp only [Uncrossed, hs.lt_iff_lt, hs.injective.eq_iff]
  unfold sep Uncrossed at h
  omega

private theorem nested_of_ordered (h : B.Narrow) (hv : B.Valid) (ho : B.Ordered) : B.Nested := by
  intro s i j k l hi hj hk hl
  have hs := sep_stretch (ho s _ _ (B.site_addr h hi hj) (B.site_addr h hk hl))
  rw [B.next_addr h hi hj, B.next_addr h hk hl] at hs
  have expand (u v : ℕ) (hb : v < 8) :
      stretch (2 * (8 * u + v)) = 32 * u + 2 * (v : ℤ) + 2 ∧
      stretch (2 * (8 * u + v) + 1) = 32 * u + 2 * (v : ℤ) + 3 := by
    unfold stretch; omega
  obtain ⟨hi',hj'⟩ := hv.1 _ _ hi _ hj
  obtain ⟨hk',hl'⟩ := hv.1 _ _ hk _ hl
  rw [(expand _ _ (hj.trans_le (h _ _ hi))).1, (expand _ _ (hl.trans_le (h _ _ hk))).1,
    (expand _ _ (hj'.trans_le (h _ _ hi'))).2, (expand _ _ (hl'.trans_le (h _ _ hk'))).2] at hs
  unfold Uncrossed at hs
  cases s <;>
    simp only [lo,Book.hi,send,dot,back,recv,axis,Uncrossed,Bool.false_eq_true,↓reduceIte] <;>
    omega

/-- The cut at the sending end of a contact can be moved across its wire. -/
private theorem cut_wire {p q r t : ℕ} (h : sep p q r t) :
    ((p < r ↔ q < r) ↔ (p ≤ t ↔ q ≤ t)) := by
  unfold sep Uncrossed at h
  omega

private def Joined (s : Bool) (p q : ℕ) := ∀ P : ℕ → Prop,
  (∀ x, B.site s x → (P x ↔ P (B.next s x))) → (P p ↔ P q)

private theorem cut_joined (ho : B.Ordered) {s p q} (hj : B.Joined s p q)
    {r} (hr : B.site s r) :
    ((p < r ↔ q < r) ↔ (p ≤ B.next s r ↔ q ≤ B.next s r)) := by
  have aux := hj (fun x => x < r ↔ x ≤ B.next s r) (by
    intro x hx
    have hh := cut_wire (ho s x r hx hr)
    tauto)
  tauto

/-- A clause is one cycle of the wire permutation, with at most one contact per station. -/
private structure Loop (s : Bool) (l : List ℕ) : Prop where
  sites : ∀ p ∈ l, B.site s p
  nodup : ∀ p ∈ l, ∀ q ∈ l, p / 8 = q / 8 → p = q
  closed : ∀ p ∈ l, B.next s p ∈ l
  propagate : ∀ P : ℕ → Prop, (∀ p ∈ l, P p → P (B.next s p)) →
    ∀ p ∈ l, P p → ∀ q ∈ l, P q

private def One (a : ℕ → Bool) (s : Bool) (l : List ℕ) :=
  ∃! p, p ∈ l ∧ B.marked a s p

private theorem inj_next (ho : B.Ordered) {s p q} (hp : B.site s p) (hq : B.site s q)
    (he : B.next s p = B.next s q) : p = q := by
  have h := ho s p q hp hq
  unfold sep Uncrossed at h
  omega

private theorem mark_addr (h : B.Narrow) (a) {s i j} (hi : i < B.n) (hj : j < B.width s i) :
    B.marked a s (8*i+j) ↔ B.on a s i := by
  unfold marked
  have := h s i hi
  rw [show (8*i+j)/8 = i by omega]

private theorem one_of_connected (h : B.Narrow) (hv : B.Valid) (ho : B.Ordered) {a}
    (hc : B.Connected (B.step a)) {s l} (hl : B.Loop s l) {p} (hp : p ∈ l) :
    B.One a s l := by
  have hm (r) (hr : B.site s r) : r ∈ l ↔ B.next s r ∈ l := by
    have hs : Set.MapsTo (B.next s) {x | x ∈ l} {x | x ∈ l} := fun x hx => hl.closed _ hx
    have hi : Set.InjOn (B.next s) {x | x ∈ l} := fun _ hx _ hy =>
      B.inj_next ho (hl.sites _ hx) (hl.sites _ hy)
    refine ⟨hl.closed _,fun hx => ?_⟩
    obtain ⟨y,hy,he⟩ := ((l.finite_toSet.injOn_iff_bijOn_of_mapsTo hs).mp hi).surjOn hx
    exact B.inj_next ho (hl.sites _ hy) hr he ▸ hy
  have hw (i j) (hi : i < B.n) (hj : j < B.width s i) :
      8*i+j ∈ l ↔ 8*(B.link s i j).1+(B.link s i j).2 ∈ l := by
    rw [hm _ (B.site_addr h hi hj),B.next_addr h hi hj]
  have hsp := hl.sites p hp
  obtain ⟨i,j,hi,hj,hij,hon⟩ := B.must_hit hc s (fun i j => 8*i+j ∈ l) hw
    hsp.1 hsp.2 (by simpa [Nat.div_add_mod] using hp)
  have uniq (x y : ℕ) (hx : x ∈ l) (hy : y ∈ l) (h₁ : B.marked a s x) (h₂ : B.marked a s y)
      (hlt : x/8 < y/8) : False := by
    have joined : B.Joined s x y := by
      intro P hP
      exact ⟨fun hu => hl.propagate P (fun p h => (hP p (hl.sites _ h)).mp) x hx hu y hy,
        fun hu => hl.propagate P (fun p h => (hP p (hl.sites _ h)).mp) y hy hu x hx⟩
    refine B.avoid_pair hc (hl.sites _ hx).2 (hl.sites _ hy).2 hlt (hl.sites _ hy).1 ?_ h₁ h₂
    intro k m hk hm'
    have hcut := B.cut_joined ho joined (B.site_addr h hk hm')
    rw [B.next_addr h hk hm'] at hcut
    have hmk := h s k hk
    have hwk := hv.1 s k hk m hm'
    have hn := h s _ hwk.1
    unfold insideOut insideIn
    omega
  have hmi := (B.mark_addr h a hi hj).mpr hon
  refine ⟨8*i+j,⟨hij,hmi⟩,?_⟩
  rintro q ⟨hq,hq'⟩
  rcases lt_trichotomy (q/8) ((8*i+j)/8) with h₁|h₁|h₁
  · exact (uniq _ _ hq hij hq' hmi h₁).elim
  · exact hl.nodup q hq _ hij h₁
  · exact (uniq _ _ hij hq hmi hq' h₁).elim

private theorem splice_of_one (h : B.Narrow) (hv : B.Valid) {a}
    (hs : ∀ s p, B.site s p → ∃ l, p ∈ l ∧ B.Loop s l ∧ B.One a s l) : B.Spliced a := by
  intro s d e hwire hoff i j hi hj
  let D (p : ℕ) := d (p/8) (p%8)
  let E (p : ℕ) := e (p/8) (p%8)
  have he (p) (hp : B.site s p) : D p ↔ E (B.next s p) := by
    obtain ⟨hk,hl⟩ := hv.1 s _ hp.1 _ hp.2
    have hw := h s _ hk
    have h' : (B.link s (p/8) (p%8)).2 < 8 := hl.trans_le hw
    unfold D E next
    rw [show (8 * (B.link s (p/8) (p%8)).1 + (B.link s (p/8) (p%8)).2) / 8 =
          (B.link s (p/8) (p%8)).1 by omega,
        show (8 * (B.link s (p/8) (p%8)).1 + (B.link s (p/8) (p%8)).2) % 8 =
          (B.link s (p/8) (p%8)).2 by omega]
    exact hwire _ _ hp.1 hp.2
  obtain ⟨l,hm,hloop,q,⟨hq,hon⟩,hu⟩ := hs s _ (B.site_addr h hi hj)
  have hele (x) (hx : x ∈ l) (hne : x ≠ q) : E x ↔ D x := by
    have h' := hloop.sites x hx
    exact hoff _ _ h'.1 h'.2 (fun h₁ => hne (hu _ ⟨hx,h₁⟩))
  have hd : ∀ x ∈ l, D x ↔ D q := by
    refine hloop.propagate (fun x => D x ↔ D q) ?_ q hq Iff.rfl
    intro x hx hd'
    by_cases hq' : B.next s x = q
    · rw [hq']
    · exact ((he x (hloop.sites x hx)).trans (hele _ (hloop.closed _ hx) hq')).symm.trans hd'
  have he' : ∀ x ∈ l, E x ↔ D q := by
    refine hloop.propagate (fun x => E x ↔ D q) ?_ (B.next s q) (hloop.closed _ hq)
      (he q (hloop.sites _ hq)).symm
    intro x hx _
    exact (he x (hloop.sites _ hx)).symm.trans (hd x hx)
  have hd' := hd _ hm
  have he'' := he' _ hm
  have := h s i hi
  simp only [D, E, show (8*i+j)/8 = i by omega, show (8*i+j)%8 = j by omega] at hd' he''
  exact ⟨hd'.trans he''.symm, q/8,q%8,(hloop.sites _ hq).1,(hloop.sites _ hq).2,hon,hd'⟩

end Book

/-! ### The crossing tile

At a crossing the four bits `u,v,x,w` encode the pairs of north and west inputs
`11,10,00,01`. Read the terminals from left to right as `W,N,u,v,x,w,S,R`. Each has
an adjacent copy with the opposite value; the upper-page pairs enforce that convention.
A tile whose column occurs in this row excludes `11` and adds the north input to the west
input. All the other tiles simply pass both bits through.

The small tables below give local contact addresses in traversal order, not geometric
left-to-right order. The order on the upper page is reversed. -/

namespace Tile

private def groups (up hit : Bool) : List (List ℕ) :=
  if up then
    [[0,8], [16,24], [32,40], [48,56], [64,72], [if hit then 81 else 80,88],
      [97,104], [112,120], [25,41,57], [if hit then 73 else 74,89,96],
      if hit then [9,58] else [9,58,73]] ++ (if hit then [[80]] else [])
  else [[1,40,89], [41,56,72,88]]

private def widths (up hit ext : Bool) : List ℕ :=
  if up then [1,2,1,2,1,2,1,3,1,if hit then 2 else 3,if hit then 2 else 1,2,2,
    if ext then 2 else 1,1,1]
  else [2,0,0,0,0,2,0,1,0,1,0,2,if ext then 1 else 0,0,0,1]

private def prevUp (hit : Bool) : List (ℕ × ℕ) :=
  [(0,8),(8,0),(9,if hit then 58 else 73),(16,24),(24,16),(25,57),(32,40),(40,32),
    (41,25),(48,56),(56,48),(57,41),(58,9),(64,72),(72,64),(73,if hit then 96 else 58),
    (74,96),(80,if hit then 80 else 88),(81,88),(88,if hit then 81 else 80),
    (89,if hit then 73 else 74),(96,89),(97,104),(104,97),(112,120),(120,112)]

private def prevDown : List (ℕ × ℕ) :=
  [(1,89),(40,1),(41,88),(56,41),(72,56),(88,72),(89,40)]

private def prev (up hit : Bool) (p : ℕ) :=
  ((if up then prevUp hit else prevDown).lookup p).getD p

private def vert (up : Bool) := if up then 105 else 96

private def localSite (up hit : Bool) (p : ℕ) := p ∈ (groups up hit).flatten

private instance instDecLocal (up hit p) : Decidable (localSite up hit p) :=
  inferInstanceAs (Decidable (p ∈ (groups up hit).flatten))

private theorem width_le (up hit ext) (t : ℕ) (ht : t < 16) :
    (widths up hit ext).getD t 0 ≤ 8 := by
  exact (show ∀ u h e, ∀ k : Fin 16, (widths u h e).getD k.val 0 ≤ 8 by decide) up hit ext ⟨t,ht⟩

private theorem all_sites (u h e) (p : ℕ) (hp : p < 128) :
    p % 8 < (widths u h e).getD (p/8) 0 ↔
      localSite u h p ∨ (u = false ∧ (p = 0 ∨ p = 120)) ∨ (e = true ∧ p = vert u) := by
  have check : ∀ u h e, ∀ x : Fin 128,
      x.val % 8 < (widths u h e).getD (x.val/8) 0 ↔
        localSite u h x.val ∨ (u = false ∧ (x.val = 0 ∨ x.val = 120)) ∨
          (e = true ∧ x.val = vert u) := by decide +kernel
  exact check u h e ⟨p,hp⟩

private theorem local_bound {u h p} (hp : localSite u h p) :
    p < 128 ∧ p ≠ vert u ∧ (u = false → 0 < p ∧ p < 120) := by
  have check : ∀ u h, ∀ p ∈ (groups u h).flatten,
      p < 128 ∧ p ≠ vert u ∧ (u = false → 0 < p ∧ p < 120) := by decide +kernel
  exact check u h p hp

private theorem prev_props {u h p} (hp : localSite u h p) :
    localSite u h (prev u h p) ∧ (p < vert u ↔ prev u h p < vert u) := by
  have check : ∀ u h, ∀ p ∈ (groups u h).flatten,
      localSite u h (prev u h p) ∧ (p < vert u ↔ prev u h p < vert u) := by decide +kernel
  exact check u h p hp

private instance instDecSep (p q r t) : Decidable (Book.sep p q r t) := by
  unfold Book.sep Uncrossed
  infer_instance

private theorem no_cross {u h p q} (hp : localSite u h p) (hq : localSite u h q) :
    Book.sep p (prev u h p) q (prev u h q) := by
  have check : ∀ u h, ∀ p ∈ (groups u h).flatten, ∀ q ∈ (groups u h).flatten,
      Book.sep p (prev u h p) q (prev u h q) := by decide +kernel
  exact check u h p hp q hq

private theorem cluster {u h l} (hl : l ∈ groups u h) :
    l ≠ [] ∧ (∀ p ∈ l, ∀ q ∈ l, p / 8 = q / 8 → p = q) ∧
    (∀ p ∈ l, prev u h p ∈ l) ∧
    ∀ p ∈ l, ∀ q ∈ l, q ∈ [p,prev u h p,prev u h (prev u h p),
      prev u h (prev u h (prev u h p))] := by
  have check : ∀ u h, ∀ l ∈ groups u h,
      l ≠ [] ∧ (∀ p ∈ l, ∀ q ∈ l, p / 8 = q / 8 → p = q) ∧
      (∀ p ∈ l, prev u h p ∈ l) ∧
      ∀ p ∈ l, ∀ q ∈ l, q ∈ [p,prev u h p,prev u h (prev u h p),
        prev u h (prev u h (prev u h p))] := by decide +kernel
  exact check _ _ _ hl

end Tile

private structure Board where
  m : ℕ
  w : ℕ
  bit : ℕ → ℕ → Bool

namespace Board

variable (A : Board)

private def Good : Prop := 0 < A.w ∧ A.m % 2 = 1
private def size := A.m * A.w
private def upper (s : Bool) (b : ℕ) := if (b / A.w) % 2 = 0 then s else !s
private def row (s : Bool) (b : ℕ) := if s then A.m - 1 - b / A.w else b / A.w
private def col (s : Bool) (b : ℕ) :=
  if A.upper s b then A.w - 1 - b % A.w else b % A.w
private def hit (s : Bool) (b : ℕ) := A.bit (A.row s b) (A.col s b)
private def ext (b : ℕ) := decide (b / A.w + 1 < A.m)
private def start (b : ℕ) := b / A.w / 2 * (2 * A.w)
private def mirror (b : ℕ) := A.start b + A.start b + 2 * A.w - 1 - b
private def left (b : ℕ) := decide (0 < b % A.w)
private def right (b : ℕ) := decide (b % A.w + 1 < A.w)

private def route (s : Bool) (b p : ℕ) : ℕ :=
  let u := A.upper s b
  if p = Tile.vert u then 128 * A.mirror b + Tile.vert (!u)
  else if !u && p == 0 && A.left b then 128 * (b-1) + 120
  else if !u && p == 120 && A.right b then 128 * (b+1)
  else 128 * b + Tile.prev u (A.hit s b) p

private def book : Book where
  n := 16 * A.size
  width s i := (Tile.widths (A.upper s (i/16)) (A.hit s (i/16)) (A.ext (i/16))).getD (i%16) 0
  link s i j := let q := A.route s (i/16) (8 * (i%16) + j); (q/8,q%8)

private theorem narrow : A.book.Narrow :=
  fun _ i _ => Tile.width_le _ _ _ _ (Nat.mod_lt i (by decide))

private theorem next_route (s) (b p : ℕ) (hp : p < 128) :
    A.book.next s (128*b+p) = A.route s b p := by
  simp only [Book.next,book,show (128*b+p)/8/16 = b by omega,
    show 8 * ((128*b+p)/8%16) + (128*b+p)%8 = p by omega,Nat.div_add_mod]

private theorem site_iff (s) (b p : ℕ) (hp : p < 128) :
    A.book.site s (128*b+p) ↔ b < A.size ∧
      (Tile.localSite (A.upper s b) (A.hit s b) p ∨
        A.upper s b = false ∧ (p = 0 ∨ p = 120) ∨
        A.ext b = true ∧ p = Tile.vert (A.upper s b)) := by
  unfold Book.site
  simp only [book,show (128*b+p)/8/16 = b by omega,show (128*b+p)/8%16 = p/8 by omega,
    show (128*b+p)%8 = p%8 by omega, Tile.all_sites _ _ _ p hp]
  exact and_congr_left' (by omega)

private theorem unpack {s p} (h : A.book.site s p) :
    ∃ b t, b < A.size ∧ t < 128 ∧ p = 128*b+t ∧
      (Tile.localSite (A.upper s b) (A.hit s b) t ∨
        A.upper s b = false ∧ (t = 0 ∨ t = 120) ∨
        A.ext b = true ∧ t = Tile.vert (A.upper s b)) := by
  have ht := Nat.mod_lt p (show 0 < 128 by decide)
  have hu := (A.site_iff s (p/128) _ ht).mp (by rwa [Nat.div_add_mod])
  exact ⟨_,_,hu.1,ht,(Nat.div_add_mod p 128).symm,hu.2⟩

private theorem row_bound (h : A.Good) {b} (hb : b < A.size) : b / A.w < A.m :=
  (Nat.div_lt_iff_lt_mul h.1).mpr hb

private theorem divmod (h : A.Good) {x} (hx : x < A.w) (q) :
    (q*A.w+x)/A.w = q ∧ (q*A.w+x)%A.w = x := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ h.1, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hx,Nat.mod_eq_of_lt hx,zero_add]
  exact ⟨rfl,rfl⟩

private theorem pair_start (b) : A.start b = (b / A.w / 2 * 2) * A.w := by
  unfold start; rw [Nat.mul_assoc]

private theorem mirror_spec (h : A.Good) {b} (hb : b < A.size) (he : A.ext b = true) :
    A.mirror b < A.size ∧ A.ext (A.mirror b) = true ∧ A.start (A.mirror b) = A.start b ∧
    (A.mirror b) / A.w = (if b/A.w%2 = 0 then b/A.w+1 else b/A.w-1) ∧
    (A.mirror b) % A.w = A.w-1-b%A.w ∧ A.mirror (A.mirror b) = b := by
  have hw := h.1
  have hm := h.2
  have hr := A.row_bound h hb
  simp only [ext,decide_eq_true_eq] at he ⊢
  let q := b/A.w
  let q' := if q%2 = 0 then q+1 else q-1
  have hq : q+1 < A.m := he
  have hq₀ : 0 ≤ q/2 := Nat.zero_le _
  have hq₁ : 0 ≤ q'/2 := Nat.zero_le _
  have hq₂ : 0 ≤ q := Nat.zero_le _
  have hq₃ : 0 ≤ q' := Nat.zero_le _
  have hq' : q'+1 < A.m := by dsimp [q']; split_ifs <;> omega
  have hdiv : q'/2 = q/2 := by dsimp [q']; split_ifs <;> omega
  have heq : q+q' = q/2*2+q/2*2+1 := by unfold q'; split <;> omega
  have hmod : b%A.w < A.w := Nat.mod_lt _ hw
  have hqval : q*A.w+b%A.w = b := Nat.div_add_mod' _ _
  have hsum : q*A.w+q'*A.w = A.start b + A.start b + A.w := by
    rw [← Nat.add_mul,heq,Nat.add_mul,Nat.add_mul,one_mul,A.pair_start]
  have eq : A.mirror b = q'*A.w+(A.w-1-b%A.w) := by unfold mirror; omega
  obtain ⟨hu,hv⟩ := A.divmod h (show A.w-1-b%A.w < A.w by omega) q'
  rw [← eq] at hu hv
  have hs : A.start (A.mirror b) = A.start b := by unfold start; rw [hu,hdiv]
  refine ⟨(Nat.div_lt_iff_lt_mul hw).mp (hu ▸ show q' < A.m by omega), by rw [hu]; omega,
    hs,hu,hv,?_⟩
  rw [mirror,hs,eq]; omega

private theorem mirror_upper (h : A.Good) {b} (hb : b < A.size) (he : A.ext b = true) (s) :
    A.upper s (A.mirror b) = !(A.upper s b) := by
  have hh := (A.mirror_spec h hb he).2.2.2.1
  unfold upper
  rw [hh]; split_ifs <;> simp <;> omega

private theorem next_block (h : A.Good) {b} (hb : b < A.size) (hr : A.right b = true) :
    b + 1 < A.size ∧ (b+1)/A.w = b/A.w ∧ (b+1)%A.w = b%A.w + 1 ∧ A.left (b+1) = true := by
  have he : b%A.w + 1 < A.w := of_decide_eq_true hr
  have hm := A.divmod h he (b/A.w)
  rw [← Nat.add_assoc, Nat.div_add_mod'] at hm
  refine ⟨(Nat.div_lt_iff_lt_mul h.1).mp (hm.1.trans_lt (A.row_bound h hb)),hm.1,hm.2,?_⟩
  simp [left,hm.2]

private theorem prev_block (h : A.Good) {b} (hb : b < A.size) (hl : A.left b = true) :
    0 < b ∧ b-1 < A.size ∧ (b-1)/A.w = b/A.w ∧ A.right (b-1) = true := by
  have he : 0 < b%A.w := of_decide_eq_true hl
  have hw := Nat.mod_lt b h.1
  have hd := Nat.div_add_mod' b A.w
  have eq : b/A.w*A.w+(b%A.w-1) = b-1 := by omega
  have hm := A.divmod h (show b%A.w-1 < A.w by omega) (b/A.w)
  rw [eq] at hm
  refine ⟨by omega,by omega,hm.1,?_⟩
  rw [right,hm.2,decide_eq_true_eq]; omega

private theorem local_wire {s b p} (h : Tile.localSite (A.upper s b) (A.hit s b) p) :
    A.book.next s (128*b+p) = 128*b+Tile.prev (A.upper s b) (A.hit s b) p := by
  obtain ⟨hp,hv,hl⟩ := Tile.local_bound h
  rw [A.next_route _ _ _ hp,route]
  cases hu : A.upper s b <;> simp only [hu] at hv hl ⊢
  · obtain ⟨h₁,h₂⟩ := hl trivial
    simp [hv,h₁.ne',h₂.ne]
  · simp [hv]

private theorem vert_wire {s b} :
    A.book.next s (128*b+Tile.vert (A.upper s b)) =
      128*A.mirror b + Tile.vert (!(A.upper s b)) := by
  rw [A.next_route _ _ _ (by unfold Tile.vert; split <;> decide)]
  simp [route]

private theorem left_wire {s b} (hu : A.upper s b = false) :
    A.book.next s (128*b+0) = if A.left b then 128*(b-1)+120 else 128*b+0 := by
  rw [A.next_route _ _ _ (by decide)]
  simp [route,hu,Tile.vert,Tile.prev,Tile.prevDown]
  rfl

private theorem right_wire {s b} (hu : A.upper s b = false) :
    A.book.next s (128*b+120) = if A.right b then 128*(b+1) else 128*b+120 := by
  rw [A.next_route _ _ _ (by decide)]
  simp [route,hu,Tile.vert,Tile.prev,Tile.prevDown]
  rfl

private theorem site_vert (s) {b} (hb : b < A.size) (he : A.ext b = true) :
    A.book.site s (128*b+Tile.vert (A.upper s b)) :=
  (A.site_iff _ _ _ (by unfold Tile.vert; split <;> decide)).mpr ⟨hb,.inr (.inr ⟨he,rfl⟩)⟩

private theorem site_port {s b p} (hb : b < A.size) (hu : A.upper s b = false)
    (hp : p = 0 ∨ p = 120) : A.book.site s (128*b+p) :=
  (A.site_iff _ _ _ (by omega)).mpr ⟨hb,.inr (.inl ⟨hu,hp⟩)⟩

private theorem site_local {s b p} (hb : b < A.size)
    (hp : Tile.localSite (A.upper s b) (A.hit s b) p) : A.book.site s (128*b+p) :=
  (A.site_iff _ _ _ (Tile.local_bound hp).1).mpr ⟨hb,.inl hp⟩

private theorem next_site (h : A.Good) {s x} (hx : A.book.site s x) :
    A.book.site s (A.book.next s x) := by
  obtain ⟨b,t,hb,_,rfl,hl|⟨hu,rfl|rfl⟩|⟨he,rfl⟩⟩ := A.unpack hx
  · rw [A.local_wire hl]; exact A.site_local hb (Tile.prev_props hl).1
  · rw [A.left_wire hu]; split
    next hleft =>
      obtain ⟨_,hb',he,_⟩ := A.prev_block h hb hleft
      exact A.site_port hb' (by unfold upper; rw [he]; exact hu) (.inr rfl)
    next => exact hx
  · rw [A.right_wire hu]; split
    next hright =>
      obtain ⟨hb',he,_⟩ := A.next_block h hb hright
      exact A.site_port (p := 0) hb' (by unfold upper; rw [he]; exact hu) (.inl rfl)
    next => exact hx
  · rw [A.vert_wire,← A.mirror_upper h hb he]
    exact A.site_vert s (A.mirror_spec h hb he).1 (A.mirror_spec h hb he).2.1

private theorem valid (h : A.Good) (ho : A.book.Ordered) : A.book.Valid := by
  have split_link (s i j) : (A.book.link s i j).2 < 8 := Nat.mod_lt _ (by decide)
  constructor
  · intro s i hi j hj
    have hn := A.next_site h (A.book.site_addr A.narrow hi hj)
    rw [A.book.next_addr A.narrow hi hj] at hn
    have hu := split_link s i j
    unfold Book.site at hn
    rw [show (8 * (A.book.link s i j).1 + (A.book.link s i j).2) / 8 =
          (A.book.link s i j).1 by omega,
        show (8 * (A.book.link s i j).1 + (A.book.link s i j).2) % 8 =
          (A.book.link s i j).2 by omega] at hn
    exact hn
  · intro s i hi j hj k hk l hl he
    have hu := A.book.inj_next ho (A.book.site_addr A.narrow hi hj)
      (A.book.site_addr A.narrow hk hl) (by
        rw [A.book.next_addr A.narrow hi hj,A.book.next_addr A.narrow hk hl,he])
    have hj' := A.narrow s i hi
    have hl' := A.narrow s k hk
    omega

private def Nonalternating (p q r t : ℕ) :=
  (p < r ∧ p < t ∧ q < r ∧ q < t) ∨ (p > r ∧ p > t ∧ q > r ∧ q > t) ∨
  ((p < r ∧ p < t ∧ q > r ∧ q > t) ∨ (q < r ∧ q < t ∧ p > r ∧ p > t)) ∨
  ((r < p ∧ r < q ∧ t > p ∧ t > q) ∨ (t < p ∧ t < q ∧ r > p ∧ r > q)) ∨
  (p = r ∧ q = t) ∨ (p = t ∧ q = r)

private theorem sep_nonalt {p q r t} (h : Nonalternating p q r t) : Book.sep p q r t := by
  unfold Nonalternating at h
  unfold Book.sep Uncrossed
  omega

private theorem sep_symm {p q r t} (h : Book.sep p q r t) : Book.sep r t p q := by
  unfold Book.sep Uncrossed at *
  omega

private def pivot (s : Bool) (b : ℕ) := 128*b + Tile.vert (A.upper s b)

private theorem pivot_bounds (s b) : 128*b+96 ≤ A.pivot s b ∧ A.pivot s b ≤ 128*b+105 := by
  unfold pivot Tile.vert; split <;> omega

private theorem pivot_mono (s) : StrictMono (A.pivot s) := by
  intro b c h
  have := A.pivot_bounds s b
  have := A.pivot_bounds s c
  omega

private theorem in_pair (h : A.Good) (b) : A.start b ≤ b ∧ b < A.start b + 2*A.w := by
  have hu : b / A.w / 2 * 2 ≤ b / A.w := by omega
  have hv : b / A.w + 1 ≤ b / A.w / 2 * 2 + 2 := by omega
  have h₁ := Nat.mul_le_mul_right A.w hu
  have h₂ := Nat.mul_le_mul_right A.w hv
  rw [Nat.add_mul,Nat.add_mul,one_mul] at h₂
  have := Nat.mod_lt b h.1
  have := Nat.div_add_mod' b A.w
  rw [A.pair_start]
  omega

private theorem mirrors_nest (h : A.Good) (s b c) :
    Book.sep (A.pivot s b) (A.pivot s (A.mirror b)) (A.pivot s c) (A.pivot s (A.mirror c)) := by
  have hb := A.in_pair h b
  have hc := A.in_pair h c
  have hn : A.start b = A.start c ∨ A.start b + 2*A.w ≤ A.start c ∨
      A.start c + 2*A.w ≤ A.start b := by
    unfold start
    rcases lt_trichotomy (b/A.w/2) (c/A.w/2) with he|he|he
    · right; left; simpa [Nat.succ_mul] using Nat.mul_le_mul_right (2*A.w) he
    · left; rw [he]
    · right; right; simpa [Nat.succ_mul] using Nat.mul_le_mul_right (2*A.w) he
  apply sep_nonalt
  have tr : Nonalternating b (A.mirror b) c (A.mirror c) := by
    unfold Nonalternating mirror
    rcases hn with he|he|he
    · rw [← he]
      rcases lt_trichotomy b c with hu|hu|hu
      · rcases lt_trichotomy (b+c+1) (A.start b+A.start b+2*A.w) with hq|hq|hq <;>
          first | exact .inr (.inr (.inl (.inl (by omega)))) |
            exact .inr (.inr (.inr (.inr (.inr (by omega))))) |
            exact .inr (.inr (.inr (.inl (.inr (by omega)))))
      · subst c; exact .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
      · rcases lt_trichotomy (b+c+1) (A.start b+A.start b+2*A.w) with hq|hq|hq <;>
          first | exact .inr (.inr (.inr (.inl (.inl (by omega))))) |
            exact .inr (.inr (.inr (.inr (.inr (by omega))))) |
            exact .inr (.inr (.inl (.inr (by omega))))
    · left; omega
    · right; left; omega
  unfold Nonalternating at tr ⊢
  simpa only [gt_iff_lt,(A.pivot_mono s).lt_iff_lt,(A.pivot_mono s).injective.eq_iff] using tr

private def Local (s : Bool) (p q : ℕ) := ∃ b x,
  Tile.localSite (A.upper s b) (A.hit s b) x ∧ p = 128*b+x ∧
    q = 128*b+Tile.prev (A.upper s b) (A.hit s b) x

private def Seam (s : Bool) (p q : ℕ) :=
  (∃ b, A.upper s b = false ∧ (p = 128*b ∨ p = 128*b+120)) ∧
  (∃ b, A.upper s b = false ∧ (q = 128*b ∨ q = 128*b+120)) ∧
  (∃ r, (p = 128*r ∨ p+8 = 128*r) ∧ (q = 128*r ∨ q+8 = 128*r)) ∧
  A.book.next s p = q ∧ A.book.next s q = p

private theorem form (h : A.Good) {s p} (hp : A.book.site s p) :
    A.Local s p (A.book.next s p) ∨ A.Seam s p (A.book.next s p) ∨
      ∃ b, p = A.pivot s b ∧ A.book.next s p = A.pivot s (A.mirror b) := by
  obtain ⟨b,t,hb,_,rfl,hl|⟨hu,rfl|rfl⟩|⟨he,rfl⟩⟩ := A.unpack hp
  · exact .inl ⟨b,_,hl,rfl,A.local_wire hl⟩
  · right; left
    rw [A.left_wire hu]
    split
    next he =>
      obtain ⟨hh,_,hi,hr⟩ := A.prev_block h hb he
      have hp' : A.upper s (b-1) = false := by unfold upper; rw [hi]; exact hu
      refine ⟨⟨b,hu,.inl rfl⟩,⟨b-1,hp',.inr rfl⟩,⟨b,.inl rfl,.inr (by omega)⟩,?_,?_⟩
      · simp only [A.left_wire hu,he,↓reduceIte]
      · rw [A.right_wire hp',hr]; simp [Nat.sub_add_cancel hh]
    next he =>
      have hw : A.book.next s (128*b+0) = 128*b+0 := by rw [A.left_wire hu]; simp [he]
      exact ⟨⟨b,hu,.inl rfl⟩,⟨b,hu,.inl rfl⟩,⟨b,.inl rfl,.inl rfl⟩,hw,hw⟩
  · right; left
    rw [A.right_wire hu]
    split
    next he =>
      obtain ⟨_,hi,_,hl⟩ := A.next_block h hb he
      have hp' : A.upper s (b+1) = false := by unfold upper; rw [hi]; exact hu
      refine ⟨⟨b,hu,.inr rfl⟩,⟨b+1,hp',.inl rfl⟩,⟨b+1,.inr (by omega),.inl rfl⟩,?_,?_⟩
      · rw [A.right_wire hu,he]; rfl
      · simpa [hl] using A.left_wire hp'
    next he =>
      have hw : A.book.next s (128*b+120) = 128*b+120 := by rw [A.right_wire hu]; simp [he]
      exact ⟨⟨b,hu,.inr rfl⟩,⟨b,hu,.inr rfl⟩,⟨b+1,.inr (by omega),.inr (by omega)⟩,hw,hw⟩
  · exact .inr (.inr ⟨b,rfl,by rw [A.vert_wire,← A.mirror_upper h hb he]; rfl⟩)

private theorem sep_local {s p q r t} (h : A.Local s p q) (h' : A.Local s r t) :
    Book.sep p q r t := by
  obtain ⟨b,x,hx,rfl,rfl⟩ := h
  obtain ⟨c,y,hy,rfl,rfl⟩ := h'
  by_cases he : b = c
  · subst c
    have hn := Tile.no_cross hx hy
    unfold Book.sep Uncrossed at hn ⊢
    omega
  · apply sep_nonalt
    have hx₁ := (Tile.local_bound hx).1
    have hx₂ := (Tile.local_bound (Tile.prev_props hx).1).1
    have hy₁ := (Tile.local_bound hy).1
    have hy₂ := (Tile.local_bound (Tile.prev_props hy).1).1
    rcases lt_trichotomy b c with h₁|h₁|h₁
    · left; omega
    · contradiction
    · right; left; omega

private theorem sep_local_vert {s p q} (h : A.Local s p q) (b c) :
    Book.sep p q (A.pivot s b) (A.pivot s c) := by
  have split (r) : (p < A.pivot s r ∧ q < A.pivot s r) ∨
      (p > A.pivot s r ∧ q > A.pivot s r) := by
    obtain ⟨k,x,hx,rfl,rfl⟩ := h
    have hx' := Tile.prev_props hx
    have h₁ := Tile.local_bound hx
    have h₂ := Tile.local_bound hx'.1
    by_cases he : k = r
    · subst k; unfold pivot; omega
    · have := A.pivot_bounds s r; omega
  apply sep_nonalt
  rcases split b with h₁ | h₁ <;> rcases split c with h₂ | h₂
  · exact .inl ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩
  · exact .inr (.inr (.inr (.inl (.inr ⟨h₂.1,h₂.2,h₁.1,h₁.2⟩))))
  · exact .inr (.inr (.inr (.inl (.inl ⟨h₁.1,h₁.2,h₂.1,h₂.2⟩))))
  · exact .inr (.inl ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩)

private theorem sep_local_seam {s p q r t} (h : A.Local s p q) (h' : A.Seam s r t) :
    Book.sep p q r t := by
  obtain ⟨k,x,hx,rfl,rfl⟩ := h
  obtain ⟨⟨b,hb,hb'⟩,⟨c,hc,hc'⟩,⟨u,hu,hv⟩,_⟩ := h'
  have h₁ := Tile.local_bound hx
  have h₂ := Tile.local_bound (Tile.prev_props hx).1
  apply sep_nonalt
  by_cases he : A.upper s k = false
  · have h₃ := h₁.2.2 he
    have h₄ := h₂.2.2 he
    by_cases hk : k < u
    · left; omega
    · right; left; omega
  · have h₃ : k ≠ b := fun eq => he (eq ▸ hb)
    have h₄ : k ≠ c := fun eq => he (eq ▸ hc)
    by_cases hk : k < u
    · left; omega
    · right; left; omega

private theorem sep_seams {s p q r t} (h : A.Seam s p q) (h' : A.Seam s r t) :
    Book.sep p q r t := by
  obtain ⟨_,_,⟨b,hp,hq⟩,h₁,h₂⟩ := h
  obtain ⟨_,_,⟨c,hr,ht⟩,h₃,h₄⟩ := h'
  have hp₁ (he : p = r) : q = t := h₁.symm.trans ((congrArg _ he).trans h₃)
  have hp₂ (he : p = t) : q = r := h₁.symm.trans ((congrArg _ he).trans h₄)
  have hq₁ (he : q = r) : p = t := h₂.symm.trans ((congrArg _ he).trans h₃)
  have hq₂ (he : q = t) : p = r := h₂.symm.trans ((congrArg _ he).trans h₄)
  apply sep_nonalt
  rcases lt_trichotomy b c with he|he|he
  · left; omega
  · subst c
    by_cases hx : p = r
    · exact .inr (.inr (.inr (.inr (.inl ⟨hx,hp₁ hx⟩))))
    · have h₁' : q ≠ t := fun h => hx (hq₂ h)
      by_cases hy : p = t
      · exact .inr (.inr (.inr (.inr (.inr ⟨hy,hp₂ hy⟩))))
      · have h₂' : q ≠ r := fun h => hy (hq₁ h)
        by_cases hlt : p < r
        · left; omega
        · right; left; omega
  · right; left; omega

private theorem sep_seam_vert {s p q} (h : A.Seam s p q) (b c) :
    Book.sep p q (A.pivot s b) (A.pivot s c) := by
  have := A.pivot_bounds s b
  have := A.pivot_bounds s c
  obtain ⟨_,_,⟨k,hp,hq⟩,_⟩ := h
  apply sep_nonalt
  by_cases hb : k ≤ b <;> by_cases hc : k ≤ c
  · left; omega
  · right; right; right; left; right; omega
  · right; right; right; left; left; omega
  · right; left; omega

private theorem ordered (h : A.Good) : A.book.Ordered := by
  intro s p q hp hq
  rcases A.form h hp with h₁|h₁|⟨b,hu,hv⟩ <;>
    rcases A.form h hq with h₂|h₂|⟨c,hw,hz⟩
  · exact A.sep_local h₁ h₂
  · exact A.sep_local_seam h₁ h₂
  · rw [hz,hw]; exact A.sep_local_vert h₁ _ _
  · exact sep_symm (A.sep_local_seam h₂ h₁)
  · exact A.sep_seams h₁ h₂
  · rw [hz,hw]; exact A.sep_seam_vert h₁ _ _
  · rw [hv,hu]; exact sep_symm (A.sep_local_vert h₂ _ _)
  · rw [hv,hu]; exact sep_symm (A.sep_seam_vert h₂ _ _)
  · rw [hv,hu,hz,hw]; exact A.mirrors_nest h s b c

private def graph := number A.book.vertices A.book.arcs

private theorem planar (h : A.Good) : WellFormed A.graph := by
  have ho := A.ordered h
  have hv := A.valid h ho
  exact A.book.well_of_draws hv (A.book.drawing A.narrow hv
    (A.book.nested_of_ordered A.narrow hv ho))

private theorem local_loop {s b l} (hb : b < A.size)
    (hl : l ∈ Tile.groups (A.upper s b) (A.hit s b)) :
    A.book.Loop s (l.map (fun p => 128*b+p)) := by
  obtain ⟨_,hd,hw,hr⟩ := Tile.cluster hl
  have hs (x) (hx : x ∈ l) : Tile.localSite (A.upper s b) (A.hit s b) x :=
    List.mem_flatten.mpr ⟨l,hl,hx⟩
  constructor
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact A.site_local hb (hs x hx)
  · intro p hp q hq he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    rw [hd x hx y hy (by omega)]
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    rw [A.local_wire (hs x hx)]
    exact List.mem_map.mpr ⟨_,hw x hx,rfl⟩
  · intro P hP p hp hu q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    have go (z) (hz : z ∈ l) (he : P (128*b+z)) :
        P (128*b+Tile.prev (A.upper s b) (A.hit s b) z) := by
      rw [← A.local_wire (hs _ hz)]
      exact hP _ (List.mem_map.mpr ⟨z,hz,rfl⟩) he
    have h₁ := go x hx hu
    have h₂ := go _ (hw _ hx) h₁
    have h₃ := go _ (hw _ (hw _ hx)) h₂
    have hy' := hr x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy'
    rcases hy' with rfl|rfl|rfl|rfl <;> assumption

private theorem short_loop (h : A.Good) {s p} (hp : A.book.site s p)
    (he : A.book.next s (A.book.next s p) = p)
    (hd : p / 8 = A.book.next s p / 8 → p = A.book.next s p) :
    A.book.Loop s [p,A.book.next s p] := by
  constructor
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact hp
    · exact A.next_site h hp
  · intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | exact fun _ => rfl | exact hd | exact fun ht => (hd ht.symm).symm
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [he]
  · intro P hP x hx hu y hy
    have hg := hP p (by simp)
    have hr := hP _ (List.mem_cons_of_mem p (List.mem_singleton_self (A.book.next s p)))
    rw [he] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | assumption | exact hg hu | exact hr hu

private def External (s : Bool) (p : ℕ) :=
  A.Seam s p (A.book.next s p) ∨ ∃ b, b < A.size ∧ A.ext b = true ∧ p = A.pivot s b

private theorem external_loop (h : A.Good) {s p} (hp : A.book.site s p) (he : A.External s p) :
    A.book.Loop s [p,A.book.next s p] := by
  apply A.short_loop h hp
  · rcases he with he|⟨b,hb,he,rfl⟩
    · exact he.2.2.2.2
    · have hm := A.mirror_spec h hb he
      unfold pivot
      rw [A.vert_wire,← A.mirror_upper h hb he,A.vert_wire,← A.mirror_upper h hm.1 hm.2.1,
        hm.2.2.2.2.2]
  · rcases he with he|⟨b,hb,he,rfl⟩
    · obtain ⟨_,_,⟨r,h₁,h₂⟩,_⟩ := he
      omega
    · have hm : A.book.next s (A.pivot s b) = A.pivot s (A.mirror b) := by
        unfold pivot; rw [A.vert_wire,← A.mirror_upper h hb he]
      rw [hm]
      unfold pivot Tile.vert; split_ifs <;> omega

private def Conditions (a : ℕ → Bool) :=
  (∀ s b, b < A.size → ∀ l ∈ Tile.groups (A.upper s b) (A.hit s b),
    A.book.One a s (l.map (fun p => 128*b+p))) ∧
  ∀ s p, A.book.site s p → A.External s p → A.book.One a s [p,A.book.next s p]

private theorem graph_iff (h : A.Good) :
    PlanarDegreeTwoDirectedHamiltonianCircuitFeasible A.graph ↔ ∃ a, A.Conditions a := by
  have ho := A.ordered h
  have hv := A.valid h ho
  rw [PlanarDegreeTwoDirectedHamiltonianCircuitFeasible,graph,
    ← tour_number (v := A.book.vertices) (List.nodup_dedup _)
      (List.ne_nil_of_mem (A.book.cap_mem true le_rfl)),
    A.book.tour_iff hv]
  apply exists_congr
  intro a
  constructor
  · intro hc
    constructor
    · intro s b hb l hl
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil l (Tile.cluster hl).1
      exact A.book.one_of_connected A.narrow hv ho hc (A.local_loop hb hl)
        (List.mem_map.mpr ⟨p,hp,rfl⟩)
    · intro s p hp he
      exact A.book.one_of_connected A.narrow hv ho hc (A.external_loop h hp he) (p := p) (by simp)
  · intro ha
    apply A.book.spliced_connected
    apply A.book.splice_of_one A.narrow hv
    intro s p hp
    by_cases he : A.External s p
    · exact ⟨_,List.mem_cons_self,A.external_loop h hp he,ha.2 s p hp he⟩
    obtain ⟨b,t,hb,_,rfl,hl|⟨hu,hp'⟩|⟨he',ht⟩⟩ := A.unpack hp
    · obtain ⟨l,hg,ht⟩ := List.mem_flatten.mp hl
      exact ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,A.local_loop hb hg,ha.1 s b hb l hg⟩
    · rcases A.form h hp with ⟨k,x,hx,hk,_⟩|hs|⟨k,hk,_⟩
      · have hh := Tile.local_bound hx
        have hbk : b = k := by omega
        subst k
        have := hh.2.2 hu
        omega
      · exact (he (.inl hs)).elim
      · have := A.pivot_bounds s k
        omega
    · exact (he (.inr ⟨b,hb,he',by rw [ht]; rfl⟩)).elim

private def lamp (a : ℕ → Bool) (s : Bool) (p : ℕ) :=
  if A.book.on a s (p/8) then 1 else 0

private theorem count_one (l : List ℕ) (hl : l.Nodup) (P : ℕ → Prop) [DecidablePred P] :
    (∃! p, p ∈ l ∧ P p) ↔ (l.map fun p => if P p then 1 else 0).sum = (1 : ℕ) := by
  have hs : (l.map fun p => if P p then 1 else 0).sum =
      (l.filter (fun p => decide (P p))).length := by
    clear hl
    induction l with
    | nil => rfl
    | cons x l ih => by_cases h : P x <;> simp [h,ih,Nat.add_comm]
  rw [hs,← List.toFinset_card_of_nodup (hl.filter _),Finset.card_eq_one]
  constructor
  · rintro ⟨p,⟨hp,hp'⟩,hu⟩
    refine ⟨p,?_⟩
    ext q
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_singleton]
    exact ⟨hu q, fun h => h.symm ▸ (show p ∈ l ∧ P p from ⟨hp,hp'⟩)⟩
  · rintro ⟨p,hp⟩
    have hh (x) : x ∈ l ∧ P x ↔ x = p := by
      simpa using Finset.ext_iff.mp hp x
    exact ⟨p,(hh p).mpr rfl,fun x => (hh x).mp⟩

private theorem local_one (a s b l) (hl : l ∈ Tile.groups (A.upper s b) (A.hit s b)) :
    A.book.One a s (l.map (fun p => 128*b+p)) ↔
      (l.map (fun p => A.lamp a s (128*b+p))).sum = 1 := by
  have hn : l.Nodup :=
    (show ∀ u h, ∀ l ∈ Tile.groups u h, l.Nodup by decide +kernel) _ _ _ hl
  have hnd := hn.map (f := fun p => 128*b+p) (fun _ _ he => Nat.add_left_cancel he)
  change (∃! p, p ∈ l.map (fun p => 128*b+p) ∧ A.book.on a s (p/8)) ↔ _
  rw [count_one _ hnd,List.map_map]
  rfl

private theorem pair_one (a s p q) (hne : p ≠ q) :
    A.book.One a s [p,q] ↔ A.lamp a s p + A.lamp a s q = 1 := by
  change (∃! x, x ∈ [p,q] ∧ A.book.on a s (x/8)) ↔ _
  rw [count_one _ (by simp [hne])]
  simp [lamp]

private theorem pin_one (a s p) : A.book.One a s [p,p] ↔ A.lamp a s p = 1 := by
  suffices (∃! q, q = p ∧ A.book.on a s (q/8)) ↔ A.book.on a s (p/8) by
    simpa [Book.One, Book.marked, lamp] using this
  constructor
  · rintro ⟨x,⟨rfl,hx⟩,_⟩; exact hx
  · exact fun hx => ⟨p,⟨rfl,hx⟩,fun _ h => h.1⟩

/-! ### Logical coordinates of the tiles -/

private def page (r : ℕ) (u : Bool) := if r%2 = 0 then u else !u
private def depth (r : ℕ) (u : Bool) := if page r u then A.m-1-r else r
private def across (c : ℕ) (u : Bool) := if u then A.w-1-c else c
private def block (r c : ℕ) (u : Bool) := A.depth r u * A.w + A.across c u
private def index (r c t : ℕ) :=
  16 * (r*A.w + A.across c (page r false)) + if page r false then 15-t else t
private abbrev Values := ℕ → ℕ → ℕ → ℕ
private def readBit (a : ℕ → Bool) : Values := fun r c t =>
  if a (A.index r c t) = page r true then 1 else 0
private def writeBits (v : Values) (i : ℕ) : Bool :=
  let b := i / 16
  let r := b / A.w
  let t := if page r false then 15-i%16 else i%16
  if v r (A.across (b%A.w) (page r false)) t = 1 then page r true else page r false

private theorem page_inv (r u) : page r (page r u) = u := by
  unfold page; split <;> simp

private theorem across_lt {c} (hc : c < A.w) (u) : A.across c u < A.w := by
  unfold across; split <;> omega

private theorem across_inv {c} (hc : c < A.w) (u) : A.across (A.across c u) u = c := by
  cases u <;> simp [across]
  omega

private theorem depth_lt {r} (hr : r < A.m) (u) : A.depth r u < A.m := by
  unfold depth; split <;> omega

private theorem block_dm (h : A.Good) {c} (hc : c < A.w) (r u) :
    A.block r c u / A.w = A.depth r u ∧ A.block r c u % A.w = A.across c u :=
  A.divmod h (A.across_lt hc _) _

private theorem block_lt (h : A.Good) {r c} (hr : r < A.m) (hc : c < A.w) (u) :
    A.block r c u < A.size := (Nat.div_lt_iff_lt_mul h.1).mp
      ((A.block_dm h hc r u).1.trans_lt (A.depth_lt hr u))

private theorem block_upper (h : A.Good) {r c} (hr : r < A.m) (hc : c < A.w) (u) :
    A.upper (page r u) (A.block r c u) = u := by
  have hm := h.2
  have he : A.depth r u % 2 = r % 2 := by unfold depth; split <;> omega
  rw [upper,(A.block_dm h hc r u).1,he]
  exact page_inv r u

private theorem block_hit (h : A.Good) {r c} (hr : r < A.m) (hc : c < A.w) (u) :
    A.hit (page r u) (A.block r c u) = A.bit r c := by
  obtain ⟨hd,he⟩ := A.block_dm h hc r u
  have hu := A.block_upper h hr hc u
  have hc' : A.col (page r u) (A.block r c u) = c := by
    rw [col,hu,he]; exact A.across_inv hc u
  rw [hit,hc',row,hd,depth]
  split <;> congr 1
  omega

private theorem decode_block (h : A.Good) {s b} (hb : b < A.size) :
    A.row s b < A.m ∧ A.col s b < A.w ∧ page (A.row s b) (A.upper s b) = s ∧
      A.block (A.row s b) (A.col s b) (A.upper s b) = b := by
  have hr := A.row_bound h hb
  have hm := h.2
  have hw := Nat.mod_lt b h.1
  have he : A.row s b % 2 = b/A.w%2 := by unfold row; split <;> omega
  have hp : page (A.row s b) (A.upper s b) = s := by
    rw [page,he,upper]; split <;> simp
  have hd : A.depth (A.row s b) (A.upper s b) = b/A.w := by
    rw [depth,hp,row]
    split
    · exact Nat.sub_sub_self (Nat.le_sub_one_of_lt hr)
    · rfl
  refine ⟨by unfold row; split <;> omega,A.across_lt hw _,hp,?_⟩
  rw [block,hd,show A.col s b = A.across (b%A.w) (A.upper s b) from rfl,
    A.across_inv hw, Nat.div_add_mod']

private theorem reflection {r} (hr : r < A.m) :
    (A.m-1-r)*A.w+r*A.w+A.w = A.size := by
  conv => lhs; rhs; rw [← one_mul A.w]
  rw [← Nat.add_mul,← Nat.add_mul,show A.m-1-r+r+1 = A.m by omega]; rfl

private theorem block_pos {r c t} (hr : r < A.m) (hc : c < A.w) (ht : t < 16) (u) :
    A.book.pos (page r u) (16*A.block r c u + (if u then 15-t else t)) = A.index r c t := by
  have := A.reflection hr
  cases u <;> by_cases he : r%2 = 0 <;>
    simp [Book.pos,Book.rev,book,index,block,depth,page,across,he] <;> omega

private theorem read_write (h : A.Good) {v : Values} {r c t}
    (hc : c < A.w) (ht : t < 16) (hv : v r c t ≤ 1) :
    A.readBit (A.writeBits v) r c t = v r c t := by
  let u := page r false
  have hd := A.divmod h (A.across_lt hc u) r
  have ht' : (if u then 15-t else t) < 16 := by split <;> omega
  have h₁ : A.index r c t / 16 = r*A.w + A.across c u := by
    change (16 * (r*A.w + A.across c u) + (if u then 15-t else t))/16 = _; omega
  have h₂ : A.index r c t % 16 = if u then 15-t else t := by
    change (16 * (r*A.w + A.across c u) + (if u then 15-t else t))%16 = _; omega
  have h₃ : (if u then 15-A.index r c t%16 else A.index r c t%16) = t := by
    rw [h₂]; split <;> omega
  have h₄ : page r false ≠ page r true := by unfold page; split <;> decide
  dsimp [u] at h₁ hd h₃
  simp only [readBit,writeBits,h₁,hd.1,hd.2,A.across_inv hc,h₃]
  by_cases he : v r c t = 1
  · simp [he]
  · simp [he,h₄]; omega

private theorem lamp_block (a : ℕ → Bool) {r c p} (hr : r < A.m) (hc : c < A.w)
    (hp : p < 128) (u : Bool) :
    A.lamp a (page r u) (128*A.block r c u+p) =
      if u then A.readBit a r c (15-p/8) else 1-A.readBit a r c (p/8) := by
  let t := if u then 15-p/8 else p/8
  have ht : t < 16 := by unfold t; split <;> omega
  have hh : (128*A.block r c u+p)/8 = 16*A.block r c u + (if u then 15-t else t) := by
    unfold t; split <;> omega
  change (if a (A.book.pos (page r u) ((128*A.block r c u+p)/8)) = page r u then 1 else 0) = _
  rw [hh,A.block_pos hr hc ht]
  cases u
  · simp only [t,Bool.false_eq_true,↓reduceIte,readBit]
    cases a (A.index r c (p/8)) <;> by_cases ho : r%2 = 0 <;> simp [page,ho]
  · rfl

private def lit (f : ℕ → ℕ) (u : Bool) (p : ℕ) :=
  if u then f (15 - p/8) else 1 - f (p/8)

private def LocalTests (f : ℕ → ℕ) (hit : Bool) :=
  ∀ u, ∀ l ∈ Tile.groups u hit, (l.map (lit f u)).sum = 1

private def Cell (f : ℕ → ℕ) (hit : Bool) :=
  (∀ t, t < 16 → f t ≤ 1) ∧ LocalTests f hit

private theorem cell_out {f hit} (h : Cell f hit) :
    f 14 + f 15 = 1 ∧ f 12 = f 2 ∧ f 14 = f 0 + if hit then f 2 else 0 := by
  obtain ⟨hb,hl⟩ := h
  have b₀ := hb 0 (by decide)
  have b₅ := hb 5 (by decide)
  have b₇ := hb 7 (by decide)
  have b₉ := hb 9 (by decide)
  have b₁₁ := hb 11 (by decide)
  have hd := hl false
  have hu := hl true
  cases hit <;> norm_num [Tile.groups,lit] at hd hu ⊢ <;> omega

private def values (n w : ℕ) (hit : Bool) : ℕ → ℕ :=
  let u := n + w - 1
  let v := n-u
  let x := 1-(n+w)
  let z := w-u
  let r := w + if hit then n else 0
  fun t => [w,1-w,n,1-n,u,1-u,v,1-v,x,1-x,z,1-z,n,1-n,r,1-r].getD t 0

private theorem values_cell {n w : ℕ} {hit : Bool} (hn : n ≤ 1)
    (hw : w + (if hit then n else 0) ≤ 1) : Cell (values n w hit) hit := by
  have hv : w ≤ 1 := by omega
  have check : ∀ n w : Fin 2, ∀ h : Bool, w.val + (if h then n.val else 0) ≤ 1 →
      (∀ i : Fin 16, values n.val w.val h i.val ≤ 1) ∧
      ∀ u, ∀ l ∈ Tile.groups u h, (l.map (lit (values n.val w.val h) u)).sum = 1 := by
    decide +kernel
  obtain ⟨h₁,h₂⟩ := check ⟨n,by omega⟩ ⟨w,by omega⟩ hit hw
  exact ⟨fun t ht => h₁ ⟨t,ht⟩,h₂⟩

private theorem local_iff (h : A.Good) (a : ℕ → Bool) :
    (∀ s b, b < A.size → ∀ l ∈ Tile.groups (A.upper s b) (A.hit s b),
      A.book.One a s (l.map (fun p => 128*b+p))) ↔
    ∀ r < A.m, ∀ c < A.w, Cell (A.readBit a r c) (A.bit r c) := by
  have he (r c) (hr : r < A.m) (hc : c < A.w) (u : Bool) (l : List ℕ)
      (hl : l ∈ Tile.groups u (A.bit r c)) :
      A.book.One a (page r u) (l.map (fun p => 128*A.block r c u+p)) ↔
        (l.map (lit (A.readBit a r c) u)).sum = 1 := by
    rw [A.local_one _ _ _ _ (by rw [A.block_upper h hr hc,A.block_hit h hr hc]; exact hl)]
    suffices l.map (fun p => A.lamp a (page r u) (128*A.block r c u+p)) =
        l.map (lit (A.readBit a r c) u) by rw [this]
    apply List.map_congr_left
    intro p hp
    have hm : Tile.localSite u (A.bit r c) p := List.mem_flatten.mpr ⟨l,hl,hp⟩
    exact A.lamp_block a hr hc (Tile.local_bound hm).1 u
  constructor
  · intro hl r hr c hc
    refine ⟨fun t _ => by unfold readBit; split <;> decide,?_⟩
    intro u l hg
    apply (he r c hr hc u l hg).mp
    apply hl _ _ (A.block_lt h hr hc u)
    rwa [A.block_upper h hr hc,A.block_hit h hr hc]
  · intro hl s b hb l hg
    obtain ⟨hr,hc,hs,he'⟩ := A.decode_block (s := s) h hb
    have hh := (he _ _ hr hc (A.upper s b) l hg).mpr
      ((hl _ hr _ hc).2 (A.upper s b) _ hg)
    simpa only [hs,he'] using hh

private def Ports (v : Values) : Prop :=
  ∀ r < A.m, ∀ c < A.w,
    (c = 0 → v r c 0 = 0) ∧ (c+1 = A.w → v r c 14 = 1) ∧
    (c + 1 < A.w → v r c 14 = v r (c+1) 0) ∧
    (r + 1 < A.m → v r c 12 = v (r+1) c 2)

private def TestAt (a : ℕ → Bool) (s : Bool) (p : ℕ) :=
  A.book.One a s [p,A.book.next s p]

private theorem test_rev {a s p q} (hp : A.book.next s p = q) (hq : A.book.next s q = p) :
    A.TestAt a s p ↔ A.TestAt a s q := by
  unfold TestAt
  rw [hp,hq]
  simp only [Book.One,List.mem_cons,List.not_mem_nil,or_false,or_comm (b := _ = q)]

private theorem has_port (h : A.Good) {b s t} (hb : b < A.size)
    (hu : A.upper s b = false) (ht : t = 0 ∨ t = 120) : A.External s (128*b+t) := by
  rcases A.form h (A.site_port hb hu ht) with ⟨k,x,hx,hk,_⟩|he|⟨k,hk,_⟩
  · have hh := Tile.local_bound hx
    have hbk : b = k := by omega
    subst k
    have := hh.2.2 hu
    omega
  · exact .inl he
  · have := A.pivot_bounds s k; omega

private theorem page_next (r : ℕ) : page (r+1) true = page r false := by
  unfold page; split_ifs <;> first | rfl | omega

private theorem extent (h : A.Good) {r c} (hr : r < A.m) (hc : c < A.w) (u) :
    A.ext (A.block r c u) = true ↔ (if u then 0 < r else r + 1 < A.m) := by
  have hm := h.2
  rw [ext,decide_eq_true_eq,(A.block_dm h hc r u).1]
  cases u <;> by_cases hr' : r%2 = 0 <;> simp [depth,page,hr'] <;> omega

private theorem mirror_block (h : A.Good) {r c} (hr : r + 1 < A.m) (hc : c < A.w) :
    A.mirror (A.block r c false) = A.block (r+1) c true := by
  have hr' : r < A.m := by omega
  have he : A.ext (A.block r c false) = true := (A.extent h hr' hc false).mpr hr
  obtain ⟨_,_,_,hq,hx,_⟩ := A.mirror_spec h (A.block_lt h hr' hc _) he
  obtain ⟨hq',hx'⟩ := A.block_dm h hc r false
  rw [hq'] at hq
  rw [hx'] at hx
  have hm := h.2
  have hq'' : A.mirror (A.block r c false)/A.w = A.depth (r+1) true := by
    rw [hq,depth,depth,page_next]
    by_cases h₀ : r%2 = 0
    · simp [page,h₀]
    · have h₁ : (A.m-1-r)%2 ≠ 0 := by omega
      simp only [page,h₀,h₁,Bool.not_false,↓reduceIte]
      omega
  rw [← Nat.div_add_mod' (A.mirror (A.block r c false)) A.w,hq'',hx,block]; rfl

private theorem vertical_link (h : A.Good) {r c} (hr : r + 1 < A.m) (hc : c < A.w) :
    A.book.next (page r false) (128*A.block r c false+96) = 128*A.block (r+1) c true+105 ∧
    A.book.next (page r false) (128*A.block (r+1) c true+105) = 128*A.block r c false+96 := by
  have hr' : r < A.m := by omega
  have hs := A.block_upper h hr' hc false
  have ht := A.block_upper h hr hc true
  rw [page_next] at ht
  have hv := A.vert_wire (s := page r false) (b := A.block r c false)
  have hw := A.vert_wire (s := page r false) (b := A.block (r+1) c true)
  have he : A.ext (A.block r c false) = true := (A.extent h hr' hc false).mpr hr
  have hb := (A.mirror_spec h (A.block_lt h hr' hc _) he).2.2.2.2.2
  rw [A.mirror_block h hr hc] at hb
  rw [hs,A.mirror_block h hr hc] at hv
  rw [ht,hb] at hw
  exact ⟨hv,hw⟩

private theorem horiz_link (h : A.Good) {r c} (hr : r < A.m) (hc : c + 1 < A.w) :
    A.book.next (page r false) (128*A.block r c false+120) = 128*A.block r (c+1) false+0 ∧
    A.book.next (page r false) (128*A.block r (c+1) false+0) = 128*A.block r c false+120 := by
  have hc' : c < A.w := by omega
  rw [A.right_wire (A.block_upper h hr hc' false), A.left_wire (A.block_upper h hr hc false),
    right,left,(A.block_dm h hc' r false).2,(A.block_dm h hc r false).2]
  simp [across,hc,block,Nat.add_assoc]

private def Tiles (v : Values) := ∀ r < A.m, ∀ c < A.w, Cell (v r c) (A.bit r c)

private theorem west_test (h : A.Good) (a) {r c} (hr : r < A.m) (hc : c < A.w) (hw : c = 0) :
    A.TestAt a (page r false) (128*A.block r c false+0) ↔ A.readBit a r c 0 = 0 := by
  rw [TestAt,A.left_wire (A.block_upper h hr hc false)]
  have hl : A.left (A.block r c false) = false := by
    rw [left,(A.block_dm h hc r false).2]; simp [across,hw]
  rw [hl]
  simp only [Bool.false_eq_true,↓reduceIte,A.pin_one]
  rw [A.lamp_block a hr hc (show 0 < 128 by decide)]
  simp; omega

private theorem east_test (h : A.Good) {a} (ha : A.Tiles (A.readBit a))
    {r c} (hr : r < A.m) (hc : c < A.w) :
    A.TestAt a (page r false) (128*A.block r c false+120) ↔
      (c+1 = A.w → A.readBit a r c 14 = 1) ∧
      (c + 1 < A.w → A.readBit a r c 14 = A.readBit a r (c+1) 0) := by
  have hu := (cell_out (ha r hr c hc)).1
  rcases Nat.eq_or_lt_of_le hc with hlast|hnext
  · have hw : A.right (A.block r c false) = false := by
      rw [right,(A.block_dm h hc r false).2]; simp [across]; omega
    rw [TestAt,A.right_wire (A.block_upper h hr hc false),hw]
    simp only [Bool.false_eq_true,↓reduceIte,A.pin_one]
    rw [A.lamp_block a hr hc (show 120 < 128 by decide)]
    norm_num; omega
  · change c + 1 < A.w at hnext
    have he := (A.horiz_link h hr hnext).1
    rw [TestAt,he,A.pair_one _ _ _ _ (by omega),
      A.lamp_block a hr hc (show 120 < 128 by decide),
      A.lamp_block a hr hnext (show 0 < 128 by decide)]
    have hv := (ha _ hr _ hnext).1 0 (by decide)
    norm_num; omega

private theorem south_test (h : A.Good) {a} (ha : A.Tiles (A.readBit a)) {r c}
    (hr : r + 1 < A.m) (hc : c < A.w) :
    A.TestAt a (page r false) (128*A.block r c false+96) ↔
      A.readBit a r c 12 = A.readBit a (r+1) c 2 := by
  have hr' : r < A.m := by omega
  have he := (A.vertical_link h hr hc).1
  rw [TestAt,he,A.pair_one _ _ _ _ (by omega),
    A.lamp_block a hr' hc (show 96 < 128 by decide)]
  have ht := A.lamp_block a hr hc (show 105 < 128 by decide) true
  rw [page_next] at ht
  rw [ht]
  have hv := (ha _ hr' _ hc).1 12 (by decide)
  norm_num; omega

private theorem conditions_iff (h : A.Good) (a) :
    A.Conditions a ↔ A.Tiles (A.readBit a) ∧ A.Ports (A.readBit a) := by
  rw [Conditions,A.local_iff h]
  refine and_congr_right fun ha => ?_
  constructor
  · intro H r hr c hc
    have hb := A.block_lt h hr hc false
    have hu := A.block_upper h hr hc false
    have hw := H _ _ (A.site_port hb hu (.inl rfl)) (A.has_port h hb hu (.inl rfl))
    have he := H _ _ (A.site_port hb hu (.inr rfl)) (A.has_port h hb hu (.inr rfl))
    obtain ⟨he₁,he₂⟩ := (A.east_test h ha hr hc).mp he
    refine ⟨fun hc' => (A.west_test h a hr hc hc').mp hw,he₁,he₂,?_⟩
    intro hr'
    have hx : A.ext (A.block r c false) = true := (A.extent h hr hc false).mpr hr'
    have hh := H _ _ (A.site_vert (page r false) hb hx) (.inr ⟨_,hb,hx,rfl⟩)
    rw [hu] at hh
    exact (A.south_test h ha hr' hc).mp hh
  · intro H s p hp he
    change A.TestAt a s p
    rcases he with ⟨⟨b,hu,hb⟩,_⟩|⟨b,hb,he,rfl⟩
    · have hs : b < A.size := by
        have hh := hp.1
        change p/8 < 16*A.size at hh
        omega
      obtain ⟨hr,hc,hs',hb'⟩ := A.decode_block (s := s) h hs
      rw [hu] at hs' hb'
      let r := A.row s b
      let c := A.col s b
      have hh := H r hr c hc
      have hw : ∀ i, i < A.w → A.TestAt a (page r false) (128*A.block r i false+120) := by
        intro i hi
        exact (A.east_test h ha hr hi).mpr ⟨(H r hr i hi).2.1,(H r hr i hi).2.2.1⟩
      rcases hb with rfl|rfl
      · suffices A.TestAt a (page r false) (128*A.block r c false+0) by
          simpa only [r,c,hs',hb',Nat.add_zero] using this
        by_cases hz : c = 0
        · exact (A.west_test h a hr hc hz).mpr (hh.1 hz)
        · have hc' : c-1+1 = c := by omega
          obtain ⟨h₁,h₂⟩ := A.horiz_link h hr (show c-1+1 < A.w by omega)
          rw [hc'] at h₁ h₂
          exact (A.test_rev h₁ h₂).mp (hw _ (by omega))
      · simpa only [r,c,hs',hb'] using hw c hc
    · obtain ⟨hr,hc,hs',hb'⟩ := A.decode_block (s := s) h hb
      let r := A.row s b
      let c := A.col s b
      have ht := A.extent h hr hc (A.upper s b)
      rw [hb'] at ht
      have hh := ht.mp he
      have hv (i) (hi : i+1 < A.m) : A.TestAt a (page i false) (128*A.block i c false+96) :=
        (A.south_test h ha hi hc).mpr ((H i (by omega) c hc).2.2.2 hi)
      unfold pivot
      cases hu : A.upper s b
      · rw [hu] at hs' hb' hh
        simpa only [r,c,hs',hb',Tile.vert,Bool.false_eq_true,↓reduceIte] using hv r hh
      · rw [hu] at hs' hb' hh
        have hpos : 0 < r := hh
        have hr' : r-1+1 = r := by omega
        obtain ⟨h₁,h₂⟩ := A.vertical_link h (show r-1+1 < A.m by omega) hc
        have he' := (A.test_rev h₁ h₂ (a := a)).mp (hv _ (by omega))
        rw [← page_next,hr'] at he'
        simpa only [r,c,hs',hb',Tile.vert,↓reduceIte] using he'

private def total (x : ℕ → ℕ) (r c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range c, if A.bit r j then x j else 0

private def CountableRows : Prop :=
  ∃ x : ℕ → ℕ, (∀ c < A.w, x c ≤ 1) ∧ ∀ r < A.m, A.total x r A.w = 1

private theorem total_succ (x r c) : A.total x r (c+1) = A.total x r c +
    (if A.bit r c then x c else 0) := by rw [total,Finset.sum_range_succ]; rfl

private theorem read_rows (h : A.Good) {v : Values} (hc : A.Tiles v) (hp : A.Ports v) :
    A.CountableRows := by
  have hm : 0 < A.m := by have := h.2; omega
  let x := fun c => v 0 c 2
  have hv (r c) (hr : r < A.m) (hw : c < A.w) : v r c 2 = x c := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have hr' : r < A.m := by omega
      rw [← (hp r hr' c hw).2.2.2 hr,(cell_out (hc r hr' c hw)).2.1,ih hr']
  refine ⟨x,fun c hw => (hc 0 hm c hw).1 2 (by decide),?_⟩
  intro r hr
  have hw (c) (ht : c < A.w) : A.total x r c = v r c 0 := by
    induction c with
    | zero => rw [(hp _ hr _ ht).1 rfl]; simp [total]
    | succ c ih =>
      have ht' : c < A.w := by omega
      rw [A.total_succ,ih ht',← (hp _ hr _ ht').2.2.1 ht,(cell_out (hc _ hr _ ht')).2.2,
        hv _ _ hr ht']
  have hlast : A.w-1 < A.w := by have := h.1; omega
  have he : A.w-1+1 = A.w := Nat.sub_add_cancel h.1
  have ht := (hp r hr _ hlast).2.1 he
  rw [(cell_out (hc _ hr _ hlast)).2.2,hv _ _ hr hlast,← hw _ hlast,← A.total_succ,he] at ht
  exact ht

private theorem cell_congr {f g : ℕ → ℕ} {hit} (h : Cell f hit)
    (he : ∀ t < 16, f t = g t) : Cell g hit := by
  refine ⟨fun t ht => by rw [← he _ ht]; exact h.1 t ht,?_⟩
  intro u l hl
  suffices l.map (lit g u) = l.map (lit f u) by rw [this]; exact h.2 _ _ hl
  apply List.map_congr_left
  intro p hp
  have hx : Tile.localSite u hit p := List.mem_flatten.mpr ⟨l,hl,hp⟩
  have := (Tile.local_bound hx).1
  unfold lit; split <;> exact (by rw [he _ (by omega)])

private theorem write_rows (h : A.Good) (hs : A.CountableRows) :
    ∃ a, A.Tiles (A.readBit a) ∧ A.Ports (A.readBit a) := by
  obtain ⟨x,hx,hrow⟩ := hs
  let v : Values := fun r c => values (x c) (A.total x r c) (A.bit r c)
  have ht : A.Tiles v := by
    intro r hr c hc
    apply values_cell (hx _ hc)
    rw [← A.total_succ]
    calc
      A.total x r (c+1) ≤ A.total x r A.w := Finset.sum_le_sum_of_subset (Finset.range_mono hc)
      _ = 1 := hrow r hr
  let a := A.writeBits v
  have he (r c t) (hr : r < A.m) (hc : c < A.w) (ht' : t < 16) :
      A.readBit a r c t = v r c t := A.read_write h hc ht' ((ht r hr c hc).1 _ ht')
  refine ⟨a,fun r hr c hc => cell_congr (ht _ hr _ hc) (fun t h₁ => (he r c t hr hc h₁).symm),?_⟩
  intro r hr c hc
  have hrgt : A.readBit a r c 14 = A.total x r (c+1) := by
    rw [he _ _ _ hr hc (by decide),A.total_succ]; rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro h₀
    rw [he _ _ _ hr hc (by decide)]
    change A.total x r c = 0
    simp [total,h₀]
  · intro hw; rw [hrgt,hw,hrow r hr]
  · intro hw; rw [hrgt,he _ _ _ hr hw (by decide)]; rfl
  · intro hm; rw [he _ _ _ hr hc (by decide),he _ _ _ hm hc (by decide)]; rfl

private theorem graph_count (h : A.Good) :
    WellFormed A.graph ∧ (PlanarDegreeTwoDirectedHamiltonianCircuitFeasible A.graph ↔
      A.CountableRows) := by
  refine ⟨A.planar h,?_⟩
  rw [A.graph_iff h]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨ht,hp⟩ := (A.conditions_iff h a).mp ha
    exact A.read_rows h ht hp
  · intro hs
    obtain ⟨a,ha⟩ := A.write_rows h hs
    exact ⟨a,(A.conditions_iff h a).mpr ha⟩

end Board

/-! ### Exact hitting set

Append a row containing one fresh element and duplicate the original rows. Thus the height is
odd and there is at least one column even for the empty family. Only the labels occurring in
this padded list need a column; the binary universe bound need not be polynomially small.
-/

open ExactHittingSet (ExactHittingSetInstance ExactHittingSetFeasible exactHittingSetDec)

private abbrev Family := List (List ℕ)
private abbrev Instance := PlanarDegreeTwoDirectedHamiltonianCircuitInstance

private def rows (i : ExactHittingSetInstance) : Family := i.2 ++ i.2 ++ [[i.1]]
private def cols (L : Family) : List ℕ := L.flatten.dedup

private def array (L : Family) : Board where
  m := L.length
  w := (cols L).length
  bit r c := (L.getD r []).contains ((cols L).getD c 0)

private def legal (i : ExactHittingSetInstance) : Bool :=
  i.2.all fun s => decide (s.dedup.length = s.length) && s.all (fun x => decide (x < i.1))

private def emit (i : ExactHittingSetInstance) : Instance :=
  if legal i then (array (rows i)).graph else (0,[])

private theorem legal_iff (i) : legal i ↔ ExactHittingSet.WellFormed i := by
  simp [legal,List.all_eq_true,← List.nodup_iff_length_dedup_eq,ExactHittingSet.WellFormed]

private theorem good_rows (i) : (array (rows i)).Good := by
  constructor
  · change 0 < (cols (rows i)).length
    apply List.length_pos_of_mem (a := i.1)
    simp [cols,rows]
  · change (rows i).length % 2 = 1
    simp [rows]; omega

private theorem mem_rows {i : ExactHittingSetInstance} {s} :
    s ∈ rows i ↔ s ∈ i.2 ∨ s = [i.1] := by simp [rows]

private theorem pad_iff {i} (h : ExactHittingSet.WellFormed i) : ExactHittingSetFeasible i ↔
    ∃ W : Finset ℕ, ∀ s ∈ rows i, (s.filter (· ∈ W)).length = 1 := by
  constructor
  · rintro ⟨W,_,hw⟩
    refine ⟨insert i.1 W,?_⟩
    intro s hs
    rcases mem_rows.mp hs with hm|rfl
    · have he : s.filter (· ∈ insert i.1 W) = s.filter (· ∈ W) := by
        apply List.filter_congr
        intro x hx
        simp [((h s hm).2 x hx).ne]
      rw [he,hw s hm]
    · simp
  · rintro ⟨W,hw⟩
    refine ⟨W.filter (· < i.1), fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
    intro s hs
    have he : s.filter (· ∈ W.filter (· < i.1)) = s.filter (· ∈ W) := by
      apply List.filter_congr
      intro x hx
      simp [(h s hs).2 x hx]
    rw [he,hw s (mem_rows.mpr (.inl hs))]

private theorem row_value {L : Family} {r} (hr : r < L.length)
    (hd : (L.getD r []).Nodup) (x : ℕ → ℕ) (W : Finset ℕ)
    (hx : ∀ c < (cols L).length, x c = if (cols L).getD c 0 ∈ W then 1 else 0) :
    (array L).total x r (array L).w = ((L.getD r []).filter (· ∈ W)).length := by
  let v := cols L
  have hv : v.Nodup := List.nodup_dedup _
  have hall {a} (ha : a ∈ L.getD r []) : a ∈ v := by
    have hs : L.getD r [] ∈ L := by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem _
    exact List.mem_dedup.mpr (List.mem_flatten.mpr ⟨_,hs,ha⟩)
  rw [Board.total,← Finset.sum_filter,← List.toFinset_card_of_nodup (hd.filter _),
    List.toFinset_filter,Finset.card_filter]
  apply Finset.sum_bij (fun c _ => v.getD c 0)
  · intro c hc
    exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (Finset.mem_filter.mp hc).2)
  · intro j hj k hk he
    have h₁ : j < v.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have h₂ : k < v.length := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [List.getD_eq_getElem _ _ h₁,List.getD_eq_getElem _ _ h₂] at he
    rw [← get_idx hv j h₁,← get_idx hv k h₂,he]
  · intro a ha
    have hs := List.mem_toFinset.mp ha
    have hi := List.idxOf_lt_length_of_mem (hall hs)
    have he : v.getD (v.idxOf a) 0 = a := by
      rw [List.getD_eq_getElem _ _ hi,List.getElem_idxOf]
    refine ⟨v.idxOf a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,?_⟩,he⟩
    change (L.getD r []).contains (v.getD (v.idxOf a) 0) = true
    rw [he,List.contains_iff_mem]; exact hs
  · intro c hc
    simpa [v] using hx c (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)

private theorem array_iff {L : Family} (hd : ∀ s ∈ L, s.Nodup) :
    (array L).CountableRows ↔ ∃ W : Finset ℕ, ∀ s ∈ L, (s.filter (· ∈ W)).length = 1 := by
  constructor
  · rintro ⟨x,hx,ht⟩
    let W := (cols L).toFinset.filter (fun a => x ((cols L).idxOf a) = 1)
    have he (c) (hc : c < (cols L).length) :
        x c = if (cols L).getD c 0 ∈ W then 1 else 0 := by
      have hh := hx c hc
      have hv : (cols L).Nodup := List.nodup_dedup _
      simp only [W,List.getD_eq_getElem _ _ hc, Finset.mem_filter,List.mem_toFinset,
        List.getElem_mem,get_idx hv,true_and]
      split <;> omega
    refine ⟨W,?_⟩
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_iff_getElem.mp hs
    have hg : L.getD r [] = L[r] := List.getD_eq_getElem _ _ hr
    have hh := row_value hr (by rw [hg]; exact hd _ hs) x W he
    rw [hg,ht r hr] at hh
    exact hh.symm
  · rintro ⟨W,hw⟩
    let x (c : ℕ) := if (cols L).getD c 0 ∈ W then 1 else 0
    refine ⟨x,fun _ _ => by unfold x; split <;> decide,?_⟩
    intro r hr
    have hs : L.getD r [] ∈ L := by rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem _
    exact (row_value hr (hd _ hs) x W (fun _ _ => rfl)).trans (hw _ hs)

private theorem answer (i) :
    (WellFormed (emit i) ∧ PlanarDegreeTwoDirectedHamiltonianCircuitFeasible (emit i)) ↔
      ExactHittingSet.WellFormed i ∧ ExactHittingSetFeasible i := by
  by_cases he : legal i = true
  · have h := (legal_iff i).mp he
    have hd (s) (hs : s ∈ rows i) : s.Nodup := by
      rcases mem_rows.mp hs with ht|rfl
      · exact (h s ht).1
      · simp
    obtain ⟨hp,hc⟩ := (array (rows i)).graph_count (good_rows i)
    simp only [emit,he,↓reduceIte,hp,true_and,h,hc,array_iff hd,pad_iff h]
  · have hn : ¬ ExactHittingSet.WellFormed i := mt (legal_iff i).mpr he
    simp [emit,he,hn,WellFormed,HamiltonianCycleDirected.WellFormed]

/-! ### Polynomial time on the canonical binary encoding

The list primitives use the frame and index constructions from
`SerializabilityOfDatabaseHistoriesMemNP`. Deduplication keeps exactly the last occurrence
of each element, detected by comparing pairs of indexed entries.
-/

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

section RawLists

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem head_raw : PolyRaw (fun p : List α × α => p.1.headD p.2) := by
  refine ⟨_,polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
    (polyFirstFrame.comp polyFirstFrame),?_⟩
  rintro ⟨l,d⟩
  cases l with
  | nil => simp [PolyRaw.encode_pair,PolyRaw.encode_nil]
  | cons a l =>
    have hn : delimit (bitEncode a) ≠ [] := by
      intro he
      simpa [length_delimit] using congrArg List.length he
    simp [PolyRaw.encode_pair,PolyRaw.encode_cons,hn]

private theorem get_raw {l : α → List β} {j : α → ℕ} (hl : PolyRaw l) (hj : PolyRaw j) (b : β) :
    PolyRaw (fun a => (l a).getD (j a) b) := by
  refine ((((hl.pair hj).comp PolyRaw.dropTakeOne).pair (PolyRaw.const b)).comp head_raw).congr ?_
  intro a
  simp [List.headD_eq_head?_getD,List.head?_eq_getElem?,List.getElem?_drop,
    List.getD_eq_getElem?_getD]

private theorem neg_raw {f : α → Bool} (hf : PolyRaw f) : PolyRaw (fun x => !(f x)) :=
  PolyRaw.boolOp (fun a _ => !a) hf (PolyRaw.const false)

private theorem filter_raw {l : α → List β} {p : α → β → Bool}
    (hl : PolyRaw l) (hp : PolyRaw (fun x : α × β => p x.1 x.2)) :
    PolyRaw (fun a => (l a).filter (p a)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr ?_
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p a b <;> simp [h,ih]

private theorem all_raw {l : α → List β} {p : α → β → Bool}
    (hl : PolyRaw l) (hp : PolyRaw (fun x : α × β => p x.1 x.2)) :
    PolyRaw (fun a => (l a).all (p a)) := by
  have h := filter_raw (p := fun a b => !(p a b)) hl (neg_raw hp)
  refine (((h.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr ?_
  intro a
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff,List.all_eq_true]

private theorem eq_raw : PolyRaw (fun p : ℕ × ℕ => p.1 == p.2) :=
  PolyRaw.natEq.congr (fun _ => Bool.eq_iff_iff.mpr (by simp))

private theorem prod_raw [BEq β] [BEq γ]
    (hu : PolyRaw (fun p : β × β => p.1 == p.2))
    (hv : PolyRaw (fun p : γ × γ => p.1 == p.2)) :
    PolyRaw (fun p : (β × γ) × (β × γ) => p.1 == p.2) := by
  have h₁ : PolyRaw (fun p : (β × γ) × (β × γ) => (p.1.1,p.2.1)) :=
    (PolyRaw.fst.comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst)
  have h₂ : PolyRaw (fun p : (β × γ) × (β × γ) => (p.1.2,p.2.2)) :=
    (PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd)
  exact (PolyRaw.boolOp Bool.and (h₁.comp hu) (h₂.comp hv)).congr fun ⟨⟨_,_⟩,_,_⟩ => rfl

private theorem index_raw [BEq β] (he : PolyRaw (fun p : β × β => p.1 == p.2)) :
    PolyRaw (fun p : List β × β => p.1.idxOf p.2) := by
  have hq : PolyRaw (fun p : (List β × β) × (β × ℕ) => (p.2.1,p.1.2)) :=
    (PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.fst.comp PolyRaw.snd)
  have hf := filter_raw (p := fun p : List β × β => fun q : β × ℕ => q.1 == p.2)
    (PolyRaw.fst.comp PolyRaw.zipIdx) (hq.comp he)
  have hm := PolyRaw.listMap (f := fun _ p => p.2) hf (PolyRaw.snd.comp PolyRaw.snd)
  refine ((hm.pair (PolyRaw.fst.comp PolyRaw.length)).comp head_raw).congr ?_
  rintro ⟨l,x⟩
  simp [List.headD_eq_head?_getD,List.idxOf,List.findIdx_eq_getD_findIdx?,
    List.findIdx?_eq_fst_find?_zipIdx]

private def lastEntry [DecidableEq β] (L : List (β × ℕ)) (x : β × ℕ) : Bool :=
  L.all fun y => !((x.1 == y.1) && decide (x.2 < y.2))

omit [BitstringEncoding β] in
private theorem dedup_index [DecidableEq β] (l : List β) :
    (l.zipIdx.filter (lastEntry l.zipIdx)).map Prod.fst = l.dedup := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let bump (x : β × ℕ) := (x.1,x.2+1)
    have hb : l.zipIdx 1 = l.zipIdx.map bump := List.zipIdx_succ (i := 0)
    let L := (a,0) :: l.zipIdx.map bump
    have he : lastEntry L ∘ bump = lastEntry l.zipIdx := by
      funext x
      simp [lastEntry,L,bump,List.all_map,Function.comp_def]
    have ha : lastEntry L (a,0) = true ↔ a ∉ l := by
      simp only [lastEntry,L,List.all_eq_true,List.mem_cons,List.mem_map]
      constructor
      · intro h hm
        have ht := h (bump (a,l.idxOf a)) (.inr ⟨_,
          List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_idxOf hm),rfl⟩)
        simp [bump] at ht
      · rintro hn q (rfl|⟨⟨b,i⟩,hb',rfl⟩)
        · simp
        · have hh : b ∈ l := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hb')
          have hne : a ≠ b := fun e => hn (e.symm ▸ hh)
          simp [bump,hne]
    rw [List.zipIdx_cons,hb]
    change (L.filter (lastEntry L)).map Prod.fst = _
    have ht : ((l.zipIdx.map bump).filter (lastEntry L)).map Prod.fst = l.dedup := by
      rw [List.filter_map,he,List.map_map]; exact ih
    by_cases hm : a ∈ l
    · have hfalse : lastEntry L (a,0) = false := Bool.eq_false_iff.mpr (mt ha.mp (not_not.mpr hm))
      rw [List.dedup_cons_of_mem hm]
      change (((a,0) :: l.zipIdx.map bump).filter (lastEntry L)).map Prod.fst = _
      simp only [List.filter_cons,hfalse,Bool.false_eq_true,↓reduceIte,ht]
    · rw [List.dedup_cons_of_notMem hm]
      change (((a,0) :: l.zipIdx.map bump).filter (lastEntry L)).map Prod.fst = _
      simp only [List.filter_cons,ha.mpr hm,↓reduceIte,List.map_cons,ht]

private theorem dedup_raw [DecidableEq β] (he : PolyRaw (fun p : β × β => p.1 == p.2)) :
    PolyRaw (fun l : List β => l.dedup) := by
  have ht : PolyRaw (fun z : List (β × ℕ) × (β × ℕ) => lastEntry z.1 z.2) := by
    apply all_raw (p := fun (z : List (β × ℕ) × (β × ℕ)) y =>
      !((z.2.1 == y.1) && decide (z.2.2 < y.2))) PolyRaw.fst
    apply neg_raw
    apply PolyRaw.boolOp Bool.and
    · exact ((PolyRaw.fst.comp PolyRaw.snd_fst).pair (PolyRaw.snd.comp PolyRaw.fst)).comp he
    · exact ((PolyRaw.fst.comp PolyRaw.snd_snd).pair (PolyRaw.snd.comp PolyRaw.snd)).comp
        PolyRaw.natLt
  have hf : PolyRaw (fun L : List (β × ℕ) => L.filter (lastEntry L)) :=
    filter_raw (p := lastEntry) PolyRaw.id ht
  exact (PolyRaw.listMap (f := fun _ p => p.1) (PolyRaw.zipIdx.comp hf)
    (PolyRaw.snd.comp PolyRaw.fst)).congr dedup_index

private theorem eq_if_raw {f g : α → ℕ} {y z : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw (fun x => if f x = g x then y x else z x) :=
  (PolyRaw.ite ((hf.pair hg).comp PolyRaw.natEq) hy hz).congr fun x => by simp

private theorem lt_if_raw {f g : α → ℕ} {y z : α → β}
    (hf : PolyRaw f) (hg : PolyRaw g) (hy : PolyRaw y) (hz : PolyRaw z) :
    PolyRaw (fun x => if f x < g x then y x else z x) :=
  (PolyRaw.ite ((hf.pair hg).comp PolyRaw.natLt) hy hz).congr fun x => by simp

private theorem mod_raw {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => f x % g x) := (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem cases_raw {p : α → Bool} (hp : PolyRaw p) (f : Bool → α → β)
    (hf : ∀ b, PolyRaw (f b)) : PolyRaw (fun x => f (p x) x) :=
  (PolyRaw.ite hp (hf true) (hf false)).congr fun x => by cases p x <;> rfl

private theorem lookup_raw {f : α → ℕ} (hf : PolyRaw f) (l : List (ℕ × ℕ)) :
    PolyRaw (fun x => (l.lookup (f x)).getD (f x)) := by
  induction l with
  | nil => exact hf
  | cons p l ih =>
    refine (eq_if_raw hf (PolyRaw.const p.1) (PolyRaw.const p.2) ih).congr ?_
    intro x
    by_cases he : f x = p.1
    · simp [List.lookup,he]
    · have hne : (f x == p.1) = false := by simpa using he
      simp [List.lookup,he,hne]

private theorem contains_raw {l : α → List ℕ} {f : α → ℕ} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw (fun x => (l x).contains (f x)) := by
  refine (neg_raw (all_raw (p := fun x y => !(y == f x)) hl
    (neg_raw ((PolyRaw.snd.pair (PolyRaw.fst.comp hf)).comp eq_raw)))).congr ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

private theorem vtx_raw : PolyRaw (fun p : Vtx × Vtx => p.1 == p.2) :=
  prod_raw eq_raw (prod_raw (PolyRaw.boolOp (· == ·) PolyRaw.fst PolyRaw.snd)
    (prod_raw eq_raw eq_raw))

private theorem dec_eq_raw [DecidableEq β]
    (h : PolyRaw (fun p : β × β => decide (p.1 = p.2))) :
    PolyRaw (fun p : β × β => p.1 == p.2) :=
  h.congr (fun _ => Bool.eq_iff_iff.mpr (by simp))

private theorem dedup_pairs_raw : PolyRaw (fun l : List (ℕ × ℕ) => l.dedup) :=
  dedup_raw (dec_eq_raw ((prod_raw eq_raw eq_raw).congr fun _ => Bool.eq_iff_iff.mpr (by simp)))

private theorem number_raw [DecidableEq β] {v : α → List β} {e : α → List (β × β)}
    (hv : PolyRaw v) (he : PolyRaw e) (hb : PolyRaw (fun p : β × β => decide (p.1 = p.2))) :
    PolyRaw (fun x => number (v x) (e x)) := by
  have hi : PolyRaw (fun z : α × (β × β) => (v z.1).idxOf z.2.1) :=
    ((PolyRaw.fst.comp hv).pair (PolyRaw.snd.comp PolyRaw.fst)).comp (index_raw (dec_eq_raw hb))
  have hj : PolyRaw (fun z : α × (β × β) => (v z.1).idxOf z.2.2) :=
    ((PolyRaw.fst.comp hv).pair (PolyRaw.snd.comp PolyRaw.snd)).comp (index_raw (dec_eq_raw hb))
  have hm := PolyRaw.listMap (f := fun x (a : β × β) => ((v x).idxOf a.1,(v x).idxOf a.2)) he
    (hi.pair hj)
  exact (hv.comp PolyRaw.length).pair (hm.comp dedup_pairs_raw)

private theorem legal_raw : PolyRaw legal := by
  have hh : PolyRaw (fun p : ExactHittingSetInstance × List ℕ =>
      decide (p.2.dedup.length = p.2.length)) :=
    (((PolyRaw.snd.comp (dedup_raw eq_raw)).comp PolyRaw.length).pair
      (PolyRaw.snd.comp PolyRaw.length)).comp PolyRaw.natEq
  have hw : PolyRaw (fun p : ExactHittingSetInstance × List ℕ =>
      p.2.all (fun x => decide (x < p.1.1))) :=
    all_raw (p := fun (q : ExactHittingSetInstance × List ℕ) (x : ℕ) => decide (x < q.1.1))
      PolyRaw.snd
      ((PolyRaw.snd.pair (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt)
  exact all_raw (p := fun (i : ExactHittingSetInstance) (s : List ℕ) =>
    decide (s.dedup.length = s.length) && s.all (fun x => decide (x < i.1)))
    PolyRaw.snd (PolyRaw.boolOp Bool.and hh hw)

private theorem rows_raw : PolyRaw rows :=
  (PolyRaw.snd.append PolyRaw.snd).append (PolyRaw.fst.singleton.singleton)

private theorem cols_raw : PolyRaw cols := PolyRaw.flatten.comp (dedup_raw eq_raw)

private theorem n_raw {l : α → Family} (hl : PolyRaw l) :
    PolyRaw (fun x => (array (l x)).book.n) :=
  (PolyRaw.const 16).natMul
    ((hl.comp PolyRaw.length).natMul ((hl.comp cols_raw).comp PolyRaw.length))

private theorem stations_raw : PolyRaw (fun L => List.range (array L).book.n) := by
  have hp := PolyRaw.listFlatMap (f := fun L (_ : List ℕ) => cols L) PolyRaw.id
    (PolyRaw.fst.comp cols_raw)
  have hr := PolyRaw.listFlatMap (f := fun (L : Family) (_ : Bool) => L.flatMap (fun _ => cols L))
    (PolyRaw.const (List.replicate 16 true)) (PolyRaw.fst.comp hp)
  refine (hr.comp PolyRaw.rangeLength).congr ?_
  intro L
  have hs {X Y : Type} (xs : List X) (ys : List Y) :
      (xs.flatMap (fun _ => ys)).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [hs,hs,List.length_replicate]; rfl

variable {L : α → Family} {b j : α → ℕ}

private theorem upper_raw (hl : PolyRaw L) (hb : PolyRaw b) (s : Bool) :
    PolyRaw (fun x => (array (L x)).upper s (b x)) :=
  eq_if_raw (mod_raw (hb.natDiv ((hl.comp cols_raw).comp PolyRaw.length)) (PolyRaw.const 2))
    (PolyRaw.const 0) (PolyRaw.const s) (PolyRaw.const (!s))

private theorem hit_raw (hl : PolyRaw L) (hb : PolyRaw b) (s : Bool) :
    PolyRaw (fun x => (array (L x)).hit s (b x)) := by
  have hc := hl.comp cols_raw
  have hw := hc.comp PolyRaw.length
  have hd := hb.natDiv hw
  have hx := mod_raw hb hw
  have hr : PolyRaw (fun x => (array (L x)).row s (b x)) :=
    PolyRaw.ite (PolyRaw.const s) (((hl.comp PolyRaw.length).natSub (PolyRaw.const 1)).natSub hd) hd
  have ht : PolyRaw (fun x => (array (L x)).col s (b x)) :=
    PolyRaw.ite (upper_raw hl hb s) ((hw.natSub (PolyRaw.const 1)).natSub hx) hx
  exact contains_raw (get_raw hl hr []) (get_raw hc ht 0)

private theorem ext_raw (hl : PolyRaw L) (hb : PolyRaw b) :
    PolyRaw (fun x => (array (L x)).ext (b x)) :=
  ((((hb.natDiv ((hl.comp cols_raw).comp PolyRaw.length)).comp PolyRaw.succ).pair
    (hl.comp PolyRaw.length))).comp PolyRaw.natLt

private theorem width_list_raw (hl : PolyRaw L) (hb : PolyRaw b) (s : Bool)
    (f : List ℕ → β) : PolyRaw (fun x => f (Tile.widths ((array (L x)).upper s (b x))
      ((array (L x)).hit s (b x)) ((array (L x)).ext (b x)))) := by
  apply cases_raw (upper_raw hl hb s) (fun u x => f (Tile.widths u ((array (L x)).hit s (b x))
    ((array (L x)).ext (b x))))
  intro u
  apply cases_raw (hit_raw hl hb s) (fun t x => f (Tile.widths u t ((array (L x)).ext (b x))))
  intro t
  exact cases_raw (ext_raw hl hb) (fun e _ => f (Tile.widths u t e)) (fun _ => PolyRaw.const _)

private theorem width_raw (hl : PolyRaw L) (hb : PolyRaw b) (s : Bool) :
    PolyRaw (fun x => (array (L x)).book.width s (b x)) :=
  get_raw (width_list_raw hl (hb.natDiv (PolyRaw.const 16)) s id)
    (mod_raw hb (PolyRaw.const 16)) 0

private theorem contacts_raw (hl : PolyRaw L) (hb : PolyRaw b) (s : Bool) :
    PolyRaw (fun x => List.range ((array (L x)).book.width s (b x))) := by
  refine (get_raw (width_list_raw hl (hb.natDiv (PolyRaw.const 16)) s (List.map List.range))
    (mod_raw hb (PolyRaw.const 16)) []).congr ?_
  intro x
  have h (l : List ℕ) (i : ℕ) : (l.map List.range).getD i [] = List.range (l.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases l[i]? <;> rfl
  exact h _ _

private theorem mirror_raw (hl : PolyRaw L) (hb : PolyRaw b) :
    PolyRaw (fun x => (array (L x)).mirror (b x)) := by
  have hw := (hl.comp cols_raw).comp PolyRaw.length
  have hd := (PolyRaw.const 2).natMul hw
  have ht := ((hb.natDiv hw).natDiv (PolyRaw.const 2)).natMul hd
  exact (((ht.natAdd ht).natAdd hd).natSub (PolyRaw.const 1)).natSub hb

private theorem prev_raw {u t : α → Bool} (hu : PolyRaw u) (ht : PolyRaw t) (hj : PolyRaw j) :
    PolyRaw (fun x => Tile.prev (u x) (t x) (j x)) := by
  apply cases_raw hu (fun s x => Tile.prev s (t x) (j x))
  intro s
  exact cases_raw ht (fun h x => Tile.prev s h (j x))
    (fun h => lookup_raw hj (if s then Tile.prevUp h else Tile.prevDown))

private theorem vert_raw {u : α → Bool} (hu : PolyRaw u) :
    PolyRaw (fun x => Tile.vert (u x)) := PolyRaw.ite hu (PolyRaw.const 105) (PolyRaw.const 96)

private theorem route_raw (hl : PolyRaw L) (hb : PolyRaw b) (hj : PolyRaw j) (s : Bool) :
    PolyRaw (fun x => (array (L x)).route s (b x) (j x)) := by
  have hw := (hl.comp cols_raw).comp PolyRaw.length
  have hc := mod_raw hb hw
  have hu := upper_raw hl hb s
  have hv := neg_raw hu
  have hleft := ((PolyRaw.const 0).pair hc).comp PolyRaw.natLt
  have hright := ((hc.comp PolyRaw.succ).pair hw).comp PolyRaw.natLt
  have west := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hv
    ((hj.pair (PolyRaw.const 0)).comp eq_raw)) hleft
  have east := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and hv
    ((hj.pair (PolyRaw.const 120)).comp eq_raw)) hright
  have c : PolyRaw (fun _ : α => (128 : ℕ)) := PolyRaw.const _
  exact eq_if_raw hj (vert_raw hu)
    ((c.natMul (mirror_raw hl hb)).natAdd (vert_raw hv))
    (PolyRaw.ite west ((c.natMul (hb.natSub (PolyRaw.const 1))).natAdd (PolyRaw.const 120))
      (PolyRaw.ite east (c.natMul (hb.comp PolyRaw.succ))
        ((c.natMul hb).natAdd (prev_raw hu (hit_raw hl hb s) hj))))

private theorem link_raw (hl : PolyRaw L) (hb : PolyRaw b) (hj : PolyRaw j) (s : Bool) :
    PolyRaw (fun x => (array (L x)).book.link s (b x) (j x)) := by
  have ht := route_raw hl (hb.natDiv (PolyRaw.const 16))
    (((PolyRaw.const 8).natMul (mod_raw hb (PolyRaw.const 16))).natAdd hj) s
  exact (ht.natDiv (PolyRaw.const 8)).pair (mod_raw ht (PolyRaw.const 8))

private theorem point_raw {i : α → ℕ} (hi : PolyRaw i) (hj : PolyRaw j) (k : ℕ) (s : Bool) :
    PolyRaw (fun x => (k,s,i x,j x)) :=
  (PolyRaw.const k).pair ((PolyRaw.const s).pair (hi.pair hj))

private theorem dest_raw (hl : PolyRaw L) (hb : PolyRaw b) (hj : PolyRaw j) (s : Bool) :
    PolyRaw (fun x => (array (L x)).book.dest s (b x) (j x)) :=
  lt_if_raw hj (width_raw hl hb s) (point_raw hb hj 3 s)
    (point_raw (hb.comp PolyRaw.succ) (PolyRaw.const 0) 0 s)

private theorem back_raw (hl : PolyRaw L) (hb : PolyRaw b) (hj : PolyRaw j) (s : Bool) :
    PolyRaw (fun x => (array (L x)).book.back s (b x) (j x)) :=
  (PolyRaw.const 5).pair ((PolyRaw.const s).pair (link_raw hl hb hj s))

set_option maxHeartbeats 800000 in
-- Elaborating the composed list maps compares the nested product encodings of all three tags.
private theorem station_raw (s : Bool) :
    PolyRaw (fun p : Family × ℕ => (array p.1).book.stations s p.2) := by
  have hi : PolyRaw (fun p : Family × ℕ => p.2) := PolyRaw.snd
  have hc := contacts_raw PolyRaw.fst hi s
  have h₁ := (point_raw hi (PolyRaw.const 0) 0 s).cons
    (point_raw hi (PolyRaw.const 0) 1 s).singleton
  have hu : PolyRaw (fun p : (Family × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hs (k) := point_raw hu PolyRaw.snd k s
  exact h₁.append (PolyRaw.listFlatMap (f := fun (p : Family × ℕ) (j : ℕ) =>
    [send s p.2 j,bend s p.2 j,recv s p.2 j]) hc
    ((hs 3).cons ((hs 4).cons (hs 5).singleton)))

private theorem vertices_raw : PolyRaw (fun L => (array L).book.vertices) := by
  have hn := n_raw (PolyRaw.id (α := Family))
  have hs := (point_raw hn (PolyRaw.const 0) 0 false).cons
    (point_raw hn (PolyRaw.const 0) 0 true).singleton
  have hb := (point_raw (PolyRaw.snd (α := Family) (β := ℕ)) (PolyRaw.const 0) 2 false).cons
    ((station_raw false).append (station_raw true))
  exact (hs.append (PolyRaw.listFlatMap (f := fun L i => center i ::
    ((array L).book.stations false i ++ (array L).book.stations true i)) stations_raw hb)).comp
      (dedup_raw (dec_eq_raw (vtx_raw.congr (fun _ => Bool.eq_iff_iff.mpr (by simp)))))

set_option maxHeartbeats 1200000 in
-- Each arc pairs two vertex codes, and checking the nine compositions exceeds the default.
private theorem local_arcs_raw (s : Bool) :
    PolyRaw (fun p : Family × ℕ => (array p.1).book.localArcs s p.2) := by
  have hi : PolyRaw (fun p : Family × ℕ => p.2) := PolyRaw.snd
  have hl : PolyRaw (fun p : Family × ℕ => p.1) := PolyRaw.fst
  have hr := ((n_raw hl).natSub (PolyRaw.const 1)).natSub hi
  have hc := point_raw hi (PolyRaw.const 0) 0 s
  have hg := point_raw hi (PolyRaw.const 0) 1 s
  have hm := point_raw (PolyRaw.ite (PolyRaw.const s) hr hi) (PolyRaw.const 0) 2 false
  have ht := point_raw (hr.comp PolyRaw.succ) (PolyRaw.const 0) 0 (!s)
  have hd := dest_raw hl hi (PolyRaw.const 0) s
  have h₀ := (hc.pair hg).cons ((hc.pair hd).cons ((hg.pair hm).cons
    ((hg.pair ht).cons (hm.pair hg).singleton)))
  have hn : PolyRaw (fun p : (Family × ℕ) × ℕ => p.1.2) := PolyRaw.fst.comp hi
  have hL := PolyRaw.fst (β := ℕ) |>.comp hl
  have hv (k) := point_raw hn PolyRaw.snd k s
  have h₁ := ((hv 3).pair (hv 4)).cons (((hv 4).pair (back_raw hL hn PolyRaw.snd s)).cons
    (((hv 5).pair (hv 3)).cons
      ((hv 5).pair (dest_raw hL hn (PolyRaw.snd.comp PolyRaw.succ) s)).singleton))
  exact h₀.append (PolyRaw.listFlatMap (f := fun (p : Family × ℕ) (j : ℕ) =>
    [(send s p.2 j,bend s p.2 j), (bend s p.2 j,(array p.1).book.back s p.2 j),
      (recv s p.2 j,send s p.2 j),(recv s p.2 j,(array p.1).book.dest s p.2 (j+1))])
      (contacts_raw hl hi s) h₁)

private theorem arcs_raw : PolyRaw (fun L => (array L).book.arcs) := by
  have hn := n_raw (PolyRaw.id (α := Family))
  have hs (s) := (point_raw hn (PolyRaw.const 0) 0 s).pair (PolyRaw.const (cap (!s) 0))
  exact ((hs false).cons (hs true).singleton).append (PolyRaw.listFlatMap
    (f := fun L i => (array L).book.localArcs false i ++ (array L).book.localArcs true i)
    stations_raw ((local_arcs_raw false).append (local_arcs_raw true)))

private theorem graph_raw : PolyRaw (fun L => (array L).graph) :=
  number_raw vertices_raw arcs_raw (vtx_raw.congr (fun _ => Bool.eq_iff_iff.mpr (by simp)))

set_option maxHeartbeats 800000 in
-- Definitional equality of the output encodings unfolds the nested graph and instance products.
private theorem emit_raw : PolyRaw emit := by
  unfold emit
  exact PolyRaw.ite legal_raw (rows_raw.comp graph_raw) (PolyRaw.const ((0, []) : Instance))

end RawLists

private theorem exact_reduction : Cslib.Complexity.PolyManyOneRed exactHittingSetDec
    planarDegreeTwoDirectedHamiltonianCircuitDec := by
  classical
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
    polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
    polyDecodable_nat))
  refine ⟨_,(PolyRaw.decodeElim hc hd emit_raw (0,[])).comp polyEncode,?_⟩
  intro x
  simp only [Function.comp_apply,exactHittingSetDec,planarDegreeTwoDirectedHamiltonianCircuitDec,
    bitDecode_bitEncode]
  cases he : bitDecode (α := ExactHittingSetInstance) x with
  | none => simp [WellFormed,HamiltonianCycleDirected.WellFormed]
  | some i => simp [answer i]

/-- **SAT reduces to DIRECTED HAMILTONIAN CIRCUIT (planar, in- and out-degree at most 2).** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT38]; Plesník (1979). -/
public theorem satDec_polyManyOneRed_planarDegreeTwoDirectedHamiltonianCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec planarDegreeTwoDirectedHamiltonianCircuitDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    ExactHittingSet.satDec_polyManyOneRed_exactHittingSet exact_reduction

end MetaMathlibExt.Complexity.NPComplete.PlanarDegreeTwoDirectedHamiltonianCircuit
