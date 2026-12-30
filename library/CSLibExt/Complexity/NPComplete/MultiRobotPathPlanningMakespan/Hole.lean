/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Rotations
import MathlibExt.GroupTheory.Perm.Cycle.Transposition

/-!
# The puzzle with one hole

Root a spanning tree at the hole, identifying occupied sites with their incoming tree edges.
Only traversing chords changes those coordinates, by rotating the corresponding tree paths.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open Equiv Equiv.Perm SimpleGraph Finset

namespace Hole

variable {V : Type} [DecidableEq V] {T G : SimpleGraph V} {r : V}

private theorem concat_rotation {u v w : V} (p : T.Walk u v) (h : T.Adj v w) :
    (p.concat h).support.formPerm = p.support.formPerm * swap v w := by
  rw [Walk.support_concat, ← p.dropLast_support_concat, List.append_assoc]
  exact List.formPerm_append_pair _ _ _

-- At a current hole `x`, `Q x` sends each site to its original label. Moving the hole
-- along a tree edge swaps just the two incident labels.
private theorem coordinates (hT : T.IsTree) (r : V) :
    ∃ Q : V → Perm V, Q r = 1 ∧ ∀ x y, T.Adj x y → Q y = Q x * swap x y := by
  choose p hp using hT.connected.exists_isPath r
  let Q (x : V) := (p x).support.formPerm
  have step {x y : V} (e : T.Adj x y) (h : x ∈ (p y).support) : Q y = Q x * swap x y := by
    unfold Q
    rw [hT.isAcyclic.path_concat (hp x) (hp y) e h, concat_rotation]
  refine ⟨Q, ?_, ?_⟩
  · unfold Q
    rw [((hp r).nil_iff_eq.mpr rfl).eq_nil]; rfl
  · intro x y e
    by_cases hx : x ∈ (p y).support
    · exact step e hx
    have hy := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp x) (hp y) e hx
    rw [step e.symm hy, swap_comm y x, mul_swap_mul_self]

variable {Q : V → Perm V} {L : Sym2 V → V}

private theorem labels (step : ∀ x y, T.Adj x y → Q y = Q x * swap x y) :
    ∃ L : Sym2 V → V, ∀ x y, T.Adj x y → L s(x, y) = Q x y := by
  classical
  let g (x y : V) := if T.Adj x y then Q x y else Classical.choice (show Nonempty V from ⟨x⟩)
  have sym (x y : V) : g x y = g y x := by
    by_cases e : T.Adj x y
    · simp [g, e, e.symm, step x y e]
    · simp [g, e, show ¬ T.Adj y x from mt Adj.symm e]
  exact ⟨Sym2.lift ⟨g, sym⟩, fun x y e => by change g x y = _; simp [g, e]⟩

private theorem frames (step : ∀ x y, T.Adj x y → Q y = Q x * swap x y)
    {x y : V} (p : T.Walk x y) : Q y = Q x * p.support.formPerm := by
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    rw [ih, step x z h, mul_assoc, Walk.support_cons]
    cases p <;> simp

private theorem slots (step : ∀ x y, T.Adj x y → Q y = Q x * swap x y)
    (lab : ∀ x y, T.Adj x y → L s(x, y) = Q x y) {x y : V} {p : T.Walk x y} (hp : p.IsPath) :
    p.edges.map L = p.support.tail.map (Q x) := by
  induction p with
  | nil => rfl
  | @cons x z y h p ih =>
    obtain ⟨hp, nx⟩ := (Walk.cons_isPath_iff _ _).mp hp
    rw [Walk.edges_cons, List.map_cons, lab _ _ h, ih hp, step x z h, Walk.support_cons,
      List.tail_cons]
    have e : z :: p.support.tail = p.support := by cases p <;> rfl
    have nz : z ∉ p.support.tail := (List.nodup_cons.mp (e.symm ▸ hp.support_nodup)).1
    have eq : p.support.tail.map (Q x * swap x z) = p.support.tail.map (Q x) := by
      apply List.map_congr_left
      intro v hv
      have vx : v ≠ x := fun f => nx (f ▸ List.mem_of_mem_tail hv)
      have vz : v ≠ z := fun f => nz (f ▸ hv)
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne vx vz]
    rw [eq, ← List.map_cons, e]

private theorem slots_injective [Finite V] (hT : T.IsTree) (hr : Q r = 1)
    (step : ∀ x y, T.Adj x y → Q y = Q x * swap x y)
    (lab : ∀ x y, T.Adj x y → L s(x, y) = Q x y) : Set.InjOn L T.edgeSet := by
  classical
  let _ := Fintype.ofFinite V
  have cover : univ.erase r ⊆ T.edgeFinset.image L := by
    intro x hx
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath r x
    have e : r :: p.support.tail = p.support := by cases p <;> rfl
    have m := p.end_mem_support
    rw [← e, List.mem_cons] at m
    have mem : x ∈ p.edges.map L := by
      rw [slots step lab hp, hr]
      exact List.mem_map.mpr ⟨x, m.resolve_left (mem_erase.mp hx).1, rfl⟩
    obtain ⟨a, ha, ea⟩ := List.mem_map.mp mem
    exact mem_image.mpr ⟨a, mem_edgeFinset.mpr (p.edges_subset_edgeSet ha), ea⟩
  have le := card_le_card cover
  have ec := hT.card_edgeFinset
  rw [card_erase_of_mem (mem_univ _), card_univ] at le
  have inj : Set.InjOn L (↑T.edgeFinset : Set (Sym2 V)) :=
    card_image_iff.mp (le_antisymm card_image_le (by omega))
  simpa using inj

private theorem map_rotation (g : Perm V) (l : List V) :
    (l.map g).formPerm = g * l.formPerm * g⁻¹ := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton => simp
  | cons_cons x y l _ ih =>
    rw [List.map_cons, List.map_cons, List.formPerm_cons_cons, List.formPerm_cons_cons,
      ← List.map_cons, ih y, ← mul_assoc g, mul_swap_eq_swap_mul g]
    simp only [mul_assoc]

/-- Closing a simple path leaves the rotation of its tail. This is the singleton first
segment of `Equiv.Perm.CycleSplice.formPerm_append_tails` for a nonempty path. -/
private theorem close_path {x y : V} {p : T.Walk x y} (hp : p.IsPath) :
    p.support.formPerm * swap x y = p.support.tail.formPerm := by
  cases p with
  | nil => simp; rfl
  | @cons _ z _ e q =>
    have h := CycleSplice.formPerm_append_tails x y [] q.support.dropLast (by
      rw [q.dropLast_support_concat]; exact hp.support_nodup)
    rw [q.dropLast_support_concat] at h
    simp only [List.nil_append, List.singleton_append, List.formPerm_singleton, one_mul] at h
    rw [Walk.support_cons, List.tail_cons, h, mul_swap_mul_self]

private def loop (Q : V → Perm V) (x y : V) := Q y * swap x y * (Q x)⁻¹

private theorem loop_eq (step : ∀ x y, T.Adj x y → Q y = Q x * swap x y)
    (lab : ∀ x y, T.Adj x y → L s(x, y) = Q x y) {x y : V} {p : T.Walk x y} (hp : p.IsPath) :
    loop Q x y = (p.edges.map L).formPerm := by
  rw [slots step lab hp, map_rotation, ← close_path hp, loop, frames step p]
  simp only [mul_assoc]

private theorem loop_rev (Q : V → Perm V) (x y : V) : loop Q y x = (loop Q x y)⁻¹ := by
  simp only [loop, mul_inv_rev, inv_inv, swap_inv, swap_comm y x, mul_assoc]

-- Once both endpoints of a tree path lie on another path, uniqueness identifies the path
-- between them in one of the two orientations.
omit [DecidableEq V] in
private theorem between {x y u v : V} (ac : T.IsAcyclic) {p : T.Walk x y} (hp : p.IsPath)
    {q : T.Walk u v} (hq : q.IsPath) (hx : x ∈ q.support) (hy : y ∈ q.support) :
    ∃ a b, q.edges = a ++ p.edges ++ b ∨ q.edges = a ++ p.edges.reverse ++ b := by
  obtain ⟨l, m, hl, hm, rfl⟩ := hq.mem_support_iff_exists_append.mp hx
  rcases (Walk.mem_support_append_iff _ _).mp hy with hy | hy
  · obtain ⟨l₁, l₂, _, hl₂, rfl⟩ := hl.mem_support_iff_exists_append.mp hy
    have eq : l₂ = p.reverse :=
      Subtype.mk.inj ((ac.subsingleton_path _ _).elim ⟨_, hl₂⟩ ⟨_, hp.reverse⟩)
    exact ⟨l₁.edges, m.edges, Or.inr (by rw [eq, Walk.edges_append, Walk.edges_append,
      Walk.edges_reverse])⟩
  · obtain ⟨m₁, m₂, hm₁, _, rfl⟩ := hm.mem_support_iff_exists_append.mp hy
    have eq : m₁ = p := Subtype.mk.inj ((ac.subsingleton_path _ _).elim ⟨_, hm₁⟩ ⟨_, hp⟩)
    exact ⟨l.edges, m₂.edges, Or.inl (by rw [eq, Walk.edges_append, Walk.edges_append,
      List.append_assoc])⟩

private def Segment {α : Type} (a b : List α) : Prop := ∃ i j k l u : List α,
  a = i ++ u ++ j ∧ (i ++ j).Disjoint b ∧ (b = k ++ u ++ l ∨ b = k ++ u.reverse ++ l)

private theorem Segment.cons {α : Type} {a b : List α} (h : Segment a b) {x} (hx : x ∉ b) :
    Segment (x :: a) b := by
  obtain ⟨i, j, k, l, u, rfl, d, e⟩ := h
  exact ⟨x :: i, j, k, l, u, rfl, by simpa using And.intro hx d, e⟩

private theorem Segment.reverse {α : Type} {a b : List α} (h : Segment a b) :
    Segment a.reverse b := by
  obtain ⟨i, j, k, l, u, rfl, d, e⟩ := h
  refine ⟨j.reverse, i.reverse, k, l, u.reverse, by simp, ?_, ?_⟩
  · simpa using (List.disjoint_reverse_left.mpr d)
  · simpa using e.symm

omit [DecidableEq V] in
private theorem segment {x y u v : V} (ac : T.IsAcyclic) {p : T.Walk x y} (hp : p.IsPath)
    {q : T.Walk u v} (hq : q.IsPath) : Segment p.edges q.edges := by
  induction lenp : p.length using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    have trim {a b} (t : T.Walk a b) (ht : t.IsPath) (len : t.length = n)
        (ha : a ∉ q.support) : Segment t.edges q.edges := by
      cases t with
      | nil => exact ⟨[], [], [], q.edges, [], rfl, by simp, Or.inl rfl⟩
      | @cons a c b e t =>
        have st := ih t.length (by rw [Walk.length_cons] at len; omega) ht.of_cons rfl
        exact st.cons (fun h => ha (q.fst_mem_support_of_mem_edges h))
    by_cases hx : x ∈ q.support
    · by_cases hy : y ∈ q.support
      · obtain ⟨i, j, h⟩ := between ac hp hq hx hy
        exact ⟨[], [], i, j, p.edges, by simp, by simp, h⟩
      · simpa using (trim p.reverse hp.reverse (by simpa using lenp) hy).reverse
    · exact trim p hp lenp hx

omit [DecidableEq V] in
private theorem mapped_segment {x y u v : V} (ac : T.IsAcyclic) (inj : Set.InjOn L T.edgeSet)
    {p : T.Walk x y} (hp : p.IsPath) {q : T.Walk u v} (hq : q.IsPath) :
    Segment (p.edges.map L) (q.edges.map L) := by
  obtain ⟨i, j, k, l, w, eq, dis, h⟩ := segment ac hp hq
  refine ⟨i.map L, j.map L, k.map L, l.map L, w.map L, by simp [eq], ?_, ?_⟩
  · rw [← List.map_append]
    intro a ha hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨f, hf, ef⟩ := List.mem_map.mp hb
    have em : e ∈ p.edges := by rw [eq]; simp only [List.mem_append] at *; tauto
    have fe := inj (q.edges_subset_edgeSet hf) (p.edges_subset_edgeSet em) ef
    exact dis he (fe ▸ hf)
  · rcases h with h | h <;> simp [h]

private theorem split_at {i j u : List V} (nd : (i ++ u ++ j).Nodup) :
    (u ++ (j ++ i)).Nodup ∧ (i ++ u ++ j).formPerm = (u ++ (j ++ i)).formPerm := by
  rw [List.append_assoc] at nd ⊢
  exact ⟨by simpa using List.nodup_append_comm.mp nd,
    by simpa using List.formPerm_eq_of_isRotated nd List.isRotated_append⟩

variable [Fintype V]

private theorem normalize {a b : List V} (na : a.Nodup) (nb : b.Nodup) (seg : Segment a b)
    (ne : a.formPerm ≠ b.formPerm) (ni : a.formPerm ≠ b.formPerm⁻¹)
    (hit : ¬Disjoint a.formPerm.support b.formPerm.support) :
    ∃ u x y : List V, u ≠ [] ∧ (x ≠ [] ∨ y ≠ []) ∧ (u ++ x ++ y).Nodup ∧
      (a.formPerm = (u ++ x).formPerm ∨ a.formPerm⁻¹ = (u ++ x).formPerm) ∧
      (b.formPerm = (u ++ y).formPerm ∨ b.formPerm⁻¹ = (u ++ y).formPerm) := by
  obtain ⟨i, j, k, l, u, rfl, dis, eq⟩ := seg
  obtain ⟨nd, ra⟩ := split_at na
  have nu : u ≠ [] := by
    rintro rfl
    apply hit
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact dis (by simpa using List.mem_of_formPerm_apply_ne (mem_support.mp hz))
      (List.mem_of_formPerm_apply_ne (mem_support.mp hz'))
  have right : ∃ y, (u ++ y).Nodup ∧ (j ++ i).Disjoint y ∧
      (b.formPerm = (u ++ y).formPerm ∨ b.formPerm⁻¹ = (u ++ y).formPerm) := by
    rcases eq with rfl | rfl
    · obtain ⟨h, r⟩ := split_at nb
      refine ⟨l ++ k, h, ?_, Or.inl r⟩
      intro z hz hz'
      exact dis (by simp only [List.mem_append] at hz ⊢; tauto)
        (by simp only [List.mem_append] at hz' ⊢; tauto)
    · have d : (l.reverse ++ u ++ k.reverse).Nodup := by
        simpa using List.nodup_reverse.mpr nb
      obtain ⟨h, r⟩ := split_at d
      refine ⟨k.reverse ++ l.reverse, h, ?_, Or.inr ?_⟩
      · intro z hz hz'
        exact dis (by simp only [List.mem_append] at hz ⊢; tauto)
          (by simp only [List.mem_append, List.mem_reverse] at hz' ⊢; tauto)
      · rw [← List.formPerm_reverse]; simpa using r
  obtain ⟨y, ny, dy, rb⟩ := right
  refine ⟨u, j ++ i, y, nu, ?_, ?_, Or.inl ra, rb⟩
  · by_contra! e
    rw [e.1] at ra
    rw [e.2] at rb
    exact rb.elim (fun r => ne (ra.trans r.symm)) (fun r => ni (ra.trans r.symm))
  · exact nd.append ny.of_append_right (List.disjoint_append_left.mpr ⟨ny.disjoint, dy⟩)

-- One orientation of each nonidentity permutation suffices, even when distinct edges yield
-- inverse rotations. This makes the two private lists not both empty in `normalize`.
private theorem family (G : SimpleGraph V) (hT : T.IsTree) (hr : Q r = 1)
    (step : ∀ x y, T.Adj x y → Q y = Q x * swap x y) :
    ∃ A : Set (Perm V), PathRotations A ∧ (∀ a ∈ A, ∃ x y, G.Adj x y ∧ a = loop Q x y) ∧
      ∀ x y, G.Adj x y → loop Q x y ∈ Subgroup.closure A := by
  classical
  obtain ⟨L, lab⟩ := labels step
  have inj := slots_injective hT hr step lab
  have nd {x y} {p : T.Walk x y} (hp : p.IsPath) : (p.edges.map L).Nodup :=
    hp.isTrail.edges_nodup.map_on fun _ he _ hf =>
      inj (p.edges_subset_edgeSet he) (p.edges_subset_edgeSet hf)
  let ord := Fintype.equivFin (Perm V)
  let A : Set (Perm V) := {a | a ≠ 1 ∧ ord a ≤ ord a⁻¹ ∧ ∃ x y, G.Adj x y ∧ a = loop Q x y}
  refine ⟨A, ⟨?_, ?_⟩, fun _ h => h.2.2, ?_⟩
  · rintro a ⟨ne, _, x, y, _, rfl⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x y
    rw [loop_eq step lab hp] at ne ⊢
    exact List.isCycle_formPerm (nd hp) (Nat.lt_of_not_ge (mt (List.formPerm_eq_one_iff _
      (nd hp)).mpr ne))
  · rintro a ⟨_, ha, x, y, _, rfl⟩ b ⟨_, hb, u, v, _, rfl⟩ ne hit
    have ni : loop Q x y ≠ (loop Q u v)⁻¹ := by
      intro e
      rw [e, inv_inv] at ha
      exact ne (e.trans (ord.injective (le_antisymm ha hb)))
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x y
    obtain ⟨q, hq⟩ := hT.connected.exists_isPath u v
    rw [loop_eq step lab hp, loop_eq step lab hq] at ne hit ni ⊢
    exact normalize (nd hp) (nd hq) (mapped_segment hT.isAcyclic inj hp hq) ne ni hit
  · intro x y adj
    by_cases e : loop Q x y = 1
    · rw [e]; exact Subgroup.one_mem _
    rcases le_total (ord (loop Q x y)) (ord (loop Q x y)⁻¹) with h | h
    · exact Subgroup.subset_closure ⟨e, h, x, y, adj, rfl⟩
    have inv : (loop Q x y)⁻¹ ∈ A :=
      ⟨inv_ne_one.mpr e, by rwa [inv_inv], y, x, adj.symm, (loop_rev Q x y).symm⟩
    exact (Subgroup.inv_mem_iff _).mp (Subgroup.subset_closure inv)

variable {B C : Finset V} {A : Set (Perm V)}

private theorem vacancy (hb : B.card + 1 = Fintype.card V) : ∃ x : V, B = univ.erase x := by
  obtain ⟨x, hx⟩ := card_eq_one.mp (show Bᶜ.card = 1 by rw [card_compl]; omega)
  exact ⟨x, by rw [← compl_compl B, hx]; ext; simp⟩

-- Track only the occupied sites. The absent site in each intermediate configuration is
-- determined by that configuration, including when the slides are reversed.
private theorem generated (Q : V → Perm V)
    (gen : ∀ x y, G.Adj x y → loop Q x y ∈ Subgroup.closure A)
    {e : B ≃ C} {n} (he : Slides G B C e n) (x y : V)
    (hx : B = univ.erase x) (hy : C = univ.erase y) :
    ∃ g ∈ Subgroup.closure A, ∀ i : B, g (Q x i) = Q y (e i) := by
  induction he generalizing x y with
  | nil B =>
    have eq : x = y := by
      by_contra ne
      have h : x ∈ B := by simp [hy, ne]
      simp [hx] at h
    subst y
    exact ⟨1, Subgroup.one_mem _, fun _ => rfl⟩
  | @slide B C e a b adj src dst mv =>
    have bx : b = x := by simpa [hx] using dst
    subst x
    have ay : a = y := by
      by_contra ne
      obtain ⟨i, hi⟩ := e.surjective ⟨a, by simp [hy, ne]⟩
      have z : swap a b i = a := (mv i).symm.trans (congrArg Subtype.val hi)
      have ib := (swap a b).injective (z.trans (swap_apply_right _ _).symm)
      exact dst (ib ▸ i.property)
    subst y
    refine ⟨loop Q b a, gen b a adj.symm, fun i => ?_⟩
    simp [loop, mv, swap_comm b a]
  | @append B C D e f _ _ _ _ ih₁ ih₂ =>
    obtain ⟨z, hz⟩ := vacancy (B := C) (by
      have hc : C.card = B.card := by simpa using Fintype.card_congr e.symm
      rw [hc, hx, card_erase_add_one (mem_univ x), card_univ])
    obtain ⟨g, hg, eg⟩ := ih₁ x z hx hz
    obtain ⟨h, hh, eh⟩ := ih₂ z y hz hy
    exact ⟨h * g, Subgroup.mul_mem _ hh hg, fun i => by rw [Perm.mul_apply, eg, eh]; rfl⟩
  | @reverse B C e _ _ ih =>
    obtain ⟨g, hg, eg⟩ := ih y x hy hx
    exact ⟨g⁻¹, Subgroup.inv_mem _ hg, fun i => by
      simpa using congrArg (⇑g⁻¹) (eg (e.symm i)).symm⟩

private theorem move_hole {x y : V} (h : G.Adj x y) :
    ∃ e : ↥(univ.erase x) ≃ ↥(univ.erase y), Slides G _ _ e 1 ∧
      ∀ i : ↥(univ.erase x), (e i : V) = swap x y i := by
  have eq (z : V) : z ∈ univ.erase x ↔ swap x y z ∈ univ.erase y := by
    simp only [mem_erase, mem_univ, and_true, swap_apply_def]
    have := h.ne
    split_ifs <;> grind
  let e := (swap x y).subtypeEquiv eq
  exact ⟨e, .slide _ h.symm (by simp [h.ne.symm]) (by simp) (fun i => by
    rw [swap_comm]; rfl), fun _ => rfl⟩

private theorem follow (le : T ≤ G) (step : ∀ x y, T.Adj x y → Q y = Q x * swap x y)
    {x y} (p : T.Walk x y) :
    ∃ e : ↥(univ.erase x) ≃ ↥(univ.erase y), Slides G _ _ e p.length ∧
      ∀ i : ↥(univ.erase x), Q y (e i) = Q x i := by
  induction p with
  | nil => exact ⟨_, .nil _, fun _ => rfl⟩
  | @cons x z y h p ih =>
    obtain ⟨e, he, me⟩ := move_hole (le h)
    obtain ⟨f, hf, mf⟩ := ih
    rw [Walk.length_cons, add_comm]
    exact ⟨_, he.append hf, fun i => by simp [mf, step x z h, me]⟩

private theorem realize_loop (le : T ≤ G) (hT : T.IsTree) (hr : Q r = 1)
    (step : ∀ x y, T.Adj x y → Q y = Q x * swap x y) {x y : V} (adj : G.Adj x y) :
    ∃ a : Perm ↥(univ.erase r), Within G _ _ a (2 * Fintype.card V + 1) ∧
      ∀ i : ↥(univ.erase r), loop Q x y i = (a i : V) := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath r x
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath y r
  obtain ⟨e, he, me⟩ := follow le step p
  obtain ⟨f, hf, mf⟩ := move_hole adj
  obtain ⟨g, hg, mg⟩ := follow le step q
  refine ⟨_, ⟨_, ?_, (he.append hf).append hg⟩, fun i => ?_⟩
  · have := hp.length_lt
    have := hq.length_lt
    omega
  · have ie : (Q x)⁻¹ i = (e i : V) := by simpa [hr] using congrArg (⇑(Q x)⁻¹) (me i).symm
    rw [loop, Perm.mul_apply, Perm.mul_apply, ie]
    simpa [hr, mf] using (mg (f (e i))).symm

omit [Fintype V] in
private theorem realize_word {g : Perm V} {n d : ℕ} (hc : Cost A g n)
    (gen : ∀ a ∈ A, ∃ e : Perm B, Within G B B e d ∧ ∀ i : B, a i = (e i : V)) :
    ∃ e : Perm B, Within G B B e (n * d) ∧ ∀ i : B, g i = (e i : V) := by
  induction hc with
  | one => exact ⟨_, ⟨0, Nat.zero_le _, .nil B⟩, fun _ => rfl⟩
  | gen h => rw [one_mul]; exact gen _ h
  | mul _ _ ia ib =>
    obtain ⟨e, he, me⟩ := ia
    obtain ⟨f, hf, mf⟩ := ib
    rw [add_comm, add_mul]
    exact ⟨_, hf.append he, fun i => by rw [Perm.mul_apply, mf, me]; rfl⟩
  | @inv a _ _ ih =>
    obtain ⟨e, he, me⟩ := ih
    exact ⟨_, he.reverse, fun i => by simpa using congrArg (⇑a⁻¹) (me (e.symm i)).symm⟩
  | mono _ le ih =>
    obtain ⟨e, he, me⟩ := ih
    exact ⟨e, he.mono (Nat.mul_le_mul_right _ le), me⟩

end Hole

open Hole in
/-- With one hole in a connected graph on `n` vertices, every realizable loop can be performed
in at most `10 ^ 7 * (n + 1) ^ 6 * (2 * n + 1)` slides. -/
theorem one_hole {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {B : Finset V} (hb : B.card + 1 = Fintype.card V) {p : Perm B} {n} (hp : Slides G B B p n) :
    Within G B B p (10 ^ 7 * (Fintype.card V + 1) ^ 6 * (2 * Fintype.card V + 1)) := by
  obtain ⟨r, rfl⟩ := vacancy hb
  obtain ⟨T, le, hT⟩ := hG.exists_isTree_le
  obtain ⟨Q, hr, step⟩ := coordinates hT r
  obtain ⟨A, ha, edge, gen⟩ := family G hT hr step
  obtain ⟨g, hg, hg'⟩ := generated Q gen hp r r rfl rfl
  obtain ⟨e, he, he'⟩ := realize_word (B := univ.erase r) (G := G)
    (d := 2 * Fintype.card V + 1) (rotation_cost ha hg) (by
      intro a h
      obtain ⟨x, y, adj, rfl⟩ := edge a h
      exact realize_loop le hT hr step adj)
  have eq : e = p := Perm.ext fun i => Subtype.ext ((he' i).symm.trans (by simpa [hr] using hg' i))
  exact eq ▸ he

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
