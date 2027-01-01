/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Assembly
import Mathlib.Data.List.ProdSigma

/-!
# Incidences in the assembled mesh

The two darts of each arc are distinct from all the others, and the two marks at a
vertex come from its own single entry in the vertex list. The apex and the opposite
corner are adjacent and receive no marks.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch

variable {d : Grid} {n i j : ℕ} {u v : Site} {e : Link}

private theorem rim_nodup (n : ℕ) : (rim n).Nodup := by
  have inj (f : ℕ → Site) (h : Function.Injective f) : ((List.range n).map f).Nodup :=
    List.nodup_range.map h
  unfold rim
  simp only [List.nodup_append, List.mem_append, List.mem_map, List.mem_range, or_imp, forall_and,
    forall_exists_index, and_imp]
  repeat' first | constructor | (apply inj; unfold Function.Injective; simp [pt])
  all_goals simp [pt]
  all_goals omega

private theorem lattice_nodup (n : ℕ) : (lattice n).Nodup := by
  unfold lattice
  simp only [List.nodup_append, List.mem_append, List.mem_map, List.mem_range, or_imp, forall_and,
    forall_exists_index, and_imp]
  refine ⟨⟨(List.nodup_range.product List.nodup_range).map ?_, List.nodup_range.map ?_, ?_⟩,
    List.nodup_range.map ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨x, y⟩; simp [pt]
  · intro i j; simp [pt]
  · rintro _ ⟨i,j⟩ m rfl _ x hx rfl
    simp at m
    simp [pt, m.1.ne]
  · intro i j; simp [pt]
  · rintro _ ⟨i,j⟩ m rfl _ x hx rfl
    simp at m
    simp [pt, m.2.ne]
  · rintro _ i hi rfl _ x hx rfl
    simp [pt, hi.ne]

private theorem point (x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) :
    pt x y ∈ lattice n ∨ pt x y = pt n n := by
  rcases hx.eq_or_lt with rfl | h <;> rcases hy.eq_or_lt with rfl | k <;>
    simp_all [lattice, pt]

private theorem rim_point (h : u ∈ rim n) : u ∈ lattice n ∨ u = pt n n := by
  simp only [rim, List.mem_append, List.mem_map, List.mem_range] at h
  rcases h with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;>
    apply point <;> omega

private theorem in_slots {w : ℕ} (h : i ∈ slots w) : 0 < i ∧ i < 9 := by
  unfold slots at h; split_ifs at h <;> simp at h <;> omega

private theorem extra_bounds (m : u ∈ extras d) : 0 < u.2.2 ∧ u.2.2 < 17 := by
  obtain ⟨e, _, g⟩ := List.mem_flatMap.mp m
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp g
  obtain ⟨a, b⟩ := in_slots hi
  simp [site, a.ne', b.ne]
  split <;> omega

private theorem lattice_bounds (m : u ∈ lattice n) : u.2.2 = 0 ∧ u ≠ pt n n := by
  simp only [lattice, List.mem_append, List.mem_map, List.mem_range] at m
  rcases m with (⟨⟨i, j⟩, h, rfl⟩ | ⟨i, h, rfl⟩) | ⟨i, h, rfl⟩ <;>
    simp [pt] at * <;> omega

private theorem nodes (d : Grid) : (extras d ++ lattice d.1.length).Nodup := by
  refine List.nodup_append.mpr ⟨?_, lattice_nodup _, fun x h _ k eq => ?_⟩
  · have nd : (links d.1.length).Nodup :=
      List.Nodup.filter _ (List.nodup_range.product (List.nodup_range.product (by decide)))
    apply List.nodup_flatMap.mpr
    constructor
    · intro e _
      apply List.Nodup.map (site_injective _)
      unfold slots; split_ifs <;> decide
    · apply nd.imp
      intro e g ne
      apply List.disjoint_left.mpr
      intro u h k
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp k
      obtain ⟨a, b⟩ := in_slots hi
      exact ne (private_link a b (in_slots hj).2.le eq.symm)
  · subst x
    exact (extra_bounds h).1.ne (lattice_bounds k).1.symm

private theorem endpoint (h : e ∈ links d.1.length) (k : i = 0 ∨ i = 9 ∨ i ∈ slots (sizeAt d e)) :
    site e i ∈ extras d ++ lattice d.1.length ∨ site e i = pt d.1.length d.1.length := by
  rw [List.mem_append, or_assoc]
  rcases k with rfl | rfl | k
  · right; exact point _ _ (mem_links.mp h).1 (mem_links.mp h).2.1
  · right
    rw [mem_links] at h
    change tip e ∈ lattice d.1.length ∨ tip e = pt d.1.length d.1.length
    unfold tip
    split_ifs at * <;> apply point <;> omega
  · exact .inl (List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨_, k, rfl⟩⟩)

private theorem mesh_ends (h : (u, v) ∈ mesh d) :
    (u ∈ extras d ++ lattice d.1.length ∨ u = pt d.1.length d.1.length) ∧
    (v ∈ extras d ++ lattice d.1.length ∨ v = pt d.1.length d.1.length) := by
  obtain ⟨e, he, i, j, m, rfl, rfl⟩ := mem_mesh.mp h
  refine ⟨endpoint he ?_, endpoint he ?_⟩ <;>
    unfold template at m <;> unfold slots <;> split_ifs at * <;> simp at * <;> omega

-- A local ranking suffices to exclude antiparallel arcs. It is not a drawing height.
private def tier (x : Site) :=
  (x.1 + x.2.1) * 5 + if x.2.2 = 0 then 0 else
    if (x.2.2 - 1) % 8 < 4 then (if x.2.2 % 2 = 1 then 3 else 2)
    else if x.2.2 % 2 = 1 then 4 else 1

private theorem uphill (h : (u, v) ∈ mesh d) : tier u < tier v := by
  obtain ⟨⟨x, y, b⟩, _, i, j, m, rfl, rfl⟩ := mem_mesh.mp h
  unfold template at m
  split_ifs at m <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
  · rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases b <;> simp [tier, site, tip, tail] <;> omega
  · rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases b <;> simp [tier, site, tip, tail] <;> omega
  · obtain ⟨rfl, rfl⟩ := m
    cases b <;> simp [tier, site, tip, tail]

private theorem apex_mesh (h : (u, v) ∈ mesh d) : u ≠ apex ∧ v ≠ apex := by
  obtain ⟨a, b⟩ := fits_mesh h
  exact ⟨by rintro rfl; exact (Nat.lt_irrefl _ a.2.2), by rintro rfl; exact (Nat.lt_irrefl _ b.2.2)⟩

private theorem arcs_nodup (d : Grid) : (arcs d).Nodup := by
  refine List.nodup_append.mpr ⟨mesh_nodup d, (rim_nodup _).map (by simp [Function.Injective]), ?_⟩
  rintro ⟨x, y⟩ m u k rfl
  obtain ⟨_, _, h⟩ := List.mem_map.mp k
  exact (apex_mesh m).1 (Prod.mk.inj h).1.symm

private theorem forward (m : (u, v) ∈ arcs d) (k : (v, u) ∈ arcs d) : False := by
  have no (x : Site) (h : x ∈ rim d.1.length) : x ≠ apex := by
    rcases rim_point h with p | rfl
    · intro eq; subst x; exact absurd (lattice_bounds p).1 (by decide)
    · simp [pt, apex]
  simp only [arcs, List.mem_append, List.mem_map, Prod.mk.injEq] at m k
  rcases m with m | ⟨_, h, rfl, rfl⟩ <;> rcases k with k | ⟨_, g, eq, _⟩
  · exact (uphill m).not_gt (uphill k)
  · exact (apex_mesh m).2 eq.symm
  · exact (apex_mesh k).2 rfl
  · exact no _ h eq.symm

private theorem record_eq (l : List (Site × Site)) (v : List Site) :
    (total l v).1 = ((l.map fun t => (t.1, t.2, true)) : Multiset _) +
      ((l.map fun t => (t.2, t.1, false)) : Multiset _) ∧
    (total l v).2 = (v : Multiset Site) + (v : Multiset Site) := by
  induction l with
  | nil =>
    induction v with
    | nil => simp [total]
    | cons a v ih =>
      simp [total] at ih
      simp only [total, List.map_nil, List.sum_nil, List.map_cons, both, mark, Prod.mk_add_mk,
        Multiset.singleton_add, List.sum_cons, zero_add, Prod.fst_add, ih,
        Multiset.coe_nil, Prod.snd_add, Multiset.cons_add, Multiset.cons_coe, Multiset.coe_add,
        List.cons_append, Multiset.coe_eq_coe, List.perm_cons, true_and]
      exact List.perm_middle.symm
  | cons a l ih =>
    simp [total] at ih
    simp only [total, List.map_cons, arc, pair, side, Bool.not_true, Prod.mk_add_mk,
      Multiset.singleton_add, Multiset.add_zero, List.sum_cons, add_assoc, Prod.fst_add, ih,
      Multiset.cons_add, Multiset.cons_coe, Multiset.coe_add, List.cons_append, Multiset.coe_eq_coe,
      List.perm_cons, Prod.snd_add, Multiset.zero_add, and_true]
    exact List.perm_middle.symm

private theorem mem_total {l : List (Site × Site)} {v : List Site} {x y : Site} {b : Bool} :
    (x, y, b) ∈ (total l v).1 ↔ (b = true ∧ (x, y) ∈ l) ∨ (b = false ∧ (y, x) ∈ l) := by
  rw [(record_eq l v).1]
  simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_map]
  constructor
  · rintro (⟨⟨i,j⟩, m, e⟩ | ⟨⟨i,j⟩, m, e⟩) <;> simp at e <;> grind
  · rintro (⟨rfl, m⟩ | ⟨rfl, m⟩)
    · exact .inl ⟨_, m, rfl⟩
    · exact .inr ⟨_, m, rfl⟩

/-- The visible mesh with its perimeter cone meets the incidence and mark conditions. -/
theorem closed (d : Grid) : Closed apex (pt d.1.length d.1.length)
    (total (arcs d) (extras d ++ lattice d.1.length)) := by
  have nd := arcs_nodup d
  refine ⟨?_, fun x y b e => ?_, fun x y b e => ?_, fun x y b e => ?_⟩
  · rw [darts, (record_eq _ _).1, Multiset.map_add, Multiset.nodup_add]
    simp only [Multiset.map_coe, List.map_map, Function.comp_def, Multiset.coe_nodup,
      Prod.mk.eta]
    rw [show (fun x : Site × Site => x) = id from rfl, List.map_id]
    refine ⟨nd, nd.map (by rintro ⟨x,y⟩ ⟨i,j⟩; simp [and_comm]), Multiset.disjoint_left.mpr ?_⟩
    rintro ⟨x,y⟩ m k
    obtain ⟨⟨i,j⟩, h, e⟩ := List.mem_map.mp (Multiset.mem_coe.mp k)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact forward (Multiset.mem_coe.mp m) h
  · rintro rfl
    rcases mem_total.mp e with ⟨_, h⟩ | ⟨_, h⟩ <;> exact forward h h
  · rw [mem_total] at e ⊢
    cases b <;> simp_all
  · rw [(record_eq _ _).2, Multiset.count_add]
    have cover : x ∈ extras d ++ lattice d.1.length ∨ x = apex ∨ x = pt d.1.length d.1.length := by
      rcases mem_total.mp e with ⟨_, m⟩ | ⟨_, m⟩
      · rcases List.mem_append.mp m with m | m
        · exact (mesh_ends m).1.imp_right Or.inr
        obtain ⟨_, _, eq⟩ := List.mem_map.mp m
        exact .inr (.inl (Prod.mk.inj eq).1.symm)
      · rcases List.mem_append.mp m with m | m
        · exact (mesh_ends m).2.imp_right Or.inr
        obtain ⟨_, h, eq⟩ := List.mem_map.mp m
        rw [← (Prod.mk.inj eq).2]
        exact (rim_point h).imp (fun g => List.mem_append.mpr (.inr g)) Or.inr
    split_ifs with h
    · have miss : x ∉ extras d ++ lattice d.1.length := by
        intro m
        rcases List.mem_append.mp m with p | p
        · have := extra_bounds p
          rcases h with rfl | rfl <;> simp [pt, apex] at this
        · have := lattice_bounds p
          rcases h with rfl | rfl <;> simp [pt, apex] at this
      simp [miss]
    · rw [Multiset.count_eq_one_of_mem (Multiset.coe_nodup.mpr (nodes d))
        (Multiset.mem_coe.mpr (cover.resolve_right h))]

/-- Every augmented arc occurs with a forward flag. -/
theorem arc_mem {a : List (Site × Site)} {l : List Site} (h : (u, v) ∈ a) :
    (u, v, true) ∈ (total a l).1 := mem_total.mpr (.inl ⟨rfl, h⟩)

/-- The apex is adjacent to the unmarked corner of every nonempty square. -/
theorem outer_edge (h : 0 < d.1.length) : (apex, pt d.1.length d.1.length) ∈ arcs d := by
  refine List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ?_, rfl⟩))
  refine List.mem_append.mpr (.inl (List.mem_append.mpr (.inr ?_)))
  exact List.mem_map.mpr ⟨d.1.length - 1, List.mem_range.mpr (by omega), by
    rw [Nat.sub_add_cancel h]⟩

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid.Patch
