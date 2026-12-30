/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Splitting vertices for DOMINATING SET

Replace each vertex by a four-vertex path. Edges go from the last port of the lower
vertex to the first port of the higher one, according to a height function separating
neighbors. The minimum cost increases by one per vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortSplit

open MetaMathlibExt.Complexity.NPComplete.DominatingSet

def path (v : ℕ) : List (ℕ × ℕ) :=
  [(4 * v, 4 * v + 1), (4 * v + 1, 4 * v + 2), (4 * v + 2, 4 * v + 3)]

def wire (h : ℕ → ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  if h e.1 < h e.2 then (4 * e.1 + 3, 4 * e.2) else (4 * e.1, 4 * e.2 + 3)

def split (I : DominatingSetInstance) (h : ℕ → ℕ) : DominatingSetInstance :=
  (4 * I.1, (List.range I.1).flatMap path ++ I.2.1.map (wire h), I.1 + I.2.2)

variable {I : DominatingSetInstance} {h : ℕ → ℕ}

private theorem path_bounds {v : ℕ} {e : ℕ × ℕ} (he : e ∈ path v) :
    4 * v ≤ e.1 ∧ e.1 + 1 = e.2 ∧ e.2 < 4 * v + 4 := by
  simp only [path, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> dsimp <;> omega

private theorem wire_bounds (h : ℕ → ℕ) (e : ℕ × ℕ) :
    (wire h e).1 / 4 = e.1 ∧ (wire h e).2 / 4 = e.2 := by
  unfold wire
  split <;> dsimp <;> omega

theorem wellFormed (h : ℕ → ℕ) (nd : I.2.1.Nodup)
    (ord : ∀ e ∈ I.2.1, e.1 < e.2 ∧ e.2 < I.1) :
    DominatingSet.WellFormed (split I h) := by
  have bounds : ∀ e ∈ (split I h).2.1, e.1 < e.2 ∧ e.2 < 4 * I.1 := by
    intro e he
    simp only [split, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at he
    rcases he with ⟨v, hv, he⟩ | ⟨d, hd, rfl⟩
    · have := path_bounds he
      omega
    · have := wire_bounds h d
      have := ord d hd
      omega
  refine ⟨List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, nd.map ?_, ?_⟩, ?_⟩
  · intro v _
    simp [path]
  · refine List.nodup_range.imp fun {a b} hab => List.disjoint_left.mpr ?_
    intro e ha hb
    have := path_bounds ha
    have := path_bounds hb
    omega
  · intro a b he
    have ha := wire_bounds h a
    rw [he] at ha
    have hb := wire_bounds h b
    exact Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)
  · intro e he f hd heq
    subst f
    obtain ⟨v, _, hp⟩ := List.mem_flatMap.mp he
    obtain ⟨d, hmem, rfl⟩ := List.mem_map.mp hd
    have := path_bounds hp
    have := wire_bounds h d
    have := ord d hmem
    omega
  · intro e he
    have hb := bounds e he
    refine ⟨hb.1.trans hb.2, hb.2, hb.1.ne, fun hr => ?_⟩
    exact hb.1.asymm (bounds _ hr).1

def site {n : ℕ} (v : Fin n) (i : Fin 4) : Fin (4 * n) :=
  ⟨4 * v.val + i.val, by omega⟩

def owner {n : ℕ} (v : Fin (4 * n)) : Fin n := ⟨v.val / 4, by omega⟩

@[simp] theorem owner_site {n : ℕ} (v : Fin n) (i : Fin 4) : owner (site v i) = v := by
  ext
  simp only [owner, site]
  omega

theorem exists_site {n : ℕ} (v : Fin (4 * n)) : ∃ a i, v = site (n := n) a i := by
  refine ⟨owner v, ⟨v.val % 4, by omega⟩, Fin.ext ?_⟩
  simp only [site, owner]
  omega

private theorem mem_paths {n : ℕ} (a b : Fin n) (i j : Fin 4) :
    ((site a i).val, (site b j).val) ∈ (List.range n).flatMap path ↔
      a = b ∧ i.val + 1 = j.val := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, _, hv⟩
    have := path_bounds hv
    simp only [site] at this
    omega
  · rintro ⟨rfl, he⟩
    refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
    simp only [path, site, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    omega

private theorem mem_wires (a b : Fin I.1) (i j : Fin 4) :
    ((site a i).val, (site b j).val) ∈ I.2.1.map (wire h) ↔
      (a.val, b.val) ∈ I.2.1 ∧
        (if h a < h b then i = 3 ∧ j = 0 else i = 0 ∧ j = 3) := by
  have eq (e : ℕ × ℕ) : wire h e = ((site a i).val, (site b j).val) ↔
      e = (a.val, b.val) ∧ (if h a < h b then i = 3 ∧ j = 0 else i = 0 ∧ j = 3) := by
    by_cases he : e = (a.val, b.val)
    · subst e
      simp only [wire, site, true_and]
      split <;> simp only [Prod.mk.injEq] <;> omega
    · have hb := wire_bounds h e
      simp only [he, false_and, iff_false]
      intro heq
      rw [heq] at hb
      simp only [site] at hb
      exact he (Prod.ext (by omega) (by omega))
  simp only [List.mem_map, eq, ← and_assoc, exists_and_right, exists_eq_right]

def Rising (I : DominatingSetInstance) (h : ℕ → ℕ) : Prop :=
  ∀ e ∈ I.2.1, h e.1 ≠ h e.2

def Link (I : DominatingSetInstance) (h : ℕ → ℕ) (a b : Fin I.1) : Prop :=
  (Graph I).Adj a b ∧ h a < h b

theorem adj_iff (hr : Rising I h) (a b : Fin I.1) (i j : Fin 4) :
    (Graph (split I h)).Adj (site a i) (site b j) ↔
      (a = b ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
      (Link I h a b ∧ i = 3 ∧ j = 0) ∨ (Link I h b a ∧ i = 0 ∧ j = 3) := by
  have he : site a i = site b j ↔ a = b ∧ i = j := by
    rw [Fin.ext_iff]; simp only [site]; omega
  have hab : (a.val, b.val) ∈ I.2.1 → h a ≠ h b := hr _
  have hba : (b.val, a.val) ∈ I.2.1 → h b ≠ h a := hr _
  change (site a i ≠ site b j ∧
    (((site a i).val, (site b j).val) ∈ (split I h).2.1 ∨
      ((site b j).val, (site a i).val) ∈ (split I h).2.1)) ↔ _
  simp only [split, List.mem_append, mem_paths, mem_wires, ne_eq, he, Link]
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  split_ifs <;> grind

/- A selected vertex pays for both ports. Otherwise leave the port facing a selected
neighbor uncovered by the single middle vertex chosen here. -/
private theorem lift_feasible (hr : Rising I h) (hI : DominatingSetFeasible I) :
    DominatingSetFeasible (split I h) := by
  classical
  obtain ⟨D, hD, hd⟩ := hI
  let lower (a : Fin I.1) := ∃ b ∈ D, Link I h b a
  let pick (a : Fin I.1) : Fin 4 := if a ∈ D then 0 else if lower a then 2 else 1
  let S := Finset.univ.image (fun a => site a (pick a)) ∪ D.image (fun a => site a 3)
  have picked (a) : site a (pick a) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  have left (a) (ha : a ∈ D) : site a 0 ∈ S := by simpa [pick, ha] using picked a
  have right (a) (ha : a ∈ D) : site a 3 ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  refine ⟨S, ?_, fun v => ?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans hD))
    exact Finset.card_image_le.trans (by simp)
  obtain ⟨a, i, rfl⟩ := exists_site (n := I.1) v
  have near (j : Fin 4) (hj : site a j ∈ S) (hij : i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) :
      site a i ∈ S ∨ ∃ u ∈ S, (Graph (split I h)).Adj u (site a i) := by
    by_cases he : i = j
    · exact Or.inl (he.symm ▸ hj)
    exact Or.inr ⟨_, hj, (adj_iff hr a a j i).mpr (.inl ⟨rfl, by omega⟩)⟩
  by_cases ha : a ∈ D
  · by_cases hi : i.val < 2
    · exact near 0 (left a ha) (by omega)
    · exact near 3 (right a ha) (by omega)
  have hp := picked a
  by_cases hl : lower a
  · simp only [pick, ha, hl, ↓reduceIte] at hp
    by_cases hi : i = 0
    · subst i
      obtain ⟨c, hc, hc'⟩ := hl
      exact Or.inr ⟨_, right c hc, (adj_iff hr c a 3 0).mpr (.inr (.inl ⟨hc', rfl, rfl⟩))⟩
    exact near 2 hp (by omega)
  · simp only [pick, ha, hl, ↓reduceIte] at hp
    by_cases hi : i = 3
    · subst i
      obtain ⟨b, hb, hba⟩ := (hd a).resolve_left ha
      have hlt : h a < h b := by
        have hne : h a ≠ h b := by
          rcases hba.2 with e | e
          · exact (hr _ e).symm
          · exact hr _ e
        exact lt_of_le_of_ne (le_of_not_gt fun e => hl ⟨b, hb, hba, e⟩) hne
      exact Or.inr ⟨_, left b hb, (adj_iff hr b a 0 3).mpr
        (.inr (.inr ⟨⟨hba.symm, hlt⟩, rfl, rfl⟩))⟩
    exact near 1 hp (by omega)

/- Reserve a vertex dominating the first middle site in each path. The owners of all
remaining choices give the original dominating set. -/
private theorem project_feasible (hr : Rising I h) (hs : DominatingSetFeasible (split I h)) :
    DominatingSetFeasible I := by
  obtain ⟨S, hS, hd⟩ := hs
  change Finset (Fin (4 * I.1)) at S
  have cover (a : Fin I.1) (i : Fin 4) : ∃ b j, site (n := I.1) b j ∈ S ∧
      ((b = a ∧ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) ∨
        ((Graph I).Adj b a ∧ ((j = 3 ∧ i = 0) ∨ (j = 0 ∧ i = 3)))) := by
    rcases hd (site a i) with hi | ⟨u, hu, hu'⟩
    · exact ⟨a, i, hi, .inl ⟨rfl, by omega⟩⟩
    obtain ⟨b, j, rfl⟩ := exists_site (n := I.1) u
    refine ⟨b, j, hu, ?_⟩
    rcases (adj_iff hr b a j i).mp hu' with ⟨he, hij⟩ | ⟨e, hj, hi⟩ | ⟨e, hj, hi⟩
    · exact .inl ⟨he, by omega⟩
    · exact .inr ⟨e.1, .inl ⟨hj, hi⟩⟩
    · exact .inr ⟨e.1.symm, .inr ⟨hj, hi⟩⟩
  have middle (a : Fin I.1) (i : Fin 4) (hi : i = 1 ∨ i = 2) :
      ∃ j, site a j ∈ S ∧ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
    obtain ⟨b, j, hj, (⟨rfl, he⟩ | ⟨_, he⟩)⟩ := cover a i
    · exact ⟨j, hj, he⟩
    · omega
  choose f hf using fun a => middle a 1 (.inl rfl)
  let B := Finset.univ.image (fun a => site a (f a))
  let D := (S \ B).image (owner (n := I.1))
  have unique (a) (ha : a ∉ D) (j) (hj : site a j ∈ S) : j = f a := by
    have hB : site a j ∈ B := by
      by_contra hn
      exact ha (Finset.mem_image.mpr ⟨_, Finset.mem_sdiff.mpr ⟨hj, hn⟩, owner_site a j⟩)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hB
    have he : b = a := by simpa using congrArg owner hb
    subst b
    simp only [site, Fin.mk.injEq] at hb
    omega
  have internal (a) (ha : a ∉ D) (j) (hj : site a j ∈ S) : j = 1 ∨ j = 2 := by
    obtain ⟨k, hk, h₂⟩ := middle a 2 (.inr rfl)
    have := (hf a).2
    rw [unique a ha k hk] at h₂
    rw [unique a ha j hj]
    omega
  refine ⟨D, ?_, fun a => ?_⟩
  · have sub : B ⊆ S := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hf a).1
    have inj : Function.Injective (fun a => site a (f a)) :=
      Function.LeftInverse.injective (g := owner) fun a => owner_site a (f a)
    have card : B.card = I.1 := by simp [B, Finset.card_image_of_injective _ inj]
    apply Finset.card_image_le.trans
    rw [Finset.card_sdiff_of_subset sub, card]
    change S.card ≤ I.1 + I.2.2 at hS
    omega
  · by_contra! hbad
    have localCover (i : Fin 4) : i.val ≤ (f a).val + 1 ∧ (f a).val ≤ i.val + 1 := by
      obtain ⟨b, j, hj, (⟨rfl, he⟩ | ⟨e, he⟩)⟩ := cover a i
      · rwa [unique _ hbad.1 _ hj] at he
      · have := internal b (fun hb => hbad.2 b hb e) j hj
        omega
    have := localCover (0 : Fin 4)
    have := localCover (3 : Fin 4)
    omega

theorem feasible_iff (hr : Rising I h) :
    DominatingSetFeasible (split I h) ↔ DominatingSetFeasible I :=
  ⟨project_feasible hr, lift_feasible hr⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PortSplit
