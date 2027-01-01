/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescenceDefs
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# The finite-grid decision problem

A grid tree lists one incoming edge for each occupied point except the origin. A grid
with spacing two charges two per nonorigin point, independently of the chosen parent.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence

/-- A point with natural-number coordinates. -/
abbrev Point := ℕ × ℕ

/-- The ordered pair of endpoints of a directed grid edge. -/
abbrev GridEdge := Point × Point

/-- Sum of the two coordinate increases, with each negative difference truncated to zero. -/
def distStep (e : GridEdge) : ℕ := (e.2.1 - e.1.1) + (e.2.2 - e.1.2)

/-- The first coordinate is strictly smaller than the second and no member of the axis lies
strictly between them. -/
def adjacent (X : Finset ℕ) (a b : ℕ) : Prop :=
  a < b ∧ ∀ x ∈ X, x ≤ a ∨ b ≤ x

/-- The origin and the edge targets form a duplicate-free list of grid points containing every
terminal. Each edge starts in the list and takes one positive horizontal or vertical step
between adjacent coordinates. The sum of the lengths is within the instance budget. -/
def GridTree (X Y : Finset ℕ) (i : RectilinearSteinerArborescenceInstance)
    (es : List GridEdge) : Prop :=
  let points := (0, 0) :: es.map Prod.snd
  (∀ p ∈ i.1, p ∈ points) ∧ (∀ p ∈ points, p.1 ∈ X ∧ p.2 ∈ Y) ∧
  points.Nodup ∧ (∀ e ∈ es, e.1 ∈ points ∧
    ((e.1.2 = e.2.2 ∧ adjacent X e.1.1 e.2.1) ∨
     (e.1.1 = e.2.1 ∧ adjacent Y e.1.2 e.2.2))) ∧
  (es.map distStep).sum ≤ i.2

/-- There exists a finite subset of the square from zero to `B` containing the origin and all
terminals in `P`, with a left or lower neighbor in the set for every nonorigin member and twice
the number of nonorigin members at most `k`. -/
def Occupied (B : ℕ) (P : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (0, 0) ∈ S ∧ (∀ p ∈ P, p ∈ S) ∧
    (∀ p ∈ S, p.1 ≤ B ∧ p.2 ≤ B ∧ (p ≠ (0, 0) →
      (0 < p.1 ∧ (p.1 - 1, p.2) ∈ S) ∨ (0 < p.2 ∧ (p.1, p.2 - 1) ∈ S))) ∧
    2 * (S.card - 1) ≤ k

/-- Double both coordinates of every terminal while keeping the budget `k`. -/
def doubled (P : List (ℕ × ℕ)) (k : ℕ) : RectilinearSteinerArborescenceInstance :=
  (P.map fun p => (2 * p.1, 2 * p.2), k)

/-- Even coordinates from zero through `2 * B` inclusive. -/
def evenAxis (B : ℕ) : Finset ℕ := (Finset.range (B + 1)).image (2 * ·)

/-- Membership in the doubled axis means there is a natural number at most `B` whose double is
the given coordinate. -/
theorem mem_evenAxis {B x : ℕ} : x ∈ evenAxis B ↔ ∃ t ≤ B, 2 * t = x := by
  simp only [evenAxis, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

private theorem adjacent_even {B x y : ℕ} (hx : x ∈ evenAxis B) (hy : y ∈ evenAxis B) :
    adjacent (evenAxis B) x y ↔ y = x + 2 := by
  obtain ⟨a, ha, rfl⟩ := mem_evenAxis.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_evenAxis.mp hy
  constructor
  · rintro ⟨hlt, h⟩
    have := h _ (mem_evenAxis.mpr ⟨a + 1, by omega, rfl⟩)
    omega
  · intro he
    refine ⟨by omega, fun z hz => ?_⟩
    obtain ⟨c, _, rfl⟩ := mem_evenAxis.mp hz
    omega

private theorem occupied_of_edges {B k : ℕ} {P : List (ℕ × ℕ)} {es : List GridEdge}
    (h : GridTree (evenAxis B) (evenAxis B) (doubled P k) es) : Occupied B P k := by
  let points := (0, 0) :: es.map Prod.snd
  let half (p : ℕ × ℕ) := (p.1 / 2, p.2 / 2)
  let S := (points.map half).toFinset
  obtain ⟨hP, hb, _, he, hk⟩ := h
  have hm (p : ℕ × ℕ) (hp : p ∈ points) : half p ∈ S :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hp)
  have steps (e : GridEdge) (h : e ∈ es) :
      (e.1.2 = e.2.2 ∧ e.2.1 = e.1.1 + 2) ∨ (e.1.1 = e.2.1 ∧ e.2.2 = e.1.2 + 2) := by
    obtain ⟨ha, hd⟩ := he e h
    have ht := hb e.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
    rwa [adjacent_even (hb _ ha).1 ht.1, adjacent_even (hb _ ha).2 ht.2] at hd
  refine ⟨S, hm (0, 0) List.mem_cons_self, ?_, ?_, ?_⟩
  · intro p hp
    have hv := hm (2 * p.1, 2 * p.2) (hP _ (List.mem_map_of_mem hp))
    simpa only [half, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Prod.mk.eta] using hv
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨x, hx, hx'⟩ := mem_evenAxis.mp (hb q hq).1
    obtain ⟨y, hy, hy'⟩ := mem_evenAxis.mp (hb q hq).2
    refine ⟨show q.1 / 2 ≤ B by omega, show q.2 / 2 ≤ B by omega, ?_⟩
    intro hn
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact (hn rfl).elim
    obtain ⟨e, h, rfl⟩ := List.mem_map.mp hq'
    have ha := hm _ (he e h).1
    rcases steps e h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine Or.inl ⟨show 0 < e.2.1 / 2 by omega, ?_⟩
      convert ha using 1
      apply Prod.ext <;> simp only [half] <;> omega
    · refine Or.inr ⟨show 0 < e.2.2 / 2 by omega, ?_⟩
      convert ha using 1
      apply Prod.ext <;> simp only [half] <;> omega
  · have hsize : S.card ≤ es.length + 1 := by
      simpa only [points, List.length_map, List.length_cons] using
        (List.toFinset_card_le (l := points.map half))
    have hcost : 2 * es.length ≤ k := by
      rw [List.sum_eq_length_nsmul _ 2 ?_, List.length_map, smul_eq_mul, Nat.mul_comm] at hk
      · exact hk
      · intro v hv
        obtain ⟨e, he', rfl⟩ := List.mem_map.mp hv
        unfold distStep
        rcases steps e he' with h' | h' <;> omega
    omega

private theorem edges_of_occupied {B k : ℕ} {P : List (ℕ × ℕ)} (h : Occupied B P k) :
    ∃ es, GridTree (evenAxis B) (evenAxis B) (doubled P k) es := by
  obtain ⟨S, hz, ht, hb, hk⟩ := h
  let L := (S.erase (0, 0)).toList
  let scale (p : ℕ × ℕ) := (2 * p.1, 2 * p.2)
  let parent (p : ℕ × ℕ) := if 0 < p.1 ∧ (p.1 - 1, p.2) ∈ S then (p.1 - 1, p.2)
    else (p.1, p.2 - 1)
  let edge (p : ℕ × ℕ) : GridEdge := (scale (parent p), scale p)
  have hm {p} (hp : p ∈ L) := Finset.mem_erase.mp (Finset.mem_toList.mp hp)
  have hpar (p) (hp : p ∈ L) : parent p ∈ S ∧
      (((parent p).2 = p.2 ∧ p.1 = (parent p).1 + 1) ∨
       ((parent p).1 = p.1 ∧ p.2 = (parent p).2 + 1)) := by
    have h := (hb p (hm hp).2).2.2 (hm hp).1
    unfold parent
    split
    · rename_i h₁
      exact ⟨h₁.2, Or.inl ⟨rfl, (Nat.sub_add_cancel h₁.1).symm⟩⟩
    · rename_i h₁
      obtain ⟨ha, ha'⟩ := h.resolve_left h₁
      exact ⟨ha', Or.inr ⟨rfl, (Nat.sub_add_cancel ha).symm⟩⟩
  have hmem (p) (hp : p ∈ S) : scale p ∈ (0, 0) :: L.map scale := by
    by_cases h₀ : p = (0, 0)
    · subst p; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem
      (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h₀, hp⟩)))
  have hxy (p) (hp : p ∈ S) : (scale p).1 ∈ evenAxis B ∧ (scale p).2 ∈ evenAxis B :=
    ⟨mem_evenAxis.mpr ⟨_, (hb p hp).1, rfl⟩, mem_evenAxis.mpr ⟨_, (hb p hp).2.1, rfl⟩⟩
  refine ⟨L.map edge, ?_⟩
  unfold GridTree
  rw [List.map_map]
  change _ ∧ (∀ p ∈ (0, 0) :: L.map scale, _) ∧ ((0, 0) :: L.map scale).Nodup ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hmem q (ht q hq)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hq
    · exact hxy _ hz
    obtain ⟨q, hL, rfl⟩ := List.mem_map.mp hq
    exact hxy _ (hm hL).2
  · have hi : Function.Injective scale := by
      intro p q heq
      simp only [scale, Prod.mk.injEq] at heq
      apply Prod.ext <;> omega
    refine List.Nodup.cons ?_ ((Finset.nodup_toList _).map hi)
    intro h₀
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp h₀
    exact (hm hp).1 (hi (show scale p = scale (0, 0) from heq))
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have ha := hxy _ (hpar p hp).1
    have hq := hxy _ (hm hp).2
    refine ⟨hmem _ (hpar p hp).1, ?_⟩
    dsimp only [edge]
    rw [adjacent_even ha.1 hq.1, adjacent_even ha.2 hq.2]
    dsimp only [scale]
    rcases (hpar p hp).2 with h' | h' <;> omega
  · rw [List.sum_eq_length_nsmul _ 2 ?_, List.length_map, List.length_map, smul_eq_mul,
      Nat.mul_comm, show L.length = S.card - 1 from
        (Finset.length_toList _).trans (Finset.card_erase_of_mem hz)]
    · exact hk
    · intro a ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      dsimp only [distStep, edge, scale]
      rcases (hpar p hp).2 with h' | h' <;> omega

/-- There exists an edge list forming a grid tree for the doubled terminals on the even axes
through `2 * B` within budget `k` exactly when `Occupied B P k` holds. -/
theorem doubled_grid_iff (B : ℕ) (P : List (ℕ × ℕ)) (k : ℕ) :
    (∃ es, GridTree (evenAxis B) (evenAxis B) (doubled P k) es) ↔ Occupied B P k :=
  ⟨fun ⟨_, h⟩ => occupied_of_edges h, edges_of_occupied⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence
