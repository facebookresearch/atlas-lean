/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
public import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.List.ProdSigma

/-!
# Primal mesh with signed-choice ladders

The Boolean axis is false for east and true for north. A dual link is perpendicular to
the primal link it decorates. Names consist of two lattice coordinates and a slot. Slot
zero belongs to the lattice point, and each outgoing link owns eight more slots.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid

/-- A primal link is its starting coordinates and the flag for a northward step. -/
abbrev Link := ℕ × ℕ × Bool

/-- A vertex is named by the lattice coordinates of its block and a slot. -/
abbrev Site := ℕ × ℕ × ℕ

/-- Start of a link. -/
def tail (e : Link) : Site := (e.1, e.2.1, 0)

/-- End of a link, one step north or east of its start. -/
def tip (e : Link) : Site :=
  if e.2.2 then (e.1, e.2.1 + 1, 0) else (e.1 + 1, e.2.1, 0)

/-- A local slot names the start at zero, the end at nine and a private vertex for
indices from one through eight. Northward links shift private slots by eight. -/
def site (e : Link) (i : ℕ) : Site :=
  if i = 0 then tail e else if i = 9 then tip e else
    (e.1, e.2.1, if e.2.2 then i + 8 else i)

/-- All potential starts and directions, filtered to have both ends on the square of
lattice points from zero to `n` inclusive in both coordinates. -/
def links (n : ℕ) : List Link :=
  let l := List.range (n + 1)
  (l ×ˢ (l ×ˢ [false, true])).filter fun e =>
    if e.2.2 then decide (e.2.1 < n) else decide (e.1 < n)

/-- Whether a link of magnitude `w` appears across the given primal link. -/
def hit (d : Grid) (e : Link) (w : ℕ) : Bool :=
  d.2.any fun t => if e.2.2 then
    t.1 + 1 == e.1 && t.2.1 == e.2.1 && !t.2.2.1 && t.2.2.2 == w
  else t.1 == e.1 && t.2.1 + 1 == e.2.1 && t.2.2.1 && t.2.2.2 == w

/-- The decoration size, with priority for one in case of conflicting records. -/
def sizeAt (d : Grid) (e : Link) : ℕ :=
  if hit d e 1 then 1 else if hit d e 2 then 2 else 0

/-- A link of size one or two uses local positions one through `2*w` on the bare path
and their translates by four on the auxiliary chain. Other sizes give just the arc from
zero to nine. -/
def template (w : ℕ) : List (ℕ × ℕ) :=
  if w = 1 then [(0, 1), (2, 1), (2, 9), (1, 5), (6, 2), (6, 5)]
  else if w = 2 then [(0, 1), (2, 1), (2, 3), (4, 3), (4, 9), (1, 5), (6, 2),
    (3, 7), (8, 4), (6, 5), (6, 7), (8, 7)]
  else [(0, 9)]

/-- The decorated arc list before numbering vertices. -/
def mesh (d : Grid) : List (Site × Site) :=
  (links d.1.length).flatMap fun e =>
    (template (sizeAt d e)).map fun t => (site e t.1, site e t.2)

/-- A valid block on the square with side `n`, with slot number at most sixteen. -/
def Fits (n : ℕ) (a : Site) : Prop := a.1 ≤ n ∧ a.2.1 ≤ n ∧ a.2.2 < 17

variable {n w i j : ℕ} {e f : Link} {d : Grid} {u v : Site}

/-- Link membership tests exactly the two coordinate bounds, using a strict bound in
the direction of travel. -/
theorem mem_links : e ∈ links n ↔ e.1 ≤ n ∧ e.2.1 ≤ n ∧
    (if e.2.2 then e.2.1 < n else e.1 < n) := by
  rcases e with ⟨x, y, b⟩
  cases b <;> simp [links, Nat.lt_succ_iff] <;> omega

/-- An active arc is the image of one of the three local templates. -/
theorem mem_mesh : (u, v) ∈ mesh d ↔ ∃ e ∈ links d.1.length, ∃ i j,
    (i, j) ∈ template (sizeAt d e) ∧ site e i = u ∧ site e j = v := by
  simp [mesh, List.mem_flatMap, List.mem_map]

/-- The link size is at most two. -/
theorem sizeAt_le (d : Grid) (e : Link) : sizeAt d e ≤ 2 := by
  unfold sizeAt; split_ifs <;> decide

/-- The endpoints of any template arc have indices between zero and nine. -/
theorem slot_bounds (m : (i, j) ∈ template w) : i ≤ 9 ∧ j ≤ 9 := by
  unfold template at m
  split_ifs at m <;> simp at m <;> omega

/-- Every local slot from zero through nine is in range on a valid link. -/
theorem site_fits (h : e ∈ links n) (b : i ≤ 9) : Fits n (site e i) := by
  rw [mem_links] at h
  unfold site Fits tip tail
  split_ifs <;> simp_all <;> omega

/-- Every arc endpoint of the mesh fits the allocated block array. -/
theorem fits_mesh (h : (u, v) ∈ mesh d) : Fits d.1.length u ∧ Fits d.1.length v := by
  obtain ⟨a, ha, b, c, m, rfl, rfl⟩ := mem_mesh.mp h
  exact ⟨site_fits ha (slot_bounds m).1, site_fits ha (slot_bounds m).2⟩

/-- Every local slot has a different name on a fixed link. -/
theorem site_injective (e : Link) : Function.Injective (site e) := by
  intro i j h
  unfold site tail tip at h
  split_ifs at h <;> simp_all

/-- A private slot from one through eight determines the link, even when compared to
any slot from zero through nine on another link. -/
theorem private_link (a : 0 < i) (b : i < 9) (c : j ≤ 9) (h : site e i = site f j) : e = f := by
  rcases e with ⟨x, y, p⟩
  rcases f with ⟨u, v, q⟩
  cases p <;> cases q <;> simp [site, a.ne', b.ne, tail, tip] at h ⊢ <;>
    split_ifs at h <;> simp_all <;> omega

private theorem owner {r s t : ℕ} (a : (i, j) ∈ template w) (b : (r, s) ∈ template t)
    (h : site e i = site f r) (k : site e j = site f s) : e = f := by
  have bound {x y z} (m : (x, y) ∈ template z) : x < 9 ∧ 0 < y ∧ y ≤ 9 := by
    unfold template at m
    split_ifs at m <;> simp at m <;> omega
  obtain ⟨hi, hj, hj'⟩ := bound a
  obtain ⟨hr, hs, hs'⟩ := bound b
  by_cases n : i = 0
  · subst i
    by_cases m : j = 9
    · subst j
      have hr' : r = 0 := by
        by_contra! n
        unfold site tail tip at h
        split_ifs at h <;> simp_all
      have hs'' : s = 9 := by
        by_contra n
        unfold site tail tip at k
        split_ifs at k <;> simp_all
      subst r s
      rcases e with ⟨x, y, p⟩
      rcases f with ⟨u, v, q⟩
      cases p <;> cases q <;> simp_all [site, tail, tip]
    · exact private_link hj (lt_of_le_of_ne hj' m) hs' k
  · exact private_link (Nat.pos_of_ne_zero n) hi hr.le h

/-- The generated mesh has no repeated arcs, even for malformed weights. -/
theorem mesh_nodup (d : Grid) : (mesh d).Nodup := by
  have nodup : (links d.1.length).Nodup :=
    List.Nodup.filter _ (List.nodup_range.product (List.nodup_range.product (by decide)))
  apply List.nodup_flatMap.mpr
  constructor
  · intro e _
    have uniq : (template (sizeAt d e)).Nodup := by unfold template; split_ifs <;> decide
    exact uniq.map fun _ _ eq => Prod.ext ((site_injective e) (Prod.mk.inj eq).1)
      ((site_injective e) (Prod.mk.inj eq).2)
  · apply nodup.imp
    intro e f ne
    rw [Function.onFun]
    apply List.disjoint_left.mpr
    intro t ht hu
    obtain ⟨⟨i, j⟩, a, rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨r, s⟩, b, eq⟩ := List.mem_map.mp hu
    exact ne (owner a b (Prod.mk.inj eq.symm).1 (Prod.mk.inj eq.symm).2)

end MetaMathlibExt.Complexity.NPComplete.UpwardPlanarityTesting.Grid
