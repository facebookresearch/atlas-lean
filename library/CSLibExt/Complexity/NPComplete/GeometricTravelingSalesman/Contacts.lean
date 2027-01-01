/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Vertical

/-!
# Neighbourhoods of the tile points

The incidence table contains every possible tour edge at a tile vertex. Distinct
entries of a row denote distinct other endpoints, including on the boundary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

abbrev Key := ℕ × ℕ
abbrev Entry := ℕ × List Key

def dest (s : Lamp) (l r : Bool) (k v : ℕ) : Pt :=
  if v < 36 then (tile s).getD v (0, 0)
  else if v = 36 then (if l then (18, 35) else (17, if k = 12 then 32 else 38))
  else if v = 37 then (if r then (60, 35) else (61, if k = 17 then 32 else 38))
  else if v = 38 then (if k = 1 then 36 else 42, 10)
  else (if k = 33 then 36 else 42, 60)

def endpoint (g : Grid) (i j m k v : ℕ) :=
  shift i j (dest (g i j) (decide (j = 0)) (decide (j + 1 = m)) k v)

def other (k : ℕ) (e : Key) := if k = e.1 then e.2 else e.1

def key (k v : ℕ) : Key := if k < v then (k, v) else (v, k)

theorem internal (g : Grid) (i j m k v : ℕ) (h : v < 36) :
    endpoint g i j m k v = cell g i j v := by simp [endpoint, dest, h, cell]

theorem entry_ok (a : Entry) (ha : a ∈ incident) :
    a.1 < 36 ∧ ∀ e ∈ a.2, (a.1 = e.1 ∨ a.1 = e.2) ∧ e.1 < e.2 := by
  have t : ∀ a ∈ incident, a.1 < 36 ∧ ∀ e ∈ a.2, (a.1 = e.1 ∨ a.1 = e.2) ∧ e.1 < e.2 := by
    decide +kernel
  exact t a ha

theorem entry_nodup (g : Grid) (i j m : ℕ) (a : Entry) (ha : a ∈ incident) :
    (a.2.map fun e => endpoint g i j m a.1 (other a.1 e)).Nodup := by
  have t : ∀ s : Lamp, ∀ l r : Bool, ∀ a ∈ incident,
      (a.2.map fun e => dest s l r a.1 (other a.1 e)).Nodup := by
    rintro ⟨_ | _, _ | _⟩ <;> decide +kernel
  simpa only [List.map_map, Function.comp_def, endpoint] using
    (t (g i j) (decide (j = 0)) (decide (j + 1 = m)) a ha).map (shift_inj i j)

private theorem within (g : Grid) (i j : ℕ) (a : Entry) (ha : a ∈ incident) (v : ℕ) (hv : v < 36)
    (hne : a.1 ≠ v) (h : sq (cell g i j a.1) (cell g i j v) ≤ 36) : key a.1 v ∈ a.2 := by
  have t : ∀ s : Lamp, ∀ a ∈ incident, ∀ v ∈ List.range 36, a.1 ≠ v →
      sq ((tile s).getD a.1 (0, 0)) ((tile s).getD v (0, 0)) ≤ 36 → key a.1 v ∈ a.2 := by
    rintro ⟨_ | _, _ | _⟩ <;> decide +kernel
  rw [cell, cell, shift_sq] at h
  exact t _ a ha v (List.mem_range.mpr hv) hne h

private theorem outside (a : Entry) (ha : a ∈ incident) :
    ((a.1 = 12 ∨ a.1 = 18) → (a.1, 36) ∈ a.2) ∧
    ((a.1 = 17 ∨ a.1 = 23) → (a.1, 37) ∈ a.2) ∧
    ((a.1 = 1 ∨ a.1 = 2) → (a.1, 38) ∈ a.2) ∧
    ((a.1 = 33 ∨ a.1 = 34) → (a.1, 39) ∈ a.2) := by
  let ok (b : Entry) (x y z : ℕ) := !(b.1 == x || b.1 == y) || b.2.contains (b.1, z)
  have t : (incident.all fun b => ok b 12 18 36 && ok b 17 23 37 && ok b 1 2 38 &&
      ok b 33 34 39) = true := by unfold ok; decide +kernel
  have h := List.all_eq_true.mp t a ha
  simp [ok] at h
  grind

theorem exits_left (g : Grid) (i j : ℕ) :
    (cell g i j 12 = (38 * j + 23, 60 * i + 32)) ∧
      (cell g i j 18 = (38 * j + 23, 60 * i + 38)) := by
  unfold cell; rcases g i j with ⟨_ | _, _ | _⟩ <;> exact ⟨rfl, rfl⟩

theorem exits_right (g : Grid) (i j : ℕ) :
    (cell g i j 17 = (38 * j + 55, 60 * i + 32)) ∧
      (cell g i j 23 = (38 * j + 55, 60 * i + 38)) := by
  unfold cell; rcases g i j with ⟨_ | _, _ | _⟩ <;> exact ⟨rfl, rfl⟩

theorem upper_pts (g : Grid) (i j m : ℕ) :
    endpoint g i j m 1 38 = gap i j 4 ∧ endpoint g i j m 2 38 = gap i j 3 := ⟨rfl, rfl⟩

theorem lower_pts (g : Grid) (i j m : ℕ) :
    endpoint g i j m 33 39 = gap (i + 1) j 0 ∧ endpoint g i j m 34 39 = gap (i + 1) j 1 := by
  change shift i j (36, 60) = shift (i + 1) j (36, 0) ∧
    shift i j (42, 60) = shift (i + 1) j (42, 0)
  simp [shift, Nat.mul_add]

theorem left_pts (g : Grid) (i j m : ℕ) :
    endpoint g i (j + 1) m 12 36 = cell g i j 17 ∧
      endpoint g i (j + 1) m 18 36 = cell g i j 23 := by
  rw [(exits_right g i j).1, (exits_right g i j).2]
  simp [endpoint, dest, shift, Nat.mul_add, Nat.add_assoc]

theorem right_pts (g : Grid) (i j m : ℕ) (h : j + 1 < m) :
    endpoint g i j m 17 37 = cell g i (j + 1) 12 ∧
      endpoint g i j m 23 37 = cell g i (j + 1) 18 := by
  rw [(exits_left g i (j + 1)).1, (exits_left g i (j + 1)).2]
  simp [endpoint, dest, shift, Nat.mul_add, Nat.add_assoc, h.ne]

namespace Circuit

variable {n m : ℕ} {g : Grid} (C : Circuit n m g)

theorem covers {i j : ℕ} (hi : i < 2 * n + 2) (hj : j < m) (a : Entry) (ha : a ∈ incident)
    (x : Pt) (hx : C.Adj (cell g i j a.1) x) :
    ∃ e ∈ a.2, endpoint g i j m a.1 (other a.1 e) = x := by
  have hk := (entry_ok a ha).1
  have ho := outside a ha
  have hp := cell_mem g hi hj hk
  have hm : 0 < m := by omega
  have hq := (C.mem hx).2
  simp only [board, List.mem_append] at hq
  rcases hq with (hf | hb) | ht
  · have hd := C.near_body hm (C.symm hx) (Or.inl hf) (Or.inr hp)
    rcases (frame_cell hf g i j a.1 hj hk hd).2 with ⟨rfl, rfl, he⟩ | ⟨e, rfl, he⟩
    · exact ⟨_, ho.1 he, by simp [other, endpoint, dest, shift]⟩
    · subst m
      exact ⟨_, ho.2.1 he, by simp [other, endpoint, dest, shift, Nat.mul_add, Nat.add_assoc]⟩
  · have hd := C.near_body hm hx (Or.inr hp) (Or.inr hb)
    obtain ⟨r, _, s, hs, v, hv, rfl⟩ := mem_cells.mp hb
    obtain ⟨rfl, he⟩ := cell_separated g i j a.1 r s v hk hv hd
    rcases he with rfl | ⟨rfl,he,_⟩ | ⟨rfl,he,_⟩
    · have hn : a.1 ≠ v := fun e => C.ne hx (congrArg (cell g i j) e)
      refine ⟨_, within g i j a ha v hv hn hd, ?_⟩
      have h : other a.1 (key a.1 v) = v := by unfold key; split <;> simp [other, hn]
      rw [h, internal _ _ _ _ _ _ hv]
    · have h : a.1 = 17 ∨ a.1 = 23 := he.imp And.left And.left
      refine ⟨_, ho.2.1 h, ?_⟩
      rcases he with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> simp only [other, h, ↓reduceIte]
      · exact (right_pts g i j m hs).1
      · exact (right_pts g i j m hs).2
    · have h : a.1 = 12 ∨ a.1 = 18 := he.imp And.right And.right
      refine ⟨_, ho.1 h, ?_⟩
      rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp only [other, h, ↓reduceIte]
      · exact (left_pts g i s m).1
      · exact (left_pts g i s m).2
  · obtain ⟨r, _, s, _, v, hv, rfl⟩ := mem_gaps.mp ht
    obtain ⟨rfl, _, he⟩ := gap_cell g r s v i j a.1 hv hk (C.short hm (C.symm hx))
    rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · refine ⟨_, ho.2.2.1 (he.imp And.right And.right), ?_⟩
      rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp only [other, h, ↓reduceIte]
      · exact (upper_pts g r s m).1
      · exact (upper_pts g r s m).2
    · refine ⟨_, ho.2.2.2 (he.imp And.right And.right), ?_⟩
      rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp only [other, h, ↓reduceIte]
      · exact (lower_pts g i s m).1
      · exact (lower_pts g i s m).2

end Circuit
end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
