/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Frame

/-!
# Well-formedness of the geometric traveling salesman instances

All points are distinct. In an instance with at least one column, their pairwise
discretized distances are at least six.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

theorem sq_self (p : Pt) : sq p p = 0 := by simp [sq]

private theorem blocks_nodup (r m : ℕ) (f : ℕ → ℕ → List Pt)
    (hn : ∀ i j, (f i j).Nodup)
    (hb : ∀ i j p, p ∈ f i j → 38 * j + 23 ≤ p.1 ∧ p.1 ≤ 38 * j + 55 ∧
      60 * i ≤ p.2 ∧ p.2 ≤ 60 * i + 53) :
    ((List.range r).flatMap fun i => (List.range m).flatMap (f i)).Nodup := by
  apply indexed_nodup
  · intro i _
    apply indexed_nodup _ _ (fun j _ => hn i j)
    intro j _ k _ p hj hk
    have := hb i j p hj; have := hb i k p hk; omega
  · intro i _ k _ p hi hk
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp hk
    have := hb i j p hj; have := hb k l p hl; omega

theorem shift_inj (i j : ℕ) : Function.Injective (shift i j) := by
  rintro ⟨x, y⟩ ⟨u, v⟩ h
  simpa [shift] using h

theorem tile_nodup (s : Lamp) : (tile s).Nodup := by
  rcases s with ⟨_ | _, _ | _⟩ <;> decide +kernel

theorem token_nodup : token.Nodup := by decide

theorem cell_inj (g : Grid) (i j k l : ℕ) (hk : k < 36) (hl : l < 36)
    (h : cell g i j k = cell g i j l) : k = l := by
  rw [cell_eq _ _ _ _ hk, cell_eq _ _ _ _ hl] at h
  exact (List.Nodup.getElem_inj_iff (tile_nodup _)).mp (shift_inj _ _ h)

theorem gap_inj (i j k l : ℕ) (hk : k < 6) (hl : l < 6)
    (h : gap i j k = gap i j l) : k = l := by
  unfold gap at h
  rw [List.getD_eq_getElem _ _ (show k < token.length from hk),
    List.getD_eq_getElem _ _ (show l < token.length from hl)] at h
  exact (List.Nodup.getElem_inj_iff token_nodup).mp (shift_inj _ _ h)

theorem cells_nodup (n m : ℕ) (g : Grid) : (cells n m g).Nodup := by
  apply blocks_nodup _ _ (fun i j => (tile (g i j)).map (shift i j))
    (fun i j => (tile_nodup _).map (shift_inj _ _))
  intro i j p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
  have he : k < 36 := by rwa [tile_length] at hk
  have h := cell_box g i j k he
  rw [cell_eq _ _ _ _ he] at h
  omega

theorem gaps_nodup (n m : ℕ) : (gaps n m).Nodup := by
  apply blocks_nodup _ _ (fun i j => token.map (shift i j))
    (fun i j => token_nodup.map (shift_inj _ _))
  intro i j p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
  have h := gap_box i j k hk
  rw [gap, List.getD_eq_getElem _ _ hk] at h
  omega

theorem board_nodup (n m : ℕ) (g : Grid) : (board n m g).Nodup := by
  rw [board, List.nodup_append, List.nodup_append]
  refine ⟨⟨frame_nodup n m, cells_nodup n m g, ?_⟩, gaps_nodup n m, ?_⟩
  · rintro p hp _ hq rfl
    obtain ⟨i, _, j, hj, k, hk, rfl⟩ := mem_cells.mp hq
    have := (frame_cell hp g i j k hj hk (by rw [sq_self]; decide)).1
    rw [sq_self] at this; omega
  · rintro p hp _ hq rfl
    obtain ⟨i, _, j, hj, k, hk, rfl⟩ := mem_gaps.mp hq
    rcases List.mem_append.mp hp with hp | hp
    · have := frame_gap hp i j k hj hk
      rw [sq_self] at this; omega
    · obtain ⟨r, _, s, _, v, hv, he⟩ := mem_cells.mp hp
      have := (gap_cell g i j k r s v hk hv (by rw [he, sq_self]; decide)).2.1
      rw [he, sq_self] at this; omega

theorem instance_wf (n m : ℕ) (g : Grid) : WellFormed (instanceOf n m g) := by
  have h : 0 < (board n m g).length := by simp [board, frame, closure]
  refine ⟨by simpa [instanceOf] using h, ?_, by simp only [instanceOf]; omega⟩
  simp only [instanceOf, List.map_map]
  apply (board_nodup _ _ _).map
  rintro ⟨x, y⟩ ⟨u, v⟩ he
  simpa [point, pack, toInt] using he

theorem cell_min (g : Grid) (i j k v : ℕ) (hk : k < 36) (hv : v < 36) (hne : k ≠ v) :
    25 < sq (cell g i j k) (cell g i j v) := by
  have a : ∀ s : Lamp, ∀ x ∈ tile s, ∀ y ∈ tile s, x ≠ y → 25 < sq x y := by
    rintro ⟨_ | _, _ | _⟩ <;> decide +kernel
  rw [cell_eq _ _ _ _ hk, cell_eq _ _ _ _ hv, shift_sq]
  apply a _ _ (List.getElem_mem _) _ (List.getElem_mem _)
  exact fun e => hne ((List.Nodup.getElem_inj_iff (tile_nodup _)).mp e)

theorem gap_min (i j k v : ℕ) (hk : k < 6) (hv : v < 6) (hne : k ≠ v) :
    25 < sq (gap i j k) (gap i j v) := by
  have a : ∀ k ∈ List.range 6, ∀ v ∈ List.range 6, k ≠ v →
      25 < sq (token.getD k (0, 0)) (token.getD v (0, 0)) := by decide
  rw [gap, gap, shift_sq]
  exact a _ (List.mem_range.mpr hk) _ (List.mem_range.mpr hv) hne

theorem board_min {n m : ℕ} {g : Grid} (hm : 0 < m) {p q : Pt}
    (hp : p ∈ board n m g) (hq : q ∈ board n m g) (hne : p ≠ q) : 25 < sq p q := by
  by_contra! hd
  have hb := sq_bound (n := 5) hd
  have h' : sq q p ≤ 25 := by rwa [sq_flip]
  simp only [board, List.mem_append, mem_cells, mem_gaps] at hp hq
  rcases hp with (hp | ⟨i, _, j, hj, k, hk, rfl⟩) | ⟨i, _, j, hj, k, hk, rfl⟩ <;>
    rcases hq with (hq | ⟨r, _, s, hs, v, hv, rfl⟩) | ⟨r, _, s, hs, v, hv, rfl⟩
  · obtain ⟨hx, hy, _⟩ := frame_box hp
    obtain ⟨hu, hw, _⟩ := frame_box hq
    apply hne; ext <;> omega
  · exact Nat.not_lt.mpr hd (frame_cell hp g r s v hs hv (by omega)).1
  · have := frame_gap hp r s v hs hv; omega
  · exact Nat.not_lt.mpr h' (frame_cell hq g i j k hj hk (by omega)).1
  · obtain ⟨rfl, h⟩ := cell_separated g i j k r s v hk hv (by omega)
    obtain rfl : j = s := by omega
    exact Nat.not_lt.mpr hd (cell_min g i j k v hk hv (by rintro rfl; exact hne rfl))
  · have := (gap_cell g r s v i j k hv hk (by omega)).2.1; omega
  · have := frame_gap hq i j k hj hk; omega
  · have := (gap_cell g i j k r s v hk hv (by omega)).2.1; omega
  · obtain ⟨rfl, rfl⟩ := gap_separated i j k r s v hk hv (by omega)
    exact Nat.not_lt.mpr hd (gap_min i j k v hk hv (by rintro rfl; exact hne rfl))

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
