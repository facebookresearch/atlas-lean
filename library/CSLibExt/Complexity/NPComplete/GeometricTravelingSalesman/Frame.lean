/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Separation
public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Tour

/-!
# The boundary of the point array

The frame is a collection of disjoint paths. Its contacts with the array are
confined to the two horizontal ports at each row end.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

theorem indexed_nodup (r : ℕ) (f : ℕ → List Pt) (h : ∀ i < r, (f i).Nodup)
    (he : ∀ i < r, ∀ j < r, ∀ p ∈ f i, p ∈ f j → i = j) :
    ((List.range r).flatMap f).Nodup := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    refine ⟨ih (fun i hi => h i (by omega)) (fun i hi j hj => he i (by omega) j (by omega)),
      h _ (by omega), ?_⟩
    rintro a ha _ hb rfl
    obtain ⟨i, hi, hi'⟩ := List.mem_flatMap.mp ha
    have hi := List.mem_range.mp hi
    have := he i (by omega) r (by omega) a hi' hb
    omega

theorem mem_bridge {x y i : ℕ} {p : Pt} : p ∈ bridge x y i ↔
    p = (x, 60 * i + 35) ∨ p = (x, 60 * i + 95) ∨
    ∃ k < 11, (y, 60 * i + 35 + 6 * k) = p := by
  simp [bridge, or_comm]

private theorem bridges_nodup (x y t r : ℕ) (h : x ≠ y) :
    ((List.range r).flatMap fun i => bridge x y (2 * i + t)).Nodup := by
  apply indexed_nodup
  · intro i _
    simp only [bridge, List.nodup_append, List.nodup_singleton,
      List.mem_singleton, List.mem_append, List.mem_map, List.mem_range]
    have hn : ((List.range 11).map fun k => (y, 60 * (2 * i + t) + 35 + 6 * k)).Nodup := by
      apply List.Nodup.map_on _ List.nodup_range
      rintro a _ b _ e; simp at e; omega
    refine ⟨⟨trivial, hn, ?_⟩, trivial, ?_⟩
    · rintro z rfl _ ⟨k, _, rfl⟩ e; exact h (congrArg Prod.fst e)
    · rintro z (rfl | ⟨k, _, rfl⟩) _ rfl e <;> simp at e; omega
  · intro i _ j _ p hp hq
    have H (a : ℕ) (ha : p ∈ bridge x y (2 * a + t)) :
        60 * (2 * a + t) + 35 ≤ p.2 ∧ p.2 ≤ 60 * (2 * a + t) + 95 := by
      rcases mem_bridge.mp ha with rfl | rfl | ⟨k, hk, rfl⟩ <;> dsimp <;> omega
    have := H i hp; have := H j hq; omega

private theorem closure_nodup (n : ℕ) : (closure n).Nodup := by
  have hn : ((List.range (20 * n + 11)).map fun k => ((0, 35 + 6 * k) : Pt)).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    rintro a _ b _ e; simp at e; omega
  unfold closure
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by decide, hn, ?_⟩, by simp, ?_⟩
  · rintro p hp _ hq rfl
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
    simp at hp
  · rintro p hp _ hq rfl
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with (rfl | rfl | rfl) | ⟨k, _, rfl⟩ <;> simp at hq

theorem frame_nodup (n m : ℕ) : (frame n m).Nodup := by
  rw [frame, List.nodup_append, List.nodup_append]
  refine ⟨⟨closure_nodup n, bridges_nodup _ _ 0 _ (by omega), ?_⟩,
    bridges_nodup _ _ 1 _ (by omega), ?_⟩
  · rintro p hp _ hq rfl
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq
    rcases mem_bridge.mp hi with rfl | rfl | ⟨k, _, rfl⟩ <;> simp [closure] at hp
  · rintro p hp _ hq rfl
    obtain ⟨j, hj, hj'⟩ := List.mem_flatMap.mp hq
    have hj := List.mem_range.mp hj
    rcases List.mem_append.mp hp with hp | hp
    · rcases mem_bridge.mp hj' with rfl | rfl | ⟨k, hk, rfl⟩ <;> simp [closure] at hp <;> omega
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
      rcases mem_bridge.mp hj' with rfl | rfl | ⟨k, _, rfl⟩ <;>
        rcases mem_bridge.mp hi with e | e | ⟨u, _, e⟩ <;> simp at e

-- The coarse shape isolates the ends without distinguishing straight segments.
theorem frame_box {n m : ℕ} {p : Pt} (h : p ∈ frame n m) :
    (p.1 = 0 ∨ p.1 = 6 ∨ p.1 = 12 ∨ p.1 = 18 ∨ p.1 = 38 * m + 22 ∨ p.1 = 38 * m + 28) ∧
    p.2 % 6 = 5 ∧ (p.1 = 18 ∨ p.1 = 38 * m + 22 → p.2 % 60 = 35) := by
  simp only [frame, List.mem_append, List.mem_flatMap, rhs, lhs, mem_bridge] at h
  rcases h with (h | ⟨i, _, hi⟩) | ⟨i, _, hi⟩
  · simp only [closure, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with ((rfl | rfl | rfl) | ⟨k, _, rfl⟩) | (rfl | rfl | rfl) <;> dsimp <;> omega
  · rcases hi with rfl | rfl | ⟨k, _, rfl⟩ <;> dsimp <;> omega
  · rcases hi with rfl | rfl | ⟨k, _, rfl⟩ <;> dsimp <;> omega

theorem frame_cell {n m : ℕ} {p : Pt} (h : p ∈ frame n m) (g : Grid) (i j k : ℕ)
    (hj : j < m) (hk : k < 36) (hd : sq p (cell g i j k) ≤ 36) :
    25 < sq p (cell g i j k) ∧
    ((j = 0 ∧ p = (18, 60 * i + 35) ∧ (k = 12 ∨ k = 18)) ∨
     (j + 1 = m ∧ p = (38 * m + 22, 60 * i + 35) ∧ (k = 17 ∨ k = 23))) := by
  obtain ⟨hx, _, hy⟩ := frame_box h
  have hb := cell_box g i j k hk
  have ha := sq_bound (n := 6) hd
  have hp : p.1 = 18 ∨ p.1 = 38 * m + 22 := by omega
  specialize hy hp
  rcases hp with hp | hp
  · have hj0 : j = 0 := by omega
    subst j
    rcases cell_left g i 0 k hk (by omega) with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
      rw [he] at ha <;> simp only [Nat.mul_zero, Nat.zero_add] at ha <;>
      have eq : p = (18, 60 * i + 35) := Prod.ext hp (by dsimp; omega) <;>
      simp [he, eq, sq, Nat.add_sub_add_left]
  · have hjm : j + 1 = m := by omega
    subst m
    rcases cell_right g i j k hk (by omega) with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
      rw [he] at ha <;>
      have eq : p = (38 * (j + 1) + 22, 60 * i + 35) := Prod.ext hp (by dsimp; omega) <;>
      simp [he, eq, sq, Nat.mul_add, Nat.add_assoc, Nat.add_sub_add_left]

theorem frame_gap {n m : ℕ} {p : Pt} (h : p ∈ frame n m) (i j k : ℕ) (hj : j < m)
    (hk : k < 6) : 49 < sq p (gap i j k) := by
  have a := (frame_box h).1
  have b := gap_box i j k hk
  by_contra! hd
  have := sq_bound (n := 7) hd
  omega

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
