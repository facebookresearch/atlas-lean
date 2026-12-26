/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Chords

/-!
# Fans on a subinterval of a convex arc

Use the first two positions as pivots. The threshold `q` separates the spokes from
the second pivot from those remaining at the first. For `b + 2 ≤ q` and `q + 1 < m`,
increasing `q` by one exchanges one internal edge. Thresholds at the first or second
position give an ordinary fan.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry NoncrossingPartition

variable {m N : ℕ} {P : Fin N → ℝ × ℝ} {v : Fin m → Fin N} {i j k l : Fin m} {b q : ℕ}

/-- The suffix starting at position `b` of the indexed arc. -/
def suffix (v : Fin m → Fin N) (b : ℕ) : Set (Fin N) := {x | ∃ i, b ≤ i.val ∧ x = v i}

/-- An increasing edge of the two-pivot fan on positions at least `b`. -/
def Spoke (b q : ℕ) (i j : Fin m) := b ≤ i.val ∧ i < j ∧
  (j.val = i.val + 1 ∨ (i.val = b ∧ q ≤ j.val) ∨ (i.val = b + 1 ∧ j.val ≤ q))

/-- The directed edges of this fan in the ambient numbering. -/
def Fan (v : Fin m → Fin N) (b q : ℕ) (x y : Fin N) :=
  ∃ i j, Spoke b q i j ∧ x = v i ∧ y = v j

/-- A maximal noncrossing family on a subset of vertices. Each undirected edge needs
only one of the two directions in the family. -/
structure Tiling (P : Fin N → ℝ × ℝ) (S : Set (Fin N)) (E : Fin N → Fin N → Prop) : Prop where
  ends : ∀ a b, E a b → a ≠ b ∧ a ∈ S ∧ b ∈ S
  planar : ∀ a b c d, E a b → E c d → ¬ Crosses P a b c d
  full : ∀ a b, a ∈ S → b ∈ S → a ≠ b → ¬ E a b → ¬ E b a →
    ∃ x y, E x y ∧ Crosses P a b x y

/-- Two increasing fan edges cannot alternate. -/
theorem Spoke.nested (h : Spoke b q i j) (h' : Spoke b q k l) :
    ¬ Alternates i.val j.val k.val l.val := by
  unfold Spoke at h h'
  unfold Alternates
  omega

/-- Every missing increasing chord on this suffix alternates with a fan edge, provided
the threshold does not exceed the last position. -/
theorem missing (hq : q < m) (hi : b ≤ i.val) (h : i < j) (he : ¬ Spoke b q i j) :
    ∃ k l : Fin m, Spoke b q k l ∧ Alternates i.val j.val k.val l.val := by
  have h' : i.val < j.val := h
  unfold Spoke at he
  have hj : i.val + 1 < j.val := by omega
  by_cases hb : i.val = b
  · have hq' : j.val < q := by omega
    refine ⟨⟨b+1,by omega⟩,⟨j.val+1,by omega⟩,⟨Nat.le_succ _,?_,.inr (.inr ⟨rfl,hq'⟩)⟩,
      .inl ⟨?_,?_,Nat.lt_succ_self _⟩⟩ <;> simp only [Fin.lt_def] <;> omega
  by_cases hl : q < j.val
  · refine ⟨⟨b,by omega⟩,⟨j.val-1,by omega⟩,⟨le_rfl,?_,.inr (.inl ⟨rfl,?_⟩)⟩,
      .inr ⟨?_,?_,?_⟩⟩ <;> simp only [Fin.lt_def] <;> omega
  · have ht : b+1 < i.val := by omega
    refine ⟨⟨b+1,by omega⟩,⟨j.val-1,by omega⟩,⟨Nat.le_succ _,?_,.inr (.inr ⟨rfl,?_⟩)⟩,
      .inr ⟨ht,?_,?_⟩⟩ <;> simp only [Fin.lt_def] <;> omega

/-- The two-pivot fan is a tiling of its suffix for any threshold in the index range
of an arc with alternating crossings. -/
theorem Arc.fan (ha : Arc P v) (b q : ℕ) (hq : q < m) :
    Tiling P (suffix v b) (Fan v b q) := by
  constructor
  · rintro _ _ ⟨i,j,h,rfl,rfl⟩
    exact ⟨ha.1.ne h.2.1.ne,⟨i,h.1,rfl⟩,⟨j,le_trans h.1 (Fin.le_def.mp h.2.1.le),rfl⟩⟩
  · rintro _ _ _ _ ⟨i,j,h,rfl,rfl⟩ ⟨k,l,h',rfl,rfl⟩ hc
    exact h.nested h' ((ha.2 i j k l h.2.1 h'.2.1).mp hc)
  · rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ hn he he'
    have cut {a c : Fin m} (h : a < c) (hb : b ≤ a.val) (hmiss : ¬ Fan v b q (v a) (v c)) :
        ∃ x y, Fan v b q x y ∧ Crosses P (v a) (v c) x y := by
      obtain ⟨k,l,hkl,alt⟩ := missing hq hb h (fun hz => hmiss ⟨a,c,hz,rfl,rfl⟩)
      exact ⟨_,_,⟨k,l,hkl,rfl,rfl⟩,(ha.2 _ _ _ _ h hkl.2.1).mpr alt⟩
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => hn (congrArg v h)) with h | h
    · exact cut h hi he
    · obtain ⟨x,y,he'',hc⟩ := cut h hj he'
      exact ⟨x,y,he'',hc.swap_left⟩

/-- For indices `b ≤ i < j` and `b+2 ≤ q`, the edge `i,j` is lost when the threshold
changes from `q` to `q+1` exactly if `(i,j) = (b,q)`, and gained exactly if
`(i,j) = (b+1,q+1)`, comparing the natural values of the indices. -/
theorem Spoke.step (hb : b + 2 ≤ q) (h : b ≤ i.val) (hij : i < j) :
    (Spoke b q i j ∧ ¬ Spoke b (q+1) i j ↔ i.val = b ∧ j.val = q) ∧
    (Spoke b (q+1) i j ∧ ¬ Spoke b q i j ↔ i.val = b+1 ∧ j.val = q+1) := by
  unfold Spoke
  omega

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
