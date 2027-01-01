/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Disjoint

/-!
# Guarded paths in discrete trees

A corridor is a chain of gaps separated by marked points. At each mark a short segment
on either side survives any folding of the path between the marks. These segments suffice
to prove both additivity across the marks and a uniform bound on the part of a chord lying
in a foreign convex set. The bound does not grow with the number of marks.

We use an interval formulation that also applies to the edges of a tree, with distance
counting the turns from one edge to another. In this metric a triangle of incident edges
need not have a central edge.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

/-- An integer metric with intermediate points at every integer distance and with each
side of a triangle contained in the union of the other sides. -/
structure Tree (V : Type*) where
  /-- Number of steps. -/
  dist : V → V → ℕ
  /-- Separation and reflexivity. -/
  zero : ∀ x y, dist x y = 0 ↔ x = y
  /-- Reversing a path preserves length. -/
  symm : ∀ x y, dist x y = dist y x
  /-- A detour cannot shorten a path. -/
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  /-- Intermediate points on a shortest path. -/
  point : ∀ x y i, i ≤ dist x y → ∃ z, dist x z = i ∧ dist x y = dist x z + dist z y
  /-- Containment of one side of a triangle in the other two. -/
  tripod : ∀ x y z w, dist x z = dist x y + dist y z →
    dist x w = dist x y + dist y w ∨ dist w z = dist w y + dist y z

namespace Tree

variable {V : Type*} (T : Tree V)

/-- The middle argument lies on the interval between the outer arguments. -/
def On (x y z : V) : Prop := T.dist x z = T.dist x y + T.dist y z

/-- The set contains the intervals between its points. -/
def Convex (A : Set V) : Prop := ∀ ⦃x y z⦄, x ∈ A → z ∈ A → T.On x y z → y ∈ A

/-- Every two points of the intersection have distance at most the stated bound. -/
def Thin (k : ℕ) (A B : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → x ∈ B → y ∈ A → y ∈ B → T.dist x y ≤ k

variable {x y z a b m p l r u v : V} {A B W Y : Set V} {δ k n : ℕ}

@[simp] theorem refl (x : V) : T.dist x x = 0 := (T.zero x x).mpr rfl

theorem cut (x y : V) (i : ℕ) (hi : i ≤ T.dist x y) :
    ∃ z, T.dist x z = i ∧ T.On x z y := T.point x y i hi

@[simp] theorem on_left (x y : V) : T.On x x y := by simp [On]

@[simp] theorem on_right (x y : V) : T.On x y y := by simp [On]

variable {T}

theorem On.symm (h : T.On x y z) : T.On z y x := by
  rw [On, T.symm z x, T.symm z y, T.symm y x, Nat.add_comm]
  exact h

theorem On.branch (h : T.On x y z) (w : V) : T.On x y w ∨ T.On w y z :=
  T.tripod x y z w h

theorem On.dist_eq (h : T.On x y z) : T.dist x z = T.dist x y + T.dist y z := h

theorem On.split (h : T.On x y z) (g : T.On x u y) : T.On x u z ∧ T.On u y z := by
  have := T.triangle u y z
  have := T.triangle x u z
  unfold On at *
  omega

theorem On.extend (h : T.On x y z) (g : T.On y z v) (hne : 0 < T.dist y z) :
    T.On x y v ∧ T.On x z v := by
  rcases h.branch v with hv | hv
  · exact ⟨hv, (hv.symm.split g.symm).1.symm⟩
  · have := T.symm z y
    have := T.symm v z
    have := T.symm v y
    unfold On at *
    omega

theorem On.before (hu : T.On x u z) (hv : T.On x v z) (hle : T.dist x u ≤ T.dist x v) :
    T.On x u v := by
  rcases hu.branch v with h | h
  · exact h
  · have := T.symm u v
    unfold On at *
    omega

theorem On.unique (hu : T.On x u z) (hv : T.On x v z) (he : T.dist x u = T.dist x v) :
    u = v := by
  have := (hu.before hv he.le).dist_eq
  exact (T.zero u v).mp (by omega)

theorem Thin.symm (h : T.Thin k A B) : T.Thin k B A :=
  fun _ _ hx hx' hy hy' => h hx' hx hy' hy

/-- Let `A`, `B`, and `W` be convex, with `B` meeting `W`. Suppose `A` meets `W` in
diameter at most `k` and `B` in diameter at most `δ`. From a mark in `A` more than
`k + 2 * (δ + 1)` steps from an anchor in `A ∩ W`, the point `δ + 1` steps toward
the anchor lies on every interval from the mark to a point of `B`. -/
theorem protected_tail (hA : T.Convex A) (hB : T.Convex B) (hW : T.Convex W)
    (hAW : T.Thin k A W) (hAB : T.Thin δ A B)
    (hm : m ∈ A) (hp : p ∈ A) (hw : p ∈ W) (hfar : k + 2 * (δ + 1) < T.dist m p)
    (hx : x ∈ B) (hb : b ∈ B) (hbw : b ∈ W)
    (hu : T.On m u p) (hdu : T.dist m u = δ + 1) : T.On m u x := by
  obtain ⟨v, hdv, hv⟩ := T.cut m p (2 * (δ + 1)) (by omega)
  have huv := hu.before hv (by omega)
  have huA := hA hm hp hu
  have hvA := hA hm hp hv
  by_contra h
  have aux : ∀ z, T.On m z p → T.dist m z ≤ 2 * (δ + 1) → ¬T.On m z x → z ∈ B := by
    intro z hz hd hz'
    rcases ((hz.branch x).resolve_left hz').branch b with hzx | hzb
    · exact hB hx hb hzx
    · have := hAW (hA hm hp hz) (hW hbw hw hzb) hp hw
      have := hz.dist_eq
      omega
  have huB := aux u hu (by omega) h
  have hvB := aux v hv hdv.le (fun g => h (g.split huv).1)
  have := hAB huA huB hvA hvB
  have := huv.dist_eq
  omega

/-- Let convex `A` and `W` meet in diameter at most `k`. On the way from a mark in
`A` to an anchor in `A ∩ W`, every point more than `k` steps short of the anchor
lies on the interval from the mark to each point of `W`. -/
theorem protected_end (hA : T.Convex A) (hW : T.Convex W) (hAW : T.Thin k A W)
    (hm : m ∈ A) (hp : p ∈ A) (hw : p ∈ W) (hfar : k + T.dist m u < T.dist m p)
    (hx : x ∈ W) (hu : T.On m u p) : T.On m u x := by
  rcases hu.branch x with h | h
  · exact h
  · have := hAW (hA hm hp hu) (hW hx hw h) hp hw
    have := hu.dist_eq
    omega

/-- The foreign set meets the interval in diameter at most `2 * δ + 1`. -/
def Clear (T : Tree V) (δ : ℕ) (Y : Set V) (x y : V) : Prop :=
  ∀ ⦃u v⦄, u ∈ Y → v ∈ Y → T.On x u y → T.On x v y → T.dist u v ≤ 2 * δ + 1

/-- Let two convex carriers meet a common convex set. If a convex set `Y` misses
that set and meets each carrier in diameter at most `δ`, then it meets each chord
joining the two carriers in diameter at most `2 * δ + 1`. -/
theorem clear_gap (hA : T.Convex A) (hB : T.Convex B) (hW : T.Convex W)
    (hY : T.Convex Y) (hmiss : Disjoint W Y) (hAY : T.Thin δ A Y) (hBY : T.Thin δ B Y)
    (hx : x ∈ A) (ha : a ∈ A) (haW : a ∈ W)
    (hy : y ∈ B) (hb : b ∈ B) (hbW : b ∈ W) : T.Clear δ Y x y := by
  have cover : ∀ z ∈ Y, T.On x z y → z ∈ A ∨ z ∈ B := by
    intro z hz hz'
    rcases hz'.branch a with h | h
    · exact Or.inl (hA hx ha h)
    rcases h.branch b with g | g
    · exact (Set.disjoint_left.mp hmiss (hW haW hbW g) hz).elim
    · exact Or.inr (hB hb hy g)
  intro u v hu hv gu gv
  by_contra h
  obtain ⟨z, hd, gz⟩ := T.cut u v (δ + 1) (by omega)
  have hz := hY hu hv gz
  have g : T.On x z y := by
    rcases gz.branch x with g | g
    · exact (gu.split g.symm).1
    · exact (gv.split g).1
  have := gz.dist_eq
  rcases cover z hz g with ha' | hb'
  · have hv' := (cover v hv gv).resolve_left fun h' => by
      have := hAY ha' hz h' hv
      omega
    rcases cover u hu gu with h' | h'
    · have := hAY h' hu ha' hz
      omega
    · have := hBY h' hu hv' hv
      omega
  · have hv' := (cover v hv gv).resolve_right fun h' => by
      have := hBY hb' hz h' hv
      omega
    rcases cover u hu gu with h' | h'
    · have := hAY h' hu hv' hv
      omega
    · have := hBY h' hu hb' hz
      omega

/-- A guard at `m` consists of opposite subsegments of length `δ + 1` towards the
neighboring points. If the mark belongs to `Y`, both outer tips lie outside `Y`. -/
def Guard (T : Tree V) (δ : ℕ) (Y : Set V) (x m z : V) : Prop :=
  ∃ l r, T.On x l m ∧ T.On m r z ∧ T.On l m r ∧
    T.dist m l = δ + 1 ∧ T.dist m r = δ + 1 ∧ (m ∈ Y → l ∉ Y ∧ r ∉ Y)

/-- Suppose a mark on a chord of a convex carrier is at least `δ + 1` steps from
both ends. If the two points `δ + 1` steps away survive on the respective paths to
the neighbors, and the foreign set meets the carrier in diameter at most `δ`, then
the mark has a guard. -/
theorem guard_of_tails (hA : T.Convex A) (hAY : T.Thin δ A Y)
    (ha : a ∈ A) (hb : b ∈ A) (hm : T.On a m b)
    (hla : δ + 1 ≤ T.dist m a) (hrb : δ + 1 ≤ T.dist m b)
    (hl : ∀ u, T.On m u a → T.dist m u = δ + 1 → T.On m u x)
    (hr : ∀ u, T.On m u b → T.dist m u = δ + 1 → T.On m u z) :
    T.Guard δ Y x m z := by
  obtain ⟨l, hdl, gl⟩ := T.cut m a _ hla
  obtain ⟨r, hdr, gr⟩ := T.cut m b _ hrb
  have hmA := hA ha hb hm
  have g := ((hm.split gl.symm).2.symm.split gr.symm).2.symm
  refine ⟨l, r, (hl l gl hdl).symm, hr r gr hdr, g, hdl, hdr, fun h => ⟨?_, ?_⟩⟩
  · intro h'
    have := hAY hmA h (hA hmA ha gl) h'
    omega
  · intro h'
    have := hAY hmA h (hA hmA hb gr) h'
    omega

private theorem near_mark (hY : T.Convex Y) (hm : m ∈ Y) (hu : u ∈ Y)
    (gl : T.On m l x) (gu : T.On m u x) (hl : l ∉ Y) (hd : T.dist m l = δ + 1) :
    T.dist m u ≤ δ := by
  by_contra h
  exact hl (hY hm hu (gl.before gu (by omega)))

private theorem clear_across (hY : T.Convex Y) (hg : T.On x m y)
    (hl : T.On x l m) (hr : T.On m r y)
    (hdl : T.dist m l = δ + 1) (hdr : T.dist m r = δ + 1)
    (h : m ∈ Y → l ∉ Y ∧ r ∉ Y) (hu : u ∈ Y) (hv : v ∈ Y)
    (gu : T.On x u m) (gv : T.On m v y) : T.dist u v ≤ 2 * δ + 1 := by
  have hm := hY hu hv (((hg.split gu).2.symm.split gv.symm).2.symm)
  have := near_mark hY hm hu hl.symm gu.symm (h hm).1 hdl
  have := near_mark hY hm hv hr gv (h hm).2 hdr
  have := T.triangle u m v
  have := T.symm u m
  omega

/-- A chain of `n` guarded marks with first gap from `x` to `m` and last endpoint `y`.
For zero marks the first gap is the whole chain. -/
inductive Corridor (T : Tree V) (δ : ℕ) (Y : Set V) : V → V → V → ℕ → Prop
  | last {x y : V} (h : T.Clear δ Y x y) : Corridor T δ Y x y y 0
  | step {x m z y : V} {n : ℕ} (h : T.Clear δ Y x m) (g : T.Guard δ Y x m z)
      (tail : Corridor T δ Y m z y n) : Corridor T δ Y x m y (n + 1)

/-- The first gap of a guarded corridor lies on the full interval. Its length plus
that of the remaining interval is at least the number of marks, and a convex foreign
set meets the full interval in diameter at most `2 * δ + 1`. -/
theorem Corridor.chord (h : T.Corridor δ Y x m y n) (hY : T.Convex Y) :
    T.On x m y ∧ n ≤ T.dist x y ∧ T.Clear δ Y x y := by
  induction h with
  | last h => exact ⟨T.on_right _ _, Nat.zero_le _, h⟩
  | @step x m z y n h g _ ih =>
    obtain ⟨hz, hn, hc⟩ := ih
    obtain ⟨l, r, hl, hr, gm, hdl, hdr, hy⟩ := g
    have hr' := (hz.split hr).1
    have gmr := (gm.extend hr' (by omega)).1
    have hg := (hl.extend gmr (by rw [T.symm]; omega)).2
    refine ⟨hg, ?_, ?_⟩
    · have := hg.dist_eq
      have := hl.dist_eq
      have := T.symm l m
      omega
    · intro u v hu hv gu gv
      rcases gu.branch m with gu' | gu' <;> rcases gv.branch m with gv' | gv'
      · exact h hu hv gu' gv'
      · exact clear_across hY hg hl hr' hdl hdr hy hu hv gu' gv'
      · rw [T.symm]
        exact clear_across hY hg hl hr' hdl hdr hy hv hu gv' gu'
      · exact hc hu hv gu' gv'

end Tree
end MathlibExt.GroupTheory.AmalgamSQ
