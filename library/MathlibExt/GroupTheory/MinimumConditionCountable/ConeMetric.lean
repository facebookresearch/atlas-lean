/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimumConditionCountable.AngularGeometry

/-!
# Hyperbolicity of the metric after coning off quasiconvex sets

Integer path metrics, four-point inequalities and cones over quasiconvex sets.
-/

/-! ## Integer distances, segments and thin geodesic triangles -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System

/-- An integer metric in which any two points are joined by a walk with as many steps as their
distance, each of length at most one. -/
public structure Road (I : Type) where
  /-- The integer distance between two vertices. -/
  D : I → I → ℕ
  /-- Distance is zero exactly for equal vertices. -/
  zero : ∀ x y, D x y = 0 ↔ x = y
  /-- The distance is symmetric. -/
  symm : ∀ x y, D x y = D y x
  /-- The distance satisfies the triangle inequality. -/
  tri : ∀ x y z, D x z ≤ D x y + D y z
  /-- Each pair admits a walk of steps of size at most one with length their distance. -/
  walk : ∀ x y, ∃ v : ℕ → I, v 0 = x ∧ v (D x y) = y ∧
    ∀ i < D x y, D (v i) (v (i + 1)) ≤ 1

namespace Road

variable {I : Type} (Y : Road I) {x y z p a b : I} {n : ℕ}

/- A set carrying shortest paths between each two of its elements. -/
private structure Trace (S : Set I) : Prop where
  split : ∀ x ∈ S, ∀ y ∈ S, ∀ i ≤ Y.D x y,
    ∃ p ∈ S, Y.D x p = i ∧ Y.D p y = Y.D x y - i

/-- The distance from a vertex to itself is zero. -/
public theorem self (x : I) : Y.D x x = 0 := (Y.zero _ _).mpr rfl

private theorem trace (x y : I) : ∃ S : Set I, Y.Trace S ∧ x ∈ S ∧ y ∈ S ∧
    ∀ a ∈ S, Y.D x y = Y.D x a + Y.D a y := by
  obtain ⟨v, h1, h2, h3⟩ := Y.walk x y
  let n := Y.D x y
  have aux (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) : Y.D (v i) (v j) ≤ j - i := by
    induction j, h using Nat.le_induction with
    | base => simp [Y.self]
    | succ j hij ih =>
      have hh := (Y.tri _ (v j) _).trans (Nat.add_le_add (ih (by omega)) (h3 j hj))
      omega
  have exact_dist (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) : Y.D (v i) (v j) = j - i := by
    have h4 := aux 0 i (Nat.zero_le _) (h.trans hj)
    have h5 := aux j n hj le_rfl
    rw [h1] at h4
    rw [show v n = y from h2] at h5
    have h6 := Y.tri x (v i) y
    have h7 := Y.tri (v i) (v j) y
    have h8 := aux i j h hj
    change n ≤ _ at h6
    omega
  refine ⟨v '' Set.Iic n, ⟨?_⟩, ⟨0, Nat.zero_le _, h1⟩, ⟨n, Set.mem_Iic.mpr le_rfl, h2⟩, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ k hk
    change i ≤ n at hi
    change j ≤ n at hj
    rcases le_total i j with h | h
    · rw [exact_dist i j h hj] at hk ⊢
      refine ⟨v (i + k), ⟨_, show i + k ≤ n by omega, rfl⟩, ?_, ?_⟩
      · rw [exact_dist i _ (by omega) (by omega)]; omega
      · rw [exact_dist _ j (by omega) hj]; omega
    · rw [Y.symm, exact_dist j i h hi] at hk
      refine ⟨v (i - k), ⟨_, show i - k ≤ n by omega, rfl⟩, ?_, ?_⟩
      · rw [Y.symm, exact_dist _ i (by omega) hi]; omega
      · rw [Y.symm (v i) (v j), exact_dist j i h hi, Y.symm, exact_dist j _ (by omega) (by omega)]
        omega
  · rintro _ ⟨i, hi, rfl⟩
    have h4 := exact_dist 0 i (Nat.zero_le _) hi
    have h5 := exact_dist i n hi le_rfl
    rw [h1] at h4
    rw [show v n = y from h2] at h5
    change i ≤ n at hi
    change n = _
    omega

private theorem part (x y : I) (h : n ≤ Y.D x y) :
    ∃ p, Y.D x p = n ∧ Y.D p y = Y.D x y - n := by
  obtain ⟨S, hs, hx, hy, -⟩ := Y.trace x y
  obtain ⟨p, -, hp⟩ := hs.split x hx y hy n h
  exact ⟨p, hp⟩

/- Bounds on the distance from a point of a geodesic to a third point. -/
private def Tripod (c : ℕ) : Prop := ∀ x y z a : I, Y.D x z = Y.D x a + Y.D a z →
    Y.D x a + Y.D a y ≤ Y.D x y + c ∨ Y.D a z + Y.D a y ≤ Y.D y z + c

private theorem four_point {c : ℕ} (h : Y.Tripod c) : FourPoint Y.D (2 * c + 1) := by
  intro x y z w
  have h1 := Y.tri x z y
  rw [Y.symm z y] at h1
  have h2 := Y.tri y x z
  rw [Y.symm y x] at h2
  let i := (Y.D x z + Y.D x y - Y.D y z) / 2
  obtain ⟨a, ha, hb⟩ := Y.part x z (n := i) (by unfold i; omega)
  have hm : Y.D x z = Y.D x a + Y.D a z := by omega
  have hy := h x y z a hm
  have hw := h x w z a hm
  have ht := Y.tri y a w
  rw [Y.symm y a] at ht
  rw [Y.symm z w, Y.symm w x]
  unfold i at ha hb
  omega

/-- An integer geodesic metric together with a four-point bound. -/
@[expose] public def toNet {δ : ℕ} (h : FourPoint Y.D δ) : Net I :=
  ⟨Y.D, Y.zero, Y.symm, Y.tri, Y.walk, δ, h⟩

end Road

namespace Net

variable {I : Type} (X : Net I) {x y z p a b : I}

/-- The geodesic metric underlying a net. -/
@[expose] public def road : Road I := ⟨X.D, X.zero, X.symm, X.tri, X.walk⟩

/-- Reversing a segment preserves betweenness. -/
public theorem reverse (h : X.Between x p y) : X.Between y p x := by
  unfold Between at *
  rw [X.symm y x, X.symm y p, X.symm p x, add_comm, h]

private theorem segment_fellow (hz : X.D x p + X.D p z ≤ X.D x z + X.δ) :
    ∃ a, X.Between x a z ∧ X.D p a ≤ 2 * X.δ := by
  by_cases hl : X.D x z ≤ X.D x p
  · exact ⟨z, by simp [Between, X.self], by omega⟩
  obtain ⟨a, ha, hb⟩ := X.part x z (n := X.D x p) (by omega)
  have hh := X.quad p a x z
  rw [X.symm p x, X.symm a x] at hh
  exact ⟨a, by unfold Between; omega, by omega⟩

/-- Every point of a triangle side lies within `2δ` of one of the other sides. -/
public theorem slim (h : X.Between x p y) (z : I) :
    (∃ a, X.Between x a z ∧ X.D p a ≤ 2 * X.δ) ∨
    (∃ a, X.Between z a y ∧ X.D p a ≤ 2 * X.δ) := by
  have ht := X.quad x y p z
  rw [X.symm y p, X.symm y z] at ht
  have he := h
  unfold Between at he
  by_cases hz : X.D x p + X.D p z ≤ X.D x z + X.δ
  · exact Or.inl (X.segment_fellow hz)
  obtain ⟨a, ha, hb⟩ := X.segment_fellow (x := y) (p := p) (z := z)
    (by rw [X.symm y p, X.symm y z]; omega)
  exact Or.inr ⟨a, X.reverse ha, hb⟩

end Net
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Preferred paths and segments in integer distances -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Road

variable {I : Type} (Y : Road I)

/-- A shortest path parametrised by distance from its initial vertex. -/
public structure Line (x y : I) (v : ℕ → I) : Prop where
  /-- The path starts at `x`. -/
  left : v 0 = x
  /-- At time `D x y` the path reaches `y`. -/
  right : v (Y.D x y) = y
  /-- Distances within the parametrised segment equal differences of the parameters. -/
  dist : ∀ i j, i ≤ j → j ≤ Y.D x y → Y.D (v i) (v j) = j - i

/-- Any two vertices are joined by a shortest path parametrised by distance. -/
public theorem line (x y : I) : ∃ v, Y.Line x y v := by
  obtain ⟨v, h1, h2, h3⟩ := Y.walk x y
  let n := Y.D x y
  have aux (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) : Y.D (v i) (v j) ≤ j - i := by
    induction j, h using Nat.le_induction with
    | base => simp [Y.self]
    | succ j hij ih =>
      have hh := (Y.tri _ (v j) _).trans (Nat.add_le_add (ih (by omega)) (h3 j hj))
      omega
  refine ⟨v, h1, h2, ?_⟩
  intro i j h hj
  have h4 := aux 0 i (Nat.zero_le _) (h.trans hj)
  have h5 := aux j n hj le_rfl
  rw [h1] at h4
  rw [show v n = y from h2] at h5
  have h6 := Y.tri x (v i) y
  have h7 := Y.tri (v i) (v j) y
  have h8 := aux i j h hj
  change n ≤ _ at h6
  omega

/- The preferred segments are slim, are small on edges, and have a chain crossing each
intermediate distance from their first endpoint. -/
private structure Ribbon (A : I → I → Set I) (B : ℕ) : Prop where
  first : ∀ x y, x ∈ A x y
  last : ∀ x y, y ∈ A x y
  reverse : ∀ x y, A x y = A y x
  small : ∀ x y, Y.D x y ≤ 1 → ∀ p ∈ A x y, Y.D p x ≤ B
  slim : ∀ x y p, p ∈ A x y → ∀ z,
    (∃ q ∈ A x z, Y.D p q ≤ B) ∨ (∃ q ∈ A z y, Y.D p q ≤ B)
  cross : ∀ x y, ∀ i ≤ Y.D x y, ∃ p ∈ A x y, Y.D x p = i

variable {Y} {A : I → I → Set I} {B i j k n : ℕ} {x y p : I} {v : ℕ → I}

/-- The vertex at parameter `i` on a shortest path is at distance `i` from its start. -/
public theorem Line.initial (l : Y.Line x y v) (hi : i ≤ Y.D x y) : Y.D x (v i) = i := by
  simpa [l.left] using l.dist 0 i (Nat.zero_le _) hi

/-- The distance to the final vertex is the path length minus the current parameter. -/
public theorem Line.final (l : Y.Line x y v) (hi : i ≤ Y.D x y) : Y.D (v i) y = Y.D x y - i := by
  simpa only [l.right] using l.dist i (Y.D x y) hi le_rfl

private theorem Line.segment (l : Y.Line x y v) (hij : i ≤ j) (hj : j ≤ Y.D x y) :
    Y.Line (v i) (v j) (fun k => v (i + k)) := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [l.dist i j hij hj, Nat.add_sub_of_le hij]
  · intro a b hab hb
    rw [l.dist i j hij hj] at hb
    rw [l.dist _ _ (by omega) (by omega)]
    omega

/-- The polynomial `10B(20B + 5)` in the preferred-path bound. -/
@[expose] public def cost (B : ℕ) := 10 * B * (20 * B + 5)

namespace Ribbon

variable (h : Y.Ribbon A B)

include h in
private theorem linear (l : Y.Line x y v) (hp : p ∈ A x y) :
    ∃ i ≤ Y.D x y, Y.D p (v i) ≤ B * (Y.D x y + 1) := by
  generalize he : Y.D x y = n
  induction n generalizing x y p v with
  | zero =>
    exact ⟨0, le_rfl, by rw [l.left, zero_add, mul_one]; exact h.small _ _ (by omega) _ hp⟩
  | succ n ih =>
    have hl := l.initial (i := n) (by omega)
    have hr := l.final (i := n) (by omega)
    rcases h.slim _ _ _ hp (v n) with ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
    · have l' := l.segment (i := 0) (j := n) (by omega) (by omega)
      simp only [l.left, Nat.zero_add] at l'
      obtain ⟨i, hi, hu⟩ := ih l' hq hl
      refine ⟨i, by omega, (Y.tri _ q _).trans ((Nat.add_le_add hh hu).trans ?_)⟩
      rw [Nat.mul_succ B (n + 1), Nat.add_comm B]
    · refine ⟨n, by omega, (Y.tri _ q _).trans ?_⟩
      have hq' := h.small _ _ (by omega : Y.D (v n) y ≤ 1) _ hq
      rw [Nat.mul_succ B (n + 1)]
      exact Nat.add_le_add (hh.trans (Nat.le_mul_of_pos_right B (by omega))) hq'

include h in
private theorem fragment (l : Y.Line x y v) (hp : p ∈ A x y) :
    ∃ i ≤ Y.D x y, 10 * Y.D p (v i) ≤ Y.D x y + cost B := by
  generalize he : Y.D x y = n
  induction n using Nat.strong_induction_on generalizing x y p v with
  | ind n ih =>
    by_cases hn : n ≤ 20 * B + 4
    · obtain ⟨i, hi, hd⟩ := h.linear l hp
      refine ⟨i, by omega, ?_⟩
      calc
        _ ≤ 10 * (B * (20 * B + 5)) := Nat.mul_le_mul_left _
          (hd.trans (Nat.mul_le_mul_left _ (by omega)))
        _ = cost B := by simp [cost, Nat.mul_assoc]
        _ ≤ _ := by omega
    let m := n / 2
    have hm : m < n := by unfold m; omega
    have hm' : 0 < m := by unfold m; omega
    have hm1 : m ≤ Y.D x y := by omega
    rcases h.slim _ _ _ hp (v m) with ⟨q, hq, hh⟩ | ⟨q, hq, hh⟩
    · have l' := l.segment (Nat.zero_le m) hm1
      simp only [l.left, Nat.zero_add] at l'
      obtain ⟨i, hi, hu⟩ := ih m hm l' hq (l.initial hm1)
      have := Y.tri p q (v i)
      exact ⟨i, by omega, by unfold m at *; omega⟩
    · have l' := l.segment hm1 le_rfl
      rw [l.right] at l'
      obtain ⟨i, hi, hu⟩ := ih (n - m) (by omega) l' hq (by rw [l.final hm1, he])
      have := Y.tri p q (v (m + i))
      exact ⟨m + i, by omega, by unfold m at *; omega⟩

end Ribbon
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Road

/-! ## Uniform fellow-travelling of preferred segments -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Road

open Rotations.System

variable {I : Type} {Y : Road I} {A : I → I → Set I} {B i j k n : ℕ} {x y p : I} {v : ℕ → I}

/-- The width parameter `cost B + 20B + 1` for preferred paths. -/
@[expose] public def width (B : ℕ) := cost B + 20 * B + 1

private theorem nearestOnSequence (x y : I) (v : ℕ → I) (p : I) : ∃ i ≤ Y.D x y,
    ∀ j ≤ Y.D x y, Y.D p (v i) ≤ Y.D p (v j) := by
  let T := (fun j => Y.D p (v j)) '' Set.Iic (Y.D x y)
  obtain ⟨_, ⟨i, hi, rfl⟩, h⟩ := (wellFounded_lt (α := ℕ)).has_min T
    ⟨_, 0, Set.mem_Iic.mpr (Nat.zero_le _), rfl⟩
  exact ⟨i, hi, fun j hj => le_of_not_gt (h _ ⟨j, hj, rfl⟩)⟩

namespace Ribbon
variable (h : Y.Ribbon A B)

include h in
private theorem follows (l : Y.Line x y v) (hp : p ∈ A x y) :
    ∃ i ≤ Y.D x y, Y.D p (v i) ≤ width B := by
  generalize he : Y.D x y = n
  induction n using Nat.strong_induction_on generalizing x y p v with
  | ind n ih =>
    obtain ⟨i, hi, hmin⟩ := nearestOnSequence (Y := Y) x y v p
    let r := Y.D p (v i)
    refine ⟨i, by omega, ?_⟩
    by_contra! hbad
    change width B < r at hbad
    let j := i - 4 * r
    let k := min n (i + 4 * r)
    have hj : j ≤ i := Nat.sub_le _ _
    have hk : i ≤ k := le_min (by omega) (by omega)
    have hk' : k ≤ Y.D x y := (min_le_left _ _).trans_eq he.symm
    have hB : B ≤ width B := by unfold width; omega
    have hleft : ¬ ∃ u ∈ A x (v j), Y.D p u ≤ 2 * B := by
      rintro ⟨u, hu, hd⟩
      by_cases hz : j = 0
      · rw [hz, l.left] at hu
        have ht := (Y.tri p u x).trans
          (Nat.add_le_add hd (h.small _ _ (by rw [Y.self]; omega) _ hu))
        have hm := hmin 0 (by omega)
        rw [l.left] at hm
        change r ≤ _ at hm
        unfold width at hbad
        omega
      have hji : j < n := by unfold j at *; omega
      have ll := l.segment (Nat.zero_le j) (hj.trans hi)
      simp only [l.left, Nat.zero_add] at ll
      obtain ⟨a, ha, he'⟩ := ih j hji ll hu (l.initial (hj.trans hi))
      have ht := Y.tri (v a) p (v i)
      rw [l.dist _ _ (ha.trans hj) hi, Y.symm (v a) p] at ht
      have h1 := Y.tri p u (v a)
      have hr : Y.D p (v i) = r := rfl
      unfold j at *
      omega
    have hright : ¬ ∃ u ∈ A (v k) y, Y.D p u ≤ 2 * B := by
      rintro ⟨u, hu, hd⟩
      by_cases hz : k = n
      · rw [hz, ← he, l.right] at hu
        have ht := (Y.tri p u y).trans
          (Nat.add_le_add hd (h.small _ _ (by rw [Y.self]; omega) _ hu))
        have hm := hmin (Y.D x y) le_rfl
        rw [l.right] at hm
        change r ≤ _ at hm
        unfold width at hbad
        omega
      have hk1 : k = i + 4 * r := by unfold k at *; omega
      have ll := l.segment hk' le_rfl
      rw [l.right] at ll
      obtain ⟨a, ha, he'⟩ := ih (n - k) (by omega) ll hu (by rw [l.final hk', he])
      have ht := Y.tri (v i) p (v (k + a))
      rw [l.dist _ _ (by omega) (by omega), Y.symm (v i) p] at ht
      have h1 := Y.tri p u (v (k + a))
      have hr : Y.D p (v i) = r := rfl
      omega
    obtain ⟨u, hu, hpu⟩ := (h.slim x y p hp (v j)).resolve_left (by
      rintro ⟨u, hu, h1⟩; exact hleft ⟨u, hu, by omega⟩)
    obtain ⟨q, hq, huq⟩ := (h.slim _ _ _ hu (v k)).resolve_right (by
      rintro ⟨q, hq, h1⟩; exact hright ⟨q, hq, (Y.tri p u q).trans (by omega)⟩)
    obtain ⟨a, ha, hd⟩ := h.fragment (l.segment (hj.trans hk) hk') hq
    rw [l.dist j k (hj.trans hk) hk'] at ha hd
    have hm := hmin (j + a) (by omega)
    change r ≤ _ at hm
    have h1 := Y.tri p u q
    have h2 := Y.tri p q (v (j + a))
    have h3 : k - j ≤ 8 * r := by unfold k j; omega
    unfold width at hbad
    omega

include h in
private theorem excess {a : I} (ha : a ∈ A x y) :
    Y.D x a + Y.D a y ≤ Y.D x y + 2 * width B := by
  obtain ⟨v, hv⟩ := Y.line x y
  obtain ⟨i, hi, hd⟩ := h.follows hv ha
  have h1 := Y.tri x (v i) a
  have h2 := Y.tri a (v i) y
  rw [Y.symm (v i) a, hv.initial hi] at h1
  rw [hv.final hi] at h2
  omega

include h in
private theorem visits (l : Y.Line x y v) (hi : i ≤ Y.D x y) :
    ∃ a ∈ A x y, Y.D (v i) a ≤ 2 * width B := by
  obtain ⟨a, ha, he⟩ := h.cross x y i hi
  obtain ⟨j, hj, hd⟩ := h.follows l ha
  have h1 := Y.tri x a (v j)
  have h2 := Y.tri x (v j) a
  rw [l.initial hj] at h1
  rw [l.initial hj, Y.symm (v j) a] at h2
  refine ⟨a, ha, (Y.tri _ (v j) _).trans ?_⟩
  rw [Y.symm (v j) a]
  rcases le_total i j with hij | hji
  · rw [l.dist i j hij hj]; omega
  · rw [Y.symm (v i) (v j), l.dist j i hji hi]; omega

include h in
private theorem tripods : Y.Tripod (6 * width B + 2 * B) := by
  intro x y z p he
  obtain ⟨v, hv⟩ := Y.line x p
  obtain ⟨w, hw⟩ := Y.line p z
  let t (i : ℕ) := if i ≤ Y.D x p then v i else w (i - Y.D x p)
  have ht : Y.Line x z t := by
    have left (i : ℕ) (hi : i ≤ Y.D x p) : t i = v i := by simp [t, hi]
    have right (i : ℕ) (hi : Y.D x p ≤ i) : t i = w (i - Y.D x p) := by
      rcases hi.eq_or_lt with rfl | h'
      · simp [t, hv.right, hw.left]
      · simp [t, not_le.mpr h']
    refine ⟨(left 0 (Nat.zero_le _)).trans hv.left, ?_, ?_⟩
    · rw [right _ (by omega), he, Nat.add_sub_cancel_left, hw.right]
    intro i j hij hj
    by_cases ha : j ≤ Y.D x p
    · rw [left i (hij.trans ha), left j ha, hv.dist i j hij ha]
    by_cases hb : Y.D x p ≤ i
    · rw [right i hb, right j (hb.trans hij), hw.dist _ _ (by omega) (by omega)]; omega
    rw [left i (by omega), right j (by omega)]
    have h1 := Y.tri x (v i) z
    have h2 := Y.tri (v i) (w (j - Y.D x p)) z
    have h3 := Y.tri (v i) p (w (j - Y.D x p))
    rw [hv.initial (by omega)] at h1
    rw [hw.final (by omega)] at h2
    rw [hv.final (by omega), hw.initial (by omega)] at h3
    omega
  obtain ⟨a, ha, hpa⟩ := h.visits ht (i := Y.D x p) (by omega)
  simp only [t, ite_eq_left le_rfl, hv.right] at hpa
  rcases h.slim _ _ _ ha y with ⟨b, hb, hab⟩ | ⟨b, hb, hab⟩
  · left
    have ht' := h.excess hb
    have hu := Y.tri p a b
    have h1 := Y.tri x b p
    rw [Y.symm b p] at h1
    have h2 := Y.tri p b y
    omega
  · right
    have ht' := h.excess hb
    have hu := Y.tri p a b
    have h1 := Y.tri p b z
    have h2 := Y.tri p b y
    rw [Y.symm b y] at h2
    omega

include h in
private theorem hyperbolic : FourPoint Y.D (2 * (6 * width B + 2 * B) + 1) :=
  Y.four_point h.tripods

end Ribbon
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Road

/-! ## The integer path metric of a symmetric relation -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

variable {I : Type}

/-- A path of the specified length whose successive vertices satisfy `E`. -/
public inductive Steps (E : I → I → Prop) (x : I) : ℕ → I → Prop
  | start : Steps E x 0 x
  | step {n : ℕ} {y z : I} (h : Steps E x n y) (he : E y z) : Steps E x (n+1) z

namespace Steps

variable {E : I → I → Prop} {x y z : I} {m n : ℕ}

/-- An edge gives a path of length one. -/
public theorem edge (h : E x y) : Steps E x 1 y := .step .start h

/-- Concatenating two paths adds their lengths. -/
public theorem trans (h : Steps E x m y) (k : Steps E y n z) : Steps E x (m+n) z := by
  induction k with
  | start => exact h
  | step _ he ih => exact .step ih he

/-- A path of a symmetric relation can be reversed without changing its length. -/
public theorem reverse (h : Steps E x m y) (hs : ∀ a b, E a b → E b a) : Steps E y m x := by
  induction h with
  | start => exact .start
  | step _ he ih => rw [Nat.add_comm]; exact (edge (hs _ _ he)).trans ih

private theorem map {J : Type} {F : J → J → Prop} (h : Steps E x n y) (f : I → J)
    (hf : ∀ a b, E a b → F (f a) (f b)) : Steps F (f x) n (f y) := by
  induction h with
  | start => exact .start
  | step _ he ih => exact .step ih (hf _ _ he)

private theorem walk (h : Steps E x n y) : ∃ v : ℕ → I, v 0 = x ∧ v n = y ∧
    ∀ i < n, E (v i) (v (i+1)) := by
  induction h with
  | start => exact ⟨fun _ => x, rfl, rfl, by simp⟩
  | @step n y z _ he ih =>
    obtain ⟨v, h0, hn, hv⟩ := ih
    refine ⟨fun i => if i ≤ n then v i else z, by simp [h0], by simp, ?_⟩
    intro i hi
    dsimp only
    rw [ite_eq_left (by omega : i ≤ n)]
    rcases lt_or_eq_of_le (show i ≤ n by omega) with h | rfl
    · rw [ite_eq_left (show i+1 ≤ n from h)]; exact hv _ h
    · simpa only [hn, ite_eq_right (Nat.not_succ_le_self _)] using he

private theorem of_walk (v : ℕ → I) (h0 : v 0 = x) (hn : v n = y)
    (he : ∀ i < n, E (v i) (v (i + 1))) : Steps E x n y := by
  subst y
  induction n with
  | zero => rw [h0]; exact .start
  | succ n ih => exact .step (ih fun i hi => he i (by omega)) (he n (by omega))

end Steps

/-- A connected symmetric relation on a vertex set. -/
public structure Links (I : Type) where
  /-- The relation joining adjacent vertices. -/
  E : I → I → Prop
  /-- Reversing an edge gives an edge. -/
  symm : ∀ x y, E x y → E y x
  /-- A finite path joins every ordered pair of vertices. -/
  conn : ∀ x y, ∃ n, Steps E x n y

namespace Links

variable (V : Links I) {x y : I} {n : ℕ}

private noncomputable def len (x y : I) : ℕ := by
  classical
  exact Nat.find (V.conn x y)

private theorem source (x y : I) : Steps V.E x (V.len x y) y := by
  classical
  exact Nat.find_spec (V.conn x y)

private theorem le (h : Steps V.E x n y) : V.len x y ≤ n := by
  classical
  exact Nat.find_min' (V.conn x y) h

private theorem edge (h : V.E x y) : V.len x y ≤ 1 := V.le (.edge h)

private theorem iff_one : V.len x y = 1 ↔ V.E x y ∧ x ≠ y := by
  have zero (x y : I) : V.len x y = 0 ↔ x = y := by
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have hx := V.source x y
      rw [he] at hx
      cases hx
      rfl
    · subst y; exact Nat.eq_zero_of_le_zero (V.le .start)
  constructor
  · intro he
    have hn : x ≠ y := fun h => by have := (zero _ _).mpr h; omega
    have hh := V.source x y
    rw [he] at hh
    cases hh with
    | step h he' => cases h; exact ⟨he', hn⟩
  · rintro ⟨hh, hn⟩
    exact le_antisymm (V.edge hh) (Nat.pos_of_ne_zero (mt (zero _ _).mp hn))

/-- The integer path metric of a connected symmetric relation. -/
public noncomputable def road : Road I where
  D := V.len
  zero := by
    intro x y
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have hx := V.source x y
      rw [he] at hx
      cases hx
      rfl
    · subst y; exact Nat.eq_zero_of_le_zero (V.le .start)
  symm x y := by
    exact le_antisymm (V.le ((V.source _ _).reverse V.symm))
      (V.le ((V.source _ _).reverse V.symm))
  tri x y z := by exact V.le ((V.source _ _).trans (V.source _ _))
  walk x y := by
    obtain ⟨v, h0, hn, hv⟩ := (V.source x y).walk
    exact ⟨v, h0, hn, fun i hi => V.edge (hv i hi)⟩

/-- A group action preserving the edge relation preserves the path metric. -/
public theorem move {G : Type} [Group G] [MulAction G I]
    (h : ∀ (g : G) x y, V.E x y → V.E (g • x) (g • y)) (g : G) (x y : I) :
    V.road.D (g • x) (g • y) = V.road.D x y := by
  have aux (k : G) (a b : I) : V.len (k • a) (k • b) ≤ V.len a b :=
    V.le ((V.source _ _).map _ (h k))
  change V.len (g • x) (g • y) = V.len x y
  exact le_antisymm (aux g _ _) (by simpa using aux g⁻¹ (g • x) (g • y))

end Links
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Adding vertices adjacent to subsets of a hyperbolic net -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

variable {I J : Type} {X : Net I}

/-- A family of nonempty sets of neighbours for the new vertices of a cone extension. -/
public structure Cone (X : Net I) (J : Type) where
  /-- The set of old vertices adjacent to each new vertex. -/
  F : J → Set I
  /-- Every new vertex has an old neighbour. -/
  ne : ∀ j, (F j).Nonempty

open Sum

namespace Cone

variable (C : Cone X J)

/-- Old pairs at distance at most one and the incidences of new vertices with their fibres. -/
@[expose] public def E : I ⊕ J → I ⊕ J → Prop
  | inl x, inl y => X.D x y ≤ 1
  | inl x, inr j => x ∈ C.F j
  | inr j, inl x => x ∈ C.F j
  | inr _, inr _ => False

/-- Cone adjacency is symmetric. -/
public theorem reverse (a b : I ⊕ J) : C.E a b → C.E b a := by
  cases a <;> cases b <;> simp only [E, X.symm] <;> exact id

/-- An old vertex itself or a chosen neighbour of a new vertex. -/
@[expose] public noncomputable def root : I ⊕ J → I
  | inl x => x
  | inr j => (C.ne j).choose

private theorem root_edge (x : I ⊕ J) : C.E x (inl (C.root x)) := by
  cases x with
  | inl a => change X.D a a ≤ 1; rw [X.self]; decide
  | inr j => exact (C.ne j).choose_spec

private theorem old_path (x y : I) : Steps C.E (inl x) (X.D x y) (inl y) := by
  obtain ⟨v, h0, hn, he⟩ := X.walk x y
  exact Steps.of_walk (inl ∘ v) (congrArg _ h0) (congrArg _ hn) he

/-- The connected symmetric relation of cone adjacency. -/
@[expose] public noncomputable def links : Links (I ⊕ J) where
  E := C.E
  symm := C.reverse
  conn a b := by
    exact ⟨_, ((Steps.edge (C.root_edge a)).trans (C.old_path (C.root a) (C.root b))).trans
      (Steps.edge (C.reverse _ _ (C.root_edge b)))⟩

/-- The path metric after adjoining the cone vertices. -/
public noncomputable abbrev Y := C.links.road

private theorem step {x y : I ⊕ J} (h : C.E x y) : C.Y.D x y ≤ 1 := C.links.edge h

/-- Vertices at distance one in the cone extension satisfy its adjacency relation. -/
public theorem edge {x y : I ⊕ J} (h : C.Y.D x y = 1) : C.E x y := (C.links.iff_one.mp h).1

private theorem atMost {x y : I ⊕ J} (h : C.Y.D x y ≤ 1) : x = y ∨ C.E x y := by
  rcases Nat.eq_zero_or_pos (C.Y.D x y) with he | he
  · exact Or.inl ((C.Y.zero _ _).mp he)
  · exact Or.inr (C.edge (le_antisymm h he))

private theorem contract (x y : I) : C.Y.D (inl x) (inl y) ≤ X.D x y := C.links.le (C.old_path x y)

/-- Old pairs at distance one remain at distance one in the cone extension. -/
public theorem old_edge {x y : I} (h : X.D x y = 1) : C.Y.D (inl x) (inl y) = 1 := by
  apply C.links.iff_one.mpr
  refine ⟨show X.D x y ≤ 1 from h.le, ?_⟩
  intro e
  have := (X.zero _ _).mpr (Sum.inl.inj e)
  omega

private def A (x y : I ⊕ J) :=
    {p | p = x ∨ p = y ∨ ∃ a : I, X.Between (C.root x) a (C.root y) ∧ inl a = p}

private theorem reverse_A (x y : I ⊕ J) : C.A x y = C.A y x := by
  ext p
  have hh (a b : I ⊕ J) (h : p ∈ C.A a b) : p ∈ C.A b a := by
    rcases h with h | h | ⟨u, hu, he⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨u, X.reverse hu, he⟩)
  exact ⟨hh _ _, hh _ _⟩

private theorem slim_A (x y p : I ⊕ J) (hp : p ∈ C.A x y) (z : I ⊕ J) :
    (∃ q ∈ C.A x z, C.Y.D p q ≤ 2 * X.δ) ∨ (∃ q ∈ C.A z y, C.Y.D p q ≤ 2 * X.δ) := by
  rcases hp with rfl | rfl | ⟨u, hu, rfl⟩
  · exact Or.inl ⟨_, Or.inl rfl, by rw [C.Y.self]; omega⟩
  · exact Or.inr ⟨_, Or.inr (Or.inl rfl), by rw [C.Y.self]; omega⟩
  rcases X.slim hu (C.root z) with ⟨v, hv, ht⟩ | ⟨v, hv, ht⟩
  · exact Or.inl ⟨_, Or.inr (Or.inr ⟨v, hv, rfl⟩), (C.contract _ _).trans ht⟩
  · exact Or.inr ⟨_, Or.inr (Or.inr ⟨v, hv, rfl⟩), (C.contract _ _).trans ht⟩

private theorem cross_A (x y : I ⊕ J) (i : ℕ) (hi : i ≤ C.Y.D x y) :
    ∃ p ∈ C.A x y, C.Y.D x p = i := by
  by_cases he : i = 0
  · exact ⟨_, Or.inl rfl, (C.Y.self x).trans he.symm⟩
  by_cases hy : C.Y.D x y = i
  · exact ⟨_, Or.inr (Or.inl rfl), hy⟩
  obtain ⟨v, hv⟩ := X.road.line (C.root x) (C.root y)
  let n := X.D (C.root x) (C.root y)
  let w (j : ℕ) := (inl (v j) : I ⊕ J)
  have h0 : C.Y.D x (w 0) ≤ 1 := by unfold w; rw [hv.left]; exact C.step (C.root_edge _)
  have hn : C.Y.D (w n) y ≤ 1 := by
    unfold w; rw [show v n = C.root y from hv.right]; exact C.step (C.reverse _ _ (C.root_edge _))
  have hfinal : i ≤ C.Y.D x (w n) := by have := C.Y.tri x (w n) y; omega
  have exists_j (m : ℕ) (hm : m ≤ n) (ht : i ≤ C.Y.D x (w m)) :
      ∃ j ≤ m, C.Y.D x (w j) = i := by
    induction m with
    | zero => exact ⟨0, le_rfl, by omega⟩
    | succ m ih =>
      by_cases h : i ≤ C.Y.D x (w m)
      · obtain ⟨j,hj,hj'⟩ := ih (by omega) h
        exact ⟨j, by omega, hj'⟩
      have h1 : C.Y.D (w m) (w (m+1)) ≤ 1 := (C.contract _ _).trans
        ((hv.dist m (m+1) (by omega) hm).le.trans (by omega))
      have h2 := C.Y.tri x (w m) (w (m+1))
      exact ⟨m+1, le_rfl, by omega⟩
  obtain ⟨j, hj, he⟩ := exists_j n le_rfl hfinal
  refine ⟨w j, Or.inr (Or.inr ⟨v j, ?_, rfl⟩), he⟩
  change n = X.road.D _ _ + X.road.D _ _
  rw [hv.initial hj, hv.final hj]
  exact (Nat.add_sub_of_le hj).symm

/-- Each segment with endpoints in a fibre stays within `k` of the fibre. -/
@[expose] public def Convex (k : ℕ) := ∀ j, ∀ x ∈ C.F j, ∀ y ∈ C.F j, ∀ p, X.Between x p y →
  ∃ a ∈ C.F j, X.D p a ≤ k

private theorem small_A {k : ℕ} (hc : C.Convex k) (x y : I ⊕ J) (h : C.Y.D x y ≤ 1)
    (p : I ⊕ J) (hp : p ∈ C.A x y) : C.Y.D p x ≤ k + 2 := by
  rcases hp with rfl | rfl | ⟨u, hu, rfl⟩
  · rw [C.Y.self]; omega
  · rw [C.Y.symm]; omega
  rcases C.atMost h with rfl | he
  · have he : u = C.root x := by
      unfold Net.Between at hu
      rw [X.self] at hu
      exact (X.zero _ _).mp (by omega)
    rw [he, C.Y.symm]
    exact (C.step (C.root_edge _)).trans (by omega)
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      change X.D a b ≤ 1 at he
      change X.D a b = X.D a u + X.D u b at hu
      exact (C.contract u a).trans (by rw [X.symm]; omega)
    | inr j =>
      obtain ⟨v, hv, hd⟩ := hc j a he _ (C.ne j).choose_spec _ hu
      have h1 := (C.contract u v).trans hd
      have h2 := C.step (x := inl v) (y := inr j) hv
      have h3 := C.Y.tri (inl u) (inl v) (inr j)
      have h4 := C.Y.tri (inl u) (inr j) (inl a)
      rw [C.Y.symm] at h
      omega
  | inr j =>
    cases y with
    | inl b =>
      obtain ⟨v, hv, hd⟩ := hc j _ (C.ne j).choose_spec b he u hu
      exact (C.Y.tri _ (inl v) _).trans ((Nat.add_le_add ((C.contract _ _).trans hd)
        (C.step (x := inl v) (y := inr j) hv)).trans (by omega))
    | inr _ => exact False.elim he

/-- The constant `2δ + k + 2` for cone extensions with `k`-quasiconvex fibres. -/
@[expose] public def bound (X : Net I) (k : ℕ) := 2 * X.δ + k + 2

private theorem ribbon {k : ℕ} (hc : C.Convex k) : C.Y.Ribbon C.A (bound X k) := by
  refine ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inr (Or.inl rfl), C.reverse_A, ?_, ?_, C.cross_A⟩
  · exact fun x y h p hp => (C.small_A hc x y h p hp).trans (by unfold bound; omega)
  · intro x y p hp z
    rcases C.slim_A x y p hp z with ⟨q,hq,h⟩ | ⟨q,hq,h⟩
    · exact Or.inl ⟨q,hq,h.trans (by unfold bound; omega)⟩
    · exact Or.inr ⟨q,hq,h.trans (by unfold bound; omega)⟩

/-- The hyperbolic integer metric of a cone extension with uniformly quasiconvex fibres. -/
@[expose] public noncomputable def net {k : ℕ} (hc : C.Convex k) : Net (I ⊕ J) :=
  C.Y.toNet (δ := 2 * (6 * Road.width (bound X k) + 2 * bound X k) + 1)
    (by exact (C.ribbon hc).hyperbolic)

end Cone
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
