/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.HyperbolicGraph

import Mathlib.Tactic.Ring

/-!
# Quasi-convex sets, hulls and chains in hyperbolic spaces

This file proves properties of nearest points on quasi-convex sets, of hulls (unions of geodesics
between the points of a set), and of chains of points. For a chain whose intermediate Gromov
products are at most `l` and whose steps, except the first and the last one, are longer than
`2 l + 4 δ`, the Gromov product of its two ends at every intermediate point is at most `l + 2 δ`
(`GSpace.chain_near`). The projection and neighbourhood bounds in `cqc_proj`, `cqc_proj2` and
`cqc_nbhd` use `CQC` (quasi-convexity in Coulon's sense), not the geodesic definition `QConvex`.
Results of Section 2 of Coulon's paper are formalized here for spaces with natural-number distances;
the constants are not the same.

## References

* R. Coulon, *Small cancellation theory and Burnside problem*, arXiv:1302.6933
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

-- The condition of `PrimeOrderSubgroups.Len.QC`, which is for a group with a proper length
-- function, here for any `GSpace`.
/-- `Q`-quasi-convex sets: every point of a geodesic between two points of `Y` is within `Q` of
`Y`. -/
def QConvex (Y : Set S.V) (Q : ℕ) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∀ q, S.d a q + S.d q b = S.d a b → ∃ y ∈ Y, S.d q y ≤ Q

/-- Nearest points exist on nonempty sets, by `exists_minimalFor_of_wellFoundedLT` and
`MinimalFor.le` for the distance to `x`. -/
theorem exists_nearest {Y : Set S.V} (hne : Y.Nonempty) (x : S.V) :
    ∃ p ∈ Y, ∀ y ∈ Y, S.d x p ≤ S.d x y := by
  obtain ⟨p, hp⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ Y) (S.d x) hne
  exact ⟨p, hp.prop, fun _ hy => hp.le hy⟩

/-- **Gromov products at nearest points are small**: for a nearest point `p` of `x` on a
`Q`-quasi-convex set and any `p'` in the set, `d(p, x) + d(p, p') ≤ d(x, p') + 2 Q + 8 δ + 1`. -/
private theorem nearest_gromov {Y : Set S.V} {Q : ℕ} (hY : S.QConvex Y Q) (x p p' : S.V)
    (hp : p ∈ Y) (hp' : p' ∈ Y) (hmin : ∀ y ∈ Y, S.d x p ≤ S.d x y) :
    S.d p x + S.d p p' ≤ S.d x p' + (2 * Q + 8 * δ + 1) := by
  obtain ⟨t, ht⟩ : ∃ t, t = (S.d p x + S.d p p' - S.d x p') / 2 := ⟨_, rfl⟩
  have tr1 := S.d_tri x p p'
  have tr2 := S.d_tri p x p'
  have tr3 := S.d_tri p p' x
  have c0 := S.d_comm x p
  have c0' := S.d_comm p' x
  obtain ⟨m, hm1, hm2⟩ := S.d_geod p p' t (by omega)
  obtain ⟨m', hm'1, hm'2⟩ := S.d_geod p x t (by omega)
  have thin := S.tripod_thin p p' x m m' t (by omega) (by omega) hm1 hm'1 (by omega)
  obtain ⟨y, hy, hmy⟩ := hY p hp p' hp' m (by omega)
  have h1 := hmin y hy
  have t1 := S.d_tri x m' m
  have t2 := S.d_tri x m y
  have c1 := S.d_comm x m'
  have c2 := S.d_comm m' x
  have c3 := S.d_comm m' m
  omega

/-- **Projection formula**: if the nearest points `p`, `p'` of `x`, `x'` on a `Q`-quasi-convex set
are more than `2 Q + 9 δ + 1` apart, then
`d(x, p) + d(p, p') + d(p', x') ≤ d(x, x') + 2 (2 Q + 8 δ + 1) + 2 δ`. -/
private theorem proj_formula {Y : Set S.V} {Q : ℕ} (hY : S.QConvex Y Q) (x x' p p' : S.V)
    (hp : p ∈ Y)
    (hp' : p' ∈ Y) (hmin : ∀ y ∈ Y, S.d x p ≤ S.d x y) (hmin' : ∀ y ∈ Y, S.d x' p' ≤ S.d x' y)
    (hfar : 2 * Q + 9 * δ + 1 < S.d p p') :
    S.d x p + S.d p p' + S.d p' x' ≤ S.d x x' + 2 * (2 * Q + 8 * δ + 1) + 2 * δ := by
  have A1 := S.nearest_gromov hY x p p' hp hp' hmin
  have A2 := S.nearest_gromov hY x' p' p hp' hp hmin'
  have f := S.hyp p x' p' x
  have c1 := S.d_comm p x
  have c2 := S.d_comm p' x'
  have c3 := S.d_comm p' p
  have c4 := S.d_comm x' p
  have c5 := S.d_comm x' x
  have c6 := S.d_comm x p'
  simp only [max_def] at f
  split_ifs at f <;> omega

/-- **Geodesics pass near far-apart projections**: let the nearest points `p`, `p'` of `x`, `x'` on
a `Q`-quasi-convex set be more than `2 Q + 9 δ + 1` apart. Any point `q` between `x` and `x'` with
`d(x, q) = d(x, p)` is within `2 (2 Q + 8 δ + 1) + 4 δ` of `p`. -/
private theorem geod_near_proj {Y : Set S.V} {Q : ℕ} (hY : S.QConvex Y Q) (x x' p p' : S.V)
    (hp : p ∈ Y)
    (hp' : p' ∈ Y) (hmin : ∀ y ∈ Y, S.d x p ≤ S.d x y) (hmin' : ∀ y ∈ Y, S.d x' p' ≤ S.d x' y)
    (hfar : 2 * Q + 9 * δ + 1 < S.d p p') (q : S.V) (hq : S.d x q + S.d q x' = S.d x x')
    (hqx : S.d x q = S.d x p) : S.d q p ≤ 2 * (2 * Q + 8 * δ + 1) + 4 * δ := by
  have hf := S.proj_formula hY x x' p p' hp hp' hmin hmin' hfar
  have t := S.d_tri p p' x'
  have hpb : S.d x p + S.d p x' ≤ S.d x x' + (2 * (2 * Q + 8 * δ + 1) + 2 * δ) := by omega
  have := S.close_of_between x x' q p 0 (2 * (2 * Q + 8 * δ + 1) + 2 * δ) 0 (by omega) hpb
    (by omega) (by omega)
  omega

/-- **Chains with small turns and long steps make progress** (a discrete form of the stability of
quasi-geodesics, compare Coulon, *Small cancellation theory and Burnside problem*,
arXiv:1302.6933, Proposition 2.7): if every intermediate Gromov product
`(x (i-1) ∣ x (i+1))_{x i}` is at most `l` and the steps `x (i-1) → x i` with `2 ≤ i < m` are longer
than `2 l + 2 δ`, then `(x 0 ∣ x (i+1))_{x i} ≤ l + δ` for every `i < m`. -/
private theorem chain_progress (x : ℕ → S.V) (l m : ℕ)
    (hturn : ∀ i, 1 ≤ i → i < m →
      S.d (x (i - 1)) (x i) + S.d (x i) (x (i + 1)) ≤ S.d (x (i - 1)) (x (i + 1)) + 2 * l)
    (hlong : ∀ i, 2 ≤ i → i < m → 2 * l + 2 * δ < S.d (x (i - 1)) (x i)) :
    ∀ i, i < m → S.d (x 0) (x i) + S.d (x i) (x (i + 1)) ≤
      S.d (x 0) (x (i + 1)) + 2 * (l + δ) := by
  intro i
  induction i with
  | zero => intro _; rw [S.d_self]; omega
  | succ i ih =>
    intro hi
    rw [show i + 1 + 1 = i + 2 by ring]
    have hP := ih (by omega)
    have ht := hturn (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel, show i + 1 + 1 = i + 2 by ring] at ht
    have f := S.hyp (x 0) (x (i + 1)) (x i) (x (i + 2))
    have c1 := S.d_comm (x (i + 1)) (x i)
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [S.d_self] at hP
      simp only [Nat.zero_add] at ht ⊢
      omega
    · have hl := hlong (i + 1) (by omega) hi
      simp only [Nat.add_sub_cancel] at hl
      have tr := S.d_tri (x i) (x (i + 1)) (x (i + 2))
      have tr2 := S.d_tri (x (i + 1)) (x i) (x (i + 2))
      simp only [max_def] at f
      split_ifs at f <;> omega

/-- **Chain points are almost between the ends of the chain** (compare Coulon, arXiv:1302.6933,
Proposition 2.7): for a chain `x 0, …, x M` with intermediate Gromov products at most `l` and steps
`x i → x (i+1)` (for `1 ≤ i ≤ M - 2`) longer than `2 l + 4 δ`, every intermediate point satisfies
`(x 0 ∣ x M)_{x j} ≤ l + 2 δ` (doubled form). -/
theorem chain_near (x : ℕ → S.V) (l M : ℕ)
    (hturn : ∀ i, 1 ≤ i → i < M →
      S.d (x (i - 1)) (x i) + S.d (x i) (x (i + 1)) ≤ S.d (x (i - 1)) (x (i + 1)) + 2 * l)
    (hlong : ∀ i, 1 ≤ i → i + 1 < M → 2 * l + 4 * δ < S.d (x i) (x (i + 1)))
    (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < M) :
    S.d (x j) (x 0) + S.d (x j) (x M) ≤ S.d (x 0) (x M) + 2 * (l + 2 * δ) := by
  -- forward progress from `x 0`
  have fwd := S.chain_progress x l M hturn (fun i hi2 hiM => by
    have := hlong (i - 1) (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega] at this; omega)
  -- backward progress from `x M` (reversed chain)
  let y : ℕ → S.V := fun k => x (M - k)
  have bwd := S.chain_progress y l M (fun i hi1 hiM => by
      have := hturn (M - i) (by omega) (by omega)
      simp only [y]
      rw [show M - (i - 1) = M - i + 1 by omega, show M - (i + 1) = M - i - 1 by omega]
      have c1 := S.d_comm (x (M - i + 1)) (x (M - i))
      have c2 := S.d_comm (x (M - i)) (x (M - i - 1))
      have c3 := S.d_comm (x (M - i + 1)) (x (M - i - 1))
      omega)
    (fun i hi2 hiM => by
      have := hlong (M - i) (by omega) (by omega)
      simp only [y]
      rw [show M - (i - 1) = M - i + 1 by omega]
      have c1 := S.d_comm (x (M - i + 1)) (x (M - i))
      omega)
  -- at `x j`: `x 0` is behind `x (j-1)`, `x M` is behind `x (j+1)`
  have f1 := fwd (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at f1
  have b1 := bwd (M - j - 1) (by omega)
  simp only [y] at b1
  rw [show M - (M - j - 1) = j + 1 by omega, show M - (M - j - 1 + 1) = j by omega,
    show M - 0 = M by omega] at b1
  have ht := hturn j hj1 hjM
  have hl1 : 1 ≤ j - 1 + 1 := by omega
  -- the step lengths on both sides of `x j`
  have hlen1 : j = 1 ∨ 2 * l + 4 * δ < S.d (x (j - 1)) (x j) := by
    rcases Nat.eq_or_lt_of_le hj1 with h | h
    · left; omega
    · right; have := hlong (j - 1) (by omega) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
  have hlen2 : j + 1 = M ∨ 2 * l + 4 * δ < S.d (x j) (x (j + 1)) := by
    rcases Nat.lt_or_ge (j + 1) M with h | h
    · right; exact hlong j hj1 h
    · left; omega
  -- iterated four-point inequality at `x j`
  have f2 := S.hyp (x j) (x 0) (x (j - 1)) (x (j + 1))
  have f3 := S.hyp (x j) (x M) (x 0) (x (j + 1))
  have c10 := S.d_comm (x (j - 1)) (x (j + 1))
  have c11 := S.d_comm (x (j + 1)) (x (j - 1))
  have c1 := S.d_comm (x 0) (x j)
  have c2 := S.d_comm (x (j - 1)) (x j)
  have c3 := S.d_comm (x M) (x j)
  have c4 := S.d_comm (x (j + 1)) (x j)
  have c5 := S.d_comm (x 0) (x (j - 1))
  have c6 := S.d_comm (x (j + 1)) (x M)
  have c7 := S.d_comm (x M) (x 0)
  have c8 := S.d_comm (x (j - 1)) (x M)
  have c9 := S.d_comm (x (j + 1)) (x 0)
  rcases hlen1 with h1 | h1 <;> rcases hlen2 with h2 | h2
  · subst h1; subst h2
    simp only [Nat.sub_self] at *
    omega
  · subst h1
    simp only [Nat.sub_self] at *
    simp only [max_def] at f3
    split_ifs at f3 <;> omega
  · subst h2
    simp only [max_def] at f2
    split_ifs at f2 <;> omega
  · simp only [max_def] at f2 f3
    split_ifs at f2 f3 <;> omega

/-- **Every point sees some step of the chain nearly as well as the whole chain** (compare Coulon,
Proposition 2.7, last assertion): for `M ≥ 1` and a chain as in `chain_near`, every vertex `p` has
some `i < M` with `(x i ∣ x (i+1))_p ≤ (x 0 ∣ x M)_p + l + 4 δ` (doubled form). -/
theorem chain_proj (x : ℕ → S.V) (l M : ℕ) (hM : 1 ≤ M)
    (hturn : ∀ i, 1 ≤ i → i < M →
      S.d (x (i - 1)) (x i) + S.d (x i) (x (i + 1)) ≤ S.d (x (i - 1)) (x (i + 1)) + 2 * l)
    (hlong : ∀ i, 1 ≤ i → i + 1 < M → 2 * l + 4 * δ < S.d (x i) (x (i + 1))) (p : S.V) :
    ∃ i, i < M ∧ S.d p (x i) + S.d p (x (i + 1)) + S.d (x 0) (x M) ≤
      S.d (x i) (x (i + 1)) + S.d p (x 0) + S.d p (x M) + 2 * l + 8 * δ := by
  classical
  -- `B j`: from `p`, the point `x j` is on the far side, towards `x M`
  let B : ℕ → Prop := fun j =>
    S.d p (x j) + S.d (x 0) (x M) ≤ S.d (x j) (x M) + S.d p (x 0) + 2 * δ
  have B0 : B 0 := by simp only [B]; omega
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.findGreatest B M := ⟨_, rfl⟩
  have hBi : B i := hi ▸ Nat.findGreatest_spec (Nat.zero_le _) B0
  have hiM : i ≤ M := hi ▸ Nat.findGreatest_le _
  rcases Nat.lt_or_ge i M with hlt | hge
  · -- `x (i+1)` is not on the far side, hence on the near side
    have hnB : ¬ B (i + 1) := by
      rw [hi]; exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
    simp only [B, not_le] at hnB
    have f := S.hyp p (x (i + 1)) (x 0) (x M)
    have hA : S.d p (x (i + 1)) + S.d (x 0) (x M) ≤
        S.d (x 0) (x (i + 1)) + S.d p (x M) + 2 * δ := by
      have c1 := S.d_comm (x (i + 1)) (x 0)
      have c2 := S.d_comm (x (i + 1)) (x M)
      simp only [max_def] at f
      split_ifs at f <;> omega
    -- `x i` lies near the geodesic from `x 0` to `x M`
    have hnear : S.d (x i) (x 0) + S.d (x i) (x M) ≤ S.d (x 0) (x M) + 2 * (l + 2 * δ) := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; rw [S.d_self]; omega
      · exact S.chain_near x l M hturn hlong i hpos hlt
    refine ⟨i, hlt, ?_⟩
    have t := S.d_tri (x 0) (x i) (x (i + 1))
    have c := S.d_comm (x i) (x 0)
    simp only [B] at hBi
    omega
  · -- `x M` itself is on the far side: use the last step
    have hiM' : i = M := le_antisymm hiM hge
    rw [hiM'] at hBi
    simp only [B, S.d_self] at hBi
    refine ⟨M - 1, by omega, ?_⟩
    rw [show M - 1 + 1 = M by omega]
    have t := S.d_tri p (x M) (x (M - 1))
    have c := S.d_comm (x M) (x (M - 1))
    omega

/-- **Distances grow along chains**: for a chain `x 0, …, x m` with intermediate Gromov products at
most `l` and steps `x (i - 1) → x i` (for `2 ≤ i ≤ m - 1`) longer than `2 l + 2 δ`, the sum of the
lengths of the first `j` steps is at most `d (x 0) (x j) + 2 (j - 1) (l + δ)` for `j ≤ m`, where
`j - 1` is truncated at zero. -/
theorem chain_length (x : ℕ → S.V) (l m : ℕ)
    (hturn : ∀ i, 1 ≤ i → i < m →
      S.d (x (i - 1)) (x i) + S.d (x i) (x (i + 1)) ≤ S.d (x (i - 1)) (x (i + 1)) + 2 * l)
    (hlong : ∀ i, 2 ≤ i → i < m → 2 * l + 2 * δ < S.d (x (i - 1)) (x i)) :
    ∀ j, j ≤ m → (Finset.range j).sum (fun i => S.d (x i) (x (i + 1))) ≤
      S.d (x 0) (x j) + 2 * (j - 1) * (l + δ) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 := S.chain_progress x l m hturn hlong j (by omega)
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have e : 2 * (j + 1 - 1) * (l + δ) = 2 * (j - 1) * (l + δ) + 2 * (l + δ) := by
        rw [show j + 1 - 1 = (j - 1) + 1 by omega]; ring
      omega

end GSpace

namespace GSpace
variable {δ : ℕ} (X : GSpace Γ δ)

/-- The hull of a set: the union of the geodesics between its points. -/
def hull (Y : Set X.V) : Set X.V := {q | ∃ a ∈ Y, ∃ b ∈ Y, X.d a q + X.d q b = X.d a b}

/-- A set lies in its hull. -/
theorem subset_hull (Y : Set X.V) : Y ⊆ X.hull Y := fun q hq => ⟨q, hq, q, hq, by simp [X.d_self]⟩

/-- **A point near a geodesic at the right place**: some geodesic from `p` to `q` contains a vertex
`w` with `2 d(x, w) + d(p, q) ≤ d(x, p) + d(x, q) + 8 δ + 1`. -/
private theorem near_geod (x p q : X.V) :
    ∃ w, X.d p w + X.d w q = X.d p q ∧ 2 * X.d x w + X.d p q ≤ X.d x p + X.d x q + 8 * δ + 1 := by
  have t1 := X.d_tri p x q
  have t2 := X.d_tri x p q
  have t3 := X.d_tri p q x
  have c1 := X.d_comm x p
  have c2 := X.d_comm q x
  obtain ⟨t, ht⟩ : ∃ t, t = (X.d p x + X.d p q - X.d x q) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw1, hw2⟩ := X.d_geod p q t (by omega)
  obtain ⟨w', hw'1, hw'2⟩ := X.d_geod p x t (by omega)
  have thin := X.tripod_thin p q x w w' t (by omega) (by omega) hw1 hw'1 (by omega)
  have tr := X.d_tri x w' w
  have c3 := X.d_comm w' x
  have c4 := X.d_comm w w'
  exact ⟨w, by omega, by omega⟩

/-- If `y` is between two points `a` and `b` of `Y`, every point between `a` and `y` lies in the
hull of `Y`. -/
private theorem hull_sub {Y : Set X.V} {a b y w : X.V} (ha : a ∈ Y) (hb : b ∈ Y)
    (hy : X.d a y + X.d y b = X.d a b) (hw : X.d a w + X.d w y = X.d a y) : w ∈ X.hull Y := by
  refine ⟨a, ha, b, hb, le_antisymm ?_ (X.d_tri a w b)⟩
  have := X.d_tri w y b
  omega

/-- **Hulls are quasi-convex** (compare Coulon, Lemma 2.15): for every vertex `x` and points `y, y'`
of the hull of `Y` there is a point `w` of the hull with
`2 d(x, w) + d(y, y') ≤ d(x, y) + d(x, y') + 12 δ + 1`. -/
theorem hull_qc (Y : Set X.V) (x : X.V) :
    ∀ y ∈ X.hull Y, ∀ y' ∈ X.hull Y, ∃ w ∈ X.hull Y,
      2 * X.d x w + X.d y y' ≤ X.d x y + X.d x y' + 12 * δ + 1 := by
  rintro y ⟨a, ha, b, hb, hy⟩ y' ⟨a', ha', b', hb', hy'⟩
  have f1 := X.hyp x a y y'
  have f2 := X.hyp x a' a y'
  have c1 := X.d_comm a y
  have c2 := X.d_comm a' y'
  have c3 := X.d_comm y' a
  have c4 := X.d_comm a a'
  -- the three candidate geodesics, all inside the hull
  obtain ⟨w₁, hw₁, hw₁'⟩ := X.near_geod x a y
  obtain ⟨w₂, hw₂, hw₂'⟩ := X.near_geod x a a'
  obtain ⟨w₃, hw₃, hw₃'⟩ := X.near_geod x a' y'
  have m₁ : w₁ ∈ X.hull Y := X.hull_sub ha hb hy hw₁
  have m₂ : w₂ ∈ X.hull Y := ⟨a, ha, a', ha', hw₂⟩
  have m₃ : w₃ ∈ X.hull Y := X.hull_sub ha' hb' hy' hw₃
  simp only [max_def] at f1 f2
  split_ifs at f1 f2
  all_goals first
    | exact ⟨w₁, m₁, by omega⟩
    | exact ⟨w₂, m₂, by omega⟩
    | exact ⟨w₃, m₃, by omega⟩

/-- **Gromov products pass to hulls** (compare Coulon, Lemma 2.16): if `(y ∣ z)_x ≤ α` for all
`y ∈ Y`, `z ∈ Z`, then `(y ∣ z)_x ≤ α + 2 δ` for all `y ∈ hull Y`, `z ∈ hull Z` (doubled form). -/
theorem gromov_hull (Y Z : Set X.V) (x : X.V) (α : ℕ)
    (h : ∀ y ∈ Y, ∀ z ∈ Z, X.d x y + X.d x z ≤ X.d y z + 2 * α) :
    ∀ y ∈ X.hull Y, ∀ z ∈ X.hull Z, X.d x y + X.d x z ≤ X.d y z + 2 * α + 4 * δ := by
  -- a point of a geodesic is `δ`-close to one of its ends, seen from `x`
  have pick : ∀ a b q : X.V, X.d a q + X.d q b = X.d a b →
      X.d q x + X.d q a ≤ X.d a x + 2 * δ ∨ X.d q x + X.d q b ≤ X.d b x + 2 * δ := by
    intro a b q hq
    have f := X.hyp q x a b
    have c1 := X.d_comm q a
    have c2 := X.d_comm x a
    have c3 := X.d_comm x b
    have c4 := X.d_comm q b
    simp only [max_def] at f
    split_ifs at f
    · left; omega
    · first | (left; omega) | (right; omega)
  rintro y ⟨y₁, hy₁, y₂, hy₂, hy⟩ z ⟨z₁, hz₁, z₂, hz₂, hz⟩
  have key : ∀ yi ∈ Y, ∀ zj ∈ Z, X.d y x + X.d y yi ≤ X.d yi x + 2 * δ →
      X.d z x + X.d z zj ≤ X.d zj x + 2 * δ →
      X.d x y + X.d x z ≤ X.d y z + 2 * α + 4 * δ := by
    intro yi hyi zj hzj h1 h2
    have := h yi hyi zj hzj
    have t := X.d_tri yi y zj
    have t' := X.d_tri y z zj
    have c1 := X.d_comm x y
    have c2 := X.d_comm x z
    have c3 := X.d_comm x yi
    have c4 := X.d_comm x zj
    have c5 := X.d_comm yi y
    have c6 := X.d_comm z zj
    omega
  rcases pick y₁ y₂ y hy with h1 | h1 <;> rcases pick z₁ z₂ z hz with h2 | h2
  · exact key y₁ hy₁ z₁ hz₁ h1 h2
  · exact key y₁ hy₁ z₂ hz₂ h1 h2
  · exact key y₂ hy₂ z₁ hz₁ h1 h2
  · exact key y₂ hy₂ z₂ hz₂ h1 h2

end GSpace

namespace GSpace
variable {δ : ℕ} {X : GSpace Γ δ}

/-- Quasi-convexity in Coulon's sense: `d(x, Y) ≤ (y ∣ y')_x + α` for all points `x` and all
`y, y' ∈ Y` (doubled form). -/
def CQC (X : GSpace Γ δ) (Y : Set X.V) (α : ℕ) : Prop :=
  ∀ x, ∀ y ∈ Y, ∀ y' ∈ Y, ∃ w ∈ Y, 2 * X.d x w + X.d y y' ≤ X.d x y + X.d x y' + 2 * α

/-- **Projections on quasi-convex sets** (compare Coulon, Lemma 2.10 (i)): for a nearest point `p`
of `x` on an `α`-quasi-convex set `Y` and every `y ∈ Y`, `d(p, x) + d(p, y) ≤ d(x, y) + 2 α`. -/
theorem cqc_proj {Y : Set X.V} {α : ℕ} (hY : CQC X Y α) (x p : X.V) (hp : p ∈ Y)
    (hmin : ∀ y ∈ Y, X.d x p ≤ X.d x y) (y : X.V) (hy : y ∈ Y) :
    X.d p x + X.d p y ≤ X.d x y + 2 * α := by
  obtain ⟨w, hw, hw'⟩ := hY x p hp y hy
  have := hmin w hw
  have := X.d_comm p x
  omega

/-- **Two projections** (compare Coulon, Lemma 2.10 (ii)): nearest points `p`, `p'` of `x`, `x'` on
an `α`-quasi-convex set are within `2 α + δ` of each other, or
`d(x, p) + d(p, p') + d(p', x') ≤ d(x, x') + 4 α + 2 δ`. -/
theorem cqc_proj2 {Y : Set X.V} {α : ℕ} (hY : CQC X Y α) (x x' p p' : X.V) (hp : p ∈ Y)
    (hp' : p' ∈ Y) (hmin : ∀ y ∈ Y, X.d x p ≤ X.d x y) (hmin' : ∀ y ∈ Y, X.d x' p' ≤ X.d x' y) :
    X.d p p' ≤ 2 * α + δ ∨
      X.d x p + X.d p p' + X.d p' x' ≤ X.d x x' + 4 * α + 2 * δ := by
  have a1 := X.cqc_proj hY x p hp hmin p' hp'
  have a2 := X.cqc_proj hY x' p' hp' hmin' p hp
  have f := X.hyp p x' p' x
  have c1 := X.d_comm p x
  have c2 := X.d_comm p' x'
  have c3 := X.d_comm p' p
  have c4 := X.d_comm x' p
  have c5 := X.d_comm x x'
  have c6 := X.d_comm x p'
  simp only [max_def] at f
  split_ifs at f
  · left; omega
  · first | (left; omega) | (right; omega)

/-- **Neighbourhoods of quasi-convex sets** (compare Coulon, Lemma 2.11): the `A`-neighbourhood of
an `α`-quasi-convex set is `(α + δ)`-quasi-convex, whatever `A`. -/
theorem cqc_nbhd {Y : Set X.V} {α : ℕ} (hY : CQC X Y α) (A : ℕ) :
    CQC X {z | ∃ y ∈ Y, X.d z y ≤ A} (α + δ) := by
  classical
  rintro x z ⟨y, hy, hzy⟩ z' ⟨y', hy', hzy'⟩
  obtain ⟨p, hp, hmin⟩ := X.exists_nearest ⟨y, hy⟩ x
  have pr := X.cqc_proj hY x p hp hmin y hy
  have pr' := X.cqc_proj hY x p hp hmin y' hy'
  by_cases hA : X.d x p ≤ A
  · refine ⟨x, ⟨p, hp, hA⟩, ?_⟩
    rw [X.d_self]
    have := X.d_tri z x z'
    have := X.d_comm z x
    omega
  · obtain ⟨w, hw1, hw2⟩ := X.d_geod x p (X.d x p - A) (by omega)
    refine ⟨w, ⟨p, hp, by omega⟩, ?_⟩
    have f := X.hyp x p z z'
    have c7 := X.d_comm x p
    have t1 := X.d_tri x z y
    have t2 := X.d_tri x z' y'
    have t3 := X.d_tri p z y
    have t4 := X.d_tri p z' y'
    have t5 := X.d_tri p y z
    have t6 := X.d_tri p y' z'
    have c1 := X.d_comm z y
    have c2 := X.d_comm z' y'
    have c3 := X.d_comm x z
    have c4 := X.d_comm x z'
    have c5 := X.d_comm y z
    have c6 := X.d_comm y' z'
    simp only [max_def] at f
    split_ifs at f <;> omega

end GSpace

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

/-- A nearest point of `x` on `Y`, or `x` itself if `Y` is empty. -/
noncomputable def pr (Y : Set S.V) (x : S.V) : S.V := by
  classical
  exact if h : Y.Nonempty then (S.exists_nearest h x).choose else x

variable {S} {Y : Set S.V} {Q : ℕ}

/-- The projection on a nonempty set lies in this set. -/
theorem pr_mem (hne : Y.Nonempty) (x : S.V) : S.pr Y x ∈ Y := by
  unfold pr; rw [dite_eq_left hne]; exact (S.exists_nearest hne x).choose_spec.1

/-- No point of a nonempty set is nearer to `x` than the projection of `x`. -/
theorem pr_min (hne : Y.Nonempty) (x : S.V) : ∀ y ∈ Y, S.d x (S.pr Y x) ≤ S.d x y := by
  unfold pr; rw [dite_eq_left hne]; exact (S.exists_nearest hne x).choose_spec.2

/-- A point of the set is at distance `0` from its projection. -/
theorem pr_self (x : S.V) (hx : x ∈ Y) : S.d x (S.pr Y x) = 0 := by
  have := pr_min ⟨x, hx⟩ x x hx
  rw [S.d_self] at this; omega

/-- **Projection formula**: if the projections of `x` and `x'` on a nonempty `Q`-quasi-convex set
are more than `2 Q + 9 δ + 1` apart, then the path from `x` to `x'` through both projections is
longer than `d(x, x')` by at most `4 Q + 18 δ + 2`. -/
theorem pr_formula (hne : Y.Nonempty) (hY : S.QConvex Y Q) (x x' : S.V)
    (hfar : 2 * Q + 9 * δ + 1 < S.d (S.pr Y x) (S.pr Y x')) :
    S.d x (S.pr Y x) + S.d (S.pr Y x) (S.pr Y x') + S.d (S.pr Y x') x' ≤
      S.d x x' + (4 * Q + 18 * δ + 2) := by
  have := S.proj_formula hY x x' _ _ (pr_mem hne x) (pr_mem hne x') (pr_min hne x)
    (pr_min hne x') hfar
  omega

/-- Projections on a nonempty `Q`-quasi-convex set increase distances by at most
`4 Q + 18 δ + 2`. -/
theorem pr_lip (hne : Y.Nonempty) (hY : S.QConvex Y Q) (x x' : S.V) :
    S.d (S.pr Y x) (S.pr Y x') ≤ S.d x x' + (4 * Q + 18 * δ + 2) := by
  by_cases h : 2 * Q + 9 * δ + 1 < S.d (S.pr Y x) (S.pr Y x')
  · have := pr_formula hne hY x x' h; omega
  · omega

/-- **Points deep in an overlap**: let `q` lie between `x` and `y`, and let its projection on a
nonempty `Q`-quasi-convex set be more than `2 Q + 9 δ + 1` away from the projections of `x` and of
`y`. Then `q` is within `4 Q + 18 δ + 2` of its projection, and this projection has excess at most
`2 (4 Q + 18 δ + 2)` over the geodesics between the projections of `x` and `y`. -/
theorem pr_deep (hne : Y.Nonempty) (hY : S.QConvex Y Q) (x y q : S.V)
    (hq : S.d x q + S.d q y = S.d x y) (h1 : 2 * Q + 9 * δ + 1 < S.d (S.pr Y q) (S.pr Y x))
    (h2 : 2 * Q + 9 * δ + 1 < S.d (S.pr Y q) (S.pr Y y)) :
    S.d q (S.pr Y q) ≤ 4 * Q + 18 * δ + 2 ∧
    S.d (S.pr Y q) (S.pr Y x) + S.d (S.pr Y q) (S.pr Y y) ≤
      S.d (S.pr Y x) (S.pr Y y) + 2 * (4 * Q + 18 * δ + 2) := by
  have c1 := S.d_comm (S.pr Y q) (S.pr Y x)
  have f1 := pr_formula hne hY x q (by omega)
  have f2 := pr_formula hne hY q y h2
  have t1 := S.d_tri x (S.pr Y x) y
  have t2 := S.d_tri (S.pr Y x) (S.pr Y y) y
  have t3 := S.d_tri (S.pr Y x) (S.pr Y q) (S.pr Y y)
  have c2 := S.d_comm (S.pr Y q) q
  constructor <;> omega

/-- If the projections of `x` and `y` on a nonempty `Q`-quasi-convex set are more than
`2 Q + 9 δ + 1` apart and `d(x, y)` is at least the distance from `x` to its projection, then some
geodesic from `x` to `y` has a point, at this distance from `x`, within `4 Q + 20 δ + 2` of the
projection of `x`. -/
theorem pr_near (hne : Y.Nonempty) (hY : S.QConvex Y Q) (x y : S.V)
    (h : 2 * Q + 9 * δ + 1 < S.d (S.pr Y x) (S.pr Y y))
    (hle : S.d x (S.pr Y x) ≤ S.d x y) :
    ∃ q, S.d x q + S.d q y = S.d x y ∧ S.d x q = S.d x (S.pr Y x) ∧
      S.d q (S.pr Y x) ≤ 4 * Q + 20 * δ + 2 := by
  obtain ⟨q, hq1, hq2⟩ := S.d_geod x y _ hle
  refine ⟨q, by omega, hq1, ?_⟩
  have := S.geod_near_proj hY x y _ _ (pr_mem hne x) (pr_mem hne y) (pr_min hne x)
    (pr_min hne y) h q (by omega) hq1
  omega

/-- Points between two points within `K` of a `Q`-quasi-convex set are within `2 K + Q + 4 δ + 1` of
this set. -/
theorem between_near (hY : S.QConvex Y Q) (p q r a b : S.V) (K : ℕ) (ha : a ∈ Y) (hb : b ∈ Y)
    (hp : S.d p a ≤ K) (hr : S.d r b ≤ K) (hq : S.d p q + S.d q r = S.d p r) :
    ∃ y ∈ Y, S.d q y ≤ 2 * K + Q + 4 * δ + 1 := by
  obtain ⟨w, hw1, hw2⟩ := S.near_geod q a b
  obtain ⟨y, hy, hwy⟩ := hY a ha b hb w hw1
  have t1 := S.d_tri q w y
  have t2 := S.d_tri q p a
  have t3 := S.d_tri q r b
  have t4 := S.d_tri p a r
  have t5 := S.d_tri a b r
  have c1 := S.d_comm q p
  have c2 := S.d_comm b r
  exact ⟨y, hy, by omega⟩

end GSpace

end MathlibExt.GroupTheory.SmallCancellation.Internal
