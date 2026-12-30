/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Module

/-!
# Wetzel's sector covers every unit arc

`wetzelSectorCovers_holds` proves the covering property for continuous curves of total
variation one. We give a direct argument, without assuming injectivity, a nonzero endpoint
chord or a parametrization by length.

## Projected chords

A pair of inward unit normals `n, m` with inner product `-√3 / 2` specifies a wedge.
We translate its sides to support the arc. A *contact* is a parameter minimizing the
corresponding projection. The central estimate `no_pair` excludes two patterns of contacts:
an alternating triple followed by a point outside the unit disk about the apex, and a similar
triple in the reverse direction, when the two radial unit vectors are more than 120° apart.

The estimates use sums of projected chords. `Bill.le` bounds such a sum by cutting the arc
at the chord endpoints and bounding the norm of the sum of the active vectors on each piece.
`Ray.share` splits a projection between two contacts on the same supporting line. If the
middle portions of the two patterns overlap and their combined projection on the overlap
is nonpositive, we can discard it. Otherwise `Ray.mixed` controls the combined vector there.

## Finding the contacts

Suppose every supported wedge has an outlier, a point at distance greater than one from its
apex. With contacts on both sides and an outlier we have three marked times. `Outside.order`
projects the endpoint chord onto a unit vector determined by their order. This constrains the
order when the bisector is perpendicular to the endpoint chord. As we sweep the bisector over
either semicircle between those directions, the order of the contacts must switch. By
compactness, at some orientation both orders occur, giving three alternating contacts.

`no_inside` compares the wedge with the other wedge on the same supporting line to show that
an outlier cannot occur within the triple. Thus each sweep gives an outlier either before or
after all three contacts. The projection constraints force different alternatives on the two
semicircles, with radial directions close to opposite directions of the chord. This gives the
contradiction to `no_pair`. Finally `Angle.rotate` puts the resulting sector in the coordinates
of `wetzelSector` using only a rotation after subtracting the apex.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace MoserConvexWormCoverConstant
namespace Sector

private lemma dot (x y : ℂ) : ⟪x, y⟫ = x.re * y.re + x.im * y.im := by
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp [mul_comm]

private lemma unit_sq {x : ℂ} (hx : ‖x‖ = 1) : x.re ^ 2 + x.im ^ 2 = 1 := by
  simpa only [dot, hx, sq, one_mul] using real_inner_self_eq_norm_sq x

private lemma bound {x : ℂ} (hx : ⟪x, x⟫ ≤ 4) : ‖x‖ ≤ 2 := by
  rw [real_inner_self_eq_norm_sq] at hx
  nlinarith

private lemma gram (n m u : ℂ) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hu : ‖u‖ = 1) :
    ⟪n, u⟫ ^ 2 + ⟪m, u⟫ ^ 2 - 2 * ⟪n, m⟫ * ⟪n, u⟫ * ⟪m, u⟫ = 1 - ⟪n, m⟫ ^ 2 := by
  simp only [dot]
  linear_combination (m.re ^ 2 + m.im ^ 2) * (u.re ^ 2 + u.im ^ 2) * unit_sq hn +
    (u.re ^ 2 + u.im ^ 2 - (n.re * u.re + n.im * u.im) ^ 2) * unit_sq hm +
    (1 - (n.re * m.re + n.im * m.im) ^ 2) * unit_sq hu -
    (m.re * u.re + m.im * u.im) ^ 2 * unit_sq hn

-- The radial unit vector u has coefficient a along the repeated support's inward normal n.
private structure Ray where
  n : ℂ
  u : ℂ
  a : ℝ
  hn : ‖n‖ = 1
  hu : ‖u‖ = 1
  lo : 0 ≤ ⟪n, u⟫
  hi : ⟪n, u⟫ ≤ 1 / 2
  pos : 3 / 2 ≤ a - ⟪n, u⟫
  eq : (a - ⟪n, u⟫) ^ 2 = 3 - 3 * ⟪n, u⟫ ^ 2

private def Ray.share (A B : Ray) := max (⟪A.n, A.u⟫ - ⟪A.n, B.u⟫) 0
private def Ray.first (A B : Ray) := (A.a - A.share B) • A.n
private def Ray.next (A B : Ray) := A.u - A.share B • A.n

private lemma unit_dot {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
  simpa [hx, hy, abs_le] using abs_real_inner_le_norm x y

private lemma first_est {p r a : ℝ} (hp : 0 ≤ p) (ha : 3 / 2 ≤ a - p)
    (ha' : (a - p) ^ 2 = 3 - 3 * p ^ 2) (hr' : r ≤ 1) :
    let t := a - max (p + r) 0
    0 ≤ t ∧ t ≤ 2 ∧ t ^ 2 + 2 * t * r ≤ 3 := by
  dsimp only
  have ha2 : a ≤ 2 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total 0 (p + r) with h | h
  · rw [max_eq_left h]
    refine ⟨?_, by linarith, ?_⟩
    · have h₁ : r ≤ 1 := by linarith
      linarith
    · nlinarith [sq_nonneg r]
  · rw [max_eq_right h]
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by linarith) h]

private lemma mixed_est {p q r w a c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (ha : 3 / 2 ≤ a - p) (ha' : (a - p) ^ 2 = 3 - 3 * p ^ 2) (hr : -1 ≤ r) (hr' : r ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 0)
    (hg : p ^ 2 + w ^ 2 + 2 * c * p * w = r ^ 2 + q ^ 2 + 2 * c * r * q) :
    let t := a - max (p + r) 0
    let y := max (q + w) 0
    t ^ 2 + 2 * t * r + y ^ 2 - 2 * y * q + 2 * t * y * c ≤ 3 := by
  dsimp only
  rcases le_total (q + w) 0 with hy | hy
  · rw [max_eq_right hy]
    linarith [(first_est hp ha ha' hr').2.2]
  rw [max_eq_left hy]
  rcases le_total 0 (p + r) with hx | hx
  · rw [max_eq_left hx]
    have h := mul_nonpos_of_nonpos_of_nonneg hc' (add_nonneg
      (mul_nonneg (show 0 ≤ a - p - r - p by nlinarith) hy) (mul_nonneg hx hq))
    linarith only [h, ha', hg, sq_nonneg p]
  · rw [max_eq_right hx]
    have h := mul_nonpos_of_nonpos_of_nonneg hc' (mul_nonneg (show 0 ≤ a - p by linarith) hy)
    have j := mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ 2 * (a - p) + (p + r) + 2 * c * q by
      nlinarith [mul_nonneg (show 0 ≤ c + 1 by linarith) hq])
    linarith only [h, j, ha', hg, sq_nonneg p]

private lemma perpendicular_product (m n d z : ℂ) (hm : ‖m‖ = 1) :
    (⟪n, d⟫ - ⟪n, m⟫ * ⟪m, d⟫) * (⟪n, z⟫ - ⟪n, m⟫ * ⟪m, z⟫) =
    (⟪n, n⟫ - ⟪n, m⟫ ^ 2) * (⟪d, z⟫ - ⟪m, d⟫ * ⟪m, z⟫) := by
  simp only [dot]
  linear_combination ((n.re * d.im - n.im * d.re) * (n.re * z.im - n.im * z.re)) *
    unit_sq hm

private lemma mixed_acute (n m u v d : ℂ) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hu : ‖u‖ = 1) (hc : 0 < ⟪n, m⟫) (hp : 0 ≤ ⟪n, u⟫)
    (hq : ⟪m, v⟫ ≤ 1 / 2) (huv : ⟪u, v⟫ < -1 / 2) (hd : ⟪n, d⟫ ≤ 0) (he : 0 ≤ ⟪m, d⟫)
    (hy : 0 < ⟪m, v⟫ - ⟪m, u⟫)
    (hpos : 0 < ⟪u - max (⟪n, u⟫ - ⟪n, v⟫) 0 • n - (v - (⟪m, v⟫ - ⟪m, u⟫) • m), d⟫) :
    ⟪n, u⟫ - ⟪n, v⟫ + ⟪n, m⟫ * (⟪m, v⟫ - ⟪m, u⟫) ≤ 0 ∧ 0 ≤ ⟪m, u⟫ := by
  let z := u - max (⟪n, u⟫ - ⟪n, v⟫) 0 • n - (v - (⟪m, v⟫ - ⟪m, u⟫) • m)
  rcases lt_or_ge ⟪n, m⟫ 1 with hc1 | h
  case inr =>
    have heq : n = m := sub_eq_zero.mp (norm_eq_zero.mp (by
      have hsub := norm_sub_sq_real n m
      rw [hn, hm] at hsub
      nlinarith))
    subst n
    rw [real_inner_self_eq_norm_sq, hm]
    exact ⟨by linarith, hp⟩
  have hfac : 0 < ⟪n, n⟫ - ⟪n, m⟫ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, hn]
    nlinarith
  have hmz : ⟪m, z⟫ ≤ 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hm,
      real_inner_comm n m]
    linarith [mul_nonneg (le_max_right (⟪n, u⟫ - ⟪n, v⟫) 0) hc.le]
  have hz : ⟪n, z⟫ - ⟪n, m⟫ * ⟪m, z⟫ < 0 := by
    have h := perpendicular_product m n d z hm
    rw [real_inner_comm z d] at h
    have hpz := mul_pos hfac (show 0 < ⟪z, d⟫ - ⟪m, d⟫ * ⟪m, z⟫ from
      sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos he hmz).trans_lt hpos))
    rw [← h] at hpz
    exact (neg_of_mul_pos_right hpz (sub_nonpos.mpr (hd.trans (mul_nonneg hc.le he))))
  simp only [z, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, hm,
    real_inner_comm n m] at hz
  have hx : ⟪n, u⟫ - ⟪n, v⟫ ≤ 0 := by
    by_contra! h
    rw [max_eq_left h.le] at hz
    linarith [mul_pos hc hy, mul_pos (mul_pos hc hc) h]
  rw [max_eq_right hx] at hz
  refine ⟨by linarith, ?_⟩
  by_contra! h
  have h' := perpendicular_product m n u (u - v) hm
  simp only [inner_sub_right, real_inner_self_eq_norm_sq u, hu] at h'
  have hpos' : 0 < (⟪n, n⟫ - ⟪n, m⟫ ^ 2) *
      (1 ^ 2 - ⟪u, v⟫ - ⟪m, u⟫ * (⟪m, u⟫ - ⟪m, v⟫)) := by
    apply mul_pos hfac
    nlinarith [(unit_dot hm hu).1, mul_nonneg (show 0 ≤ 1 + ⟪m, u⟫ by
      linarith [(unit_dot hm hu).1]) hy.le]
  rw [← h'] at hpos'
  exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
    hc.le h.le).trans hp)) (by linarith)).not_gt hpos'

private lemma Ray.first_bounds (A B : Ray) : ‖A.first B‖ ≤ 2 ∧ ‖A.first B - B.u‖ ≤ 2 := by
  obtain ⟨ht, ht', hs⟩ := first_est A.lo A.pos A.eq
    (show -⟪A.n, B.u⟫ ≤ 1 by linarith [(unit_dot A.hn B.hu).1])
  simp only [← sub_eq_add_neg] at ht ht' hs
  constructor
  · rw [first, share, norm_smul, A.hn, mul_one, Real.norm_of_nonneg ht]
    exact ht'
  · apply bound
    simp only [first, share, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, A.hn,
        mul_one, sq_abs, B.hu, real_inner_comm A.n B.u]
    linarith

private lemma Ray.next_bound (A B : Ray) : ‖A.next B‖ ≤ 2 := by
  apply bound
  simp only [next, share, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, A.hn,
      mul_one, sq_abs, A.hu, real_inner_comm A.n A.u]
  rcases le_total (⟪A.n, A.u⟫ - ⟪A.n, B.u⟫) 0 with h | h
  · rw [max_eq_right h]; norm_num
  rw [max_eq_left h]
  have hb := unit_dot A.hn B.hu
  nlinarith [sq_nonneg ⟪A.n, A.u⟫, mul_nonneg (sub_nonneg.mpr hb.2)
    (show 0 ≤ 1 + ⟪A.n, B.u⟫ by linarith [hb.1])]

private lemma Ray.next_sub_next (A B : Ray) : ‖A.next B - B.next A‖ ≤ 2 := by
  let z := A.u - B.u
  have hz : ‖z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [A.hu, B.hu]; norm_num)
  have h (X Y : Ray) : X.share Y * ⟪X.n, X.u - Y.u⟫ = X.share Y ^ 2 := by
    rw [share, inner_sub_right]
    rcases le_total (⟪X.n, X.u⟫ - ⟪X.n, Y.u⟫) 0 with e | e
    · rw [max_eq_right e]; ring
    rw [max_eq_left e]; ring
  have ha := h A B
  have hb := h B A
  rw [← neg_sub, inner_neg_right] at hb
  rw [show A.next B - B.next A = z - A.share B • A.n + B.share A • B.n by
    unfold next z; abel]
  apply bound
  change A.share B * ⟪A.n, z⟫ = _ at ha
  change B.share A * -⟪B.n, z⟫ = _ at hb
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq A.n,
      real_inner_self_eq_norm_sq B.n,
    real_inner_self_eq_norm_sq z, A.hn, B.hn, real_inner_comm A.n z, real_inner_comm B.n z,
      real_inner_comm A.n B.n]
  have hj : 0 ≤ A.share B * B.share A * (1 + ⟪A.n, B.n⟫) := mul_nonneg
    (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (by linarith [(unit_dot A.hn B.hn).1])
  nlinarith [sq_nonneg (A.share B - B.share A), norm_nonneg z]

private lemma Ray.mixed (A B : Ray) (d : ℂ) (hd : ⟪A.n, d⟫ ≤ 0) (he : 0 ≤ ⟪B.n, d⟫)
    (huv : ⟪A.u, B.u⟫ < -1 / 2) (hpos : 0 < ⟪A.next B - B.next A, d⟫) :
    ‖A.first B - B.next A‖ ≤ 2 := by
  rcases le_or_gt (⟪B.n, B.u⟫ - ⟪B.n, A.u⟫) 0 with hy | hy
  · simpa only [next, share, max_eq_right hy, zero_smul, sub_zero] using (A.first_bounds B).2
  apply bound
  simp only [first, next, share, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq A.n, real_inner_self_eq_norm_sq B.n,
    real_inner_self_eq_norm_sq B.u, A.hn, B.hn, B.hu, real_inner_comm A.n B.n,
    real_inner_comm A.n B.u, real_inner_comm B.n B.u]
  rcases le_or_gt ⟪A.n, B.n⟫ 0 with hc | hc
  · have hr := unit_dot A.hn B.hu
    have h := mixed_est A.lo B.lo B.hi A.pos A.eq
      (show -1 ≤ -⟪A.n, B.u⟫ by linarith [hr.2]) (by linarith [hr.1])
      (unit_dot A.hn B.hn).1 hc (w := -⟪B.n, A.u⟫) (by
        linarith only [gram A.n B.n A.u A.hn B.hn A.hu, gram A.n B.n B.u A.hn B.hn B.hu])
    simp only [← sub_eq_add_neg] at h
    linarith only [h]
  simp only [next, share, max_eq_left hy.le] at hpos
  obtain ⟨h1, h2⟩ := mixed_acute A.n B.n A.u B.u d A.hn B.hn A.hu hc A.lo B.hi huv hd he hy hpos
  rw [max_eq_right (by linarith [mul_pos hc hy] : ⟪A.n, A.u⟫ - ⟪A.n, B.u⟫ ≤ 0),
    max_eq_left hy.le]
  have h3 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ A.a by linarith [A.lo, A.pos]) h1
  linarith only [A.eq, h3, sq_nonneg ⟪A.n, A.u⟫, mul_nonneg h2 hy.le, sq_nonneg
    (⟪B.n, B.u⟫ - ⟪B.n, A.u⟫)]

private lemma Ray.jump (A B : Ray) : ‖A.first B - A.next B‖ ≤ 2 := by
  rw [show A.first B - A.next B = A.a • A.n - A.u by unfold first next; module]
  apply bound
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq A.n, real_inner_self_eq_norm_sq A.u, A.hn, A.hu,
    real_inner_comm A.n A.u]
  linarith [A.eq, sq_nonneg ⟪A.n, A.u⟫]

-- A finite sum of projected chords is bounded by total variation times the largest
-- norm of the sum of the vectors active at a cut through the parameter interval.
private abbrev T := ArcParameter

private def Bill (f : T → ℂ) (w : T → ℂ) (r : ℝ) : Prop :=
  ∃ (s : Finset T) (g : T → ℝ), g 1 - g 0 = r ∧ ∀ a b : T, a < b →
    (∀ t ∈ s, t ≤ a ∨ b ≤ t) → g b - g a = ⟪w a, f b - f a⟫

private def leg (p q : T) (v : ℂ) (t : T) :=
  if p ≤ t then (if q ≤ t then (0 : ℂ) else v) else 0

private lemma bill_leg (f : T → ℂ) {p q : T} (h : p ≤ q) (v : ℂ) :
    Bill f (leg p q v) ⟪v, f q - f p⟫ := by
  refine ⟨{p, q}, fun t => ⟪v, f (min (max t p) q)⟫, ?_, ?_⟩ <;> dsimp only
  · rw [max_eq_left (show p ≤ 1 from p.2.2), min_eq_right (show q ≤ 1 from q.2.2),
      max_eq_right (show 0 ≤ p from p.2.1), min_eq_left h, inner_sub_right]
  intro a b hab habs
  have hp := habs p (by simp)
  have hq := habs q (by simp)
  unfold leg
  split_ifs with e e'
  · rw [max_eq_left e, max_eq_left (e.trans hab.le), min_eq_right e',
      min_eq_right (e'.trans hab.le), sub_self, inner_zero_left]
  · have hb := hq.resolve_left e'
    rw [max_eq_left e, max_eq_left (e.trans hab.le), min_eq_left (hab.le.trans hb),
      min_eq_left hb, inner_sub_right]
  · have hb := hp.resolve_left e
    rw [max_eq_right (hab.le.trans hb), max_eq_right hb, sub_self, inner_zero_left]

private lemma Bill.add {f w v : T → ℂ} {r s : ℝ} (h : Bill f w r) (k : Bill f v s) :
    Bill f (fun t => w t + v t) (r + s) := by
  obtain ⟨a, g, hg, ha⟩ := h
  obtain ⟨b, l, hl, hb⟩ := k
  refine ⟨a ∪ b, fun t => g t + l t, by linarith, fun i j hij hh => ?_⟩
  rw [inner_add_left, ← ha i j hij (fun t ht => hh t (Finset.mem_union_left _ ht)),
    ← hb i j hij (fun t ht => hh t (Finset.mem_union_right _ ht))]
  ring

private lemma Bill.neg {f w : T → ℂ} {r : ℝ} (h : Bill f w r) :
    Bill f (fun t => -w t) (-r) := by
  obtain ⟨a, g, hg, ha⟩ := h
  refine ⟨a, fun t => -g t, by linarith, fun i j hij hh => ?_⟩
  rw [inner_neg_left, ← ha i j hij hh]
  ring

private def len (γ : UnitArc) (t : T) := (eVariationOn γ.path (Icc (0 : T) t)).toReal

private lemma chord (γ : UnitArc) {a b : T} (h : a ≤ b) :
    ‖γ.path b - γ.path a‖ ≤ len γ b - len γ a := by
  have fin (s : Set T) : eVariationOn γ.path s ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [γ.length_eq_one]; simp) (eVariationOn.mono _ (subset_univ s))
  have hh := eVariationOn.Icc_add_Icc γ.path (show 0 ≤ a from a.2.1) h (mem_univ a)
  simp only [univ_inter] at hh
  rw [← dist_eq_norm, len, len, ← hh, ENNReal.toReal_add (fin _) (fin _), add_sub_cancel_left]
  exact BoundedVariationOn.dist_le (show BoundedVariationOn γ.path (Icc a b) from fin _)
    (right_mem_Icc.mpr h) (left_mem_Icc.mpr h)

private lemma Bill.le {γ : UnitArc} {w : T → ℂ} {r k : ℝ} (h : Bill γ.path w r)
    (hw : ∀ t, ‖w t‖ ≤ k) : r ≤ k := by
  obtain ⟨s, g, hg, hs⟩ := h
  have hsum (a b : T) (hab : a ≤ b) (l : Finset T) (hl : ∀ t ∈ s, a < t → t < b → t ∈ l) :
      g b - g a ≤ k * (len γ b - len γ a) := by
    induction l using Finset.induction_on_min generalizing a with
    | empty =>
      rcases hab.eq_or_lt with rfl | hab
      · simp
      rw [hs _ _ hab (fun t ht => or_iff_not_imp_left.mpr fun h₁ => le_of_not_gt fun h₂ =>
        Finset.notMem_empty _ (hl t ht (lt_of_not_ge h₁) h₂))]
      exact (real_inner_le_norm _ _).trans (mul_le_mul (hw a) (chord γ hab.le)
        (norm_nonneg _) ((norm_nonneg _).trans (hw a)))
    | insert x l hx ih =>
      by_cases hax : a < x ∧ x < b
      · have hix := ih x hax.2.le (fun t ht hxt htb => (Finset.mem_insert.mp
          (hl t ht (hax.1.trans hxt) htb)).resolve_left hxt.ne')
        have gax := hs a x hax.1 (fun t ht => or_iff_not_imp_left.mpr fun hat => by
          by_contra! htx
          exact (hx t ((Finset.mem_insert.mp (hl t ht (lt_of_not_ge hat)
            (htx.trans hax.2))).resolve_left htx.ne)).not_gt htx)
        have he := (real_inner_le_norm (w a) (γ.path x - γ.path a)).trans
          (mul_le_mul (hw a) (chord γ hax.1.le) (norm_nonneg _) ((norm_nonneg _).trans (hw a)))
        linarith
      exact ih a hab fun t ht hat htb => (Finset.mem_insert.mp (hl t ht hat htb)).resolve_left
        (by rintro rfl; exact hax ⟨hat, htb⟩)
  have hh := hsum 0 1 (by exact zero_le_one) s (fun _ ht _ _ => ht)
  have hi : Icc (0 : T) 1 = univ := eq_univ_of_forall fun t => ⟨t.2.1, t.2.2⟩
  simpa [len, hi, γ.length_eq_one, hg] using hh

private lemma Ray.next_sub_unit (A B : Ray) : ‖A.next B - B.u‖ ≤ 2 := by
  rw [show A.next B - B.u = (A.u - B.u) - A.share B • A.n by unfold next; abel]
  have h := (norm_sub_le A.u B.u).trans (by rw [A.hu, B.hu]; norm_num : ‖A.u‖ + ‖B.u‖ ≤ 2)
  have h' := norm_sub_sq_real (A.u - B.u) (A.share B • A.n)
  rw [real_inner_smul_right, real_inner_comm, inner_sub_right, norm_smul, A.hn, mul_one,
    Real.norm_eq_abs, sq_abs, share] at h'
  unfold share
  rcases le_total (⟪A.n, A.u⟫ - ⟪A.n, B.u⟫) 0 with e | e
  · rw [max_eq_right e, zero_smul, sub_zero]; exact h
  rw [max_eq_left e] at h' ⊢
  nlinarith [norm_nonneg (A.u - B.u), sq_nonneg (⟪A.n, A.u⟫ - ⟪A.n, B.u⟫)]

-- Consecutive supporting contacts and an outlying point, in either time direction.
private structure Run (γ : UnitArc) extends Ray where
  p : T
  b : T
  q : T
  f : T
  side : ∀ t, ⟪n, γ.path q⟫ ≤ ⟪n, γ.path t⟫
  same : ⟪n, γ.path p⟫ = ⟪n, γ.path q⟫
  far : 1 < a * ⟪n, γ.path b - γ.path p⟫ + ⟪u, γ.path f - γ.path b⟫

private lemma Run.sep {γ : UnitArc} (A : Run γ) :
    1 < 2 * (‖γ.path A.b - γ.path A.q‖ + ‖γ.path A.f - γ.path A.q‖) := by
  have hk := Ray.jump A.toRay A.toRay
  rw [show A.first A.toRay - A.next A.toRay = A.a • A.n - A.u by
    unfold Ray.first Ray.next; module] at hk
  have h := (real_inner_le_norm _ (γ.path A.b - γ.path A.q)).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have g := real_inner_le_norm A.u (γ.path A.f - γ.path A.q)
  rw [A.hu] at g
  have e := A.far
  simp only [inner_sub_left, real_inner_smul_left, inner_sub_right, A.same] at h e g
  linarith [norm_nonneg (γ.path A.f - γ.path A.q)]

private lemma Run.price {γ : UnitArc} (A : Run γ) (B : Ray) :
    1 < ⟪A.first B, γ.path A.b - γ.path A.p⟫ + ⟪A.next B, γ.path A.q - γ.path A.b⟫ +
      ⟪A.u, γ.path A.f - γ.path A.q⟫ := by
  have h := A.far
  simp only [Ray.first, Ray.next, inner_sub_left, real_inner_smul_left, inner_sub_right,
    A.same] at h ⊢
  linarith

private lemma leg_cases {p b q f t : T} (h : p ≤ b) (k : b ≤ q) (l : q ≤ f) (x y z : ℂ) :
    let w := leg p b x t + leg b q y t + leg q f z t
    (w = 0 ∧ (t < p ∨ f ≤ t)) ∨ (w = x ∧ t < b) ∨ (w = y ∧ b ≤ t ∧ t < q) ∨
      (w = z ∧ q ≤ t) := by
  rcases le_or_gt f t with ht | ht
  · left
    exact ⟨by simp [leg, ht, l.trans ht, k.trans (l.trans ht)], Or.inr ht⟩
  dsimp only [leg]
  split_ifs <;> simp only [zero_add, add_zero] <;> grind

private lemma leg_rev_cases {g d e h t : T} (h₁ : g ≤ d) (h₂ : d ≤ e) (h₃ : e ≤ h)
    (x y z : ℂ) :
    let w := leg e h x t + leg d e y t + leg g d z t
    (w = 0 ∧ (t < g ∨ h ≤ t)) ∨ (w = x ∧ e ≤ t) ∨ (w = y ∧ d ≤ t ∧ t < e) ∨
      (w = z ∧ t < d) := by
  rw [show leg e h x t + leg d e y t + leg g d z t =
    leg g d z t + leg d e y t + leg e h x t by abel]
  have hh := leg_cases (t := t) h₁ h₂ h₃ z y x
  grind

private lemma pair_bound (A B : Ray) {p b q f g d e h t : T} (hpb : p ≤ b) (hbq : b ≤ q)
    (hqf : q ≤ f) (hgd : g ≤ d) (hde : d ≤ e) (heh : e ≤ h) (hbe : b ≤ e)
    (good : d ≤ t → t < q → ‖A.first B - B.next A‖ ≤ 2 ∧ ‖B.first A - A.next B‖ ≤ 2) :
    ‖leg p b (A.first B) t + leg b q (A.next B) t + leg q f A.u t +
     -(leg e h (B.first A) t + leg d e (B.next A) t + leg g d B.u t)‖ ≤ 2 := by
  rw [← sub_eq_add_neg]
  have h₁ := A.first_bounds B
  have h₂ := B.first_bounds A
  rcases leg_cases (t := t) hpb hbq hqf (A.first B) (A.next B) A.u with
    ⟨ha, _⟩|⟨ha, ha'⟩|⟨ha, ha', ha''⟩|⟨ha, _⟩ <;>
    rcases leg_rev_cases (t := t) hgd hde heh (B.first A) (B.next A) B.u with
      ⟨hb, _⟩|⟨hb, hb'⟩|⟨hb, hb', hb''⟩|⟨hb, _⟩ <;> rw [ha, hb]
  · simp
  · simpa using h₂.1
  · simpa using B.next_bound A
  · simp [B.hu]
  · simpa using h₁.1
  · exact ((ha'.trans_le hbe).not_ge hb').elim
  · exact (good hb' (ha'.trans_le hbq)).1
  · exact h₁.2
  · simpa using A.next_bound B
  · rw [norm_sub_rev]; exact (good (hde.trans hb') ha'').2
  · exact A.next_sub_next B
  · exact A.next_sub_unit B
  · simp [A.hu]
  · rw [norm_sub_rev]; exact h₂.2
  · rw [norm_sub_rev]; exact B.next_sub_unit A
  · exact (norm_sub_le _ _).trans (by rw [A.hu, B.hu]; norm_num)

private lemma pair_cross (A B : Ray) {p b q f g d e h t : T} (hpb : p ≤ b) (hbq : b ≤ q)
    (hqf : q ≤ f) (hgd : g ≤ d) (hde : d ≤ e) (heh : e ≤ h) (hbe : b ≤ e)
    (hdt : d ≤ t) (htq : t < q) :
    ‖leg p b (A.first B) t + leg b q (A.next B) t + leg q f A.u t +
     -(leg e h (B.first A) t + leg d e (B.next A) t + leg g d B.u t) +
     (B.next A - A.next B)‖ ≤ 2 := by
  rcases leg_cases (t := t) hpb hbq hqf (A.first B) (A.next B) A.u with
    ⟨ha, ha'⟩|⟨ha, ha'⟩|⟨ha, ha', _⟩|⟨ha, ha'⟩ <;>
    rcases leg_rev_cases (t := t) hgd hde heh (B.first A) (B.next A) B.u with
      ⟨hb, hb'⟩|⟨hb, hb'⟩|⟨hb, _, hb'⟩|⟨hb, hb'⟩ <;> rw [ha, hb] <;>
    try (exfalso; grind)
  · rw [show (0 : ℂ) + -B.next A + (B.next A - A.next B) = -A.next B by abel, norm_neg]
    exact A.next_bound B
  · rw [show A.first B + -B.next A + (B.next A - A.next B) = A.first B - A.next B by abel]
    exact A.jump B
  · rw [show A.next B + -(0 : ℂ) + (B.next A - A.next B) = B.next A by abel]
    exact B.next_bound A
  · rw [show A.next B + -B.first A + (B.next A - A.next B) = -(B.first A - B.next A) by abel,
      norm_neg]; exact B.jump A
  · rw [show A.next B + -B.next A + (B.next A - A.next B) = 0 by abel]; simp

private lemma no_pair {γ : UnitArc} (A B : Run γ) (hpb : A.p ≤ A.b) (hbq : A.b ≤ A.q)
    (hqf : A.q ≤ A.f) (hgd : B.f ≤ B.q) (hde : B.q ≤ B.b) (heh : B.b ≤ B.p)
    (huv : ⟪A.u, B.u⟫ < -1 / 2) : False := by
  have hbe : A.b ≤ B.b := by
    by_contra! h
    have h₁ := A.sep
    have h₂ := B.sep
    rw [norm_sub_rev (γ.path A.b)] at h₁
    rw [norm_sub_rev (γ.path B.f)] at h₂
    have htotal : len γ A.f - len γ B.f ≤ 1 := by
      have hlen : len γ A.f ≤ 1 := by
        have he := eVariationOn.mono γ.path (subset_univ (Icc 0 A.f))
        rw [γ.length_eq_one] at he
        simpa [len] using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) he
      exact (sub_le_self _ ENNReal.toReal_nonneg).trans hlen
    linarith [chord γ hbq, chord γ hqf, chord γ hgd, chord γ hde, chord γ h.le,
      norm_nonneg (γ.path A.b - γ.path B.b)]
  have ha := ((bill_leg γ.path hpb (A.first B.toRay)).add
    (bill_leg γ.path hbq (A.next B.toRay))).add (bill_leg γ.path hqf A.u)
  have hb := ((bill_leg γ.path heh (B.first A.toRay)).add
    (bill_leg γ.path hde (B.next A.toRay))).add (bill_leg γ.path hgd B.u)
  have hl := A.price B.toRay
  have hr := B.price A.toRay
  rw [← neg_sub (γ.path B.p), ← neg_sub (γ.path B.b) (γ.path B.q),
    ← neg_sub (γ.path B.q) (γ.path B.f), inner_neg_right, inner_neg_right, inner_neg_right] at hr
  let w := A.next B.toRay - B.next A.toRay
  let z := γ.path A.q - γ.path B.q
  by_cases h : B.q ≤ A.q ∧ ⟪w, z⟫ ≤ 0
  · have hc := ((ha.add hb.neg).add (bill_leg γ.path h.1 (B.next A.toRay - A.next B.toRay))).le
      (k := 2) (fun t => by
        by_cases ht : B.q ≤ t ∧ t < A.q
        · rw [show leg B.q A.q (B.next A.toRay - A.next B.toRay) t =
            B.next A.toRay - A.next B.toRay by simp [leg, ht.1, ht.2.not_ge]]
          exact pair_cross _ _ hpb hbq hqf hgd hde heh hbe ht.1 ht.2
        rw [show leg B.q A.q (B.next A.toRay - A.next B.toRay) t = 0 by
          unfold leg; split_ifs <;> grind, add_zero]
        exact pair_bound _ _ hpb hbq hqf hgd hde heh hbe (fun hx hy => (ht ⟨hx, hy⟩).elim))
    have hz : 0 ≤ ⟪B.next A.toRay - A.next B.toRay, z⟫ := by
      rw [← neg_sub, inner_neg_left]; exact neg_nonneg.mpr h.2
    unfold z at hz
    linarith only [hl, hr, hz, hc]
  have hc := (ha.add hb.neg).le (k := 2) (fun t => by
    apply pair_bound _ _ hpb hbq hqf hgd hde heh hbe
    intro hd hq
    have hp := lt_of_not_ge fun h' => h ⟨hd.trans hq.le, h'⟩
    have hd' : ⟪A.n, z⟫ ≤ 0 := by rw [inner_sub_right]; exact sub_nonpos.mpr (A.side _)
    have he' : 0 ≤ ⟪B.n, z⟫ := by rw [inner_sub_right]; exact sub_nonneg.mpr (B.side _)
    have hn : 0 < ⟪B.next A.toRay - A.next B.toRay, -z⟫ := by
      rw [← neg_sub, inner_neg_left, inner_neg_right, neg_neg]
      exact hp
    refine ⟨A.toRay.mixed B.toRay z hd' he' huv hp, B.toRay.mixed A.toRay (-z) ?_ ?_ ?_ hn⟩
    · rw [inner_neg_right]; exact neg_nonpos.mpr he'
    · rw [inner_neg_right]; exact neg_nonneg.mpr hd'
    · rw [real_inner_comm]; exact huv)
  linarith only [hl, hr, hc]

private lemma sqrt_three : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt_bounds : 3 / 2 ≤ (√3 : ℝ) ∧ (√3 : ℝ) ≤ 2 := by
  constructor <;> nlinarith [sqrt_three, Real.sqrt_nonneg 3]

-- Inward unit normals to the two sides of a thirty-degree angle.
private structure Angle (n m : ℂ) : Prop where
  hn : ‖n‖ = 1
  hm : ‖m‖ = 1
  cos : ⟪n, m⟫ = -√3 / 2

private lemma Angle.flip {n m : ℂ} (h : Angle n m) : Angle m n :=
  ⟨h.hm, h.hn, (real_inner_comm _ _).trans h.cos⟩

private lemma Angle.opposite {n m : ℂ} (h : Angle n m) : Angle n (-√3 • n - m) := by
  have h₁ := h.cos
  constructor
  · exact h.hn
  · have he : ⟪-√3 • n - m, -√3 • n - m⟫ = 1 := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq n, real_inner_self_eq_norm_sq m, h.hn, h.hm, h.cos,
        real_inner_comm n m]
      ring
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith [norm_nonneg (-√3 • n - m)]
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.hn, h.cos]
    ring

private lemma Angle.unit_bound {n m : ℂ} (h : Angle n m) {u : ℂ} (hu : ‖u‖ = 1)
    (hp : 0 ≤ ⟪n, u⟫) (hq : 0 ≤ ⟪m, u⟫) :
    ⟪n, u⟫ ≤ 1 / 2 ∧ 1 / 2 ≤ ⟪n, u⟫ + ⟪m, u⟫ ∧
      ⟪n, u⟫ ^ 2 + ⟪m, u⟫ ^ 2 + √3 * ⟪n, u⟫ * ⟪m, u⟫ = 1 / 4 := by
  have he := gram n m u h.hn h.hm hu
  rw [h.cos] at he
  have hh : ⟪n, u⟫ ^ 2 + ⟪m, u⟫ ^ 2 + √3 * ⟪n, u⟫ * ⟪m, u⟫ = 1 / 4 := by
    linarith only [he, sqrt_three]
  refine ⟨?_, ?_, hh⟩
  · nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 3) hp) hq, sq_nonneg ⟪m, u⟫]
  · nlinarith [mul_nonneg (sub_nonneg.mpr sqrt_bounds.2) (mul_nonneg hp hq)]

private def Touch (γ : UnitArc) (n : ℂ) (t : T) := ∀ s, ⟪n, γ.path t⟫ ≤ ⟪n, γ.path s⟫

private lemma touch (γ : UnitArc) (n : ℂ) : ∃ t, Touch γ n t := by
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_const.inner γ.path.continuous : Continuous fun s => ⟪n, γ.path s⟫).continuousOn
  exact ⟨t, fun s => ht (mem_univ s)⟩

private structure Outside (γ : UnitArc) (n m : ℂ) (p b : T) where
  f : T
  o : ℂ
  on₁ : ⟪n, γ.path p⟫ = ⟪n, o⟫
  on₂ : ⟪m, γ.path b⟫ = ⟪m, o⟫
  r : ℝ
  u : ℂ
  far : 1 < r
  hu : ‖u‖ = 1
  hp : 0 ≤ ⟪n, u⟫
  hq : 0 ≤ ⟪m, u⟫
  at_f : γ.path f - o = r • u

private def Miss (γ : UnitArc) := ∀ {n m : ℂ} {p b : T}, Angle n m → Touch γ n p →
  Touch γ m b → Nonempty (Outside γ n m p b)

private lemma Outside.proj {γ : UnitArc} {n m : ℂ} {p b : T} (h : Angle n m)
    (w : Outside γ n m p b) :
    1 / 2 < ⟪n + m, γ.path w.f⟫ + ⟪-m, γ.path b⟫ + ⟪-n, γ.path p⟫ := by
  have e := congrArg (fun z => ⟪n + m, z⟫) w.at_f
  simp only [inner_sub_right, real_inner_smul_right, inner_add_left] at e
  rw [inner_add_left, inner_neg_left, inner_neg_left, w.on₁, w.on₂]
  nlinarith [(h.unit_bound w.hu w.hp w.hq).2.1, w.far]

-- A second angle sharing the repeated side rules out an outlier between its contacts.
private lemma half_bound {v : ℂ} (h : ⟪v, v⟫ ≤ 1) : ‖v‖ ≤ 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith

private lemma Angle.short {n m : ℂ} (a : Angle n m) (t d g : T) :
    ‖leg 0 g (n + m) t + leg 0 d (-m) t‖ ≤ 1 := by
  have h : ‖n + m‖ ≤ 1 := by
    apply half_bound
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, a.hn, a.hm, a.cos]
    linarith [sqrt_bounds.1]
  simp only [leg, show 0 ≤ t from t.2.1, ite_true]
  split_ifs <;> simp [a.hn, a.hm, h]

set_option maxHeartbeats 800000 in
-- The four free contact times give sixteen inner-product calculations.
private lemma Angle.middle {n m : ℂ} (a : Angle n m) (t b f d g : T) :
    let k := -√3 • n - m
    ‖leg 0 f (n + m) t + leg 0 b (-m) t + (leg 0 g (n + k) t + leg 0 d (-k) t) + -n‖ ≤ 1 := by
  dsimp only [leg]
  simp only [show 0 ≤ t from t.2.1, ite_true]
  split_ifs <;> apply half_bound <;>
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_neg_left, inner_neg_right, inner_zero_left, inner_zero_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq n, real_inner_self_eq_norm_sq m,
      a.hn, a.hm, real_inner_comm n m, a.cos] <;>
    linarith only [sqrt_three, sqrt_bounds.1, sqrt_bounds.2]

private lemma no_inside {γ : UnitArc} (miss : Miss γ) {n m : ℂ} {p b q : T} (a : Angle n m)
    (hn : Touch γ n q) (w : Outside γ n m p b) (hpb : p ≤ b) (hbq : b ≤ q)
    (hpf : p ≤ w.f) (hfq : w.f ≤ q) : False := by
  let k := -√3 • n - m
  obtain ⟨d, hd⟩ := touch γ k
  obtain ⟨v⟩ := miss a.opposite hn hd
  have bill (t : T) (u : ℂ) := bill_leg γ.path (show 0 ≤ t from t.2.1) u
  have H := ((((bill w.f (n + m)).add (bill b (-m))).add
    ((bill v.f (n + k)).add (bill d (-k)))).add (bill p (-n))).add (bill q (-n))
  have h := H.le (k := 1) (fun t => by
    rcases lt_or_ge t p with ht | ht
    · have he : leg 0 w.f (n + m) t + leg 0 b (-m) t = n := by
        simp [leg, show 0 ≤ t from t.2.1, (ht.trans_le hpf).not_ge, (ht.trans_le hpb).not_ge]
      rw [he, show leg 0 p (-n) t = -n by simp [leg, show 0 ≤ t from t.2.1, ht.not_ge],
        show leg 0 q (-n) t = -n by simp [leg, show 0 ≤ t from t.2.1,
          (ht.trans_le (hpb.trans hbq)).not_ge]]
      let z := leg 0 v.f (n + k) t + leg 0 d (-k) t
      rw [show n + z + -n + -n = z - n by abel]
      apply half_bound
      simp only [z, leg, show 0 ≤ t from t.2.1, ite_true]
      have ha : Angle n k := a.opposite
      split_ifs <;> simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_neg_left, inner_neg_right, inner_zero_left, inner_zero_right,
        real_inner_self_eq_norm_sq n, real_inner_self_eq_norm_sq k, ha.hn, ha.hm,
        real_inner_comm n k, ha.cos] <;> linarith [sqrt_bounds.1]
    rcases lt_or_ge t q with htq | htq
    · rw [show leg 0 p (-n) t = 0 by simp [leg, ht],
        show leg 0 q (-n) t = -n by simp [leg, show 0 ≤ t from t.2.1, htq.not_ge]]
      rw [add_zero]
      exact a.middle t b w.f d v.f
    simpa only [leg, show 0 ≤ t from t.2.1, ht, htq, hbq.trans htq, hfq.trans htq,
      ite_true, zero_add, add_zero] using a.opposite.short t d v.f)
  have h₁ := w.proj a
  have h₂ := v.proj a.opposite
  simp only [inner_sub_right, inner_add_left, inner_neg_left] at h h₁ h₂
  linarith only [h, h₁, h₂]

-- The three possible orders of two contacts and a test point lead to three
-- different unit vectors that can be subtracted from every chord at once.
private def coeff (n m u : ℂ) := 4 * ⟪n, u⟫ + 2 * √3 * ⟪m, u⟫
private def turn (n m u : ℂ) := (2 * ⟪n, u⟫) • n - (2 * ⟪m, u⟫) • m
private def aim (n m u : ℂ) := coeff n m u • n - turn n m u

private lemma Angle.span {n m : ℂ} (a : Angle n m) (x : ℂ) :
    coeff n m x • n + coeff m n x • m = x := by
  let y := coeff n m x • n + coeff m n x • m - x
  have he (i j : ℂ) (h : Angle i j) : ⟪i, coeff i j x • i + coeff j i x • j - x⟫ = 0 := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, h.hn, h.cos]
    unfold coeff
    linear_combination -⟪i, x⟫ * sqrt_three
  have hn : ⟪n, y⟫ = 0 := he n m a
  have hm : ⟪m, y⟫ = 0 := by unfold y; rw [add_comm]; exact he m n a.flip
  apply sub_eq_zero.mp
  change y = 0
  by_contra hy
  let u := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hg := gram n m u a.hn a.hm hu
  simp only [u, real_inner_smul_right, hn, hm, a.cos] at hg
  linarith only [hg, sqrt_three]

private lemma Angle.split {n m : ℂ} (a : Angle n m) (u : ℂ) :
    aim n m u + aim m n u = u := by
  calc
    _ = coeff n m u • n + coeff m n u • m := by unfold aim turn; abel
    _ = _ := a.span u

private lemma Angle.units {n m u : ℂ} (a : Angle n m) (hu : ‖u‖ = 1)
    (hp : 0 ≤ ⟪n, u⟫) (hq : 0 ≤ ⟪m, u⟫) :
    ‖turn n m u‖ = 1 ∧ ‖aim n m u‖ = 1 ∧
      0 < ⟪turn n m u, n - m⟫ ∧ 0 < ⟪aim n m u, n - m⟫ := by
  obtain ⟨_, h, hg⟩ := a.unit_bound hu hp hq
  have h₁ : ⟪n, turn n m u⟫ = coeff n m u / 2 := by
    rw [turn, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, a.hn, a.cos, coeff]; ring
  have h₂ : ⟪m, turn n m u⟫ = -(coeff m n u / 2) := by
    rw [turn, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, a.hm, a.flip.cos, coeff]; ring
  have ht : ‖turn n m u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [turn]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h₁, h₂, coeff, coeff]
    linarith only [hg]
  have hs : ‖aim n m u‖ ^ 2 = 1 := by
    rw [aim, norm_sub_sq_real, real_inner_smul_left, norm_smul, a.hn, mul_one,
      Real.norm_eq_abs, sq_abs, ht, h₁]; ring
  refine ⟨by nlinarith [norm_nonneg (turn n m u)], by nlinarith [norm_nonneg (aim n m u)], ?_, ?_⟩
  · rw [real_inner_comm, inner_sub_left, h₁, h₂, coeff, coeff]
    nlinarith [Real.sqrt_nonneg 3]
  · rw [aim, real_inner_comm, inner_sub_right, inner_sub_left, inner_sub_left, h₁, h₂,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, a.hn,
      a.flip.cos, coeff, coeff]
    linarith only [h, hp, hq, mul_nonneg (Real.sqrt_nonneg 3) hp,
      mul_nonneg (Real.sqrt_nonneg 3) hq, congrArg (· * ⟪m, u⟫) sqrt_three]

private lemma Angle.ray_eq {n m u : ℂ} (a : Angle n m) (hu : ‖u‖ = 1)
    (hp : 0 ≤ ⟪n, u⟫) (hq : 0 ≤ ⟪m, u⟫) :
    3 / 2 ≤ coeff n m u - ⟪n, u⟫ ∧ (coeff n m u - ⟪n, u⟫) ^ 2 = 3 - 3 * ⟪n, u⟫ ^ 2 := by
  obtain ⟨_, h, hg⟩ := a.unit_bound hu hp hq
  unfold coeff
  constructor
  · nlinarith [sqrt_bounds.1]
  linear_combination 12 * hg + 4 * ⟪m, u⟫ ^ 2 * sqrt_three

private lemma Outside.score {γ : UnitArc} {n m : ℂ} {p b : T} (h : Angle n m)
    (w : Outside γ n m p b) :
    1 < coeff n m w.u * ⟪n, γ.path b - γ.path p⟫ + ⟪w.u, γ.path w.f - γ.path b⟫ := by
  have he : ⟪w.u, γ.path w.f - w.o⟫ = w.r := by
    rw [w.at_f, real_inner_smul_right, real_inner_self_eq_norm_sq, w.hu]; ring
  have hj := congrArg (fun z => ⟪z, γ.path b - w.o⟫) (h.span w.u)
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, w.on₂] at hj
  rw [inner_sub_right] at he
  rw [inner_sub_right, inner_sub_right, w.on₁]
  linarith only [he, hj, w.far]

private lemma aim_pos {γ : UnitArc} {x y z : T} (hxy : x ≤ y) (hyz : y ≤ z)
    {v w j D : ℂ} {s : ℝ} (hs : 0 ≤ s) (hd : γ.path 1 - γ.path 0 = s • D)
    (hj : ‖j‖ = 1) (hv : ‖v - j‖ = 1) (hw : ‖w - j‖ = 1)
    (h : 1 < ⟪v, γ.path y - γ.path x⟫ + ⟪w, γ.path z - γ.path y⟫) : 0 < ⟪j, D⟫ := by
  have H := ((bill_leg γ.path hxy v).add (bill_leg γ.path hyz w)).add
    (bill_leg γ.path (show (0 : T) ≤ 1 from zero_le_one) j).neg
  have hl := H.le (k := 1) (fun t => by
    rcases le_or_gt 1 t with ht | ht
    · simp [leg, ht, hyz.trans ((show z ≤ 1 from z.2.2).trans ht),
        (show z ≤ 1 from z.2.2).trans ht]
    have h0 : 0 ≤ t := t.2.1
    rw [show leg 0 1 j t = j by simp [leg, h0, ht.not_ge], ← sub_eq_add_neg]
    unfold leg
    split_ifs <;> simp [hj, hv, hw])
  rw [hd, real_inner_smul_right] at hl
  by_contra! he
  linarith [mul_nonpos_of_nonneg_of_nonpos hs he]

private lemma Outside.order {γ : UnitArc} {n m D : ℂ} {p b : T} {s : ℝ}
    (hs : 0 ≤ s) (hd : γ.path 1 - γ.path 0 = s • D) (a : Angle n m)
    (w : Outside γ n m p b) (h : p ≤ b) :
    (b ≤ w.f → 0 < ⟪aim n m w.u, D⟫) ∧ (w.f ≤ p → ⟪aim m n w.u, D⟫ < 0) ∧
    (p ≤ w.f → w.f ≤ b → 0 < ⟪turn n m w.u, D⟫) := by
  obtain ⟨ht, hl, _⟩ := a.units w.hu w.hp w.hq
  have hk := (a.flip.units w.hu w.hq w.hp).2.1
  have hsum := a.split w.u
  have h₁ : coeff n m w.u • n - aim n m w.u = turn n m w.u := by rw [aim]; abel
  have h₂ : coeff n m w.u • n - w.u = turn n m w.u - aim m n w.u := by
    nth_rw 2 [← hsum]
    unfold aim
    abel
  have score := w.score a
  refine ⟨fun hb => aim_pos h hb hs hd hl (v := coeff n m w.u • n) (w := w.u)
    (by rw [h₁, ht]) (by rwa [show w.u - aim n m w.u = aim m n w.u from sub_eq_iff_eq_add'.mpr
      hsum.symm]) (by rw [real_inner_smul_left]; exact score), ?_, ?_⟩
  · intro hf
    have hh := aim_pos hf h hs hd (v := -w.u) (w := coeff n m w.u • n - w.u)
      (j := -aim m n w.u) (by rw [norm_neg, hk])
      (by rw [neg_sub_neg, norm_sub_rev, show w.u - aim m n w.u = aim n m w.u from
        sub_eq_iff_eq_add.mpr hsum.symm, hl]) (by rw [h₂, sub_neg_eq_add, sub_add_cancel, ht])
    apply neg_pos.mp
    rw [← inner_neg_left]
    apply hh
    rw [inner_neg_left, inner_sub_left, real_inner_smul_left]
    simp only [inner_sub_right] at score ⊢
    linarith only [score]
  · intro hf hb
    apply aim_pos hf hb hs hd ht (v := coeff n m w.u • n) (w := coeff n m w.u • n - w.u)
    · rw [← aim, hl]
    · rw [h₂, sub_right_comm, sub_self, zero_sub, norm_neg, hk]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    simp only [inner_sub_right] at score ⊢
    linarith only [score]

private lemma Angle.aligned {n m u D : ℂ} (a : Angle n m) (hu : ‖u‖ = 1)
    (hp : 0 ≤ ⟪n, u⟫) (hq : 0 ≤ ⟪m, u⟫) (hd : ‖D‖ = 1)
    (hl : 0 < ⟪aim n m u, D⟫) (hk : 0 < ⟪aim m n u, D⟫) :
    √3 / 2 < ⟪u, D⟫ ∧ 0 < ⟪n + m, D⟫ := by
  have h₁ := (a.units hu hp hq).2.1
  have h₂ := (a.flip.units hu hq hp).2.1
  have he := norm_add_sq_real (aim n m u) (aim m n u)
  rw [a.split, hu, h₁, h₂] at he
  have hg := gram _ _ _ h₁ h₂ hd
  rw [show ⟪aim n m u, aim m n u⟫ = -1 / 2 by linarith] at hg
  have hc := congrArg (fun z => ⟪z, D⟫) (a.split u)
  rw [inner_add_left] at hc
  have h : √3 / 2 < ⟪u, D⟫ := by
    rw [← hc]
    nlinarith [sqrt_three, sqrt_bounds.1, mul_pos hl hk]
  have hdist : ‖D - u‖ ^ 2 < 1 / 2 := by
    rw [norm_sub_sq_real, hd, hu, real_inner_comm u D]
    linarith [sqrt_bounds.1]
  have hn : ‖n + m‖ ^ 2 ≤ 1 / 2 := by
    rw [norm_add_sq_real, a.hn, a.hm, a.cos]
    linarith [sqrt_bounds.1]
  have hj := real_inner_le_norm (n + m) (u - D)
  rw [inner_sub_right, inner_add_left, norm_sub_rev] at hj
  exact ⟨h, by nlinarith [(a.unit_bound hu hp hq).2.1, sq_nonneg (‖D - u‖ - ‖n + m‖)]⟩

private def Forward (γ : UnitArc) (D : ℂ) := ∃ A : Run γ, A.p ≤ A.b ∧ A.b ≤ A.q ∧
  A.q ≤ A.f ∧ √3 / 2 < ⟪A.u, D⟫

private def Backward (γ : UnitArc) (D : ℂ) := ∃ A : Run γ, A.f ≤ A.q ∧ A.q ≤ A.b ∧
  A.b ≤ A.p ∧ ⟪A.u, D⟫ < -(√3 / 2)

private lemma triple {γ : UnitArc} {D n m : ℂ} {s : ℝ} (hD : ‖D‖ = 1) (hs : 0 ≤ s)
    (hd : γ.path 1 - γ.path 0 = s • D) (miss : Miss γ) (a : Angle n m)
    {p b q : T} (hp : Touch γ n p) (hb : Touch γ m b) (hq : Touch γ n q)
    (hpb : p ≤ b) (hbq : b ≤ q) :
    (0 < ⟪n + m, D⟫ ∧ Forward γ D) ∨ (⟪n + m, D⟫ < 0 ∧ Backward γ D) := by
  obtain ⟨w⟩ := miss a hp hb
  have he := le_antisymm (hp q) (hq p)
  let w' : Outside γ m n b q :=
    ⟨w.f, w.o, w.on₂, he.symm.trans w.on₁, w.r, w.u, w.far, w.hu, w.hq, w.hp, w.at_f⟩
  have h₁ := w.order hs hd a hpb
  have h₂ := w'.order hs hd a.flip hbq
  have ha := a.ray_eq w.hu w.hp w.hq
  let y : Ray := ⟨n, w.u, coeff n m w.u, a.hn, w.hu, w.hp,
    (a.unit_bound w.hu w.hp w.hq).1, ha.1, ha.2⟩
  rcases le_total q w.f with hf | hf
  · have h := a.aligned w.hu w.hp w.hq hD (h₁.1 (hbq.trans hf)) (h₂.1 hf)
    let A : Run γ := ⟨y, p, b, q, w.f, hq, he, w.score a⟩
    exact .inl ⟨h.2, A, hpb, hbq, hf, h.1⟩
  · have hf' : w.f ≤ p := le_of_not_gt fun h => no_inside miss a hq w hpb hbq h.le hf
    have hh : ⟪aim n m w.u, D⟫ < 0 := h₂.2.1 (hf'.trans hpb)
    have h := a.aligned w.hu w.hp w.hq (D := -D) (by rw [norm_neg, hD])
      (by rw [inner_neg_right]; exact neg_pos.mpr hh)
      (by rw [inner_neg_right]; exact neg_pos.mpr (h₁.2.1 hf'))
    simp only [inner_neg_right] at h
    have hw : 1 < coeff n m w.u * ⟪n, γ.path b - γ.path q⟫ + ⟪w.u, γ.path w.f - γ.path b⟫ := by
      rw [inner_sub_right, ← he, ← inner_sub_right]; exact w.score a
    let A : Run γ := ⟨y, q, b, p, w.f, hp, he.symm, hw⟩
    exact .inr ⟨neg_pos.mp h.2, A, hf', hpb, hbq, by change ⟪w.u, D⟫ < _; linarith [h.1]⟩

private lemma incompatible {γ : UnitArc} {D : ℂ} (hd : ‖D‖ = 1)
    (ha : Forward γ D) (hb : Backward γ D) : False := by
  obtain ⟨A, hp, hq, hf, hu⟩ := ha
  obtain ⟨B, hg, he, hh, hv⟩ := hb
  apply no_pair A B hp hq hf hg he hh
  have h := real_inner_le_norm (A.u - B.u) D
  rw [inner_sub_left, hd, mul_one] at h
  have h₁ : √3 < ‖A.u - B.u‖ := by linarith
  have h₂ := pow_lt_pow_left₀ h₁ (Real.sqrt_nonneg 3) (by decide : 2 ≠ 0)
  rw [norm_sub_sq_real, A.hu, B.hu, sqrt_three] at h₂
  linarith

private def Ordered (γ : UnitArc) (n m : ℂ) :=
  ∃ p b : T, Touch γ n p ∧ Touch γ m b ∧ p ≤ b

private lemma ordered_or (γ : UnitArc) (n m : ℂ) : Ordered γ n m ∨ Ordered γ m n := by
  obtain ⟨p, hp⟩ := touch γ n
  obtain ⟨b, hb⟩ := touch γ m
  exact (le_total p b).imp (fun h => ⟨p, b, hp, hb, h⟩) (fun h => ⟨b, p, hb, hp, h⟩)

private lemma not_ordered {γ : UnitArc} (miss : Miss γ) {n m D : ℂ} {s t : ℝ}
    (hs : 0 ≤ s) (hd : γ.path 1 - γ.path 0 = s • D) (ht : 0 ≤ t) (he : D = t • (m - n))
    (a : Angle n m) : ¬Ordered γ n m := by
  rintro ⟨p, b, hp, hb, hpb⟩
  obtain ⟨w⟩ := miss a hp hb
  have h := w.order hs hd a hpb
  obtain ⟨_, _, h₁, h₂⟩ := a.units w.hu w.hp w.hq
  have h₃ := (a.flip.units w.hu w.hq w.hp).2.2.2
  rw [he] at h
  simp only [real_inner_smul_right] at h
  rcases le_total b w.f with hf | hf
  · have h₄ := h.1 hf
    rw [← neg_sub n m, inner_neg_right] at h₄
    exact (mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr h₂.le)).not_gt h₄
  rcases le_total w.f p with hf' | hf'
  · exact (mul_nonneg ht h₃.le).not_gt (h.2.1 hf')
  have h₄ := h.2.2 hf' hf
  rw [← neg_sub n m, inner_neg_right] at h₄
  exact (mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr h₁.le)).not_gt h₄

-- Contact times need not be unique or depend continuously on the direction. Both
-- possible orders are closed conditions because the space of pairs of times is compact.
private lemma closed_order (γ : UnitArc) {n m : ℝ → ℂ} (hn : Continuous n) (hm : Continuous m) :
    IsClosed {t | Ordered γ (n t) (m t)} := by
  let V := ℝ × T × T
  have ht (f : V → ℂ) (g : V → T) (hf : Continuous f) (hg : Continuous g) :
      IsClosed {x | Touch γ (f x) (g x)} := by
    unfold Touch
    rw [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (hf.inner (γ.path.continuous.comp hg))
      (hf.inner continuous_const)
  let S : Set V := {x | Touch γ (n x.1) x.2.1} ∩
    ({x | Touch γ (m x.1) x.2.2} ∩ {x | x.2.1 ≤ x.2.2})
  have h : IsClosed S := (ht _ _ (hn.comp continuous_fst) continuous_snd.fst).inter
    ((ht _ _ (hm.comp continuous_fst) continuous_snd.snd).inter
      (isClosed_le continuous_snd.fst continuous_snd.snd))
  have he : {t | Ordered γ (n t) (m t)} = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨p, b, hp, hb, hpb⟩
      exact ⟨(t, p, b), ⟨hp, hb, hpb⟩, rfl⟩
    · rintro ⟨⟨s, p, b⟩, ⟨hp, hb, hpb⟩, rfl⟩
      exact ⟨p, b, hp, hb, hpb⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S h

private def perp (z : ℂ) := Complex.I * z

private lemma perp_norm (z : ℂ) : ‖perp z‖ = ‖z‖ := by simp [perp]

private lemma perp_dot (z : ℂ) : ⟪perp z, z⟫ = 0 := by
  simp [perp]; ring

private lemma perp_twice (z : ℂ) : perp (perp z) = -z := by
  rw [perp, perp, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

private def normals (x : ℂ) (s c : ℝ) := s • x + c • perp x

private lemma normal_pair {x : ℂ} (hx : ‖x‖ = 1) {s c : ℝ}
    (hs : s ^ 2 + c ^ 2 = 1) (hc : c ^ 2 - s ^ 2 = √3 / 2) :
    Angle (normals x s c) (normals x s (-c)) := by
  have hh (d : ℝ) (hd : d ^ 2 = c ^ 2) : ‖normals x s d‖ = 1 := by
    have h : ⟪normals x s d, normals x s d⟫ = 1 := by
      simp only [normals, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq (perp x),
        perp_norm, hx, real_inner_comm (perp x) x, perp_dot]
      linarith
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (normals x s d)]
  refine ⟨hh c rfl, hh (-c) (neg_sq _), ?_⟩
  simp only [normals, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq (perp x), perp_norm, hx,
    real_inner_comm (perp x) x, perp_dot]
  linarith

private lemma sweep {γ : UnitArc} {D : ℂ} {r : ℝ} (hD : ‖D‖ = 1) (hr : 0 ≤ r)
    (hd : γ.path 1 - γ.path 0 = r • D) (miss : Miss γ) (ε : ℝ) (hε : ε ^ 2 = 1) :
    (0 < ε ∧ Forward γ D) ∨ (ε < 0 ∧ Backward γ D) := by
  let s := Real.sin (Real.pi / 12)
  let c := Real.cos (Real.pi / 12)
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  have hcs : c ^ 2 - s ^ 2 = √3 / 2 := by
    rw [← Real.cos_two_mul', show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  let X (t : ℝ) := normals D (ε * √(1 - t ^ 2)) t
  let n (t : ℝ) := normals (X t) s c
  let m (t : ℝ) := normals (X t) s (-c)
  have hn : Continuous n := by unfold n X normals perp; fun_prop
  have hm : Continuous m := by unfold m X normals perp; fun_prop
  have ha (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : Angle (n t) (m t) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])
    have hx : ⟪X t, X t⟫ = 1 := by
      simp only [X, normals, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq D, real_inner_self_eq_norm_sq (perp D),
        perp_norm, hD, real_inner_comm (perp D) D, perp_dot]
      linear_combination (√(1 - t ^ 2)) ^ 2 * hε + hsq
    rw [real_inner_self_eq_norm_sq] at hx
    exact normal_pair (x := X t) (by nlinarith [norm_nonneg (X t)])
      (Real.sin_sq_add_cos_sq _) hcs
  have hL : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hR : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have he : D = (2 * c)⁻¹ • (n (-1) - m (-1)) := by
    have hx : X (-1) = -perp D := by simp [X, normals]
    unfold n m normals
    rw [hx, show perp (-perp D) = D by simp [perp, ← mul_assoc]]
    rw [show s • -perp D + c • D - (s • -perp D + -c • D) = (2 * c) • D by module,
      inv_smul_smul₀ (by positivity)]
  have hf : D = (2 * c)⁻¹ • (m 1 - n 1) := by
    have hx : X 1 = perp D := by simp [X, normals]
    unfold n m normals
    rw [hx, perp_twice]
    rw [show s • perp D + -c • -D - (s • perp D + c • -D) = (2 * c) • D by module,
      inv_smul_smul₀ (by positivity)]
  have hl := (ordered_or γ (n (-1)) (m (-1))).resolve_right
    (not_ordered miss hr hd (by positivity) he (ha _ hL).flip)
  have hj := (ordered_or γ (n 1) (m 1)).resolve_left
    (not_ordered miss hr hd (by positivity) hf (ha _ hR))
  obtain ⟨t, ht, ⟨p, b, hp, hb, hpb⟩, ⟨d, q, hd', hq, hdq⟩⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1)) _ _
      (closed_order γ hn hm) (closed_order γ hm hn) (fun t _ => ordered_or γ (n t) (m t))
      ⟨-1, hL, hl⟩ ⟨1, hR, hj⟩
  have htr : (0 < ⟪n t + m t, D⟫ ∧ Forward γ D) ∨
      (⟪n t + m t, D⟫ < 0 ∧ Backward γ D) := by
    rcases le_total b q with h | h
    · exact triple hD hr hd miss (ha _ ht) hp hb hq hpb h
    rw [add_comm]
    exact triple hD hr hd miss (ha _ ht).flip hd' hq hb hdq h
  have hx : ⟪n t + m t, D⟫ = ε * (2 * s * √(1 - t ^ 2)) := by
    rw [show n t + m t = (2 * s) • X t by unfold n m normals; module]
    simp only [X, normals, real_inner_smul_left, inner_add_left, perp_dot,
      real_inner_self_eq_norm_sq, hD]
    ring
  rw [hx] at htr
  have hz : 0 ≤ 2 * s * √(1 - t ^ 2) := by positivity
  exact htr.imp (fun h => ⟨pos_of_mul_pos_left h.1 hz, h.2⟩)
    (fun h => ⟨neg_of_mul_neg_left h.1 hz, h.2⟩)

private lemma not_miss (γ : UnitArc) : ¬Miss γ := by
  intro h
  let z := γ.path 1 - γ.path 0
  let D := Complex.exp ((z.arg : ℂ) * Complex.I)
  have hu : ‖D‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : γ.path 1 - γ.path 0 = ‖z‖ • D := (Complex.norm_mul_exp_arg_mul_I z).symm
  have h₁ := sweep hu (norm_nonneg z) he h 1 (by norm_num)
  have h₂ := sweep hu (norm_nonneg z) he h (-1) (by norm_num)
  exact incompatible hu (h₁.resolve_right (by norm_num)).2 (h₂.resolve_left (by norm_num)).2

-- Intersect the two supporting lines, then rotate their internal bisector onto the
-- positive real axis. The projection onto the sum of the normals is at least half
-- the radial distance, exactly the inequality for this cone.
private lemma Angle.apex {n m : ℂ} (a : Angle n m) (x y : ℝ) :
    ∃ o : ℂ, ⟪n, o⟫ = x ∧ ⟪m, o⟫ = y := by
  refine ⟨(4 * x + 2 * √3 * y) • n + (4 * y + 2 * √3 * x) • m, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, a.hn, a.cos]
    linear_combination -x * sqrt_three
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, a.hm, a.flip.cos]
    linear_combination -y * sqrt_three

private lemma normalize (z : ℂ) (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private lemma Angle.project {n m z : ℂ} (a : Angle n m) (hn : 0 ≤ ⟪n, z⟫)
    (hm : 0 ≤ ⟪m, z⟫) : ‖z‖ ≤ 2 * ⟪n + m, z⟫ := by
  by_cases hz : z = 0
  · simp [hz]
  have hh := (a.unit_bound (normalize z hz)
    (by rw [real_inner_smul_right]; exact mul_nonneg (by positivity) hn)
    (by rw [real_inner_smul_right]; exact mul_nonneg (by positivity) hm)).2.1
  rw [real_inner_smul_right, real_inner_smul_right, ← mul_add, inv_mul_eq_div] at hh
  rw [inner_add_left]
  linarith [(le_div_iff₀ (norm_pos_iff.mpr hz)).mp hh]

private lemma mem_of_axis {z : ℂ} (h : ‖z‖ ≤ 1)
    (hc : Real.cos (Real.pi / 12) * ‖z‖ ≤ z.re) : z ∈ wetzelSector := by
  let c := Real.cos (Real.pi / 12)
  let s := Real.sin (Real.pi / 12)
  have hcos : 0 < c := Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  have hsin : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  change c * ‖z‖ ≤ z.re at hc
  have hr := (mul_nonneg hcos.le (norm_nonneg _)).trans hc
  refine ⟨h, hr, ?_⟩
  rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hcos]
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hcos.le) (mul_nonneg hsin.le hr)).mp
  have hsq := pow_le_pow_left₀ (mul_nonneg hcos.le (norm_nonneg _)) hc 2
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply] at hsq
  rw [mul_pow, sq_abs, mul_pow]
  change z.im ^ 2 * c ^ 2 ≤ s ^ 2 * z.re ^ 2
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  linarith only [hsq, congrArg (· * z.re ^ 2) hcs]

private lemma Angle.rotate {n m : ℂ} (a : Angle n m) :
    ∃ θ : ℝ, ∀ z : ℂ, 0 ≤ ⟪n, z⟫ → 0 ≤ ⟪m, z⟫ → ‖z‖ ≤ 1 →
      Complex.exp (θ * Complex.I) * z ∈ wetzelSector := by
  let c := Real.cos (Real.pi / 12)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  have hcs : 2 * c ^ 2 - 1 = √3 / 2 := by
    rw [← Real.cos_two_mul, show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  let u := (2 * c) • (n + m)
  have hu : ‖u‖ = 1 := by
    have he : ‖u‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real,
        a.hn, a.hm, a.cos]
      linear_combination (2 * (2 - √3)) * hcs - sqrt_three
    nlinarith [norm_nonneg u]
  let v := (starRingEnd ℂ) u
  have hv : ‖v‖ = 1 := by rw [Complex.norm_conj, hu]
  refine ⟨v.arg, fun z hn hm hz => ?_⟩
  have he := Complex.norm_mul_exp_arg_mul_I v
  rw [hv, Complex.ofReal_one, one_mul] at he
  rw [he]
  apply mem_of_axis
  · rwa [norm_mul, hv, one_mul]
  have hr : (v * z).re = ⟪u, z⟫ := by rw [dot]; simp [v, Complex.mul_re]
  rw [norm_mul, hv, one_mul, hr, real_inner_smul_left]
  change c * ‖z‖ ≤ 2 * c * ⟪n + m, z⟫
  linarith only [mul_le_mul_of_nonneg_left (a.project hn hm) hc.le]

private lemma covers : CoversEveryUnitArc wetzelSector := by
  intro γ
  by_contra h
  apply not_miss γ
  intro n m p b a hp hb
  obtain ⟨o, ho, ho'⟩ := a.apex ⟪n, γ.path p⟫ ⟪m, γ.path b⟫
  have hn (t : T) : 0 ≤ ⟪n, γ.path t - o⟫ := by
    rw [inner_sub_right, ho]; exact sub_nonneg.mpr (hp t)
  have hm (t : T) : 0 ≤ ⟪m, γ.path t - o⟫ := by
    rw [inner_sub_right, ho']; exact sub_nonneg.mpr (hb t)
  obtain ⟨f, hf⟩ : ∃ f, 1 < ‖γ.path f - o‖ := by
    by_contra! he
    obtain ⟨θ, hθ⟩ := a.rotate
    apply h
    refine ⟨θ, -(Complex.exp (θ * Complex.I) * o), fun t => ?_⟩
    rw [move, ← sub_eq_add_neg, ← mul_sub]
    exact hθ _ (hn t) (hm t) (he t)
  have hne := norm_pos_iff.mp (lt_trans zero_lt_one hf)
  exact ⟨⟨f, o, ho.symm, ho'.symm, ‖γ.path f - o‖, ‖γ.path f - o‖⁻¹ • (γ.path f - o),
    hf, normalize _ hne, by rw [real_inner_smul_right]; exact mul_nonneg (by positivity) (hn f),
    by rw [real_inner_smul_right]; exact mul_nonneg (by positivity) (hm f),
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hne) _).symm⟩⟩

end Sector

@[expose] public section

/-- **Wetzel's sector covering claim.** The proposition that the closed circular sector $S$ of
radius $1$ and angle $30^\circ$ with apex $0$ and symmetric about the positive real axis, that is,
the set of complex numbers $z$ with $|z| \le 1$, $\operatorname{Re} z \ge 0$ and
$|\operatorname{Im} z| \le \tan(\pi/12)\operatorname{Re} z$, covers every unit arc: for every
continuous curve $\gamma : [0,1] \to \mathbb{C}$ of length (total variation) exactly $1$ there are
an angle $\theta \in \mathbb{R}$ and a point $c \in \mathbb{C}$ such that
$e^{i\theta}\gamma(t) + c \in S$ for all $t \in [0,1]$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd) (not read; unverified);
source-specific interval-arc adaptation (not read; unverified).
-/
def wetzelSectorCovers : Prop := CoversEveryUnitArc wetzelSector

/-- **Wetzel's sector covers every unit arc.** Let $S$ be the closed circular sector of radius $1$
and angle $30^\circ$ with apex $0$ and symmetric about the positive real axis, that is, the set of
complex numbers $z$ with $|z| \le 1$, $\operatorname{Re} z \ge 0$ and
$|\operatorname{Im} z| \le \tan(\pi/12)\operatorname{Re} z$. Then for every continuous curve
$\gamma : [0,1] \to \mathbb{C}$ of length (total variation) exactly $1$ there are an angle
$\theta \in \mathbb{R}$ and a point $c \in \mathbb{C}$ such that $e^{i\theta}\gamma(t) + c \in S$
for all $t \in [0,1]$.

Source: Optimization Problems, constant 13a, closed claim `wetzelSectorCovers`
(not read; unverified). -/
theorem wetzelSectorCovers_holds : wetzelSectorCovers := Sector.covers

end
end MoserConvexWormCoverConstant
