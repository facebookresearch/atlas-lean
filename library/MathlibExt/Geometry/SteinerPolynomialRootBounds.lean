/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Geometry.Convex.Covering

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.MeasureTheory.Measure.Lebesgue.AreaBySections

/-!
# Roots of the Steiner polynomial of a thickened planar lens

Source: M. A. Hernández Cifre (with M. Henk), in Konvexgeometrie, Oberwolfach Reports 3 (2006), no.
56, p. 3328, Conjecture 1, DOI 10.4171/OWR/2006/56. The conjecture is older than the report: Henk
and Hernández Cifre, Notes on the roots of Steiner polynomials (arXiv:math/0703373, §1), say that it
was posed earlier, after a problem of Teissier, in their references [10] and [11], and the report
attributes it to its references [4] and [5]. UnsolvedMath record UM-30000626 (`OWR-1394-001`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A convex body is a compact convex set with nonempty interior (MathlibExt's
`ConvexCovering.IsConvexBody`). The Steiner polynomial is any real polynomial `f` with `f(λ) = vol(K
+ λ Bⁿ)` for `λ ≥ 0` (Steiner's formula; `f` is unique). The chain is read on the multiset of
complex roots: some root has real part `≤ -R`, some root has real part `≥ -r`, and all real parts
are `≤ 0`. `n ≥ 1` (for `n = 0` the polynomial is constant).
-/

@[expose] public section

namespace MathlibExt.Geometry.SteinerPolynomialRootBoundsOWR1394Problem001Wanted

open MeasureTheory Pointwise
open ConvexCovering (IsConvexBody)

/-- The inradius of `K`: the supremum of the radii of the closed balls contained in `K`. -/
noncomputable def inradius {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {r : ℝ | ∃ c, Metric.closedBall c r ⊆ K}

/-- The circumradius of `K`: the infimum of the radii of the closed balls containing `K`. -/
noncomputable def circumradius {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {R : ℝ | ∃ c, K ⊆ Metric.closedBall c R}

/-- `f` is the Steiner polynomial of `K`: `f(λ) = vol(K + λ Bⁿ)` for every `λ ≥ 0`, where `Bⁿ` is
the closed Euclidean unit ball (Steiner's formula; `f` is unique). -/
def IsSteinerPolynomial {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (f : Polynomial ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    f.eval t = (volume (K + t • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The conjecture of Teissier type for Steiner polynomials (Oberwolfach Report 56/2006, p. 3328,
Conjecture 1): for every convex body `K ⊆ ℝⁿ` (`n ≥ 1`; compact, convex, nonempty interior, as
MathlibExt's `ConvexCovering.IsConvexBody`) with inradius `r` and circumradius `R`, the real parts
`a₁ ≤ ⋯ ≤ aₙ` of the (complex) roots of its Steiner polynomial satisfy `a₁ ≤ -R ≤ -r ≤ aₙ ≤ 0`:
some root has real part at most `-R`, some root has real part at least `-r`, and every root has
nonpositive real part. -/
def steinerRootBounds : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
    ∀ f : Polynomial ℝ, IsSteinerPolynomial K f →
      (∃ z ∈ (f.map (algebraMap ℝ ℂ)).roots, z.re ≤ -circumradius K) ∧
        (∃ z ∈ (f.map (algebraMap ℝ ℂ)).roots, -inradius K ≤ z.re) ∧
        ∀ z ∈ (f.map (algebraMap ℝ ℂ)).roots, z.re ≤ 0

noncomputable section

open Set Real Metric Polynomial
open scoped ENNReal

/-! ## The lens and its outer parallel bodies -/

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev radius : ℝ := √10 / 3
private abbrev offset : ℝ := 1 / 3
private abbrev nu : ℝ := 1 / 100
private def pt (x y z : ℝ) : Space := !₂[x, y, z]
private def lens : Set Space :=
  closedBall (pt 0 (-offset) 0) radius ∩ closedBall (pt 0 offset 0) radius ∩ {v | v 2 = 0}
private def tube (s : ℝ) : Set Space := lens + closedBall 0 s

private lemma radius_sq : radius ^ 2 = 10 / 9 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

private lemma dist_sq (u v : Space) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  simp [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, add_assoc]

private lemma mem_lens {x y : ℝ} : pt x y 0 ∈ lens ↔
    x ^ 2 + (y + offset) ^ 2 ≤ radius ^ 2 ∧ x ^ 2 + (y - offset) ^ 2 ≤ radius ^ 2 := by
  have hr : 0 ≤ radius := by positivity
  simp [lens, Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, dist_sq, pt]

private lemma compact_lens : IsCompact lens := by
  apply IsCompact.inter_right ((isCompact_closedBall _ _).inter_right isClosed_closedBall)
  exact isClosed_eq (by fun_prop) continuous_const

private lemma convex_lens : Convex ℝ lens := by
  apply ((convex_closedBall _ _).inter (convex_closedBall _ _)).inter
  intro x hx y hy a b _ _ _
  change x 2 = 0 at hx
  change y 2 = 0 at hy
  change a * x 2 + b * y 2 = 0
  rw [hx, hy]; ring

private lemma lens_origin : (0 : Space) ∈ lens := by
  have h : pt 0 0 0 ∈ lens := mem_lens.mpr (by rw [radius_sq]; norm_num)
  convert h
  ext i; fin_cases i <;> rfl

private lemma compact_tube (s : ℝ) : IsCompact (tube s) :=
  compact_lens.add (isCompact_closedBall _ _)

private lemma body_tube : IsConvexBody (tube nu) := by
  refine ⟨compact_tube _, convex_lens.add (convex_closedBall _ _), 0, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Space) (by norm_num : 0 < nu)) ?_
  intro p hp
  exact ⟨0, lens_origin, p, ball_subset_closedBall hp, zero_add p⟩

private lemma endpoint {x : ℝ} (hx : x ^ 2 = 1) : pt ((1 + nu) * x) 0 0 ∈ tube nu := by
  refine ⟨pt x 0 0, mem_lens.mpr (by rw [hx, radius_sq]; norm_num), pt (nu * x) 0 0, ?_, ?_⟩
  · rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : 0 ≤ nu), dist_sq]
    simp [pt, mul_pow, hx]
  · ext i; fin_cases i <;> simp [pt]; ring

-- Any enclosing ball must contain both ends of the thickened horizontal diameter.
private lemma circum_body : 1 + nu ≤ circumradius (tube nu) := by
  obtain ⟨R, hR⟩ := (compact_tube nu).isBounded.subset_closedBall (0 : Space)
  apply le_csInf (show {R : ℝ | ∃ c, tube nu ⊆ closedBall c R}.Nonempty from ⟨R, 0, hR⟩)
  rintro r ⟨c, h⟩
  let p := pt ((1 + nu) * 1) 0 0
  let q := pt ((1 + nu) * -1) 0 0
  have hp : dist p c ≤ r := h (endpoint (x := 1) (by norm_num))
  have hq : dist q c ≤ r := h (endpoint (x := -1) (by norm_num))
  have hd : dist p q ^ 2 = (2 * (1 + nu)) ^ 2 := by rw [dist_sq]; norm_num [p, q, pt]
  have he := (sq_eq_sq₀ (dist_nonneg (x := p) (y := q)) (by norm_num : 0 ≤ 2 * (1 + nu))).mp hd
  linarith [dist_triangle_right p q c]

private lemma scaled_ball {t : ℝ} (ht : 0 ≤ t) :
    t • closedBall (0 : Space) 1 = closedBall 0 t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [Set.zero_smul_set, Metric.nonempty_closedBall.mpr (zero_le_one : (0 : ℝ) ≤ 1)]
    rfl
  · rw [smul_closedBall' h.ne', smul_zero, Real.norm_of_nonneg ht, mul_one]

private lemma tube_add {t : ℝ} (ht : 0 ≤ t) :
    tube nu + t • closedBall (0 : Space) 1 = tube (t + nu) := by
  unfold tube
  rw [add_assoc, ← scaled_ball (t := nu) (by norm_num),
    ← scaled_ball (t := t + nu) (add_nonneg ht (by norm_num)),
    add_comm t nu, (convex_closedBall (0 : Space) 1).add_smul (by norm_num : 0 ≤ nu) ht]

/-! ## The shifted cubic and its roots -/

private abbrev angle := Real.arctan 3
private abbrev area := 20 / 9 * angle - 2 / 3
private abbrev perim := 4 * radius * angle

-- Integrate the bounds `1 - x² ≤ 1 / (1 + x²) ≤ 1 - x² + x⁴` up to `1/3`.
private lemma angle_bounds : 1.248 < angle ∧ angle < 1.250 := by
  let b : ℝ := 1 / 3
  have hden : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2)) := by
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x ↦ by positivity)
  have hlo : Continuous (fun x : ℝ ↦ 1 - x ^ 2) := by fun_prop
  have hhi : Continuous (fun x : ℝ ↦ 1 - x ^ 2 + x ^ 4) := by fun_prop
  have hl := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := b) (by norm_num [b])
    (hlo.intervalIntegrable _ _) (hden.intervalIntegrable _ _) (fun x _ ↦
      (le_div_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg (x ^ 2)]))
  have hu := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := b) (by norm_num [b])
    (hden.intervalIntegrable _ _) (hhi.intervalIntegrable _ _) (fun x _ ↦
      (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg (x ^ 3)]))
  change (∫ x in 0..b, 1 - x ^ 2) ≤ _ at hl
  change _ ≤ (∫ x in 0..b, 1 - x ^ 2 + x ^ 4) at hu
  have intLo : (∫ x in 0..b, 1 - x ^ 2) = b - b ^ 3 / 3 := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ ↦ x ^ 2) by fun_prop).intervalIntegrable _ _),
      integral_pow, intervalIntegral.integral_const]
    norm_num
  have intHi : (∫ x in 0..b, 1 - x ^ 2 + x ^ 4) = b - b ^ 3 / 3 + b ^ 5 / 5 := by
    rw [intervalIntegral.integral_add (hlo.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ ↦ x ^ 4) by fun_prop).intervalIntegrable _ _),
      intLo, integral_pow]
    norm_num
  rw [intLo, integral_one_div_one_add_sq, Real.arctan_zero, sub_zero] at hl
  rw [intHi, integral_one_div_one_add_sq, Real.arctan_zero, sub_zero] at hu
  have ha := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num [b, one_div] at hl hu ha
  constructor <;> dsimp only [angle] <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]

private def lensPoly : Polynomial ℝ :=
  let S := X + C nu
  S * (C (4 * π / 3) * S ^ 2 + C (π * perim / 2) * S + C (2 * area))

private lemma coeff_bounds : (π * perim / 2) ^ 2 + 1 < 4 * (4 * π / 3) * (2 * area) ∧
    3 * perim / 16 < 1 := by
  obtain ⟨hl, hu⟩ := angle_bounds
  have hr : radius < 3.163 / 3 := by nlinarith [radius_sq, show 0 ≤ radius by positivity]
  have hpos : 0 ≤ radius := by positivity
  have hp₀ : 0 ≤ perim := mul_nonneg (by positivity) (by linarith)
  have hp : perim < 5.272 := by
    have := mul_lt_mul_of_pos_right hr (by linarith : 0 < angle)
    dsimp only [perim]; linarith
  have ha : 2.106 < area := by dsimp only [area]; linarith
  have hB₀ : 0 ≤ π * perim / 2 := by positivity
  have hB : π * perim / 2 < 8.284 := by
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d6.le hp₀]
  have hAC : 4.188 * 4.212 < (4 * π / 3) * (2 * area) :=
    mul_lt_mul_of_pos_of_nonneg (by linarith [Real.pi_gt_d6]) (by linarith) (by norm_num)
      (by positivity)
  exact ⟨by nlinarith [sq_lt_sq₀ hB₀ (by norm_num : (0 : ℝ) ≤ 8.284) |>.mpr hB], by linarith⟩

private lemma root_bound {z : ℂ} (hz : z ∈ (lensPoly.map (algebraMap ℝ ℂ)).roots) :
    -(1 + nu) < z.re := by
  have he := Polynomial.IsRoot.def.mp (Polynomial.isRoot_of_mem_roots hz)
  let s : ℂ := z + (nu : ℝ)
  let a := 4 * π / 3
  let b := π * perim / 2
  let c := 2 * area
  have h : s * ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ)) = 0 := by
    simpa [lensPoly, s, a, b, c] using he
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨hmargin, hp⟩ := coeff_bounds
  change b ^ 2 + 1 < 4 * a * c at hmargin
  have hd : b ^ 2 < 4 * a * c := by linarith only [hmargin]
  have hs : s.re = z.re + nu := by simp [s]
  rcases mul_eq_zero.mp h with h | h
  · rw [h, Complex.zero_re] at hs; linarith
  · have hR : a * (s.re * s.re - s.im * s.im) + b * s.re + c = 0 := by
      simpa [pow_two, Complex.mul_re] using congrArg Complex.re h
    have hI : a * (s.re * s.im + s.im * s.re) + b * s.im = 0 := by
      simpa [pow_two, Complex.mul_im] using congrArg Complex.im h
    have hIm : s.im ≠ 0 := by
      intro hz'; rw [hz'] at hR
      have heq : a * s.re ^ 2 + b * s.re + c = 0 := by nlinarith only [hR]
      nlinarith only [sq_nonneg (2 * a * s.re + b), congrArg (fun u : ℝ ↦ 4 * a * u) heq, hd]
    have hab : 2 * a * s.re + b = 0 := (mul_eq_zero.mp
      (show (2 * a * s.re + b) * s.im = 0 by linarith only [hI])).resolve_right hIm
    have hb : b < 2 * a := by
      dsimp [b, a]; nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hp)]
    by_contra! hz'
    nlinarith only [hab, hb, mul_nonpos_of_nonneg_of_nonpos ha.le
      (show s.re + 1 ≤ 0 by linarith only [hs, hz'])]

/-! ## Horizontal sections -/

-- In a fixed horizontal section it suffices to work in the positive quadrant.
-- Both the lens and a disk are invariant under coordinate reflections, and in that
-- quadrant they contain the rectangle between the origin and each of their points.
private def Reach (X Y ρ : ℝ) : Prop :=
  ∃ u v a b : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ a ∧ 0 ≤ b ∧
    u ^ 2 + (v + offset) ^ 2 ≤ radius ^ 2 ∧ a ^ 2 + b ^ 2 ≤ ρ ^ 2 ∧
    X ≤ u + a ∧ Y ≤ v + b

private lemma split_coord {x u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hx : |x| ≤ u + a) :
    ∃ w, |w| ≤ u ∧ |x - w| ≤ a := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    by_cases hxu : x ≤ u
    · exact ⟨x, by rwa [abs_of_nonneg h], by simpa using ha⟩
    · exact ⟨u, by simp [abs_of_nonneg hu], by rw [abs_of_nonneg (by linarith)]; linarith⟩
  · rw [abs_of_nonpos h] at hx
    by_cases hxu : -x ≤ u
    · exact ⟨x, by rwa [abs_of_nonpos h], by simpa using ha⟩
    · exact ⟨-u, by simp [abs_of_nonneg hu], by rw [abs_of_nonpos (by linarith)]; linarith⟩

private lemma mem_abs_lens {x y : ℝ} : pt x y 0 ∈ lens ↔
    |x| ^ 2 + (|y| + offset) ^ 2 ≤ radius ^ 2 := by
  rw [mem_lens, sq_abs]
  dsimp only [offset]
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]; exact ⟨And.left, fun h' ↦ ⟨h', by nlinarith⟩⟩
  · rw [abs_of_nonpos h]; constructor
    · rintro ⟨_, h'⟩; nlinarith
    · intro h'; constructor <;> nlinarith

private lemma tube_section {x y z s : ℝ} (hs : 0 ≤ s) : pt x y z ∈ tube s ↔
    |z| ≤ s ∧ Reach |x| |y| (√(s ^ 2 - z ^ 2)) := by
  have flip (w : Space) : pt (w 0) (w 1) (w 2) = w := by ext i; fin_cases i <;> rfl
  constructor
  · rintro ⟨w, hw, k, hk, he⟩
    have hwz : w 2 = 0 := hw.2
    have hl := (mem_abs_lens (x := w 0) (y := w 1)).mp (by rwa [← hwz, flip])
    have hk' := (sq_le_sq₀ dist_nonneg hs).mpr (mem_closedBall.mp hk)
    rw [dist_sq] at hk'; simp only [PiLp.zero_apply, sub_zero] at hk'
    have h₀ := congrArg (fun q : Space ↦ q 0) he
    have h₁ := congrArg (fun q : Space ↦ q 1) he
    have h₂ := congrArg (fun q : Space ↦ q 2) he
    change w 0 + k 0 = x at h₀; change w 1 + k 1 = y at h₁
    change w 2 + k 2 = z at h₂; rw [hwz, zero_add] at h₂
    rw [h₂] at hk'
    have hslice : 0 ≤ s ^ 2 - z ^ 2 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]
    refine ⟨(sq_le_sq₀ (abs_nonneg _) hs).mp (by rwa [sq_abs, ← sub_nonneg]),
      |w 0|, |w 1|, |k 0|, |k 1|, abs_nonneg _, abs_nonneg _, abs_nonneg _, abs_nonneg _, hl, ?_,
      by rw [← h₀]; exact abs_add_le .., by rw [← h₁]; exact abs_add_le ..⟩
    rw [sq_abs, sq_abs, Real.sq_sqrt hslice]; nlinarith
  · rintro ⟨hz, u, v, a, b, hu, hv, ha, hb, hl, hd, hx, hy⟩
    obtain ⟨w, hw, hdx⟩ := split_coord hu ha hx
    obtain ⟨k, hk, hdy⟩ := split_coord hv hb hy
    have hrad := (sq_le_sq₀ (abs_nonneg _) hs).mpr hz
    rw [sq_abs] at hrad
    rw [Real.sq_sqrt (sub_nonneg.mpr hrad)] at hd
    refine ⟨pt w k 0, mem_abs_lens.mpr ?_, pt (x - w) (y - k) z, ?_, ?_⟩
    · exact (add_le_add ((sq_le_sq₀ (abs_nonneg _) hu).2 hw)
        ((sq_le_sq₀ (by positivity) (by positivity)).2 (add_le_add_left hk offset))).trans hl
    · rw [mem_closedBall, ← sq_le_sq₀ dist_nonneg hs, dist_sq]
      have h₁ := (sq_le_sq₀ (abs_nonneg _) ha).2 hdx
      have h₂ := (sq_le_sq₀ (abs_nonneg _) hb).2 hdy
      simp [pt, sq_abs] at h₁ h₂ ⊢; linarith
    · ext i; fin_cases i <;> simp [pt]

private abbrev heightRatio : ℝ := offset / radius
private abbrev topY (ρ : ℝ) := radius + ρ - offset
private def cap (r y : ℝ) := √(r ^ 2 - y ^ 2)
-- Below the switch, the bounding arc is centered at the endpoint (1, 0). Above it,
-- the boundary is the circular arc of radius r + ρ centered at (0, -c).
private def width (ρ Y : ℝ) : ℝ :=
  if Y ≤ heightRatio * ρ then 1 + cap ρ Y else cap (radius + ρ) (Y + offset)

private lemma radius_pos : 0 < radius := by positivity
private lemma offset_lt_radius : offset < radius := by
  dsimp only [offset]; nlinarith [radius_sq, radius_pos, sq_nonneg (radius - 1 / 3)]
private lemma ratio_mul : heightRatio * radius = offset := div_mul_cancel₀ _ radius_pos.ne'
private lemma ratio_bounds : 0 < heightRatio ∧ heightRatio < 1 :=
  ⟨by positivity, (div_lt_one radius_pos).mpr offset_lt_radius⟩

private lemma dot_le {x y a b R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (h : x ^ 2 + y ^ 2 ≤ R ^ 2) (k : a ^ 2 + b ^ 2 ≤ S ^ 2) : x * a + y * b ≤ R * S := by
  have hc : (x * a + y * b) ^ 2 ≤ (R * S) ^ 2 := calc
    _ ≤ (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (x * b - y * a)]
    _ ≤ R ^ 2 * S ^ 2 := mul_le_mul h k (by positivity) (by positivity)
    _ = _ := by ring
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR hS)).mp (by simpa using hc))

-- The forward inclusion uses supporting lines. For the reverse inclusion we exhibit a
-- decomposition on each boundary arc, then use the downward closure encoded in `Reach`.
private lemma reach_iff {X Y ρ : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hρ : 0 ≤ ρ) :
    Reach X Y ρ ↔ Y ≤ topY ρ ∧ X ≤ width ρ Y := by
  have hr := radius_pos
  have hh := ratio_bounds
  have hq := ratio_mul
  have hr2 : radius ^ 2 = 1 + offset ^ 2 := by rw [radius_sq]; norm_num
  have hsum : 0 < radius + ρ := by positivity
  constructor
  · rintro ⟨u, v, a, b, hu, hv, ha, hb, hl, hd, hx, hy⟩
    have ht : v + offset ≤ radius :=
      (sq_le_sq₀ (by positivity) hr.le).mp (by linarith [sq_nonneg u])
    have hbρ : b ≤ ρ := (sq_le_sq₀ hb hρ).mp (by linarith [sq_nonneg a])
    refine ⟨by dsimp only [topY]; linarith, ?_⟩
    unfold width
    split_ifs with hs
    · have support : u + offset * v ≤ 1 := by
        have h := dot_le hr.le hr.le hl
          (show 1 ^ 2 + offset ^ 2 ≤ radius ^ 2 by linarith only [hr2])
        nlinarith only [h, hr2]
      obtain hzero | hρ := hρ.eq_or_lt
      · subst ρ
        have ha₀ : a ≤ 0 := (sq_le_sq₀ ha le_rfl).mp (by nlinarith only [hd, sq_nonneg b])
        have hcap : 0 ≤ cap 0 Y := Real.sqrt_nonneg _
        have hv₀ : 0 ≤ offset * v := mul_nonneg (by norm_num) hv
        linarith only [hx, ha₀, support, hv₀, hcap]
      have hYr : Y < ρ := hs.trans_lt (by nlinarith only [mul_pos (sub_pos.mpr hh.2) hρ])
      have hpos : 0 < cap ρ Y := Real.sqrt_pos.2 (by nlinarith [sq_lt_sq₀ hY hρ.le |>.mpr hYr])
      have hsq : (cap ρ Y) ^ 2 = ρ ^ 2 - Y ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_lt_sq₀ hY hρ.le |>.mpr hYr])
      have hY' : Y * radius ≤ offset * ρ := by
        have := mul_le_mul_of_nonneg_right hs hr.le; nlinarith only [this, congrArg (· * ρ) hq]
      have hang : Y ≤ offset * cap ρ Y := by
        have ht := (sq_le_sq₀ (mul_nonneg hY hr.le) (by positivity)).mpr hY'
        apply (sq_le_sq₀ hY (by positivity)).mp
        nlinarith only [ht, congrArg (· * Y ^ 2) hr2, congrArg (offset ^ 2 * ·) hsq]
      have hproj := dot_le hρ.le hρ.le hd (show (cap ρ Y) ^ 2 + Y ^ 2 ≤ ρ ^ 2 by linarith)
      apply (mul_le_mul_iff_right₀ hpos).mp
      nlinarith only [mul_le_mul_of_nonneg_left hx hpos.le, mul_le_mul_of_nonneg_left hy hY,
        mul_le_mul_of_nonneg_left support hpos.le, mul_le_mul_of_nonneg_right hang hv, hproj, hsq]
    · have hdot := dot_le hr.le hρ hl hd
      have hx' := (sq_le_sq₀ hX (add_nonneg hu ha)).mpr hx
      have hy' := (sq_le_sq₀ (by positivity) (by positivity)).mpr (add_le_add_right hy offset)
      apply Real.le_sqrt_of_sq_le
      nlinarith only [hl, hd, hdot, hx', hy']
  · rintro ⟨hy, hx⟩
    unfold width at hx
    split_ifs at hx with hs
    · have hYr := hs.trans (by simpa using mul_le_mul_of_nonneg_right hh.2.le hρ)
      refine ⟨1, 0, cap ρ Y, Y, zero_le_one, le_rfl, Real.sqrt_nonneg _, hY,
        by linarith, ?_, hx, by simp⟩
      rw [cap, Real.sq_sqrt (by nlinarith [sq_le_sq₀ hY hρ |>.mpr hYr])]; linarith
    · let M := radius + ρ
      let U := cap M (Y + offset)
      have htop : Y + offset ≤ M := by change Y ≤ radius + ρ - offset at hy; dsimp [M]; linarith
      have hU : U ^ 2 + (Y + offset) ^ 2 = M ^ 2 := by
        dsimp only [U, cap]
        rw [Real.sq_sqrt (by nlinarith [sq_le_sq₀ (by positivity) hsum.le |>.mpr htop])]; ring
      let l := radius / M
      let k := ρ / M
      have hl : 0 ≤ l := by dsimp [l, M]; positivity
      have hk : 0 ≤ k := by dsimp [k, M]; positivity
      have hM : M ≠ 0 := hsum.ne'
      have hlk : l + k = 1 := by dsimp only [l, k, M]; field_simp
      have hv : offset ≤ l * (Y + offset) := by
        dsimp only [l]; rw [div_mul_eq_mul_div, le_div_iff₀ hsum]
        have hh' := mul_le_mul_of_nonneg_right (le_of_not_ge hs) hr.le
        nlinarith only [hh', congrArg (· * ρ) hq]
      refine ⟨l * U, l * (Y + offset) - offset, k * U, k * (Y + offset),
        mul_nonneg hl (Real.sqrt_nonneg _),
        sub_nonneg.mpr hv, mul_nonneg hk (Real.sqrt_nonneg _), mul_nonneg hk (by positivity),
        ?_, ?_, ?_, ?_⟩
      · rw [sub_add_cancel, mul_pow, mul_pow, ← mul_add, hU]; dsimp only [l]; field_simp; rfl
      · rw [mul_pow, mul_pow, ← mul_add, hU]; dsimp only [k]; field_simp; rfl
      · nlinarith only [hx, congrArg (· * U) hlk]
      · nlinarith only [congrArg (· * (Y + offset)) hlk]

/-! ## Integrating the two arcs of a quadrant -/

private lemma cap_scale (s : ℝ) (hs : 0 ≤ s) (u : ℝ) : cap s (s * u) = s * cap 1 u := by
  unfold cap
  rw [show s ^ 2 - (s * u) ^ 2 = s ^ 2 * (1 ^ 2 - u ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hs]

private lemma cap_ratio : cap 1 heightRatio = 1 / radius := by
  have hq := ratio_bounds
  have hr := radius_pos
  unfold cap
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by nlinarith [sq_lt_sq₀ hq.1.le zero_le_one |>.mpr hq.2])]
  unfold heightRatio
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

private lemma transition (ρ : ℝ) (hρ : 0 ≤ ρ) :
    1 + cap ρ (heightRatio * ρ) = cap (radius + ρ) (heightRatio * ρ + offset) := by
  have h : heightRatio * ρ + offset = (radius + ρ) * heightRatio := by nlinarith only [ratio_mul]
  rw [h, mul_comm heightRatio ρ, cap_scale _ hρ,
    cap_scale _ (add_nonneg radius_pos.le hρ), cap_ratio]
  field_simp [radius_pos.ne']

private lemma width_cont {ρ : ℝ} (hρ : 0 ≤ ρ) : Continuous (width ρ) := by
  unfold width
  apply Continuous.if_le (by fun_prop [cap]) (by fun_prop [cap]) continuous_id continuous_const
  intro Y hY
  change Y = _ at hY
  rw [hY]; exact transition ρ hρ

private lemma integral_cap_scale {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    (∫ y in (s * a)..(s * b), cap s y) = s ^ 2 * ∫ y in a..b, cap 1 y := by
  obtain rfl | hs := hs.eq_or_lt
  · simp
  have hc (y : ℝ) : cap s y = s * cap 1 (y / s) := by
    conv_lhs => rw [show y = s * (y / s) by field_simp]
    exact cap_scale s hs.le _
  simp_rw [hc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hs.ne']
  simp [hs.ne', smul_eq_mul, pow_two, mul_assoc]

private lemma twice_half_integral (f : ℝ → ℝ) (hf : Continuous f) (he : ∀ x, f (-x) = f x)
    (b : ℝ) : (∫ x in (-b)..b, f x) = 2 * ∫ x in 0..b, f x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := b) f
  simp only [he, neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-b) 0)
    (hf.intervalIntegrable 0 b), ← h]; ring

private lemma cap_quarter : (∫ y in (0 : ℝ)..1, cap 1 y) = π / 4 := by
  have h := twice_half_integral (cap 1) (by fun_prop [cap]) (fun _ ↦ by simp [cap]) 1
  have h' : (∫ y in (-1 : ℝ)..1, cap 1 y) = π / 2 := by simpa [cap] using integral_sqrt_one_sub_sq
  linarith

private lemma angle_ratio : Real.arcsin heightRatio = π / 2 - angle := by
  have heq : heightRatio = Real.sin (Real.arctan (3 : ℝ)⁻¹) := by
    rw [Real.sin_arctan]
    have hsq : √(1 + ((3 : ℝ)⁻¹) ^ 2) = radius := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) radius_pos.le).mp
      rw [Real.sq_sqrt (by positivity), radius_sq]; norm_num
    rw [hsq]; simp only [heightRatio, offset, one_div]
  rw [heq, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan _).le (Real.arctan_lt_pi_div_two _).le,
    Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 3)]

private lemma cap_segment : (∫ y in (0 : ℝ)..heightRatio, cap 1 y) =
    (heightRatio / radius + π / 2 - angle) / 2 := by
  let F := fun y : ℝ ↦ (y * √(1 - y ^ 2) + Real.arcsin y) / 2
  have hd : ∀ x ∈ uIcc 0 heightRatio, HasDerivAt F (cap 1 x) x := by
    rw [uIcc_of_le ratio_bounds.1.le]; intro x hx
    have hlo := hx.1
    have hhi := hx.2.trans_lt ratio_bounds.2
    have hrad : 0 < 1 - x ^ 2 := by nlinarith [sq_lt_sq₀ hlo zero_le_one |>.mpr hhi]
    have hdx : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; norm_num
    have hA := Real.hasDerivAt_arcsin (by linarith : x ≠ -1) hhi.ne
    apply ((((hasDerivAt_id x).mul (hdx.sqrt hrad.ne')).add hA).div_const 2).congr_deriv
    simp only [cap, one_pow, id_eq, one_mul]
    field_simp [(Real.sqrt_pos.mpr hrad).ne']
    nlinarith only [Real.sq_sqrt hrad.le]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (cap 1) by fun_prop [cap]).intervalIntegrable _ _)
  rw [hi, show F 0 = 0 by simp [F], sub_zero]
  have he := cap_ratio
  simp only [cap, one_pow] at he
  change (heightRatio * √(1 - heightRatio ^ 2) + Real.arcsin heightRatio) / 2 = _
  rw [he, angle_ratio]; ring

private lemma plane_integral {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∫ y in (-topY ρ)..(topY ρ), 2 * width ρ |y|) = area + perim * ρ + π * ρ ^ 2 := by
  let m := heightRatio * ρ
  let T := topY ρ
  have hm : 0 ≤ m := mul_nonneg ratio_bounds.1.le hρ
  have hT : m ≤ T := by
    have := mul_le_mul_of_nonneg_right ratio_bounds.2.le hρ
    dsimp only [m, T, topY]; linarith [offset_lt_radius]
  have hc := width_cont hρ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 m) (hc.intervalIntegrable m T)
  have hleft : (∫ y in 0..m, width ρ y) = m + ρ ^ 2 * ∫ y in 0..heightRatio, cap 1 y := by
    have hi := integral_cap_scale hρ 0 heightRatio
    simp only [mul_zero, mul_comm ρ heightRatio] at hi
    calc
      _ = ∫ y in 0..m, 1 + cap ρ y := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hm]; intro y hy; simp [width, show y ≤ heightRatio * ρ from hy.2]
      _ = _ := by rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
                     ((show Continuous (cap ρ) by fun_prop [cap]).intervalIntegrable _ _), hi]; simp
  have hright : (∫ y in m..T, width ρ y) = (radius + ρ) ^ 2 * ∫ y in heightRatio..1, cap 1 y := by
    calc
      _ = ∫ y in m..T, cap (radius + ρ) (y + offset) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hT]; intro y hy
        rcases hy.1.eq_or_lt with h | h
        · subst y; simpa [width, m] using transition ρ hρ
        · simp [width, show ¬ y ≤ heightRatio * ρ from not_le.mpr h]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right (cap (radius + ρ)) offset,
          show m + offset = (radius + ρ) * heightRatio by dsimp [m]; nlinarith only [ratio_mul],
          show T + offset = (radius + ρ) * 1 by dsimp [T, topY]; ring,
          integral_cap_scale (add_nonneg radius_pos.le hρ)]
  have hunit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((show Continuous (cap 1) by fun_prop [cap]).intervalIntegrable 0 heightRatio)
    ((show Continuous (cap 1) by fun_prop [cap]).intervalIntegrable heightRatio 1)
  rw [cap_quarter, cap_segment] at hunit
  rw [cap_segment] at hleft
  rw [intervalIntegral.integral_const_mul,
    twice_half_integral (fun y ↦ width ρ |y|) (hc.comp continuous_abs) (fun _ ↦ by rw [abs_neg]),
    intervalIntegral.integral_congr (g := width ρ) (by
      rw [uIcc_of_le (hm.trans hT)]; intro y hy; exact congrArg (width ρ) (abs_of_nonneg hy.1)),
    ← hsplit, hleft, hright, show (∫ y in heightRatio..1, cap 1 y) = _ from eq_sub_of_add_eq' hunit]
  dsimp only [m, area, perim, heightRatio]
  field_simp [radius_pos.ne']
  ring_nf
  nlinarith only [congrArg (fun u : ℝ ↦ u * (√10) ^ 2 * angle)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10))]

/-! ## Cavalieri integration in the height coordinate -/

private def coords : Space ≃ᵐ (ℝ × (ℝ × ℝ)) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow.trans MeasurableEquiv.prodComm))

private lemma coords_preserving : MeasurePreserving coords (volume : Measure Space) volume :=
  ((PiLp.volume_preserving_ofLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((volume_preserving_finTwoArrow ℝ).trans Measure.measurePreserving_swap))

private lemma coords_inv (x y z : ℝ) : coords.symm (z, y, x) = pt x y z := by
  apply coords.injective
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

private def slab (s : ℝ) := coords.symm ⁻¹' tube s
private lemma slab_meas (s : ℝ) : MeasurableSet (slab s) :=
  coords.symm.measurable (compact_tube s).isClosed.measurableSet

private lemma width_nn (ρ y : ℝ) : 0 ≤ width ρ y := by
  unfold width; split_ifs <;> unfold cap <;> positivity

private lemma slice_area {s z : ℝ} (hs : 0 ≤ s) (hz : |z| ≤ s) :
    volume (Prod.mk z ⁻¹' slab s) = ENNReal.ofReal
      (area + perim * cap s z + π * (cap s z) ^ 2) := by
  let ρ := cap s z
  have hp : 0 ≤ ρ := Real.sqrt_nonneg _
  let w := fun y ↦ width ρ |y|
  have hw : Continuous w := (width_cont hp).comp continuous_abs
  have ht : 0 ≤ topY ρ := by dsimp only [topY]; linarith [offset_lt_radius]
  have hsec (y x : ℝ) : (z, y, x) ∈ slab s ↔ |y| ≤ topY ρ ∧ |x| ≤ w y := by
    change coords.symm (z, y, x) ∈ tube s ↔ _
    rw [coords_inv, tube_section hs, and_iff_right hz]
    exact reach_iff (abs_nonneg _) (abs_nonneg _) hp
  have he := volume_eq_ofReal_intervalIntegral_of_sections
    ((slab_meas s).preimage (measurable_prodMk_left : Measurable (Prod.mk z)))
    hw.neg hw (neg_le_self ht) (fun y hy x hx ↦
      (hsec y x).mpr ⟨abs_le.mpr ⟨hy.1.le, hy.2.le⟩, abs_le.mpr ⟨hx.1.le, hx.2.le⟩⟩)
    (fun y _ x hx ↦ abs_le.mp ((hsec y x).mp hx).2) (fun y hy ↦ by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx; exact hy (abs_le.mp ((hsec y x).mp hx).1))
  rw [he, ← plane_integral hp]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  change max (w y - -w y) 0 = 2 * w y
  rw [max_eq_left (by linarith only [show 0 ≤ w y from width_nn ..])]; ring

private def sectionArea (s z : ℝ) := area + perim * cap s z + π * (cap s z) ^ 2

private lemma slice_integral {s : ℝ} (hs : 0 < s) :
    (∫ z in (-s)..s, sectionArea s z) =
      2 * area * s + π * perim / 2 * s ^ 2 + 4 * π / 3 * s ^ 3 := by
  have hcap : Continuous (cap s) := by fun_prop [cap]
  have hrad : (∫ z in (-s)..s, cap s z) = s ^ 2 * (π / 2) := by
    simpa [cap, integral_sqrt_one_sub_sq] using integral_cap_scale hs.le (-1) 1
  have hrad₂ : (∫ z in (-s)..s, (cap s z) ^ 2) = ∫ z in (-s)..s, s ^ 2 - z ^ 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (neg_le_self hs.le)]
    intro z hz
    apply Real.sq_sqrt
    have h := (sq_le_sq₀ (abs_nonneg z) hs.le).mpr (abs_le.mpr hz)
    rwa [sq_abs, ← sub_nonneg] at h
  unfold sectionArea
  have h₁ : Continuous (fun z ↦ perim * cap s z) := continuous_const.mul hcap
  have h₂ : Continuous (fun z ↦ π * (cap s z) ^ 2) := by fun_prop [cap]
  have h₃ : Continuous (fun z ↦ area + perim * cap s z) := continuous_const.add h₁
  rw [intervalIntegral.integral_add (h₃.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (h₁.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hrad, hrad₂,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ ↦ x ^ 2) by fun_prop).intervalIntegrable _ _), integral_pow]
  simp only [intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring

private lemma tube_volume {s : ℝ} (hs : 0 < s) : (volume (tube s)).toReal =
    2 * area * s + π * perim / 2 * s ^ 2 + 4 * π / 3 * s ^ 3 := by
  have hmeas := slab_meas s
  have hc : Continuous (sectionArea s) := by fun_prop [sectionArea, cap]
  have ha : 0 ≤ area := by dsimp only [area]; linarith [angle_bounds.1]
  have hp : 0 ≤ perim := mul_nonneg (by positivity) (by linarith [angle_bounds.1])
  have hnn (z : ℝ) : 0 ≤ sectionArea s z := by unfold sectionArea cap; positivity
  have hae : (fun z ↦ volume (Prod.mk z ⁻¹' slab s)) =ᵐ[volume]
      (Ioo (-s) s).indicator (fun z ↦ ENNReal.ofReal (sectionArea s z)) := by
    filter_upwards [Measure.ae_ne volume (-s), Measure.ae_ne volume s] with z h₁ h₂
    by_cases h : z ∈ Ioo (-s) s
    · rw [indicator_of_mem h]; exact slice_area hs.le (abs_lt.mpr h).le
    · rw [indicator_of_notMem h]
      suffices hh : Prod.mk z ⁻¹' slab s = ∅ by rw [hh, measure_empty]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨y, x⟩ hmem
      change coords.symm (z, y, x) ∈ tube s at hmem
      rw [coords_inv, tube_section hs.le] at hmem
      obtain ⟨hL, hR⟩ := abs_le.mp hmem.1
      exact h ⟨lt_of_le_of_ne hL h₁.symm, lt_of_le_of_ne hR h₂⟩
  have hvol : volume (tube s) = ENNReal.ofReal (∫ z in (-s)..s, sectionArea s z) := by
    calc
      _ = volume (slab s) :=
        ((MeasurePreserving.symm coords coords_preserving).measure_preimage_equiv _).symm
      _ = _ := by
        rw [Measure.volume_eq_prod, Measure.prod_apply hmeas, lintegral_congr_ae hae,
          lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal,
          intervalIntegral.integral_of_le (neg_le_self hs.le), integral_Ioc_eq_integral_Ioo]
        · exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        · exact Filter.Eventually.of_forall hnn
  rw [hvol, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (neg_le_self hs.le)
    (fun z _ ↦ hnn z)), slice_integral hs]

private lemma isSteiner_lensPoly : IsSteinerPolynomial (tube nu) lensPoly := by
  intro t ht
  rw [tube_add ht, tube_volume (add_pos_of_nonneg_of_pos ht (by norm_num : 0 < nu))]
  simp [lensPoly]; ring

/--
Resolved false: Henk and Hernández Cifre (Theorem 1.3) constructed a three-dimensional convex body
with nonempty interior (a planar lens plus a small ball) whose Steiner polynomial has all roots with
real part greater than `-R`, violating `a₁ ≤ -R`; their Theorem 1.2 also gives a body in `ℝ^15` with
a root of positive real part. Source: M. A. Hernández Cifre (with M. Henk), in Konvexgeometrie,
Oberwolfach Reports 3 (2006), no. 56, p. 3328, Conjecture 1 (a conjecture posed earlier, after a
problem of Teissier; see the module note), DOI 10.4171/OWR/2006/56; resolution: M. Henk and M. A.
Hernández Cifre, Notes on the roots of Steiner polynomials, Rev. Mat. Iberoam. 24 (2008), 631-644,
arXiv:math/0703373, Theorem 1.3: there is K ∈ K³ (the body L + νB³, L a planar lens, ν > 0) such
that all real parts of the roots of f(K, B³, s) are greater than -R(K; B³); Theorem 1.2: a
2-tangential body in ℝ^15 whose Steiner polynomial has a root with positive real part,
https://arxiv.org/abs/math/0703373.
-/
public theorem steinerRootBounds_refuted : ¬ steinerRootBounds := by
  intro h
  obtain ⟨z, hz, hR⟩ := (h 3 (by decide) (tube nu) body_tube lensPoly isSteiner_lensPoly).1
  exact (not_lt_of_ge (hR.trans (neg_le_neg circum_body))) (root_bound hz)

end

end MathlibExt.Geometry.SteinerPolynomialRootBoundsOWR1394Problem001Wanted
