/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The incenter bisects the mixtilinear touch chord

The main result is `incenter_eq_midpoint_mixtilinear_touch_chord`: for a triangle in a
two-dimensional real Euclidean affine space, a circle of positive radius tangent to the two
side segments from vertex `0` (at points other than vertex `0`) and internally tangent to
the circumcircle has the incenter as the midpoint of its two touchpoints; moreover each
touchpoint is the unique intersection of its side line with the perpendicular to the
vertex–incenter line through the incenter. The proof is a vector computation in the basis of
unit vectors along the two sides from vertex `0`.

Sources: Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411 (2013),
§1.4, p. 12; Yufei Zhao, *Lemmas in Euclidean Geometry* (2007), Lemma 5,
https://yufeizhao.com/olympiad/geolemmas.pdf.
-/

@[expose] public section

open EuclideanGeometry
open scoped Affine RealInnerProductSpace

namespace MathlibExt.Geometry.MixtilinearTouchChord

/-- Squared distance from a point to a foot of a perpendicular on a line through two points,
via Pythagoras: with `F` on the line through `Q` and `R` and `A - F` orthogonal to the line
direction, `‖A - F‖² * ‖R - Q‖² = ‖A - Q‖² * ‖R - Q‖² - ⟪A - Q, R - Q⟫²`. -/
private theorem dist_foot_sq {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A Q R F : P)
    (hmem : F ∈ line[ℝ, Q, R]) (horth : ⟪A -ᵥ F, R -ᵥ Q⟫ = 0) :
    ‖A -ᵥ F‖ ^ 2 * ‖R -ᵥ Q‖ ^ 2 =
      ‖A -ᵥ Q‖ ^ 2 * ‖R -ᵥ Q‖ ^ 2 - ⟪A -ᵥ Q, R -ᵥ Q⟫ ^ 2 := by
  have hmem' : (F -ᵥ Q) +ᵥ Q ∈ line[ℝ, Q, R] := by
    rw [vsub_vadd]
    exact hmem
  obtain ⟨t, ht⟩ := vadd_left_mem_affineSpan_pair.mp hmem'
  have hAF : (A -ᵥ F) = (A -ᵥ Q) - t • (R -ᵥ Q) := by
    rw [← vsub_sub_vsub_cancel_right A F Q, ← ht]
  have ht_eq : t * ‖R -ᵥ Q‖ ^ 2 = ⟪A -ᵥ Q, R -ᵥ Q⟫ := by
    have horth2 := horth
    rw [hAF, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at horth2
    linarith
  have hAFQ : ⟪A -ᵥ F, F -ᵥ Q⟫ = 0 := by
    rw [← ht, real_inner_smul_right, horth, mul_zero]
  have hadd : (A -ᵥ Q) = (A -ᵥ F) + (F -ᵥ Q) := (vsub_add_vsub_cancel _ _ _).symm
  have hnorm := norm_add_sq_real (A -ᵥ F) (F -ᵥ Q)
  rw [← hadd, hAFQ] at hnorm
  have hFQ : ‖F -ᵥ Q‖ ^ 2 = t ^ 2 * ‖R -ᵥ Q‖ ^ 2 := by
    rw [← ht, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hFQ] at hnorm
  have hpyth : ‖A -ᵥ Q‖ ^ 2 = ‖A -ᵥ F‖ ^ 2 + t ^ 2 * ‖R -ᵥ Q‖ ^ 2 := by
    linear_combination hnorm
  have hIsq : ⟪A -ᵥ Q, R -ᵥ Q⟫ ^ 2 = (t * ‖R -ᵥ Q‖ ^ 2) ^ 2 := by rw [ht_eq]
  rw [hpyth, hIsq]
  ring

/-- Uniqueness of the perpendicular intersection on a side line: with `w`, `w₂` unit vectors
with inner product `c₀`, `Q - A = e • w` with `e ≠ 0`, `F - A = s • w` and
`I - A = μ • w + μ • w₂` where `s = 2 * μ` and `μ * (1 + c₀) ≠ 0`, the point `F` is the
unique point of the line through `A` and `Q` whose displacement from `I` is orthogonal to
`I - A`. -/
private theorem unique_perp_inter {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A I Q F : P) (w w₂ : V) (s μ e c₀ : ℝ)
    (hQ : Q -ᵥ A = e • w) (he : e ≠ 0)
    (hw : ‖w‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (hc₀ : ⟪w, w₂⟫ = c₀) (hc₀' : ⟪w₂, w⟫ = c₀)
    (hF : F -ᵥ A = s • w) (hI : I -ᵥ A = μ • w + μ • w₂)
    (hμ : μ * (1 + c₀) ≠ 0) (hsμ : s = 2 * μ) :
    ∀ p : P, (p ∈ line[ℝ, A, Q] ∧ ⟪p -ᵥ I, I -ᵥ A⟫ = 0) ↔ p = F := by
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hw₂w₂ : ⟪w₂, w₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
  intro p
  constructor
  · rintro ⟨hmem, hinner⟩
    have hmem' : (p -ᵥ A) +ᵥ A ∈ line[ℝ, A, Q] := by
      rw [vsub_vadd]
      exact hmem
    obtain ⟨t, ht⟩ := vadd_left_mem_affineSpan_pair.mp hmem'
    have hpA : p -ᵥ A = (t * e) • w := by rw [← ht, hQ, smul_smul]
    have hsub : (p -ᵥ A) - (I -ᵥ A) = p -ᵥ I := vsub_sub_vsub_cancel_right p I A
    have hexpand : ⟪p -ᵥ I, I -ᵥ A⟫ = μ * (1 + c₀) * (t * e - 2 * μ) := by
      rw [← hsub, hpA, hI]
      simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      rw [hww, hw₂w₂, hc₀, hc₀']
      ring
    rw [hexpand] at hinner
    have hte : t * e = s := by
      rcases mul_eq_zero.mp hinner with h | h
      · exact absurd h hμ
      · linarith [hsμ]
    calc p = (p -ᵥ A) +ᵥ A := (vsub_vadd _ _).symm
      _ = (F -ᵥ A) +ᵥ A := by rw [hpA, hF, hte]
      _ = F := vsub_vadd _ _
  · intro h
    rw [h]
    refine ⟨?_, ?_⟩
    · have hmem' : (F -ᵥ A) +ᵥ A ∈ line[ℝ, A, Q] :=
        vadd_left_mem_affineSpan_pair.mpr ⟨s / e, by rw [hQ, smul_smul,
          div_mul_cancel₀ _ he, hF]⟩
      rwa [vsub_vadd] at hmem'
    · have hFI : F -ᵥ I = (F -ᵥ A) - (I -ᵥ A) :=
        (vsub_sub_vsub_cancel_right F I A).symm
      rw [hFI, hF, hI]
      simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      rw [hww, hw₂w₂, hc₀, hc₀', hsμ]
      ring

/-- The incenter bisects the touch chord of the mixtilinear incircle at vertex `0`.
Let `t` be a nondegenerate triangle in a two-dimensional real Euclidean affine space.
A circle of positive radius tangent to the segments from vertex `0` to vertices `1` and `2`
at `X` and `Y`, neither equal to vertex `0`, and internally tangent to the circumcircle,
has `t.incenter` as the midpoint of `XY`. Moreover, `X` and `Y` are the unique intersections
of those side lines with the perpendicular to the vertex–incenter line through the incenter.

Sources: Paul Yiu, *Introduction to the Geometry of the Triangle*, version 13.0411 (2013),
§1.4, p. 12; Yufei Zhao, *Lemmas in Euclidean Geometry* (2007), Lemma 5,
https://yufeizhao.com/olympiad/geolemmas.pdf. -/
public theorem incenter_eq_midpoint_mixtilinear_touch_chord
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [FiniteDimensional ℝ V]
    (hDim : Module.finrank ℝ V = 2) (t : Affine.Triangle ℝ P) (ω : Sphere P) (X Y : P)
    (hRadius : 0 < ω.radius)
    (hXSegment : X ∈ affineSegment ℝ (t.points 0) (t.points 1))
    (hYSegment : Y ∈ affineSegment ℝ (t.points 0) (t.points 2))
    (hXNe : X ≠ t.points 0) (hYNe : Y ≠ t.points 0)
    (hXTangent : ω.IsTangentAt X line[ℝ, t.points 0, t.points 1])
    (hYTangent : ω.IsTangentAt Y line[ℝ, t.points 0, t.points 2])
    (hInternal : ω.IsIntTangent t.circumsphere) :
    t.incenter = midpoint ℝ X Y ∧
      (∀ p : P, (p ∈ line[ℝ, t.points 0, t.points 1] ∧
        ⟪(p -ᵥ t.incenter : V), t.incenter -ᵥ t.points 0⟫ = 0) ↔ p = X) ∧
      (∀ p : P, (p ∈ line[ℝ, t.points 0, t.points 2] ∧
        ⟪(p -ᵥ t.incenter : V), t.incenter -ᵥ t.points 0⟫ = 0) ↔ p = Y)
    := by
  have h01' : t.points 0 ≠ t.points 1 :=
    fun h => (by decide : (0 : Fin 3) ≠ 1) (t.independent.injective h)
  have h02' : t.points 0 ≠ t.points 2 :=
    fun h => (by decide : (0 : Fin 3) ≠ 2) (t.independent.injective h)
  have h12' : t.points 1 ≠ t.points 2 :=
    fun h => (by decide : (1 : Fin 3) ≠ 2) (t.independent.injective h)
  set A : P := t.points 0 with hAdef
  set B : P := t.points 1 with hBdef
  set C : P := t.points 2 with hCdef
  set e₀ : ℝ := dist B C with he₀def
  set e₁ : ℝ := dist A C with he₁def
  set e₂ : ℝ := dist A B with he₂def
  have he₀pos : 0 < e₀ := by rw [he₀def]; exact dist_pos.mpr h12'
  have he₁pos : 0 < e₁ := by rw [he₁def]; exact dist_pos.mpr h02'
  have he₂pos : 0 < e₂ := by rw [he₂def]; exact dist_pos.mpr h01'
  have he₀ne : e₀ ≠ 0 := ne_of_gt he₀pos
  have he₁ne : e₁ ≠ 0 := ne_of_gt he₁pos
  have he₂ne : e₂ ≠ 0 := ne_of_gt he₂pos
  have hXYlen : dist A X = dist A Y :=
    Sphere.IsTangentAt.dist_eq_of_mem_of_mem hXTangent hYTangent
      (left_mem_affineSpan_pair _ _ _) (left_mem_affineSpan_pair _ _ _)
  set s : ℝ := dist A X with hsdef
  have hspos : 0 < s := by rw [hsdef]; exact dist_pos.mpr hXNe.symm
  have hYlen : dist A Y = s := hXYlen.symm
  have hYlen_pos : 0 < dist A Y := dist_pos.mpr hYNe.symm
  have hsne : s ≠ 0 := by rw [← hYlen]; exact ne_of_gt hYlen_pos
  set u : V := (e₂⁻¹) • (B -ᵥ A) with hudef
  set v : V := (e₁⁻¹) • (C -ᵥ A) with hvdef
  have hBu : B -ᵥ A = e₂ • u := by
    rw [hudef, smul_smul, mul_inv_cancel₀ he₂ne, one_smul]
  have hCu : C -ᵥ A = e₁ • v := by
    rw [hvdef, smul_smul, mul_inv_cancel₀ he₁ne, one_smul]
  have hBe : ‖B -ᵥ A‖ = e₂ := by rw [he₂def, dist_eq_norm_vsub']
  have hCe : ‖C -ᵥ A‖ = e₁ := by rw [he₁def, dist_eq_norm_vsub']
  have hu_norm : ‖u‖ = 1 := by
    rw [hudef, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (le_of_lt he₂pos)), hBe, inv_mul_cancel₀ he₂ne]
  have hv_norm : ‖v‖ = 1 := by
    rw [hvdef, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (le_of_lt he₁pos)), hCe, inv_mul_cancel₀ he₁ne]
  have hXv : X -ᵥ A = s • u := by
    simp only [affineSegment, Set.mem_image, Set.mem_Icc] at hXSegment
    obtain ⟨r, ⟨hr0, -⟩, hXr⟩ := hXSegment
    have hXr2 : X -ᵥ A = r • (B -ᵥ A) := by
      rw [← hXr, AffineMap.lineMap_apply, vadd_vsub]
    have hreu : X -ᵥ A = (r * e₂) • u := by rw [hXr2, hBu, smul_smul]
    have hsr : s = r * e₂ := by
      have hsn : s = ‖X -ᵥ A‖ := by rw [hsdef, dist_eq_norm_vsub']
      rw [hsn, hreu, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hr0 (le_of_lt he₂pos))]
    rw [hreu, ← hsr]
  have hYv : Y -ᵥ A = s • v := by
    simp only [affineSegment, Set.mem_image, Set.mem_Icc] at hYSegment
    obtain ⟨r, ⟨hr0, -⟩, hYr⟩ := hYSegment
    have hYr2 : Y -ᵥ A = r • (C -ᵥ A) := by
      rw [← hYr, AffineMap.lineMap_apply, vadd_vsub]
    have hreu : Y -ᵥ A = (r * e₁) • v := by rw [hYr2, hCu, smul_smul]
    have hsr : s = r * e₁ := by
      have hsn : s = ‖Y -ᵥ A‖ := by rw [← hYlen, dist_eq_norm_vsub']
      rw [hsn, hreu, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hr0 (le_of_lt he₁pos))]
    rw [hreu, ← hsr]
  set c₀ : ℝ := ⟪u, v⟫ with hc₀def
  have hLIpair : LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
    have hLI := (affineIndependent_iff_linearIndependent_vsub ℝ t.points 0).mp t.independent
    have hinj : Function.Injective
        (![⟨1, by decide⟩, ⟨2, by decide⟩] : Fin 2 → { x : Fin 3 // x ≠ 0 }) := by decide
    have hcomp := hLI.comp
      (![⟨1, by decide⟩, ⟨2, by decide⟩] : Fin 2 → { x : Fin 3 // x ≠ 0 }) hinj
    have heq : (fun i : { x : Fin 3 // x ≠ 0 } => t.points i -ᵥ t.points 0) ∘
        (![⟨1, by decide⟩, ⟨2, by decide⟩] : Fin 2 → { x : Fin 3 // x ≠ 0 }) =
        ![t.points 1 -ᵥ t.points 0, t.points 2 -ᵥ t.points 0] := by
      funext i
      fin_cases i <;> rfl
    rwa [heq, ← hBdef, ← hCdef, ← hAdef] at hcomp
  have huv : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have e1 : (a * e₂⁻¹) • (e₂ • u) = a • u := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ he₂ne, mul_one]
    have e2 : (b * e₁⁻¹) • (e₁ • v) = b • v := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ he₁ne, mul_one]
    have h2 : (a * e₂⁻¹) • (B -ᵥ A) + (b * e₁⁻¹) • (C -ᵥ A) = 0 := by
      rw [hBu, hCu, e1, e2]
      exact hab
    rw [LinearIndependent.pair_iff] at hLIpair
    obtain ⟨ha, hb⟩ := hLIpair _ _ h2
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.mp ha with h | h
      · exact h
      · exact absurd h (inv_ne_zero he₂ne)
    · rcases mul_eq_zero.mp hb with h | h
      · exact h
      · exact absurd h (inv_ne_zero he₁ne)
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ V := by
    rw [Fintype.card_fin]
    exact hDim.symm
  set b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank huv hcard with hbdef
  have hb0 : b 0 = u := by simp [hbdef, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b 1 = v := by simp [hbdef, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hexcoord : ∀ w : V, ∃ p q : ℝ, w = p • u + q • v := by
    intro w
    have h := b.sum_repr w
    rw [Fin.sum_univ_two, hb0, hb1] at h
    exact ⟨_, _, h.symm⟩
  have huvpair := LinearIndependent.pair_iff.mp huv
  have hune : u ≠ v := by
    intro hcon
    have h0 : (1 : ℝ) • u + (-1 : ℝ) • v = 0 := by
      rw [hcon, ← add_smul, add_neg_cancel, zero_smul]
    exact one_ne_zero (huvpair 1 (-1) h0).1
  have huneg : u ≠ -v := by
    intro hcon
    have h0 : (1 : ℝ) • u + (1 : ℝ) • v = 0 := by
      rw [hcon, one_smul, one_smul, neg_add_cancel]
    exact one_ne_zero (huvpair 1 1 h0).1
  have hc₀lt : c₀ < 1 := by
    have huv0 : u - v ≠ 0 := sub_ne_zero.mpr hune
    have hpos : 0 < ‖u - v‖ ^ 2 := pow_pos (norm_pos_iff.mpr huv0) 2
    rw [norm_sub_sq_real, hu_norm, hv_norm, ← hc₀def] at hpos
    linarith
  have hc₀gt : -1 < c₀ := by
    have huvadd0 : u + v ≠ 0 := fun h => huneg (eq_neg_of_add_eq_zero_left h)
    have hpos : 0 < ‖u + v‖ ^ 2 := pow_pos (norm_pos_iff.mpr huvadd0) 2
    rw [norm_add_sq_real, hu_norm, hv_norm, ← hc₀def] at hpos
    linarith
  have h1c0 : (1 : ℝ) + c₀ ≠ 0 := ne_of_gt (by linarith)
  have hc0sq : c₀ ^ 2 < 1 := by
    have g1 : (0 : ℝ) < 1 - c₀ := sub_pos.mpr hc₀lt
    have g2 : (0 : ℝ) < 1 + c₀ := by linarith
    nlinarith [mul_pos g1 g2]
  have hσne : (1 : ℝ) - c₀ ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr hc0sq)
  have hc₀comm : ⟪v, u⟫ = c₀ := by rw [real_inner_comm, ← hc₀def]
  set O : P := ω.center with hOdef
  set r : ℝ := ω.radius with hrdef
  have hrpos : 0 < r := by rw [hrdef]; exact hRadius
  obtain ⟨p, q, hpq⟩ := hexcoord (O -ᵥ A)
  have hXu : ⟪X -ᵥ O, u⟫ = 0 := by
    have hA := hXTangent.inner_right_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A B)
    have hAX : A -ᵥ X = (-s) • u := by
      rw [(neg_vsub_eq_vsub_rev X A).symm, hXv, ← neg_smul]
    rw [hAX, real_inner_smul_right] at hA
    rcases mul_eq_zero.mp hA with h | h
    · exact absurd (neg_eq_zero.mp h) hsne
    · exact h
  have hYu : ⟪Y -ᵥ O, v⟫ = 0 := by
    have hA := hYTangent.inner_right_eq_zero_of_mem (left_mem_affineSpan_pair ℝ A C)
    have hAY : A -ᵥ Y = (-s) • v := by
      rw [(neg_vsub_eq_vsub_rev Y A).symm, hYv, ← neg_smul]
    rw [hAY, real_inner_smul_right] at hA
    rcases mul_eq_zero.mp hA with h | h
    · exact absurd (neg_eq_zero.mp h) hsne
    · exact h
  have hOu : ⟪O -ᵥ A, u⟫ = s := by
    have hsub : (O -ᵥ A) = (O -ᵥ X) + (X -ᵥ A) := (vsub_add_vsub_cancel _ _ _).symm
    have hOX : O -ᵥ X = -(X -ᵥ O) := (neg_vsub_eq_vsub_rev _ _).symm
    rw [hsub, hOX, inner_add_left, inner_neg_left, hXu, neg_zero, zero_add, hXv,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hOv : ⟪O -ᵥ A, v⟫ = s := by
    have hsub : (O -ᵥ A) = (O -ᵥ Y) + (Y -ᵥ A) := (vsub_add_vsub_cancel _ _ _).symm
    have hOY : O -ᵥ Y = -(Y -ᵥ O) := (neg_vsub_eq_vsub_rev _ _).symm
    rw [hsub, hOY, inner_add_left, inner_neg_left, hYu, neg_zero, zero_add, hYv,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have eOu1 : ⟪p • u, u⟫ = p := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have eOu2 : ⟪q • v, u⟫ = q * c₀ := by rw [real_inner_smul_left, hc₀comm]
  have eOv1 : ⟪p • u, v⟫ = p * c₀ := by rw [real_inner_smul_left, ← hc₀def]
  have eOv2 : ⟪q • v, v⟫ = q := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  rw [hpq, inner_add_left, eOu1, eOu2] at hOu
  rw [hpq, inner_add_left, eOv1, eOv2] at hOv
  have hpq_eq : p = q := by
    have hsub : (p - q) * (1 - c₀) = 0 := by linear_combination hOu - hOv
    have h1c : (1 : ℝ) - c₀ ≠ 0 := ne_of_gt (sub_pos.mpr hc₀lt)
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · exact absurd h h1c
  set lam : ℝ := s / (1 + c₀) with hlamdef
  have hlam : lam * (1 + c₀) = s := by rw [hlamdef, div_mul_cancel₀ _ h1c0]
  have hsq_lam : (lam * (1 + c₀)) ^ 2 = s ^ 2 := by rw [hlam]
  have hp_lam : p = lam := by
    rw [← hpq_eq] at hOu
    have hpeq : p * (1 + c₀) = s := by linear_combination hOu
    rw [hlamdef, eq_div_iff h1c0]
    exact hpeq
  have hO : O -ᵥ A = lam • u + lam • v := by rw [hpq, hp_lam, ← hpq_eq, hp_lam]
  have hXmem : X ∈ ω := hXTangent.mem_sphere
  have hreq : r = dist X O := by
    rw [hrdef, hOdef]
    exact (mem_sphere.1 hXmem).symm
  have hexpand_r : r ^ 2 = (lam - s) ^ 2 + 2 * (lam - s) * lam * c₀ + lam ^ 2 := by
    have hsub : (O -ᵥ A) - (X -ᵥ A) = O -ᵥ X := vsub_sub_vsub_cancel_right O X A
    rw [hO, hXv] at hsub
    have hOX : O -ᵥ X = (lam - s) • u + lam • v := by
      rw [← hsub, sub_smul]
      abel
    have hrr : r ^ 2 = ‖O -ᵥ X‖ ^ 2 := by rw [hreq, dist_eq_norm_vsub']
    have n1 : ‖(lam - s) • u‖ ^ 2 = (lam - s) ^ 2 := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have n2 : ‖lam • v‖ ^ 2 = lam ^ 2 := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have n3 : ⟪(lam - s) • u, lam • v⟫ = (lam - s) * lam * c₀ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← hc₀def]
      ring
    rw [hrr, hOX, norm_add_sq_real, n1, n2, n3]
    ring
  have hr2 : r ^ 2 * (1 + c₀) ^ 2 = s ^ 2 * (1 - c₀ ^ 2) := by
    rw [hexpand_r, hlamdef]
    field_simp
    ring
  have hcos : e₀ ^ 2 = e₁ ^ 2 + e₂ ^ 2 - 2 * e₁ * e₂ * c₀ := by
    have hCB : C -ᵥ B = (C -ᵥ A) - (B -ᵥ A) := (vsub_sub_vsub_cancel_right C B A).symm
    have he0 : e₀ ^ 2 = ‖C -ᵥ B‖ ^ 2 := by rw [he₀def, dist_eq_norm_vsub']
    have n1 : ‖e₁ • v‖ ^ 2 = e₁ ^ 2 := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt he₁pos)]
    have n2 : ‖e₂ • u‖ ^ 2 = e₂ ^ 2 := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (le_of_lt he₂pos)]
    have n3 : ⟪e₁ • v, e₂ • u⟫ = e₁ * e₂ * c₀ := by
      rw [real_inner_smul_left, real_inner_smul_right, hc₀comm]
      ring
    rw [he0, hCB, hCu, hBu, norm_sub_sq_real, n1, n2, n3]
    ring
  set Oc : P := t.circumcenter with hOcdef
  set R : ℝ := t.circumradius with hRdef
  have hAmem : A ∈ t.circumsphere := by
    rw [hAdef]; exact t.mem_circumsphere 0
  have hBmem : B ∈ t.circumsphere := by
    rw [hBdef]; exact t.mem_circumsphere 1
  have hCmem : C ∈ t.circumsphere := by
    rw [hCdef]; exact t.mem_circumsphere 2
  have hRnonneg : 0 ≤ R := by
    rw [hRdef]
    exact Sphere.radius_nonneg_of_mem hAmem
  have hRA : dist Oc A = R := by
    rw [hOcdef, hRdef]; exact mem_sphere'.1 hAmem
  have hRB : dist Oc B = R := by
    rw [hOcdef, hRdef]; exact mem_sphere'.1 hBmem
  have hRC : dist Oc C = R := by
    rw [hOcdef, hRdef]; exact mem_sphere'.1 hCmem
  obtain ⟨α, β, hαβ⟩ := hexcoord (Oc -ᵥ A)
  have hOcA : ‖Oc -ᵥ A‖ ^ 2 = R ^ 2 := by
    have h := hRA
    rw [dist_eq_norm_vsub] at h
    rw [h]
  have hOcB : ‖Oc -ᵥ B‖ ^ 2 = R ^ 2 := by
    have h := hRB
    rw [dist_eq_norm_vsub] at h
    rw [h]
  have hOcC : ‖Oc -ᵥ C‖ ^ 2 = R ^ 2 := by
    have h := hRC
    rw [dist_eq_norm_vsub] at h
    rw [h]
  have hOcBv : Oc -ᵥ B = (α - e₂) • u + β • v := by
    have hsub : (Oc -ᵥ A) - (B -ᵥ A) = Oc -ᵥ B := vsub_sub_vsub_cancel_right Oc B A
    rw [hαβ, hBu] at hsub
    rw [← hsub, sub_smul]
    abel
  have hOcCv : Oc -ᵥ C = α • u + (β - e₁) • v := by
    have hsub : (Oc -ᵥ A) - (C -ᵥ A) = Oc -ᵥ C := vsub_sub_vsub_cancel_right Oc C A
    rw [hαβ, hCu] at hsub
    rw [← hsub, sub_smul]
    abel
  have nOcA : ‖Oc -ᵥ A‖ ^ 2 = α ^ 2 + 2 * α * β * c₀ + β ^ 2 := by
    have n1 : ‖α • u‖ ^ 2 = α ^ 2 := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have n2 : ‖β • v‖ ^ 2 = β ^ 2 := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have n3 : ⟪α • u, β • v⟫ = α * β * c₀ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← hc₀def]
      ring
    rw [hαβ, norm_add_sq_real, n1, n2, n3]
    ring
  have nOcB : ‖Oc -ᵥ B‖ ^ 2 = (α - e₂) ^ 2 + 2 * (α - e₂) * β * c₀ + β ^ 2 := by
    have n1 : ‖(α - e₂) • u‖ ^ 2 = (α - e₂) ^ 2 := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have n2 : ‖β • v‖ ^ 2 = β ^ 2 := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have n3 : ⟪(α - e₂) • u, β • v⟫ = (α - e₂) * β * c₀ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← hc₀def]
      ring
    rw [hOcBv, norm_add_sq_real, n1, n2, n3]
    ring
  have nOcC : ‖Oc -ᵥ C‖ ^ 2 = α ^ 2 + 2 * α * (β - e₁) * c₀ + (β - e₁) ^ 2 := by
    have n1 : ‖α • u‖ ^ 2 = α ^ 2 := by
      rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have n2 : ‖(β - e₁) • v‖ ^ 2 = (β - e₁) ^ 2 := by
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have n3 : ⟪α • u, (β - e₁) • v⟫ = α * (β - e₁) * c₀ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← hc₀def]
      ring
    rw [hOcCv, norm_add_sq_real, n1, n2, n3]
    ring
  have heq1 : α + β * c₀ = e₂ / 2 := by
    have hBB : ‖Oc -ᵥ B‖ ^ 2 = ‖Oc -ᵥ A‖ ^ 2 := by rw [hOcB, hOcA]
    rw [nOcB, nOcA] at hBB
    have hlin : 2 * e₂ * (α + β * c₀) = e₂ ^ 2 := by linear_combination -hBB
    rw [eq_div_iff (by norm_num)]
    have h2 : ((α + β * c₀) * 2) * e₂ = e₂ * e₂ := by linear_combination hlin
    exact mul_right_cancel₀ he₂ne h2
  have heq2 : β + α * c₀ = e₁ / 2 := by
    have hCC : ‖Oc -ᵥ C‖ ^ 2 = ‖Oc -ᵥ A‖ ^ 2 := by rw [hOcC, hOcA]
    rw [nOcC, nOcA] at hCC
    have hlin : 2 * e₁ * (β + α * c₀) = e₁ ^ 2 := by linear_combination -hCC
    rw [eq_div_iff (by norm_num)]
    have h2 : ((β + α * c₀) * 2) * e₁ = e₁ * e₁ := by linear_combination hlin
    exact mul_right_cancel₀ he₁ne h2
  have hα : α * (1 - c₀ ^ 2) = (e₂ - e₁ * c₀) / 2 := by
    linear_combination heq1 - c₀ * heq2
  have hβ : β * (1 - c₀ ^ 2) = (e₁ - e₂ * c₀) / 2 := by
    linear_combination heq2 - c₀ * heq1
  set A2 : ℝ := 2 * (1 - c₀ ^ 2) * α with hA2def
  set B2 : ℝ := 2 * (1 - c₀ ^ 2) * β with hB2def
  have hA2 : A2 = e₂ - e₁ * c₀ := by rw [hA2def]; linear_combination 2 * hα
  have hB2 : B2 = e₁ - e₂ * c₀ := by rw [hB2def]; linear_combination 2 * hβ
  have hR2 : R ^ 2 * (2 * (1 - c₀ ^ 2)) ^ 2 = (1 - c₀ ^ 2) * e₀ ^ 2 := by
    have hexpand : R ^ 2 = α ^ 2 + 2 * α * β * c₀ + β ^ 2 := by
      rw [← hOcA, nOcA]
    have hstep : R ^ 2 * (2 * (1 - c₀ ^ 2)) ^ 2 =
        A2 ^ 2 + B2 ^ 2 + 2 * A2 * B2 * c₀ := by
      rw [hexpand, hA2def, hB2def]
      ring
    rw [hstep, hA2, hB2, hcos]
    ring
  have hR2' : R ^ 2 * (4 * (1 - c₀ ^ 2)) = e₀ ^ 2 := by
    have h : (R ^ 2 * (4 * (1 - c₀ ^ 2))) * (1 - c₀ ^ 2) =
        e₀ ^ 2 * (1 - c₀ ^ 2) := by
      linear_combination hR2
    exact mul_right_cancel₀ hσne h
  have hαβsum : (α + β) * 2 * (1 + c₀) = e₁ + e₂ := by
    have hsum : (α + β) * (1 - c₀ ^ 2) = (e₁ + e₂) * (1 - c₀) / 2 := by
      linear_combination hα + hβ
    have hmul : ((α + β) * 2 * (1 + c₀)) * (1 - c₀ ^ 2) =
        (e₁ + e₂) * (1 - c₀ ^ 2) := by
      linear_combination (2 * (1 + c₀)) * hsum
    exact mul_right_cancel₀ hσne hmul
  have hdist : dist O Oc = R - r := by
    rw [hOdef, hOcdef, hrdef, hRdef]
    exact Sphere.IsIntTangent.dist_center hInternal
  have hRr : 2 * R * r * (1 + c₀) = e₀ * s := by
    have hsq : (2 * R * r * (1 + c₀)) ^ 2 = (e₀ * s) ^ 2 := by
      have hcalc : (1 - c₀ ^ 2) * (2 * R * r * (1 + c₀)) ^ 2 =
          (1 - c₀ ^ 2) * (e₀ * s) ^ 2 := by
        have e1 : (1 - c₀ ^ 2) * (2 * R * r * (1 + c₀)) ^ 2 =
            (R ^ 2 * (4 * (1 - c₀ ^ 2))) * (r ^ 2 * (1 + c₀) ^ 2) := by ring
        rw [e1, hR2', hr2]
        ring
      exact mul_left_cancel₀ hσne hcalc
    have h1c0pos : (0 : ℝ) < 1 + c₀ := by linarith
    have hL : 0 ≤ 2 * R * r * (1 + c₀) := by positivity
    have hR : 0 ≤ e₀ * s := by positivity
    exact (sq_eq_sq₀ hL hR).mp hsq
  have hE'' : 2 * lam ^ 2 * (1 + c₀) - 2 * lam * (α + β) * (1 + c₀) + 2 * R * r -
      r ^ 2 = 0 := by
    have hsub : O -ᵥ Oc = (O -ᵥ A) - (Oc -ᵥ A) :=
      (vsub_sub_vsub_cancel_right O Oc A).symm
    have hnorm : ‖O -ᵥ Oc‖ ^ 2 =
        ‖O -ᵥ A‖ ^ 2 - 2 * ⟪O -ᵥ A, Oc -ᵥ A⟫ + ‖Oc -ᵥ A‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real]
    have nOA : ‖O -ᵥ A‖ ^ 2 = 2 * lam ^ 2 * (1 + c₀) := by
      have n1 : ‖lam • u‖ ^ 2 = lam ^ 2 := by
        rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
      have n2 : ‖lam • v‖ ^ 2 = lam ^ 2 := by
        rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs]
      have n3 : ⟪lam • u, lam • v⟫ = lam * lam * c₀ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← hc₀def]
        ring
      rw [hO, norm_add_sq_real, n1, n2, n3]
      ring
    have m1 : ⟪lam • u, α • u⟫ = lam * α := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hu_norm, one_pow, mul_one]
    have m2 : ⟪lam • u, β • v⟫ = lam * β * c₀ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← hc₀def]
      ring
    have m3 : ⟪lam • v, α • u⟫ = lam * α * c₀ := by
      rw [real_inner_smul_left, real_inner_smul_right, hc₀comm]
      ring
    have m4 : ⟪lam • v, β • v⟫ = lam * β := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hv_norm, one_pow, mul_one]
    have nInner : ⟪O -ᵥ A, Oc -ᵥ A⟫ = lam * (α + β) * (1 + c₀) := by
      rw [hO, hαβ, inner_add_left, inner_add_right, inner_add_right, m1, m2, m3, m4]
      ring
    have hdsq : ‖O -ᵥ Oc‖ ^ 2 = (R - r) ^ 2 := by
      have h := hdist
      rw [dist_eq_norm_vsub] at h
      rw [h]
    rw [hnorm, nOA, hOcA, nInner] at hdsq
    linear_combination hdsq
  have hE2 : s * (1 + c₀) * ((1 + c₀) * s - ((e₁ + e₂) - e₀)) = 0 := by
    linear_combination (1 + c₀) ^ 2 * hE'' - 2 * (1 + c₀) * hsq_lam +
      2 * (α + β) * (1 + c₀) ^ 2 * hlam - (1 + c₀) * hRr + hr2 +
      s * (1 + c₀) * hαβsum
  have hs1c0 : (1 + c₀) * s = (e₁ + e₂) - e₀ := by
    have hne1 : s * (1 + c₀) ≠ 0 := mul_ne_zero hsne h1c0
    have hX : (1 + c₀) * s - ((e₁ + e₂) - e₀) = 0 := by
      rcases mul_eq_zero.mp hE2 with h | h
      · exact absurd h hne1
      · exact h
    linarith
  have hs_eq : s * (e₀ + e₁ + e₂) = 2 * e₁ * e₂ := by
    have hmul : (s * (e₀ + e₁ + e₂)) * (1 + c₀) = (2 * e₁ * e₂) * (1 + c₀) := by
      linear_combination (e₀ + e₁ + e₂) * hs1c0 - hcos
    exact mul_right_cancel₀ h1c0 hmul
  have heAB : ‖A -ᵥ B‖ = e₂ := by rw [he₂def, dist_eq_norm_vsub]
  have heAC : ‖A -ᵥ C‖ = e₁ := by rw [he₁def, dist_eq_norm_vsub]
  have heBC : ‖B -ᵥ C‖ = e₀ := by rw [he₀def, dist_eq_norm_vsub]
  have heCB : ‖C -ᵥ B‖ = e₀ := by rw [he₀def, dist_eq_norm_vsub']
  have hcompl0 : ({0}ᶜ : Set (Fin 3)) = {1, 2} := by ext x; fin_cases x <;> decide
  have hcompl1 : ({1}ᶜ : Set (Fin 3)) = {0, 2} := by ext x; fin_cases x <;> decide
  have hcompl2 : ({2}ᶜ : Set (Fin 3)) = {0, 1} := by ext x; fin_cases x <;> decide
  have hspan0 : affineSpan ℝ (Set.range (t.faceOpposite 0).points) = line[ℝ, B, C] := by
    rw [Affine.Simplex.range_faceOpposite_points, hcompl0, Set.image_insert_eq,
      Set.image_singleton, ← hBdef, ← hCdef]
  have hspan1 : affineSpan ℝ (Set.range (t.faceOpposite 1).points) = line[ℝ, A, C] := by
    rw [Affine.Simplex.range_faceOpposite_points, hcompl1, Set.image_insert_eq,
      Set.image_singleton, ← hAdef, ← hCdef]
  have hspan2 : affineSpan ℝ (Set.range (t.faceOpposite 2).points) = line[ℝ, A, B] := by
    rw [Affine.Simplex.range_faceOpposite_points, hcompl2, Set.image_insert_eq,
      Set.image_singleton, ← hAdef, ← hBdef]
  have hF0mem : t.altitudeFoot 0 ∈ line[ℝ, B, C] := by
    rw [← hspan0]
    exact t.altitudeFoot_mem_affineSpan_faceOpposite 0
  have hF1mem : t.altitudeFoot 1 ∈ line[ℝ, A, C] := by
    rw [← hspan1]
    exact t.altitudeFoot_mem_affineSpan_faceOpposite 1
  have hF2mem : t.altitudeFoot 2 ∈ line[ℝ, A, B] := by
    rw [← hspan2]
    exact t.altitudeFoot_mem_affineSpan_faceOpposite 2
  have hF0orth : ⟪A -ᵥ t.altitudeFoot 0, C -ᵥ B⟫ = 0 := by
    have hmem : (C -ᵥ B) ∈ line[ℝ, B, C].direction := by
      rw [direction_affineSpan]
      exact vsub_rev_mem_vectorSpan_pair ℝ B C
    have horthmem : t.altitudeFoot 0 -ᵥ A ∈ line[ℝ, B, C].directionᗮ := by
      rw [← hspan0]
      exact EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal _ _
    have h0 : ⟪C -ᵥ B, t.altitudeFoot 0 -ᵥ A⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem horthmem
    have e1 : A -ᵥ t.altitudeFoot 0 = -(t.altitudeFoot 0 -ᵥ A) :=
      (neg_vsub_eq_vsub_rev _ _).symm
    rw [e1, inner_neg_left, real_inner_comm, h0, neg_zero]
  have hF1orth : ⟪B -ᵥ t.altitudeFoot 1, C -ᵥ A⟫ = 0 := by
    have hmem : (C -ᵥ A) ∈ line[ℝ, A, C].direction := by
      rw [direction_affineSpan]
      exact vsub_rev_mem_vectorSpan_pair ℝ A C
    have horthmem : t.altitudeFoot 1 -ᵥ B ∈ line[ℝ, A, C].directionᗮ := by
      rw [← hspan1]
      exact EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal _ _
    have h0 : ⟪C -ᵥ A, t.altitudeFoot 1 -ᵥ B⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem horthmem
    have e1 : B -ᵥ t.altitudeFoot 1 = -(t.altitudeFoot 1 -ᵥ B) :=
      (neg_vsub_eq_vsub_rev _ _).symm
    rw [e1, inner_neg_left, real_inner_comm, h0, neg_zero]
  have hF2orth : ⟪C -ᵥ t.altitudeFoot 2, B -ᵥ A⟫ = 0 := by
    have hmem : (B -ᵥ A) ∈ line[ℝ, A, B].direction := by
      rw [direction_affineSpan]
      exact vsub_rev_mem_vectorSpan_pair ℝ A B
    have horthmem : t.altitudeFoot 2 -ᵥ C ∈ line[ℝ, A, B].directionᗮ := by
      rw [← hspan2]
      exact EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal _ _
    have h0 : ⟪B -ᵥ A, t.altitudeFoot 2 -ᵥ C⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem horthmem
    have e1 : C -ᵥ t.altitudeFoot 2 = -(t.altitudeFoot 2 -ᵥ C) :=
      (neg_vsub_eq_vsub_rev _ _).symm
    rw [e1, inner_neg_left, real_inner_comm, h0, neg_zero]
  have hh0 : t.height 0 = ‖A -ᵥ t.altitudeFoot 0‖ := by
    change dist (t.points 0) (t.altitudeFoot 0) = _
    rw [dist_eq_norm_vsub, hAdef]
  have hh1 : t.height 1 = ‖B -ᵥ t.altitudeFoot 1‖ := by
    change dist (t.points 1) (t.altitudeFoot 1) = _
    rw [dist_eq_norm_vsub, hBdef]
  have hh2 : t.height 2 = ‖C -ᵥ t.altitudeFoot 2‖ := by
    change dist (t.points 2) (t.altitudeFoot 2) = _
    rw [dist_eq_norm_vsub, hCdef]
  have hpol0 : ⟪A -ᵥ B, C -ᵥ B⟫ = (e₂ ^ 2 + e₀ ^ 2 - e₁ ^ 2) / 2 := by
    have hsub : A -ᵥ C = (A -ᵥ B) + (B -ᵥ C) := (vsub_add_vsub_cancel _ _ _).symm
    have hexpand : ‖A -ᵥ C‖ ^ 2 =
        ‖A -ᵥ B‖ ^ 2 + 2 * ⟪A -ᵥ B, B -ᵥ C⟫ + ‖B -ᵥ C‖ ^ 2 := by
      rw [hsub, norm_add_sq_real]
    rw [heAC, heAB, heBC] at hexpand
    have hneg : ⟪A -ᵥ B, B -ᵥ C⟫ = -⟪A -ᵥ B, C -ᵥ B⟫ := by
      have e : B -ᵥ C = -(C -ᵥ B) := (neg_vsub_eq_vsub_rev _ _).symm
      rw [e, inner_neg_right]
    rw [hneg] at hexpand
    rw [eq_div_iff (by norm_num)]
    linear_combination hexpand
  have hpol1 : ⟪B -ᵥ A, C -ᵥ A⟫ = (e₁ ^ 2 + e₂ ^ 2 - e₀ ^ 2) / 2 := by
    have hsub : C -ᵥ B = (C -ᵥ A) + (A -ᵥ B) := (vsub_add_vsub_cancel _ _ _).symm
    have hexpand : ‖C -ᵥ B‖ ^ 2 =
        ‖C -ᵥ A‖ ^ 2 + 2 * ⟪C -ᵥ A, A -ᵥ B⟫ + ‖A -ᵥ B‖ ^ 2 := by
      rw [hsub, norm_add_sq_real]
    rw [heCB, hCe, heAB] at hexpand
    have hneg1 : ⟪C -ᵥ A, A -ᵥ B⟫ = -⟪B -ᵥ A, C -ᵥ A⟫ := by
      have e : A -ᵥ B = -(B -ᵥ A) := (neg_vsub_eq_vsub_rev _ _).symm
      rw [real_inner_comm, e, inner_neg_left]
    rw [hneg1] at hexpand
    rw [eq_div_iff (by norm_num)]
    linear_combination hexpand
  have hpol2 : ⟪C -ᵥ A, B -ᵥ A⟫ = (e₁ ^ 2 + e₂ ^ 2 - e₀ ^ 2) / 2 := by
    have hsub : C -ᵥ B = (C -ᵥ A) + (A -ᵥ B) := (vsub_add_vsub_cancel _ _ _).symm
    have hexpand : ‖C -ᵥ B‖ ^ 2 =
        ‖C -ᵥ A‖ ^ 2 + 2 * ⟪C -ᵥ A, A -ᵥ B⟫ + ‖A -ᵥ B‖ ^ 2 := by
      rw [hsub, norm_add_sq_real]
    rw [heCB, hCe, heAB] at hexpand
    have hneg2 : ⟪C -ᵥ A, A -ᵥ B⟫ = -⟪C -ᵥ A, B -ᵥ A⟫ := by
      have e : A -ᵥ B = -(B -ᵥ A) := (neg_vsub_eq_vsub_rev _ _).symm
      rw [e, inner_neg_right]
    rw [hneg2] at hexpand
    rw [eq_div_iff (by norm_num)]
    linear_combination hexpand
  have hH0 : (t.height 0) ^ 2 * e₀ ^ 2 =
      (4 * e₂ ^ 2 * e₀ ^ 2 - (e₂ ^ 2 + e₀ ^ 2 - e₁ ^ 2) ^ 2) / 4 := by
    have hfoot := dist_foot_sq A B C (t.altitudeFoot 0) hF0mem hF0orth
    rw [← hh0, heCB, heAB, hpol0] at hfoot
    linear_combination hfoot
  have hH1 : (t.height 1) ^ 2 * e₁ ^ 2 =
      (4 * e₂ ^ 2 * e₁ ^ 2 - (e₂ ^ 2 + e₁ ^ 2 - e₀ ^ 2) ^ 2) / 4 := by
    have hfoot := dist_foot_sq B A C (t.altitudeFoot 1) hF1mem hF1orth
    rw [← hh1, hCe, hBe, hpol1] at hfoot
    linear_combination hfoot
  have hH2 : (t.height 2) ^ 2 * e₂ ^ 2 =
      (4 * e₁ ^ 2 * e₂ ^ 2 - (e₁ ^ 2 + e₂ ^ 2 - e₀ ^ 2) ^ 2) / 4 := by
    have hfoot := dist_foot_sq C A B (t.altitudeFoot 2) hF2mem hF2orth
    rw [← hh2, hBe, hCe, hpol2] at hfoot
    linear_combination hfoot
  have hsq01 : (t.height 0 * e₀) ^ 2 = (t.height 1 * e₁) ^ 2 := by
    rw [mul_pow, mul_pow, hH0, hH1]
    ring
  have hsq02 : (t.height 0 * e₀) ^ 2 = (t.height 2 * e₂) ^ 2 := by
    rw [mul_pow, mul_pow, hH0, hH2]
    ring
  have h01eq : t.height 0 * e₀ = t.height 1 * e₁ :=
    (sq_eq_sq₀ (mul_nonneg (le_of_lt (t.height_pos 0)) (le_of_lt he₀pos))
      (mul_nonneg (le_of_lt (t.height_pos 1)) (le_of_lt he₁pos))).mp hsq01
  have h02eq : t.height 0 * e₀ = t.height 2 * e₂ :=
    (sq_eq_sq₀ (mul_nonneg (le_of_lt (t.height_pos 0)) (le_of_lt he₀pos))
      (mul_nonneg (le_of_lt (t.height_pos 2)) (le_of_lt he₂pos))).mp hsq02
  set H : ℝ := t.height 0 * e₀ with hHdef
  have hHpos : 0 < H := by rw [hHdef]; exact mul_pos (t.height_pos 0) he₀pos
  have hHne : H ≠ 0 := ne_of_gt hHpos
  have hperimpos : 0 < e₀ + e₁ + e₂ := by positivity
  have hperimne : e₀ + e₁ + e₂ ≠ 0 := ne_of_gt hperimpos
  have hh1e : t.height 1 * e₁ = H := by rw [← h01eq, hHdef]
  have hh2e : t.height 2 * e₂ = H := by rw [← h02eq, hHdef]
  have hinv0 : (t.height 0)⁻¹ = e₀ / H := by
    have h0ne : t.height 0 ≠ 0 := ne_of_gt (t.height_pos 0)
    rw [eq_div_iff hHne, hHdef, ← mul_assoc, inv_mul_cancel₀ h0ne, one_mul]
  have hinv1 : (t.height 1)⁻¹ = e₁ / H := by
    have h1ne : t.height 1 ≠ 0 := ne_of_gt (t.height_pos 1)
    rw [eq_div_iff hHne, ← hh1e, ← mul_assoc, inv_mul_cancel₀ h1ne, one_mul]
  have hinv2 : (t.height 2)⁻¹ = e₂ / H := by
    have h2ne : t.height 2 ≠ 0 := ne_of_gt (t.height_pos 2)
    rw [eq_div_iff hHne, ← hh2e, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
  have hS : ∑ i, (t.height i)⁻¹ = (e₀ + e₁ + e₂) / H := by
    rw [Fin.sum_univ_three, hinv0, hinv1, hinv2, ← add_div, ← add_div]
  have hw0 : t.excenterWeights ∅ 0 = e₀ / (e₀ + e₁ + e₂) := by
    simp only [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
      Affine.Simplex.excenterWeightsUnnorm_empty_apply]
    rw [hS, hinv0]
    field_simp [hHne, hperimne]
  have hw1 : t.excenterWeights ∅ 1 = e₁ / (e₀ + e₁ + e₂) := by
    simp only [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
      Affine.Simplex.excenterWeightsUnnorm_empty_apply]
    rw [hS, hinv1]
    field_simp [hHne, hperimne]
  have hw2 : t.excenterWeights ∅ 2 = e₂ / (e₀ + e₁ + e₂) := by
    simp only [Affine.Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
      Affine.Simplex.excenterWeightsUnnorm_empty_apply]
    rw [hS, hinv2]
    field_simp [hHne, hperimne]
  have hIcomb : t.incenter -ᵥ A =
      (e₁ / (e₀ + e₁ + e₂)) • (B -ᵥ A) + (e₂ / (e₀ + e₁ + e₂)) • (C -ᵥ A) := by
    have hsum1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), t.excenterWeights ∅ i = 1 :=
      (Affine.Simplex.sum_excenterWeights_eq_one_iff t).mpr t.excenterExists_empty
    have hAC := t.incenter_eq_affineCombination
    have hAC2 := Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      (Finset.univ : Finset (Fin 3)) (t.excenterWeights ∅) (t.points) hsum1 A
    rw [hAC, hAC2, vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three,
      ← hAdef, ← hBdef, ← hCdef, vsub_self, smul_zero, zero_add, hw1, hw2]
  set μ : ℝ := e₁ * e₂ / (e₀ + e₁ + e₂) with hμdef
  have hμpos : 0 < μ := by positivity
  have hsμ : s = 2 * μ := by
    have h2 : 2 * (e₁ * e₂ / (e₀ + e₁ + e₂)) = (2 * e₁ * e₂) / (e₀ + e₁ + e₂) := by
      ring
    rw [hμdef, h2, eq_div_iff hperimne]
    exact hs_eq
  have hIu : t.incenter -ᵥ A = μ • u + μ • v := by
    have e1 : (e₁ / (e₀ + e₁ + e₂)) • (e₂ • u) =
        ((e₁ * e₂) / (e₀ + e₁ + e₂)) • u := by
      rw [smul_smul, div_mul_eq_mul_div]
    have e2 : (e₂ / (e₀ + e₁ + e₂)) • (e₁ • v) =
        ((e₁ * e₂) / (e₀ + e₁ + e₂)) • v := by
      rw [smul_smul, div_mul_eq_mul_div, mul_comm e₂ e₁]
    rw [hIcomb, hBu, hCu, hμdef, e1, e2]
  have hMu : midpoint ℝ X Y -ᵥ A = (s / 2) • u + (s / 2) • v := by
    have hhalf : (⅟2 : ℝ) = 1 / 2 := by norm_num
    have hcs : (1 / 2 : ℝ) * s = s / 2 := by ring
    have e1 : (⅟2 : ℝ) • (s • u) = (s / 2) • u := by rw [hhalf, smul_smul, hcs]
    have e2 : (⅟2 : ℝ) • (s • v) = (s / 2) • v := by rw [hhalf, smul_smul, hcs]
    rw [midpoint_vsub, hXv, hYv, e1, e2]
  have hmain : t.incenter = midpoint ℝ X Y := by
    have hvs : t.incenter -ᵥ A = midpoint ℝ X Y -ᵥ A := by
      rw [hIu, hMu]
      have hsm : s / 2 = μ := by rw [hsμ]; ring
      rw [hsm]
    calc t.incenter = (t.incenter -ᵥ A) +ᵥ A := (vsub_vadd _ _).symm
      _ = (midpoint ℝ X Y -ᵥ A) +ᵥ A := by rw [hvs]
      _ = midpoint ℝ X Y := vsub_vadd _ _
  have hμ1c0 : μ * (1 + c₀) ≠ 0 := mul_ne_zero (ne_of_gt hμpos) h1c0
  have hIu' : t.incenter -ᵥ A = μ • v + μ • u := by
    rw [hIu]
    exact add_comm _ _
  have hside1 : ∀ p : P, (p ∈ line[ℝ, A, B] ∧
      ⟪p -ᵥ t.incenter, t.incenter -ᵥ A⟫ = 0) ↔ p = X :=
    unique_perp_inter A t.incenter B X u v s μ e₂ c₀ hBu he₂ne hu_norm hv_norm
      hc₀def.symm hc₀comm hXv hIu hμ1c0 hsμ
  have hside2 : ∀ p : P, (p ∈ line[ℝ, A, C] ∧
      ⟪p -ᵥ t.incenter, t.incenter -ᵥ A⟫ = 0) ↔ p = Y :=
    unique_perp_inter A t.incenter C Y v u s μ e₁ c₀ hCu he₁ne hv_norm hu_norm
      hc₀comm hc₀def.symm hYv hIu' hμ1c0 hsμ
  exact ⟨hmain, hside1, hside2⟩

end MathlibExt.Geometry.MixtilinearTouchChord
