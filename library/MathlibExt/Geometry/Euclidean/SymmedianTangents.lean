/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Tactic.FinCases

/-!
# Circumcircle tangents and the symmedian

In a two-dimensional real Euclidean affine space, if a triangle's first angle is not right,
the tangents at its second and third vertices meet on the reflection of its median from the
first vertex in the internal angle bisector. In coordinates along the two sides from the first
vertex, the two tangency equations are linear. In the right-angle case the equations are
inconsistent and the tangents are parallel.

## References

* R. A. Johnson, *Modern Geometry* (1929), §§344, 347.
* P. Yiu, *Introduction to the Geometry of the Triangle* (2013), §4.5.1.
-/

public section

noncomputable section

open EuclideanGeometry
open scoped Affine EuclideanGeometry RealInnerProductSpace

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private abbrev unitBisector (u v : V) : Submodule ℝ V :=
  ℝ ∙ (‖u‖⁻¹ • u + ‖v‖⁻¹ • v)

/-- The symmedian from vertex `0` of a real Euclidean triangle. It is the line through that vertex
in the direction obtained by reflecting its median direction in the span of the sum of the two
unit side vectors from vertex `0` (the internal angle bisector). -/
@[expose] def symmedianFromFirst (s : Triangle ℝ P) : AffineSubspace ℝ P :=
  let a := s.points 0
  let b := s.points 1
  let c := s.points 2
  let u : V := b -ᵥ a
  let v : V := c -ᵥ a
  let K := ℝ ∙ (NormedSpace.normalize u + NormedSpace.normalize v)
  AffineSubspace.mk' a (ℝ ∙ K.reflection (midpoint ℝ b c -ᵥ a : V))

private theorem sideVectors_independent (s : Triangle ℝ P) :
    LinearIndependent ℝ ![(s.points 1 -ᵥ s.points 0 : V), s.points 2 -ᵥ s.points 0] := by
  let j : Fin 2 → {i : Fin 3 // i ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩]
  have hj : Function.Injective j := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [j]
  have h := (affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent
  convert h.comp j hj using 1
  funext i
  fin_cases i <;> rfl

private theorem reflection_unit_sum (x y : V) (h : ‖x‖ = ‖y‖) :
    (ℝ ∙ (x + y)).reflection x = y := by
  let R := (ℝ ∙ (x + y)).reflection
  have h₁ : R (x + y) = x + y :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have h₂ : R (x - y) = -(x - y) := by
    apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_add_sub_eq_zero_iff]
    exact h
  rw [map_add] at h₁
  rw [map_sub] at h₂
  change R x = y
  apply smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • R x = (2 : ℝ) • y
  simp only [two_smul]
  calc
    R x + R x = (R x + R y) + (R x - R y) := by abel
    _ = y + y := by rw [h₁, h₂]; abel

private theorem scaled_reflected_median (a b c : P) (hb : b ≠ a) (hc : c ≠ a) :
    let u : V := b -ᵥ a
    let v : V := c -ᵥ a
    (2 * (‖u‖ * ‖v‖)) • (unitBisector u v).reflection (midpoint ℝ b c -ᵥ a : V) =
      ‖v‖ ^ 2 • u + ‖u‖ ^ 2 • v := by
  dsimp only
  let u : V := b -ᵥ a
  let v : V := c -ᵥ a
  let x : V := ‖u‖⁻¹ • u
  let y : V := ‖v‖⁻¹ • v
  let R := (unitBisector u v).reflection
  change (2 * (‖u‖ * ‖v‖)) • R (midpoint ℝ b c -ᵥ a : V) = _
  have hu : u ≠ 0 := vsub_ne_zero.mpr hb
  have hv : v ≠ 0 := vsub_ne_zero.mpr hc
  have hx : ‖x‖ = 1 := NormedSpace.norm_normalize hu
  have hy : ‖y‖ = 1 := NormedSpace.norm_normalize hv
  have h₁ : R x = y := reflection_unit_sum x y (hx.trans hy.symm)
  have h₂ : R y = x := by rw [← h₁]; exact Submodule.reflection_reflection _ _
  have hRu : R u = ‖u‖ • y := by
    calc
      R u = R (‖u‖ • x) := congrArg R (NormedSpace.norm_smul_normalize u).symm
      _ = _ := by rw [map_smul, h₁]
  have hRv : R v = ‖v‖ • x := by
    calc
      R v = R (‖v‖ • y) := congrArg R (NormedSpace.norm_smul_normalize v).symm
      _ = _ := by rw [map_smul, h₂]
  rw [midpoint_vsub, map_add, map_smul, map_smul, hRu, hRv, smul_add]
  change (2 * (‖u‖ * ‖v‖)) • ((⅟2 : ℝ) • (‖u‖ • y)) +
    (2 * (‖u‖ * ‖v‖)) • ((⅟2 : ℝ) • (‖v‖ • x)) = ‖v‖ ^ 2 • u + ‖u‖ ^ 2 • v
  rw [add_comm]
  dsimp only [x, y]
  simp only [smul_smul]
  have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h₁' : (2 * (‖u‖ * ‖v‖)) * ((⅟2 : ℝ) * (‖v‖ * ‖u‖⁻¹)) = ‖v‖ ^ 2 := by
    rw [invOf_eq_inv]
    field_simp [hu']
  have h₂' : (2 * (‖u‖ * ‖v‖)) * ((⅟2 : ℝ) * (‖u‖ * ‖v‖⁻¹)) = ‖u‖ ^ 2 := by
    rw [invOf_eq_inv]
    field_simp [hv']
  rw [h₁', h₂']

private theorem tangentCoordinates {s : Triangle ℝ P} (t : P) (x y : ℝ)
    (ht : (t -ᵥ s.points 0 : V) = x • (s.points 1 -ᵥ s.points 0 : V) +
      y • (s.points 2 -ᵥ s.points 0 : V)) :
    let u : V := s.points 1 -ᵥ s.points 0
    let v : V := s.points 2 -ᵥ s.points 0
    let m := ‖u‖ ^ 2
    let n := ‖v‖ ^ 2
    let k := ⟪u, v⟫
    (t ∈ s.circumsphere.orthRadius (s.points 1) ∧
      t ∈ s.circumsphere.orthRadius (s.points 2)) ↔
      x * m + y * (2 * k - n) = m ∧ x * (2 * k - m) + y * n = n := by
  dsimp only
  let a := s.points 0
  let b := s.points 1
  let c := s.points 2
  let o := s.circumcenter
  let u : V := b -ᵥ a
  let v : V := c -ᵥ a
  let w : V := o -ᵥ a
  let m := ‖u‖ ^ 2
  let n := ‖v‖ ^ 2
  let k := ⟪u, v⟫
  have huv : ⟪v, u⟫ = k := real_inner_comm u v
  have hUnity (i : Fin 3) :
      ‖(s.points i -ᵥ a : V) - w‖ ^ 2 = ‖w‖ ^ 2 := by
    dsimp [w]
    rw [vsub_sub_vsub_cancel_right, ← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V,
      s.dist_circumcenter_eq_circumradius, s.dist_circumcenter_eq_circumradius']
  have h₁ : 2 * ⟪u, w⟫ = m := by
    have h := hUnity 1
    change ‖u - w‖ ^ 2 = ‖w‖ ^ 2 at h
    rw [norm_sub_sq_real] at h
    dsimp only [m]
    linarith
  have h₂ : 2 * ⟪v, w⟫ = n := by
    have h := hUnity 2
    change ‖v - w‖ ^ 2 = ‖w‖ ^ 2 at h
    rw [norm_sub_sq_real] at h
    dsimp only [n]
    linarith
  have ht₁ : (t -ᵥ b : V) = x • u + y • v - u := by
    rw [← ht]
    exact (vsub_sub_vsub_cancel_right t b a).symm
  have ht₂ : (t -ᵥ c : V) = x • u + y • v - v := by
    rw [← ht]
    exact (vsub_sub_vsub_cancel_right t c a).symm
  have hb : (b -ᵥ o : V) = u - w := (vsub_sub_vsub_cancel_right b o a).symm
  have hc : (c -ᵥ o : V) = v - w := (vsub_sub_vsub_cancel_right c o a).symm
  change (t ∈ s.circumsphere.orthRadius b ∧ t ∈ s.circumsphere.orthRadius c) ↔ _
  rw [Sphere.mem_orthRadius_iff_inner_left, Sphere.mem_orthRadius_iff_inner_left,
    circumsphere_center, ht₁, ht₂, hb, hc]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  change ((x * m + y * ⟪v, u⟫ - m) - (x * ⟪u, w⟫ + y * ⟪v, w⟫ - ⟪u, w⟫) = 0 ∧
    (x * k + y * n - n) - (x * ⟪u, w⟫ + y * ⟪v, w⟫ - ⟪v, w⟫) = 0) ↔ _
  rw [huv]
  have hw₁ : ⟪u, w⟫ = m / 2 := by linarith
  have hw₂ : ⟪v, w⟫ = n / 2 := by linarith
  rw [hw₁, hw₂]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith


variable [Fact (Module.finrank ℝ V = 2)]

private theorem exists_sideCoordinates (s : Triangle ℝ P) (p : P) :
    ∃ x y : ℝ, (p -ᵥ s.points 0 : V) = x • (s.points 1 -ᵥ s.points 0 : V) +
      y • (s.points 2 -ᵥ s.points 0 : V) := by
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ
    (Fact.out : Module.finrank ℝ V = 2)
  let b := basisOfLinearIndependentOfCardEqFinrank (sideVectors_independent s)
    (by simpa using (Fact.out : Module.finrank ℝ V = 2).symm)
  let q : V := p -ᵥ s.points 0
  have hb : ⇑b = ![(s.points 1 -ᵥ s.points 0 : V), s.points 2 -ᵥ s.points 0] :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b.repr q 0, b.repr q 1, ?_⟩
  have h := b.sum_repr q
  rw [Fin.sum_univ_two] at h
  simpa only [hb, Matrix.cons_val_zero, Matrix.cons_val_one] using h.symm

private theorem solveTangentCoordinates {m n k x y : ℝ}
    (hk : k ≠ 0) (hL : m + n - 2 * k ≠ 0)
    (hx : x * m + y * (2 * k - n) = m) (hy : x * (2 * k - m) + y * n = n) :
    x = n / (2 * k) ∧ y = m / (2 * k) := by
  have hx' : (2 * k) * x = n := by
    apply mul_left_cancel₀ hL
    calc
      _ = n * (x * m + y * (2 * k - n)) - (2 * k - n) * (x * (2 * k - m) + y * n) := by ring
      _ = _ := by rw [hx, hy]; ring
  have hy' : (2 * k) * y = m := by
    apply mul_left_cancel₀ hL
    calc
      _ = m * (x * (2 * k - m) + y * n) - (2 * k - m) * (x * m + y * (2 * k - n)) := by ring
      _ = _ := by rw [hx, hy]; ring
  have h : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  exact ⟨(eq_div_iff h).mpr (by linarith), (eq_div_iff h).mpr (by linarith)⟩

/-- For a nondegenerate triangle in a two-dimensional real Euclidean affine space whose angle
at vertex `0` is not right, the circumcircle tangents at vertices `1` and `2` meet at exactly one
point `t`. The line from vertex `0` to `t` is the reflection of its median in its internal
angle bisector. -/
theorem existsUnique_tangentIntersection_symmedian (s : Triangle ℝ P)
    (hangle : ∠ (s.points 1) (s.points 0) (s.points 2) ≠ Real.pi / 2) :
    ∃ t : P, line[ℝ, s.points 0, t] = s.symmedianFromFirst ∧ ∀ p : P,
      (p ∈ s.circumsphere.orthRadius (s.points 1) ∧
        p ∈ s.circumsphere.orthRadius (s.points 2)) ↔ p = t := by
  let a := s.points 0
  let b := s.points 1
  let c := s.points 2
  let u : V := b -ᵥ a
  let v : V := c -ᵥ a
  let m := ‖u‖ ^ 2
  let n := ‖v‖ ^ 2
  let k := ⟪u, v⟫
  have hk : k ≠ 0 := fun h ↦
    hangle ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two u v).mp h)
  have h2k : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  have hb : b ≠ a := s.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hc : c ≠ a := s.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hbc : c ≠ b := s.independent.injective.ne (by decide : (2 : Fin 3) ≠ 1)
  have hL : m + n - 2 * k = ‖(c -ᵥ b : V)‖ ^ 2 := by
    rw [← vsub_sub_vsub_cancel_right c b a]
    change _ = ‖v - u‖ ^ 2
    rw [norm_sub_sq_real, real_inner_comm u v]
    dsimp only [m, n, k]
    ring
  have hL₀ : m + n - 2 * k ≠ 0 := by
    rw [hL]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hbc))
  let t : P := ((n / (2 * k)) • u + (m / (2 * k)) • v) +ᵥ a
  have ht : (t -ᵥ a : V) = (n / (2 * k)) • u + (m / (2 * k)) • v := by
    dsimp only [t]
    rw [vadd_vsub]
  have ht' := (tangentCoordinates t (n / (2 * k)) (m / (2 * k)) ht).mpr (by
    change n / (2 * k) * m + m / (2 * k) * (2 * k - n) = m ∧
      n / (2 * k) * (2 * k - m) + m / (2 * k) * n = n
    constructor <;> field_simp [h2k] <;> ring)
  refine ⟨t, ?_, fun p ↦ ⟨?_, ?_⟩⟩
  · let R := (unitBisector u v).reflection (midpoint ℝ b c -ᵥ a : V)
    change line[ℝ, a, t] = AffineSubspace.mk' a (ℝ ∙ R)
    apply (AffineSubspace.eq_iff_direction_eq_of_mem
      (left_mem_affineSpan_pair ℝ a t) (AffineSubspace.self_mem_mk' a _)).2
    rw [direction_affineSpan, vectorSpan_pair_rev, AffineSubspace.direction_mk', ht]
    have hR : (2 * (‖u‖ * ‖v‖)) • R = n • u + m • v := scaled_reflected_median a b c hb hc
    have hs : (n / (2 * k)) • u + (m / (2 * k)) • v =
        ((2 * k)⁻¹ * (2 * (‖u‖ * ‖v‖))) • R := by
      rw [← smul_smul, hR, smul_add, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv,
        mul_comm n, mul_comm m]
    rw [hs]
    have hscale : (2 * k)⁻¹ * (2 * (‖u‖ * ‖v‖)) ≠ 0 := by
      exact mul_ne_zero (inv_ne_zero h2k) (mul_ne_zero two_ne_zero (mul_ne_zero
        (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hb))
        (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hc))))
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hscale) R
  · intro hp
    obtain ⟨x, y, hpcoord⟩ := exists_sideCoordinates s p
    obtain ⟨hx, hy⟩ := (tangentCoordinates p x y hpcoord).mp hp
    obtain ⟨rfl, rfl⟩ := solveTangentCoordinates hk hL₀ hx hy
    exact vsub_left_cancel (hpcoord.trans ht.symm)
  · rintro rfl
    exact ht'

/-- For a nondegenerate triangle in a two-dimensional real Euclidean affine space whose angle
at vertex `0` is right, the circumcircle tangents at vertices `1` and `2` have no common point. -/
theorem not_exists_mem_both_tangents_of_angle_eq_pi_div_two (s : Triangle ℝ P)
    (hangle : ∠ (s.points 1) (s.points 0) (s.points 2) = Real.pi / 2) :
    ¬ ∃ t : P, t ∈ s.circumsphere.orthRadius (s.points 1) ∧
      t ∈ s.circumsphere.orthRadius (s.points 2) := by
  rintro ⟨t, hb, hc⟩
  let u : V := s.points 1 -ᵥ s.points 0
  let v : V := s.points 2 -ᵥ s.points 0
  have hk : ⟪u, v⟫ = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two u v).mpr hangle
  obtain ⟨x, y, ht⟩ := exists_sideCoordinates s t
  obtain ⟨hx, hy⟩ := (tangentCoordinates t x y ht).mp ⟨hb, hc⟩
  change x * ‖u‖ ^ 2 + y * (2 * ⟪u, v⟫ - ‖v‖ ^ 2) = ‖u‖ ^ 2 at hx
  change x * (2 * ⟪u, v⟫ - ‖u‖ ^ 2) + y * ‖v‖ ^ 2 = ‖v‖ ^ 2 at hy
  rw [hk] at hx hy
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr
    (s.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0)))
  nlinarith [sq_nonneg ‖v‖, mul_pos hu hu]

/-- In a two-dimensional real Euclidean affine space, the circumcircle tangents at vertices
`1` and `2` of a nondegenerate triangle are parallel if and only if its angle at vertex `0`
is right. -/
theorem tangents_parallel_iff_angle_eq_pi_div_two (s : Triangle ℝ P) :
    s.circumsphere.orthRadius (s.points 1) ∥ s.circumsphere.orthRadius (s.points 2) ↔
      ∠ (s.points 1) (s.points 0) (s.points 2) = Real.pi / 2 := by
  have hba : s.points 1 ≠ s.points 0 := s.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hac : s.points 0 ≠ s.points 2 := s.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hbc : s.points 1 ≠ s.points 2 := s.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  constructor
  · intro hpar
    by_contra hangle
    obtain ⟨t, _, ht⟩ := s.existsUnique_tangentIntersection_symmedian hangle
    have hm := (ht t).mpr rfl
    have heq := (AffineSubspace.eq_iff_direction_eq_of_mem hm.1 hm.2).mpr hpar.direction_eq
    exact hbc (s.circumsphere.orthRadius_injective heq)
  · intro hangle
    have hd := Sphere.isDiameter_of_angle_eq_pi_div_two (s.mem_circumsphere 1)
      (s.mem_circumsphere 0) (s.mem_circumsphere 2) hba hac hangle
    apply Sphere.orthRadius_parallel_orthRadius_iff.mpr
    refine ⟨-1, by norm_num, ?_⟩
    rw [← hd.midpoint_eq_center, right_vsub_midpoint, left_vsub_midpoint, neg_one_smul,
      ← smul_neg, neg_vsub_eq_vsub_rev]

end Affine.Simplex
