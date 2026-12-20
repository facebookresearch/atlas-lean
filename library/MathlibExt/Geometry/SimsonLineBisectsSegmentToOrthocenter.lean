/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.NinePointCircle
import Mathlib.Analysis.InnerProductSpace.TwoDim
import MathlibExt.Geometry.Euclidean.SimsonWallace

/-!
# The Simson line bisects the segment to the orthocenter

For a nondegenerate triangle in a two-dimensional real Euclidean affine space, the midpoint
of the segment joining a point of the circumcircle to the orthocenter lies on the Simson
line of that point together with the three pedal feet, and on the nine-point circle.

## Main results

* `Affine.Triangle.simson_line_bisects_segment_to_orthocenter`: the four points consisting
  of the three orthogonal projections of a circumcircle point to the side lines and the
  midpoint of the segment to the orthocenter are collinear, and the midpoint lies on the
  nine-point circle.

The collinearity of the three feet is `Affine.Simplex.simson_wallace`.

## Implementation notes

The proof works in coordinates with respect to B - A and C - A using an orientation's
area form.

## References

* Roger A. Johnson, *Modern Geometry* (1929), §327, p. 207,
  https://archive.org/details/bwb_P9-AFM-481.
* Paul Yiu, *Introduction to the Geometry of the Triangle* (version 13.0411, April 2013),
  §5.3, Exercise 2, p. 67,
  https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf.
* Wikipedia, *Simson line*, revision 1371079326, section on properties,
  https://en.wikipedia.org/w/index.php?title=Simson_line&oldid=1371079326.
-/

public section

noncomputable section

open scoped Affine RealInnerProductSpace
open EuclideanGeometry

namespace Affine.Triangle

private theorem proj_orthogonalProjection_line {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (a b p : P) :
    (orthogonalProjection (line[ℝ, a, b]) p : P) =
      (⟪(b -ᵥ a : V), (p -ᵥ a : V)⟫ / ‖(b -ᵥ a : V)‖ ^ 2) • (b -ᵥ a : V) +ᵥ a := by
  let u : V := b -ᵥ a
  let t : ℝ := ⟪u, p -ᵥ a⟫ / ‖u‖ ^ 2
  change (orthogonalProjection (line[ℝ, a, b]) p : P) = t • u +ᵥ a
  apply (coe_orthogonalProjection_eq_iff_mem (s := line[ℝ, a, b])).2
  refine ⟨?_, ?_⟩
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨t, by rw [AffineMap.lineMap_apply]⟩
  · rw [direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪u, p -ᵥ (t • u +ᵥ a)⟫ = 0
    rw [vsub_vadd_eq_vsub_sub, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    by_cases hu : u = 0
    · simp [hu]
    · dsimp only [t]
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), sub_self]

private theorem proj_faceOpposite_eq_line {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (s : Affine.Triangle ℝ P) (p : P) (i j k : Fin 3)
    (h : ({i} : Set (Fin 3))ᶜ = {j, k}) :
    (((s.faceOpposite i).orthogonalProjectionSpan p : P)) =
      (orthogonalProjection (line[ℝ, s.points j, s.points k]) p : P) := by
  unfold Affine.Simplex.orthogonalProjectionSpan
  refine orthogonalProjection_congr ?_ rfl
  rw [Affine.Simplex.range_faceOpposite_points, h, Set.image_pair]

private theorem smul_of_areaForm_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (ρ : Orientation ℝ V (Fin 2)) {u v : V} (hu : u ≠ 0)
    (hz : ρ.areaForm u v = 0) : ∃ r : ℝ, r • u = v := by
  by_cases h : 0 ≤ ⟪u, v⟫
  · obtain ⟨r, _, hr⟩ :=
      ((ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay u v).mp ⟨h, hz⟩).exists_nonneg_left hu
    exact ⟨r, hr⟩
  · have hv : 0 ≤ ⟪u, -v⟫ := by rw [inner_neg_right]; exact neg_nonneg.mpr (le_of_not_ge h)
    have hz' : ρ.areaForm u (-v) = 0 := by rw [map_neg, hz, neg_zero]
    obtain ⟨r, _, hr⟩ :=
      ((ρ.nonneg_inner_and_areaForm_eq_zero_iff_sameRay u (-v)).mp
        ⟨hv, hz'⟩).exists_nonneg_left hu
    exact ⟨-r, by rw [neg_smul, hr, neg_neg]⟩

private theorem coords_of_areaForm_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (ρ : Orientation ℝ V (Fin 2)) {u v : V} (hu : u ≠ 0)
    (h : ρ.areaForm u v ≠ 0) (q : V) : ∃ x y : ℝ, q = x • u + y • v := by
  let x := ρ.areaForm q v / ρ.areaForm u v
  let y := ρ.areaForm u q / ρ.areaForm u v
  let z := q - (x • u + y • v)
  have h₁ : ρ.areaForm u z = 0 := by
    simp only [z, map_sub, map_add, map_smul, smul_eq_mul, Orientation.areaForm_apply_self,
      mul_zero, zero_add, y, div_mul_cancel₀ _ h, sub_self]
  have h₂ : ρ.areaForm z v = 0 := by
    simp only [z, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, Orientation.areaForm_apply_self, mul_zero, add_zero,
      x, div_mul_cancel₀ _ h, sub_self]
  obtain ⟨r, hr⟩ := smul_of_areaForm_eq_zero ρ hu h₁
  rw [← hr, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at h₂
  have hz : z = 0 := by rw [← hr, h₂.resolve_right h, zero_smul]
  exact ⟨x, y, sub_eq_zero.mp hz⟩

/-- **The Simson line bisects the segment to the orthocenter.** Let `t` be a nondegenerate
triangle with vertices `A = t.points 0`, `B = t.points 1`, `C = t.points 2` in a
two-dimensional real Euclidean affine space, with circumcircle `Γ = t.circumsphere` and
orthocenter `H = t.orthocenter`. For every point `P = p` of `Γ`, with `X`, `Y`, `Z` the
orthogonal projections of `P` to the side lines `BC`, `CA`, `AB`, the four points `X`, `Y`,
`Z` and the midpoint `M = (P + H) / 2` of the segment `PH` are collinear — they lie on the
Simson line of `P` — and `M` lies on the nine-point circle `t.ninePointCircle` of `t`.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §327, p. 207,
https://archive.org/details/bwb_P9-AFM-481; Paul Yiu, *Introduction to the Geometry of the
Triangle* (version 13.0411, April 2013), §5.3, Exercise 2, p. 67,
https://web.archive.org/web/20230418101349/http://math.fau.edu/Yiu/YIUIntroductionToTriangleGeometry130411.pdf;
Wikipedia, *Simson line*, revision 1371079326, section on properties,
https://en.wikipedia.org/w/index.php?title=Simson_line&oldid=1371079326. -/
public theorem simson_line_bisects_segment_to_orthocenter {V P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (_hdim : Module.finrank ℝ V = 2) (t : Affine.Triangle ℝ P) (p : P)
    (hp : p ∈ t.circumsphere) :
    Collinear ℝ ({((t.faceOpposite 0).orthogonalProjectionSpan p : P),
      ((t.faceOpposite 1).orthogonalProjectionSpan p : P),
      ((t.faceOpposite 2).orthogonalProjectionSpan p : P),
      midpoint ℝ p t.orthocenter} : Set P) ∧
    midpoint ℝ p t.orthocenter ∈ t.ninePointCircle
    := by
  have hfact : Fact (Module.finrank ℝ V = 2) := ⟨_hdim⟩
  have hf : Module.finrank ℝ V = 2 := Fact.out
  let _ : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_eq_succ hf
  let ρ : Orientation ℝ V (Fin 2) := (Module.finBasisOfFinrankEq ℝ V hf).orientation
  obtain ⟨hcol, hnt, -, -, -⟩ := Simplex.simson_wallace t
  let a := t.points 0
  let b := t.points 1
  let c := t.points 2
  let u : V := b -ᵥ a
  let v : V := c -ᵥ a
  let q : V := p -ᵥ a
  let m := ‖u‖ ^ 2
  let n := ‖v‖ ^ 2
  let k := ⟪u, v⟫
  let D := m * n - k ^ 2
  let L := m + n - 2 * k
  let X : P := (t.faceOpposite 0).orthogonalProjectionSpan p
  let Y : P := (t.faceOpposite 1).orthogonalProjectionSpan p
  let Z : P := (t.faceOpposite 2).orthogonalProjectionSpan p
  let H : P := t.orthocenter
  let M : P := midpoint ℝ p H
  have hba : b ≠ a := t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have hca : c ≠ a := t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hcb : c ≠ b := t.independent.injective.ne (by decide : (2 : Fin 3) ≠ 1)
  have hu : u ≠ 0 := vsub_ne_zero.mpr hba
  have hv : v ≠ 0 := vsub_ne_zero.mpr hca
  have hnc : ¬Collinear ℝ ({a, b, c} : Set P) :=
    (affineIndependent_iff_not_collinear_of_ne (k := ℝ) (p := t.points)
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2)).mp t.independent
  have huv : ρ.areaForm u v ≠ 0 := by
    intro hz
    apply hnc
    rw [collinear_iff_of_mem (Set.mem_insert a _)]
    obtain ⟨r, hr⟩ := smul_of_areaForm_eq_zero ρ hu hz
    refine ⟨u, ?_⟩
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by change b = 1 • (b -ᵥ a : V) +ᵥ a; simp⟩
    · exact ⟨r, by rw [hr]; change c = (c -ᵥ a : V) +ᵥ a; simp⟩
  obtain ⟨x, y, hq⟩ := coords_of_areaForm_ne_zero ρ hu huv q
  obtain ⟨xh, yh, hH⟩ := coords_of_areaForm_ne_zero ρ hu huv (H -ᵥ a)
  have hm : m ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hn : n ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hk : ⟪u, v⟫ = k := rfl
  have hm' : ‖u‖ ^ 2 = m := rfl
  have hn' : ‖v‖ ^ 2 = n := rfl
  have huv' : ⟪v, u⟫ = k := real_inner_comm u v
  have hvu : (c -ᵥ b : V) = v - u := by
    dsimp [u, v]
    rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev, vsub_add_vsub_cancel]
  have hL : ‖(c -ᵥ b : V)‖ ^ 2 = L := by
    rw [hvu, norm_sub_sq_real, huv']
    dsimp only [L, m, n]
    ring
  have hL₀ : L ≠ 0 := by
    rw [← hL]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr hcb))
  have hGram : D = (ρ.areaForm u v) ^ 2 := by
    have h := ρ.inner_sq_add_areaForm_sq u v
    dsimp only [D, m, n, k]
    linarith
  have hD₀ : D ≠ 0 := by
    rw [hGram]
    exact pow_ne_zero 2 huv
  have hD : D = m * n - k ^ 2 := rfl
  have hLdef : L = m + n - 2 * k := rfl
  have hOa : dist a t.circumcenter = t.circumradius := t.dist_circumcenter_eq_circumradius 0
  have hOb : dist b t.circumcenter = t.circumradius := t.dist_circumcenter_eq_circumradius 1
  have hOc : dist c t.circumcenter = t.circumradius := t.dist_circumcenter_eq_circumradius 2
  have hbb : ‖b -ᵥ t.circumcenter‖ ^ 2 = ‖a -ᵥ t.circumcenter‖ ^ 2 := by
    rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, hOb, hOa]
  have hcc : ‖c -ᵥ t.circumcenter‖ ^ 2 = ‖a -ᵥ t.circumcenter‖ ^ 2 := by
    rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, hOc, hOa]
  have hdecompU : u + (a -ᵥ t.circumcenter : V) = b -ᵥ t.circumcenter := by
    dsimp only [u]
    rw [vsub_add_vsub_cancel]
  have hdecompV : v + (a -ᵥ t.circumcenter : V) = c -ᵥ t.circumcenter := by
    dsimp only [v]
    rw [vsub_add_vsub_cancel]
  have hnormU : ‖u + (a -ᵥ t.circumcenter : V)‖ ^ 2 = ‖a -ᵥ t.circumcenter‖ ^ 2 := by
    rw [hdecompU]
    exact hbb
  have hnormV : ‖v + (a -ᵥ t.circumcenter : V)‖ ^ 2 = ‖a -ᵥ t.circumcenter‖ ^ 2 := by
    rw [hdecompV]
    exact hcc
  rw [norm_add_sq_real] at hnormU hnormV
  have huaO : 2 * ⟪u, a -ᵥ t.circumcenter⟫ = -m := by
    dsimp only [m]
    linear_combination hnormU
  have hvaO : 2 * ⟪v, a -ᵥ t.circumcenter⟫ = -n := by
    dsimp only [n]
    linear_combination hnormV
  have hSyl := t.orthocenter_vsub_circumcenter_eq_sum_vsub
  rw [Fin.sum_univ_three] at hSyl
  have hSyl' : (H -ᵥ t.circumcenter : V) =
      (a -ᵥ t.circumcenter) + (b -ᵥ t.circumcenter) + (c -ᵥ t.circumcenter) := hSyl
  have hbridge : (H -ᵥ a : V) = (H -ᵥ t.circumcenter) - (a -ᵥ t.circumcenter) := by
    rw [vsub_sub_vsub_cancel_right]
  have hbO : (b -ᵥ t.circumcenter : V) = u + (a -ᵥ t.circumcenter) := by
    dsimp only [u]
    rw [vsub_add_vsub_cancel]
  have hcO : (c -ᵥ t.circumcenter : V) = v + (a -ᵥ t.circumcenter) := by
    dsimp only [v]
    rw [vsub_add_vsub_cancel]
  have e1 : ⟪u, H -ᵥ a⟫ = k := by
    rw [hbridge, hSyl', hbO, hcO]
    simp only [inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, hk, hm']
    linear_combination huaO
  have e2 : ⟪v, H -ᵥ a⟫ = k := by
    rw [hbridge, hSyl', hbO, hcO]
    simp only [inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, huv', hn']
    linear_combination hvaO
  have h1 : xh * m + yh * k = k := by
    have e := e1
    rw [hH, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hk, hm'] at e
    exact e
  have h2 : xh * k + yh * n = k := by
    have e := e2
    rw [hH, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, huv', hn'] at e
    exact e
  have hs : D * xh = k * (n - k) := by linear_combination n * h1 - k * h2 + xh * hD
  have ht : D * yh = k * (m - k) := by linear_combination m * h2 - k * h1 + yh * hD
  have hU : ⟪u, q⟫ = m * x + k * y := by
    rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp only [m, k]
    ring
  have hV : ⟪v, q⟫ = k * x + n * y := by
    rw [hq, inner_add_right, real_inner_smul_right, real_inner_smul_right, huv',
      real_inner_self_eq_norm_sq]
    dsimp only [n]
    ring
  have hqb : (p -ᵥ b : V) = q - u := by
    dsimp [q, u]
    rw [sub_eq_add_neg, neg_vsub_eq_vsub_rev, vsub_add_vsub_cancel]
  have hUV : ⟪(c -ᵥ b : V), (p -ᵥ b : V)⟫ = (k - m) * (x - 1) + (n - k) * y := by
    rw [hvu, hqb, inner_sub_left, inner_sub_right, inner_sub_right, hV, hU, huv',
      real_inner_self_eq_norm_sq]
    dsimp only [m, k]
    ring
  let α := (m * x + k * y) / m
  let β := (k * x + n * y) / n
  let ζ := ((k - m) * (x - 1) + (n - k) * y) / L
  have hZ : Z = α • u +ᵥ a := by
    rw [show Z = _ from proj_faceOpposite_eq_line t p 2 0 1
      (by ext i; fin_cases i <;> decide)]
    rw [proj_orthogonalProjection_line, show (b -ᵥ a : V) = u from rfl,
      show (p -ᵥ a : V) = q from rfl, hU]
  have hY : Y = β • v +ᵥ a := by
    rw [show Y = _ from proj_faceOpposite_eq_line t p 1 0 2
      (by ext i; fin_cases i <;> decide)]
    rw [proj_orthogonalProjection_line, show (c -ᵥ a : V) = v from rfl,
      show (p -ᵥ a : V) = q from rfl, hV]
  have hX : X = ζ • (v - u) +ᵥ b := by
    rw [show X = _ from proj_faceOpposite_eq_line t p 0 1 2
      (by ext i; fin_cases i <;> decide)]
    rw [proj_orthogonalProjection_line, hUV, hL, hvu]
  have hx : (X -ᵥ Z : V) = (1 - ζ - α) • u + ζ • v := by
    rw [hX, hZ, show b = u +ᵥ a from (vsub_vadd b a).symm, vadd_vadd,
      vadd_vsub_vadd_cancel_right, smul_sub, sub_smul, sub_smul, one_smul]
    abel
  have hy : (Y -ᵥ Z : V) = (-α) • u + β • v := by
    rw [hY, hZ, vadd_vsub_vadd_cancel_right, neg_smul]
    abel
  have hZa : (Z -ᵥ a : V) = α • u := by
    rw [hZ, vadd_vsub]
  have hα : m * α = m * x + k * y := by
    simp only [α]
    rw [mul_comm m _, div_mul_cancel₀ _ hm]
  have hβ : n * β = k * x + n * y := by
    simp only [β]
    rw [mul_comm n _, div_mul_cancel₀ _ hn]
  have hPdist : dist p t.circumcenter = t.circumradius := by
    have h := hp
    rwa [mem_sphere, Affine.Simplex.circumsphere_center,
      Affine.Simplex.circumsphere_radius] at h
  have hdecompP : (p -ᵥ t.circumcenter : V) = q + (a -ᵥ t.circumcenter) := by
    dsimp only [q]
    rw [vsub_add_vsub_cancel]
  have hnormP : ‖p -ᵥ t.circumcenter‖ ^ 2 = ‖a -ᵥ t.circumcenter‖ ^ 2 := by
    rw [← dist_eq_norm_vsub V, ← dist_eq_norm_vsub V, hPdist, hOa]
  have hqA : ⟪q, a -ᵥ t.circumcenter⟫ =
      x * ⟪u, a -ᵥ t.circumcenter⟫ + y * ⟪v, a -ᵥ t.circumcenter⟫ := by
    rw [hq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hqNorm : ‖q‖ ^ 2 = m * x ^ 2 + 2 * k * x * y + n * y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hq, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, ← hq, hU, hV]
    ring
  have hC : m * x ^ 2 + 2 * k * x * y + n * y ^ 2 - m * x - n * y = 0 := by
    rw [hdecompP, norm_add_sq_real, hqNorm] at hnormP
    linear_combination hnormP - 2 * hqA - x * huaO - y * hvaO
  have hMmid : (M -ᵥ Z : V) = midpoint ℝ (p -ᵥ Z : V) (H -ᵥ Z : V) := by
    have h := midpoint_vsub_midpoint (R := ℝ) p H Z Z
    rw [midpoint_self] at h
    exact h
  have hsubP : (p -ᵥ Z : V) = (p -ᵥ a) - (Z -ᵥ a) := by
    rw [vsub_sub_vsub_cancel_right]
  have hsubH : (H -ᵥ Z : V) = (H -ᵥ a) - (Z -ᵥ a) := by
    rw [vsub_sub_vsub_cancel_right]
  have hpZ : (p -ᵥ Z : V) = (x - α) • u + y • v := by
    rw [hsubP, show (p -ᵥ a : V) = q from rfl, hq, hZa, sub_smul]
    abel
  have hHZ : (H -ᵥ Z : V) = (xh - α) • u + yh • v := by
    rw [hsubH, hH, hZa, sub_smul]
    abel
  have hEP : ρ.areaForm (Y -ᵥ Z : V) ((x - α) • u + y • v) =
      ((-α) * y - β * (x - α)) * ρ.areaForm u v := by
    rw [hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Orientation.areaForm_apply_self, ρ.areaForm_swap v u]
    ring
  have hEQ : ρ.areaForm (Y -ᵥ Z : V) ((xh - α) • u + yh • v) =
      ((-α) * yh - β * (xh - α)) * ρ.areaForm u v := by
    rw [hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Orientation.areaForm_apply_self, ρ.areaForm_swap v u]
    ring
  have hG : α * (y + yh) + β * (x + xh) - 2 * α * β = 0 := by
    have hmnD : m * n * D ≠ 0 := mul_ne_zero (mul_ne_zero hm hn) hD₀
    have key : m * n * D * (α * (y + yh) + β * (x + xh) - 2 * α * β) = 0 := by
      linear_combination (n * D * (y + yh) - 2 * D * (n * β)) * hα +
        (m * D * (x + xh) - 2 * D * (m * x + k * y)) * hβ +
        (m * (k * x + n * y)) * hs + (n * (m * x + k * y)) * ht +
        (-k * D) * hC + (-(m * k * x + n * k * y)) * hD
    exact (mul_eq_zero.mp key).resolve_left hmnD
  have hP : ((-α) * y - β * (x - α)) + ((-α) * yh - β * (xh - α)) = 0 := by
    linear_combination (-1) * hG
  have harea1 : ρ.areaForm (Y -ᵥ Z : V) (M -ᵥ Z : V) = 0 := by
    rw [hMmid, hpZ, hHZ, midpoint_eq_smul_add, map_smul, map_add, hEP, hEQ, smul_eq_mul]
    linear_combination ((⅟2 : ℝ) * ρ.areaForm u v) * hP
  have hZmem : Z ∈ affineSpan ℝ ({X, Y, Z} : Set P) := subset_affineSpan ℝ _ (by simp)
  have hYmem : Y ∈ affineSpan ℝ ({X, Y, Z} : Set P) := subset_affineSpan ℝ _ (by simp)
  have hXmem : X ∈ affineSpan ℝ ({X, Y, Z} : Set P) := subset_affineSpan ℝ _ (by simp)
  have hM : M ∈ affineSpan ℝ ({X, Y, Z} : Set P) := by
    by_cases hYZ : Y = Z
    · by_cases hXZ : X = Z
      · exfalso
        have hntp := hnt p
        change (({Z, Y, X} : Set P)).Nontrivial at hntp
        rw [hYZ, hXZ] at hntp
        obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := hntp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₁ hw₂
        rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl <;>
          exact absurd rfl hne
      · have hYZsub : (Y -ᵥ Z : V) = 0 := by rw [hYZ, vsub_self]
        have hα0 : α = 0 := by
          have h1 : ρ.areaForm (Y -ᵥ Z : V) v = 0 := by simp [hYZsub]
          rw [hy] at h1
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, Orientation.areaForm_apply_self, mul_zero, add_zero] at h1
          have h2 := (mul_eq_zero.mp h1).resolve_right huv
          exact neg_eq_zero.mp h2
        have hβ0 : β = 0 := by
          have h1 : ρ.areaForm (Y -ᵥ Z : V) u = 0 := by simp [hYZsub]
          rw [hy] at h1
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, Orientation.areaForm_apply_self, mul_zero, zero_add] at h1
          have hvu0 : ρ.areaForm v u ≠ 0 := by
            rw [ρ.areaForm_swap]
            exact neg_ne_zero.mpr huv
          have h2 := (mul_eq_zero.mp h1).resolve_right hvu0
          exact h2
        have hmx : m * x + k * y = 0 := by rw [← hα, hα0, mul_zero]
        have hnx : k * x + n * y = 0 := by rw [← hβ, hβ0, mul_zero]
        have hx0 : x = 0 := by
          have hDx : D * x = 0 := by linear_combination n * hmx - k * hnx + x * hD
          exact (mul_eq_zero.mp hDx).resolve_left hD₀
        have hy0 : y = 0 := by
          have hDy : D * y = 0 := by linear_combination m * hnx - k * hmx + y * hD
          exact (mul_eq_zero.mp hDy).resolve_left hD₀
        have hnum : (k - m) * (x - 1) + (n - k) * y = m - k := by rw [hx0, hy0]; ring
        have hζ : L * ζ = m - k := by
          have hLζ : L * ζ = (k - m) * (x - 1) + (n - k) * y := by
            simp only [ζ]
            rw [mul_comm L _, div_mul_cancel₀ _ hL₀]
          rw [hLζ]
          exact hnum
        have hpZ0 : (p -ᵥ Z : V) = 0 := by
          rw [hpZ, hx0, hα0, hy0]
          simp
        have hHZ2 : (H -ᵥ Z : V) = xh • u + yh • v := by
          rw [hHZ, hα0]
          simp
        have hxZ : (X -ᵥ Z : V) = (1 - ζ) • u + ζ • v := by
          rw [hx, hα0]
          simp
        have hE2form : ρ.areaForm ((1 - ζ) • u + ζ • v) (xh • u + yh • v) =
            ((1 - ζ) * yh - ζ * xh) * ρ.areaForm u v := by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            Orientation.areaForm_apply_self, ρ.areaForm_swap v u]
          ring
        have hG2 : 2 * D * ((1 - ζ) * yh - ζ * xh) = 0 := by
          linear_combination 2 * (1 - ζ) * ht + (-2 * ζ) * hs + (-2 * k) * hζ +
            2 * k * ζ * hLdef
        have hP2 : (1 - ζ) * yh - ζ * xh = 0 := by
          have h2D : (2 : ℝ) * D ≠ 0 := mul_ne_zero two_ne_zero hD₀
          exact (mul_eq_zero.mp hG2).resolve_left h2D
        have harea2 : ρ.areaForm (X -ᵥ Z : V) (M -ᵥ Z : V) = 0 := by
          rw [hMmid, hpZ0, hHZ2, midpoint_eq_smul_add, zero_add, map_smul, hxZ, hE2form,
            hP2, zero_mul, smul_zero]
        have hXZne : (X -ᵥ Z : V) ≠ 0 := vsub_ne_zero.mpr hXZ
        obtain ⟨r, hr⟩ := smul_of_areaForm_eq_zero ρ hXZne harea2
        have hMline : M = r • (X -ᵥ Z : V) +ᵥ Z := by
          calc M = (M -ᵥ Z : V) +ᵥ Z := (vsub_vadd M Z).symm
            _ = r • (X -ᵥ Z : V) +ᵥ Z := by rw [hr]
        rw [hMline]
        have hdir : r • (X -ᵥ Z : V) ∈ (affineSpan ℝ ({X, Y, Z} : Set P)).direction := by
          apply Submodule.smul_mem
          exact AffineSubspace.vsub_mem_direction hXmem hZmem
        exact AffineSubspace.vadd_mem_of_mem_direction hdir hZmem
    · have hYZne : (Y -ᵥ Z : V) ≠ 0 := vsub_ne_zero.mpr hYZ
      obtain ⟨r, hr⟩ := smul_of_areaForm_eq_zero ρ hYZne harea1
      have hMline : M = r • (Y -ᵥ Z : V) +ᵥ Z := by
        calc M = (M -ᵥ Z : V) +ᵥ Z := (vsub_vadd M Z).symm
          _ = r • (Y -ᵥ Z : V) +ᵥ Z := by rw [hr]
      rw [hMline]
      have hdir : r • (Y -ᵥ Z : V) ∈ (affineSpan ℝ ({X, Y, Z} : Set P)).direction := by
        apply Submodule.smul_mem
        exact AffineSubspace.vsub_mem_direction hYmem hZmem
      exact AffineSubspace.vadd_mem_of_mem_direction hdir hZmem
  have hset : ({X, Y, Z, M} : Set P) = insert M {X, Y, Z} := by
    ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have h3 : Collinear ℝ ({X, Y, Z} : Set P) := by
    have hset3 : ({Z, Y, X} : Set P) = {X, Y, Z} := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        rcases h with rfl | rfl | rfl <;> simp
      · intro h
        rcases h with rfl | rfl | rfl <;> simp
    rw [← hset3]
    have h := (hcol p).mpr hp
    simpa using h
  have hNine : M ∈ t.ninePointCircle := by
    have hI : (⅟2 : ℝ) = 1 / 2 := by
      rw [invOf_eq_inv]
      norm_num
    have hHO : (H -ᵥ t.circumcenter : V) = (3 : ℝ) • (t.centroid -ᵥ t.circumcenter) := by
      have h := t.orthocenter_eq_smul_vsub_vadd_circumcenter
      simp only [H]
      rw [h, vadd_vsub, Simplex.univ_centroid_eq]
    have h1N : (t.ninePointCircle.center -ᵥ t.circumcenter : V) =
        (⅟2 : ℝ) • (H -ᵥ t.circumcenter) := by
      rw [Affine.Simplex.ninePointCircle_center, vadd_vsub, hHO, hI, smul_smul]
      congr 1
      norm_num
    have hmemN : (midpoint ℝ t.circumcenter H -ᵥ t.circumcenter : V) =
        (⅟2 : ℝ) • (H -ᵥ t.circumcenter) :=
      midpoint_vsub_left _ _
    have hN : t.ninePointCircle.center = midpoint ℝ t.circumcenter H := by
      calc t.ninePointCircle.center
          = (t.ninePointCircle.center -ᵥ t.circumcenter : V) +ᵥ t.circumcenter :=
            (vsub_vadd _ _).symm
        _ = (midpoint ℝ t.circumcenter H -ᵥ t.circumcenter : V) +ᵥ t.circumcenter := by
            rw [h1N, hmemN]
        _ = midpoint ℝ t.circumcenter H := vsub_vadd _ _
    have hMN : (M -ᵥ midpoint ℝ t.circumcenter H : V) =
        (⅟2 : ℝ) • (p -ᵥ t.circumcenter) :=
      midpoint_vsub_midpoint_same_right ℝ _ _ _
    have hpO : ‖p -ᵥ t.circumcenter‖ = t.circumradius := by
      have h := hp
      rw [mem_sphere, Affine.Simplex.circumsphere_center,
        Affine.Simplex.circumsphere_radius] at h
      rwa [dist_eq_norm_vsub V] at h
    have hnorm2 : ‖(⅟2 : ℝ)‖ = 1 / 2 := by
      rw [hI]
      exact Real.norm_of_nonneg (by norm_num)
    rw [mem_sphere, hN, Affine.Simplex.ninePointCircle_radius, dist_eq_norm_vsub V, hMN,
      norm_smul, hnorm2, hpO]
    field
  rw [hset, collinear_insert_iff_of_mem_affineSpan hM]
  exact ⟨h3, hNine⟩

end Affine.Triangle
