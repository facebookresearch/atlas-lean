/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
public import MathlibExt.Geometry.MoserWormCover.HalfDisk
public import MathlibExt.Geometry.MoserWormCover.HalfSemidisk
public import MathlibExt.Geometry.MoserWormCover.MinimalConvexCover
public import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour
public import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundWetzel1973Holds
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea

/-!
# Khandhawit–Pagonakis–Sriswasdi lower bound

Every nonempty convex set of the plane that contains a congruent copy of each unit-length curve
has area at least `0.232239`, so the convex worm cover constant is at least `0.232239`
(`MoserConvexWormCoverConstant.lowerBoundKhandhawitPagonakisSriswasdi2013_holds`).

## Proof outline

* Normalisation. Start from a convex cover of minimal area. A rotation and a translation move it
  so that it contains the vertices `0`, `1 / 2`, `1 / 2 + i / 4`, `i / 4` of a unit-length
  rectangular worm. The cover also contains a unit segment `AB`, and a reflection makes its
  direction `c - s i` satisfy `0 ≤ c` and `0 ≤ s`. Each cover contains a copy of the worm
  that traces two sides of an equilateral triangle of side `1 / 2`. Turning it by a multiple of
  `π / 3` gives an orientation `x + y i` with `0 ≤ x` and `|y| ≤ 1 / 2`.
* Compactness. The closure of a convex cover is again a convex cover of the same area, since the
  frontier of a convex set is null. A closed convex cover through the rectangle's vertices is
  bounded, because no triangle with vertices in the cover has more area than the cover.
* Projections. Triangles spanned by `AB` and other points of the cover, and the bounding box of the
  cover, bound the area `a` below. This gives `c + 2 s ≤ 8 a` from the rectangle,
  `√3 x + |y| ≤ 8 a` from the triangle, and a mixed bound from the two together. A polygonal worm
  of unit length whose width in every direction is at least `0.4355` gives
  `c + 2 · 0.4355 ≤ 8 a`.
* Conclusion. `area_bound_of_projections` shows that these four inequalities together force
  `0.232239 ≤ a`.

## References

* T. Khandhawit, D. Pagonakis and S. Sriswasdi, *Lower bound for convex hull area and universal
  cover problems*, International Journal of Computational Geometry & Applications **23** (2013).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace MoserConvexWormCoverConstant

/-- **Khandhawit–Pagonakis–Sriswasdi 2013 lower bound on the convex worm cover constant (claim).**
This proposition asserts that $0.232239 \le \mu$, where $\mu$ is the convex worm cover constant:
the infimum of the areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$ such that every
continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$ can be moved into $\Omega$
by a rotation followed by a translation.

Source: Optimization Problems, constant 13a, closed claim
`lowerBoundKhandhawitPagonakisSriswasdi2013`.
-/
def lowerBoundKhandhawitPagonakisSriswasdi2013 : Prop :=
  (232239 : ℝ) / 1000000 ≤ convexWormCoverConstant

section Helpers

private lemma rectangle_sine_le {c s : ℝ} (hc : 0 ≤ c)
    (hcircle : c ^ 2 + s ^ 2 = 1) (h : c + 2 * s ≤ 1.857912) :
    s ≤ 0.494315 := by
  by_contra! hn
  have hsq := mul_nonneg (show 0 ≤ 1.857912 - 2 * s - c by linarith)
    (show 0 ≤ 1.857912 - 2 * s + c by linarith)
  have hd := mul_nonneg (sub_nonneg.mpr hn.le)
    (show 0 ≤ 4 * 1.857912 - 5 * (s + 0.494315) by linarith)
  nlinarith only [hsq, hd, hcircle]

private lemma triangle_sine_le {r x y : ℝ} (hr : 0 ≤ r) (hrsq : r ^ 2 = 3)
    (hx : 0 ≤ x) (hy : y ≤ 1 / 2) (hcircle : x ^ 2 + y ^ 2 = 1)
    (h : r * x + y ≤ 1.857912) : y ≤ 0.143884 := by
  by_contra! hn
  have hsq := mul_nonneg (show 0 ≤ 1.857912 - y - r * x by linarith)
    (show 0 ≤ 1.857912 - y + r * x by nlinarith [mul_nonneg hr hx])
  have hprod : (r * x) * (r * x) = 3 * (1 - y ^ 2) := by
    calc
      (r * x) * (r * x) = r ^ 2 * x ^ 2 := by ring
      _ = _ := by rw [hrsq, show x ^ 2 = 1 - y ^ 2 by linarith]
  have hd := mul_nonneg (sub_nonneg.mpr hn.le)
    (show 0 ≤ 2 * 1.857912 - 4 * (y + 0.143884) by linarith)
  nlinarith only [hsq, hprod, hd]

private lemma cosine_chord {c s : ℝ} (hc : 0 ≤ c) (hcircle : c ^ 2 + s ^ 2 = 1)
    (hs : 0.16 ≤ s) (ht : s ≤ 0.494315) :
    1.0435113 - 0.3524645 * s ≤ c := by
  let L : ℝ := 1.0435113 - 0.3524645 * s
  change L ≤ c
  by_contra! hn
  have hsq : 0 < L ^ 2 - c ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hn) (show 0 < L + c by linarith)]
  have hbound : L ^ 2 + s ^ 2 ≤ 1 := by
    dsimp [L]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht), ht]
  linarith

-- Section 3 of Khandhawit, Pagonakis and Sriswasdi reduces the area estimate to
-- competing bounds. Here c and s are the cosine and sine of the long side of
-- the rectangle. The triangle's orientation is represented by x and y.
private lemma area_bound_of_projections {a c s x y : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hx : 0 ≤ x) (hy : |y| ≤ 1 / 2) (hxy : x ^ 2 + y ^ 2 = 1)
    (hrect : c + 2 * s ≤ 8 * a) (htri : Real.sqrt 3 * x + |y| ≤ 8 * a)
    (hmixed : c + (Real.sqrt 3 * x - y) / 2 * c + (x + Real.sqrt 3 * y) / 2 * s ≤ 8 * a)
    (hwide : c + 2 * 0.4355 ≤ 8 * a) : (0.232239 : ℝ) ≤ a := by
  by_contra! ha
  have hr := Real.sqrt_nonneg (3 : ℝ)
  have hrsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hu := rectangle_sine_le hc hcs (by linarith)
  have hv := triangle_sine_le hr hrsq hx hy (by simpa using hxy) (by linarith)
  rcases le_total s 0.16 with hlo | hlo
  · have hc' : 0.987 ≤ c := by
      by_contra! hn
      nlinarith only [hcs, mul_nonneg hs (sub_nonneg.mpr hlo),
        mul_nonneg hc (sub_nonneg.mpr hn.le), hn, hlo]
    linarith
  · have hx' : 0.98959455 ≤ x := by
      by_contra! hn
      have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith only [hxy, hsq, mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hv),
        mul_nonneg hx (sub_nonneg.mpr hn.le), hn, hv]
    have hr' : 1.7320508 ≤ Real.sqrt 3 := by
      by_contra! hn
      nlinarith only [hrsq, mul_nonneg hr (sub_nonneg.mpr hn.le), hn]
    have hr'' : Real.sqrt 3 ≤ 1.73205081 := by
      by_contra! hn
      nlinarith only [hrsq, mul_nonneg hr (sub_nonneg.mpr hn.le), hn]
    have hsign : Real.sqrt 3 * s ≤ c := by
      have hsmall : Real.sqrt 3 * s ≤ 0.86 := by
        calc
          Real.sqrt 3 * s ≤ 1.73205081 * 0.494315 :=
            mul_le_mul hr'' hu hs (by norm_num)
          _ ≤ 0.86 := by norm_num
      have hl := cosine_chord hc hcs hlo hu
      linarith
    have hmin : 1.7850719 * c + 0.6194044 * s ≤
        c + (Real.sqrt 3 * x - y) / 2 * c + (x + Real.sqrt 3 * y) / 2 * s := by
      have h₁ : (1.7320508 : ℝ) * 0.98959455 ≤ Real.sqrt 3 * x :=
        mul_le_mul hr' hx' (by norm_num) hr
      have h₂ : y ≤ 0.143884 := (le_abs_self y).trans hv
      have h₃ := mul_nonneg (sub_nonneg.mpr hsign) (sub_nonneg.mpr h₂)
      have h₄ := mul_nonneg hc (sub_nonneg.mpr h₁)
      have h₅ := mul_nonneg hs (sub_nonneg.mpr hx')
      have h₆ := mul_nonneg hs (sub_nonneg.mpr
        (mul_le_mul_of_nonneg_right hr' (by norm_num : (0 : ℝ) ≤ 0.143884)))
      nlinarith only [h₃, h₄, h₅, h₆, hc, hs]
    have hchord := cosine_chord hc hcs hlo hu
    have hcert : 1.857912 ≤ 1.7850719 * c + 0.6194044 * s := by linarith
    linarith

private def tracedBy (S : Set ℂ) (d : ℝ) (p : ℂ) : Prop :=
  ∃ f : ℝ → ℂ, LipschitzWith 1 f ∧ f d = p ∧ S ⊆ f '' Icc 0 d

private lemma tracedBy_singleton (p : ℂ) : tracedBy {p} 0 p := by
  refine ⟨fun _ ↦ p, LipschitzWith.mk_one (fun _ _ ↦ by simp), rfl, ?_⟩
  rintro _ rfl
  exact ⟨0, by simp, rfl⟩

private lemma tracedBy_insert {S : Set ℂ} {d e : ℝ} {p q : ℂ}
    (h : tracedBy S d p) (hd : 0 ≤ d) (hde : d < e) (hpq : ‖q - p‖ ≤ e - d) :
    tracedBy (insert q S) e q := by
  obtain ⟨f, hf, hfd, hS⟩ := h
  let line := fun t : ℝ ↦ p + ((t - d) / (e - d)) • (q - p)
  have hline (u v : ℝ) : dist (line u) (line v) ≤ dist u v := by
    rw [dist_eq_norm, Real.dist_eq]
    have heq : line u - line v = ((u - v) / (e - d)) • (q - p) := by
      dsimp [line]
      rw [add_sub_add_left_eq_sub]
      change ((u - d) / (e - d)) • (q - p) - ((v - d) / (e - d)) • (q - p) = _
      rw [← sub_smul]
      have h : (u - d) / (e - d) - (v - d) / (e - d) = (u - v) / (e - d) := by ring
      rw [h, Complex.real_smul]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.mpr hde)]
    exact (mul_le_mul_of_nonneg_left hpq (by positivity)).trans_eq
      (div_mul_cancel₀ _ (sub_ne_zero.mpr hde.ne'))
  have hld : line d = p := by simp [line]
  let g := fun t ↦ if t ≤ d then f t else line t
  have hgl (u : ℝ) (hu : u ≤ d) : g u = f u := ite_eq_left hu
  have hgr (u : ℝ) (hu : d < u) : g u = line u := ite_eq_right hu.not_ge
  have hcross (u v : ℝ) (hu : u ≤ d) (hv : d < v) : dist (g u) (g v) ≤ dist u v := by
    rw [hgl u hu, hgr v hv]
    calc
      dist (f u) (line v) ≤ dist (f u) p + dist p (line v) := dist_triangle ..
      _ ≤ dist u d + dist d v := by
        exact add_le_add (by simpa [hfd] using hf.dist_le_mul u d)
          (by simpa [hld] using hline d v)
      _ = dist u v := by
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu),
          abs_of_nonpos (sub_nonpos.mpr hv.le), abs_of_nonpos (sub_nonpos.mpr (hu.trans hv.le))]
        ring
  refine ⟨g, LipschitzWith.mk_one ?_, ?_, ?_⟩
  · intro u v
    by_cases hu : u ≤ d <;> by_cases hv : v ≤ d
    · simpa [hgl u hu, hgl v hv] using hf.dist_le_mul u v
    · exact hcross u v hu (lt_of_not_ge hv)
    · simpa only [dist_comm] using hcross v u hv (lt_of_not_ge hu)
    · rw [hgr u (lt_of_not_ge hu), hgr v (lt_of_not_ge hv)]
      exact hline u v
  · rw [hgr _ hde]
    change p + ((e - d) / (e - d)) • (q - p) = q
    rw [div_self (sub_ne_zero.mpr hde.ne'), one_smul, add_sub_cancel]
  · rintro z (rfl | hz)
    · refine ⟨e, ⟨hd.trans hde.le, le_rfl⟩, ?_⟩
      rw [hgr _ hde]
      change p + ((e - d) / (e - d)) • (z - p) = z
      rw [div_self (sub_ne_zero.mpr hde.ne'), one_smul, add_sub_cancel]
    · obtain ⟨t, ht, rfl⟩ := hS hz
      exact ⟨t, ⟨ht.1, ht.2.trans hde.le⟩, hgl t ht.2⟩

private lemma variation_smul (f : ArcParameter → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    eVariationOn (fun t ↦ r • f t) univ = ENNReal.ofReal r * eVariationOn f univ := by
  unfold eVariationOn
  simp_rw [edist_dist, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr,
    ENNReal.ofReal_mul hr, ← Finset.mul_sum, ENNReal.mul_iSup]

private lemma cover_tracedBy {Ω S : Set ℂ} {d : ℝ} {p : ℂ}
    (hΩ : IsConvexUniversalCover Ω) (h : tracedBy S d p) (hd : d ≤ 1) :
    ∃ θ b, ∀ z ∈ S, move θ b z ∈ Ω := by
  obtain ⟨f, hf, -, hS⟩ := h
  let F : ArcParameter → ℂ := fun t ↦ f t
  let v := eVariationOn F univ
  have hv : v ≤ 1 := by
    simpa [F, v, Function.comp_def, parameter_variation] using
      hf.lipschitzOnWith.comp_eVariationOn_le
        (g := (Subtype.val : ArcParameter → ℝ)) (s := univ) (mapsTo_univ _ _)
  have hvfin : v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hv
  by_cases hvz : v = 0
  · obtain ⟨b, hb⟩ := hΩ.1
    refine ⟨0, b - F 0, fun z hz ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := hS hz
    let u : ArcParameter := ⟨t, ht.1, ht.2.trans hd⟩
    have he : F u = F 0 := edist_eq_zero.mp
      ((eVariationOn.eq_zero_iff F).mp hvz u (mem_univ _) 0 (mem_univ _))
    change move 0 (b - F 0) (F u) ∈ Ω
    simpa [he, move] using hb
  have hvpos : 0 < v.toReal := ENNReal.toReal_pos hvz hvfin
  let path : C(ArcParameter, ℂ) :=
    ⟨fun t ↦ v.toReal⁻¹ • F t,
      (hf.continuous.comp continuous_subtype_val).const_smul v.toReal⁻¹⟩
  have hlen : eVariationOn path univ = 1 := by
    change eVariationOn (fun t ↦ v.toReal⁻¹ • F t) univ = 1
    rw [variation_smul _ (inv_nonneg.mpr hvpos.le), ENNReal.ofReal_inv_of_pos hvpos,
      ENNReal.ofReal_toReal hvfin]
    exact ENNReal.inv_mul_cancel hvz hvfin
  obtain ⟨θ, b, hb⟩ := hΩ.2.2 ⟨path, hlen⟩
  change ∀ t, move θ b (v.toReal⁻¹ • F t) ∈ Ω at hb
  refine ⟨θ, v.toReal • b + (1 - v.toReal) • move θ b (v.toReal⁻¹ • F 0), ?_⟩
  intro z hz
  obtain ⟨t, ht, rfl⟩ := hS hz
  let u : ArcParameter := ⟨t, ht.1, ht.2.trans hd⟩
  have hvle : v.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hv
  have hm := hΩ.2.1 (hb u) (hb 0) hvpos.le (sub_nonneg.mpr hvle)
    (by ring : v.toReal + (1 - v.toReal) = 1)
  convert hm using 1
  change move θ _ (F u) = _
  simp only [move, Complex.real_smul]
  push_cast
  have hne : (v.toReal : ℂ) ≠ 0 := by exact_mod_cast hvpos.ne'
  field_simp [hne]
  ring

private lemma norm_sq_coordinates (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma norm_le_of_coordinates {z : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (h : z.re ^ 2 + z.im ^ 2 ≤ d ^ 2) : ‖z‖ ≤ d := by
  nlinarith only [norm_sq_coordinates z, norm_nonneg z, h, hd]

-- This polygonal path has enough width for the area estimate.
private def broadPoints : Set ℂ :=
  {⟨0.230, 0⟩, ⟨0.1755, 0.166⟩, ⟨0.1483, 0.221⟩, ⟨0, 0.437⟩,
    ⟨-0.1483, 0.221⟩, ⟨-0.1755, 0.166⟩, ⟨-0.230, 0⟩}

private lemma broadPoints_traced :
    tracedBy broadPoints 1 ⟨0.230, 0⟩ := by
  have h := tracedBy_singleton (⟨-0.230, 0⟩ : ℂ)
  have h₁ := tracedBy_insert (e := 0.175) (q := ⟨-0.1755, 0.166⟩) h
    (by norm_num) (by norm_num) (by
      apply norm_le_of_coordinates <;> norm_num)
  have h₂ := tracedBy_insert (e := 0.237) (q := ⟨-0.1483, 0.221⟩) h₁
    (by norm_num) (by norm_num) (by
      apply norm_le_of_coordinates <;> norm_num)
  have h₃ := tracedBy_insert (e := 0.5) (q := ⟨0, 0.437⟩) h₂
    (by norm_num) (by norm_num) (by
      apply norm_le_of_coordinates <;> norm_num)
  have h₄ := tracedBy_insert (e := 0.763) (q := ⟨0.1483, 0.221⟩) h₃
    (by norm_num) (by norm_num) (by
      apply norm_le_of_coordinates <;> norm_num)
  have h₅ := tracedBy_insert (e := 0.825) (q := ⟨0.1755, 0.166⟩) h₄
    (by norm_num) (by norm_num) (by
      apply norm_le_of_coordinates <;> norm_num)
  exact tracedBy_insert h₅ (by norm_num) (by norm_num) (by
    apply norm_le_of_coordinates <;> norm_num)

private lemma cone_projection {k a b a₁ a₂ : ℝ} {u v : ℂ}
    (hk : 0 ≤ k) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hu : k * ‖u‖ ≤ a * u.re + b * u.im) (hv : k * ‖v‖ ≤ a * v.re + b * v.im)
    (h : ‖a₁ • u + a₂ • v‖ = 1) :
    k ≤ a * (a₁ • u + a₂ • v).re + b * (a₁ • u + a₂ • v).im := by
  calc
    k = k * ‖a₁ • u + a₂ • v‖ := by rw [h, mul_one]
    _ ≤ k * (a₁ * ‖u‖ + a₂ * ‖v‖) := by
      gcongr
      simpa only [norm_smul, Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂] using
        norm_add_le (a₁ • u) (a₂ • v)
    _ ≤ _ := by
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hu ha₁, mul_le_mul_of_nonneg_left hv ha₂]

private lemma projection_between_slopes {k a b x y m n : ℝ} (hk : 0 ≤ k)
    (hmn : m < n) (hm : m * x ≤ y) (hn : y ≤ n * x)
    (hunit : ‖(⟨x, y⟩ : ℂ)‖ = 1)
    (h₁ : k * ‖(⟨1, m⟩ : ℂ)‖ ≤ a + b * m)
    (h₂ : k * ‖(⟨1, n⟩ : ℂ)‖ ≤ a + b * n) : k ≤ a * x + b * y := by
  let a₁ := (n * x - y) / (n - m)
  let a₂ := (y - m * x) / (n - m)
  have hden := sub_pos.mpr hmn
  have heq : a₁ • (⟨1, m⟩ : ℂ) + a₂ • (⟨1, n⟩ : ℂ) = ⟨x, y⟩ := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, mul_one, a₁, a₂] <;>
      field_simp [hden.ne'] <;> ring
  have h := cone_projection hk
    (div_nonneg (sub_nonneg.mpr hn) hden.le)
    (div_nonneg (sub_nonneg.mpr hm) hden.le)
    (u := ⟨1, m⟩) (v := ⟨1, n⟩)
    (by simpa using h₁) (by simpa using h₂) (heq.symm ▸ hunit)
  rwa [heq] at h

private lemma broad_projection {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hunit : ‖(⟨x, y⟩ : ℂ)‖ = 1) :
    ∃ a b : ℝ, (⟨a, b⟩ : ℂ) ∈ broadPoints ∧ (⟨-a, b⟩ : ℂ) ∈ broadPoints ∧
      0.4355 ≤ (0.230 + a) * x + b * y := by
  have ray (m a b : ℝ) (h : 0 ≤ a + b * m)
      (hsq : 1 + m ^ 2 ≤ ((a + b * m) / 0.4355) ^ 2) :
      0.4355 * ‖(⟨1, m⟩ : ℂ)‖ ≤ a + b * m := by
    have hn := norm_le_of_coordinates (z := (⟨1, m⟩ : ℂ))
      (div_nonneg h (by norm_num : (0 : ℝ) ≤ 0.4355)) (by simpa using hsq)
    simpa only [mul_comm] using (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.4355)).mp hn
  by_cases h₁ : y ≤ 0.33 * x
  · refine ⟨0.230, 0, by simp [broadPoints], by simp [broadPoints], ?_⟩
    exact projection_between_slopes (m := 0) (n := 0.33) (by norm_num) (by norm_num)
      (by simpa using hy) h₁ hunit
      (ray _ _ _ (by norm_num) (by norm_num)) (ray _ _ _ (by norm_num) (by norm_num))
  by_cases h₂ : y ≤ 0.5 * x
  · refine ⟨0.1755, 0.166, by simp [broadPoints], by simp [broadPoints], ?_⟩
    exact projection_between_slopes (m := 0.33) (n := 0.5) (by norm_num) (by norm_num)
      (le_of_not_ge h₁) h₂ hunit
      (ray _ _ _ (by norm_num) (by norm_num)) (ray _ _ _ (by norm_num) (by norm_num))
  by_cases h₃ : y ≤ 0.69 * x
  · refine ⟨0.1483, 0.221, by simp [broadPoints], by simp [broadPoints], ?_⟩
    exact projection_between_slopes (m := 0.5) (n := 0.69) (by norm_num) (by norm_num)
      (le_of_not_ge h₂) h₃ hunit
      (ray _ _ _ (by norm_num) (by norm_num)) (ray _ _ _ (by norm_num) (by norm_num))
  refine ⟨0, 0.437, by simp [broadPoints], by simp [broadPoints], ?_⟩
  have heq : x • (⟨1, 0.69⟩ : ℂ) + (y - 0.69 * x) • (⟨0, 1⟩ : ℂ) = ⟨x, y⟩ := by
    apply Complex.ext
    · simp
    · simp
      ring
  have hi : ‖(⟨0, 1⟩ : ℂ)‖ = 1 := Complex.norm_I
  have h := cone_projection (k := 0.4355) (a := 0.230) (b := 0.437)
    (by norm_num) hx (sub_nonneg.mpr (le_of_not_ge h₃))
    (u := ⟨1, 0.69⟩) (v := ⟨0, 1⟩)
    (by simpa using ray 0.69 0.230 0.437 (by norm_num) (by norm_num))
    (by norm_num [hi]) (heq.symm ▸ hunit)
  rw [heq] at h
  simpa only [add_zero] using h

private lemma broad_width {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ p ∈ broadPoints, ∃ q ∈ broadPoints,
      0.4355 ≤ |u.re * (p.re - q.re) + u.im * (p.im - q.im)| := by
  have hunit : ‖(⟨|u.re|, |u.im|⟩ : ℂ)‖ = 1 := by
    nlinarith only [norm_sq_coordinates (⟨|u.re|, |u.im|⟩ : ℂ), norm_sq_coordinates u,
      sq_abs u.re, sq_abs u.im, hu, norm_nonneg (⟨|u.re|, |u.im|⟩ : ℂ)]
  obtain ⟨a, b, hp, hq, hab⟩ := broad_projection (abs_nonneg _) (abs_nonneg _) hunit
  have hl : (⟨-0.230, 0⟩ : ℂ) ∈ broadPoints := by simp [broadPoints]
  have hr : (⟨0.230, 0⟩ : ℂ) ∈ broadPoints := by simp [broadPoints]
  rcases le_total 0 u.re with he | he <;> rcases le_total 0 u.im with hm | hm
  · refine ⟨_, hp, _, hl, ?_⟩
    apply (le_abs_self _).trans' _
    rw [abs_of_nonneg he, abs_of_nonneg hm] at hab
    change 0.4355 ≤ u.re * (a - (-0.230)) + u.im * (b - 0)
    linarith
  · refine ⟨_, hr, _, hq, ?_⟩
    apply (le_abs_self _).trans' _
    rw [abs_of_nonneg he, abs_of_nonpos hm] at hab
    change 0.4355 ≤ u.re * (0.230 - -a) + u.im * (0 - b)
    linarith
  · refine ⟨_, hq, _, hr, ?_⟩
    apply (le_abs_self _).trans' _
    rw [abs_of_nonpos he, abs_of_nonneg hm] at hab
    change 0.4355 ≤ u.re * (-a - 0.230) + u.im * (b - 0)
    linarith
  · refine ⟨_, hl, _, hp, ?_⟩
    apply (le_abs_self _).trans' _
    rw [abs_of_nonpos he, abs_of_nonpos hm] at hab
    change 0.4355 ≤ u.re * (-0.230 - a) + u.im * (0 - b)
    linarith

private noncomputable def triangle (p q r : ℂ) : Set ℂ := convexHull ℝ {p, q, r}

private lemma triangle_compact (p q r : ℂ) : IsCompact (triangle p q r) :=
  (by simp : ({p, q, r} : Set ℂ).Finite).isCompact_convexHull ℝ

private lemma triangle_subset {K : Set ℂ} (hK : Convex ℝ K) {p q r : ℂ}
    (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K) : triangle p q r ⊆ K := by
  apply convexHull_min _ hK
  rintro _ (rfl | rfl | rfl)
  · exact hp
  · exact hq
  · exact hr

private lemma triangle_area (p q r : ℂ) :
    (volume (triangle p q r)).toReal =
      |(q.re - p.re) * (r.im - p.im) - (q.im - p.im) * (r.re - p.re)| / 2 := by
  let e := Complex.orthonormalBasisOneI.repr
  have he : e '' triangle p q r = convexHull ℝ {e p, e q, e r} := by
    change (e.toLinearEquiv.toLinearMap : ℂ → EuclideanSpace ℝ (Fin 2)) '' _ = _
    rw [triangle, LinearMap.image_convexHull]
    simp
  have hpre : e.symm ⁻¹' triangle p q r = e '' triangle p q r := by
    ext x
    exact ⟨fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩, by
      rintro ⟨y, hy, rfl⟩
      simpa using hy⟩
  have hvol := e.symm.measurePreserving.measure_preimage
    (triangle_compact p q r).isClosed.measurableSet.nullMeasurableSet
  rw [hpre, he] at hvol
  rw [← hvol, toReal_volume_convexHull_triangle]
  have hcoord (z : ℂ) : (e z).ofLp = ![z.re, z.im] :=
    Complex.orthonormalBasisOneI_repr_apply z
  simp only [← map_sub, hcoord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.sub_re, Complex.sub_im]

private noncomputable def coordForm (a b : ℝ) : ℂ →ₗ[ℝ] ℝ :=
  a • Complex.reCLM.toLinearMap + b • Complex.imCLM.toLinearMap

private lemma coordForm_apply (a b : ℝ) (z : ℂ) :
    coordForm a b z = a * z.re + b * z.im := rfl

private lemma null_coord_line {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (o : ℂ) :
    volume {z : ℂ | coordForm a b z = coordForm a b o} = 0 := by
  let f := coordForm a b
  have he : {z : ℂ | f z = f o} = (fun z : ℂ ↦ -o + z) ⁻¹' (f.ker : Set ℂ) := by
    ext z
    change f z = f o ↔ f (-o + z) = 0
    rw [map_add, map_neg, neg_add_eq_sub, sub_eq_zero]
  rw [he, measure_preimage_add]
  apply Measure.addHaar_submodule
  intro htop
  rcases hab with ha | hb
  · have h : (1 : ℂ) ∈ f.ker := htop ▸ Submodule.mem_top
    have h' : f 1 = 0 := LinearMap.mem_ker.mp h
    exact ha (by simpa [f, coordForm_apply] using h')
  · have h : Complex.I ∈ f.ker := htop ▸ Submodule.mem_top
    have h' : f Complex.I = 0 := LinearMap.mem_ker.mp h
    exact hb (by simpa [f, coordForm_apply] using h')

private lemma triangle_form_le {a b d : ℝ} {p q r : ℂ}
    (hp : coordForm a b p ≤ d) (hq : coordForm a b q ≤ d) (hr : coordForm a b r ≤ d) :
    ∀ z ∈ triangle p q r, coordForm a b z ≤ d :=
  triangle_subset (convex_halfSpace_le (coordForm a b).isLinear d) hp hq hr

private lemma triangle_form_ge {a b d : ℝ} {p q r : ℂ}
    (hp : d ≤ coordForm a b p) (hq : d ≤ coordForm a b q) (hr : d ≤ coordForm a b r) :
    ∀ z ∈ triangle p q r, d ≤ coordForm a b z :=
  triangle_subset (convex_halfSpace_ge (coordForm a b).isLinear d) hp hq hr

private lemma separated_triangles {S T : Set ℂ} {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (o : ℂ) (hS : ∀ z ∈ S, coordForm a b z ≤ coordForm a b o)
    (hT : ∀ z ∈ T, coordForm a b o ≤ coordForm a b z) : AEDisjoint volume S T := by
  apply le_antisymm _ bot_le
  change volume (S ∩ T) ≤ 0
  rw [← null_coord_line hab o]
  exact measure_mono fun z hz ↦ le_antisymm (hS z hz.1) (hT z hz.2)

private lemma triangle_area_sum_le {ι : Type*} [Fintype ι] {K : Set ℂ}
    {p q r : ι → ℂ} (hf : volume K ≠ ⊤)
    (hsub : ∀ i, triangle (p i) (q i) (r i) ⊆ K)
    (hd : Pairwise fun i j ↦ AEDisjoint volume (triangle (p i) (q i) (r i))
      (triangle (p j) (q j) (r j))) :
    (∑ i, (volume (triangle (p i) (q i) (r i))).toReal) ≤ (volume K).toReal := by
  classical
  let S := fun i ↦ triangle (p i) (q i) (r i)
  have hsum : (∑ i, volume (S i)) ≤ volume K := by
    rw [← measure_biUnion_finset₀ (s := Finset.univ) (f := S)
      (fun i _ j _ hij ↦ hd hij)
      (fun i _ ↦ (triangle_compact ..).isClosed.measurableSet.nullMeasurableSet)]
    exact measure_mono (iUnion₂_subset fun i _ ↦ hsub i)
  have hreal := ENNReal.toReal_mono hf hsum
  rwa [ENNReal.toReal_sum
    (fun i _ ↦ (triangle_compact (p i) (q i) (r i)).measure_lt_top.ne)] at hreal

private lemma segment_area {K : Set ℂ} {a b p q : ℂ}
    (hK : Convex ℝ K) (hf : volume K ≠ ⊤)
    (ha : a ∈ K) (hb : b ∈ K) (hp : p ∈ K) (hq : q ∈ K) :
    |(b.re - a.re) * (p.im - q.im) - (b.im - a.im) * (p.re - q.re)| / 2 ≤ (volume K).toReal := by
  classical
  let A := (b.re - a.re) * (p.im - a.im) - (b.im - a.im) * (p.re - a.re)
  let B := (b.re - a.re) * (q.im - a.im) - (b.im - a.im) * (q.re - a.re)
  rw [show (b.re - a.re) * (p.im - q.im) - (b.im - a.im) * (p.re - q.re) =
    A - B by dsimp [A, B]; ring]
  have hA : |A| / 2 ≤ (volume K).toReal := by
    rw [← triangle_area]
    exact ENNReal.toReal_mono hf (measure_mono (triangle_subset hK ha hb hp))
  have hB : |B| / 2 ≤ (volume K).toReal := by
    rw [← triangle_area]
    exact ENNReal.toReal_mono hf (measure_mono (triangle_subset hK ha hb hq))
  have hsum (hAB : A ≤ 0) (hBA : 0 ≤ B) : |A| / 2 + |B| / 2 ≤ (volume K).toReal := by
    by_cases he : a = b
    · subst b
      simp [A, B]
    have hne : -(b.im - a.im) ≠ 0 ∨ b.re - a.re ≠ 0 := by
      by_contra! hn
      apply he
      apply Complex.ext <;> linarith [hn.1, hn.2]
    have hdis : AEDisjoint volume (triangle a b p) (triangle a b q) := by
      apply separated_triangles hne a
      · apply triangle_form_le <;> simp only [coordForm_apply]
        · rfl
        · ring_nf
          exact le_rfl
        · dsimp [A] at hAB
          linarith
      · apply triangle_form_ge <;> simp only [coordForm_apply]
        · rfl
        · ring_nf
          exact le_rfl
        · dsimp [B] at hBA
          linarith
    let r : Fin 2 → ℂ := ![p, q]
    have h := triangle_area_sum_le (p := fun _ : Fin 2 ↦ a) (q := fun _ ↦ b) (r := r) hf
      (by
        intro i
        fin_cases i
        · exact triangle_subset hK ha hb hp
        · exact triangle_subset hK ha hb hq)
      (by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hdis
        · exact hdis.symm
        · exact (hij rfl).elim)
    simpa [Fin.sum_univ_two, r, triangle_area, A, B] using h
  by_cases h1 : A ≤ 0 <;> by_cases h2 : B ≤ 0
  · rw [abs_of_nonpos h1] at hA
    rw [abs_of_nonpos h2] at hB
    rw [div_le_iff₀ (by norm_num), abs_le]
    constructor <;> linarith
  · have h' := hsum h1 (le_of_not_ge h2)
    rw [abs_of_nonpos h1, abs_of_nonneg (le_of_not_ge h2)] at h'
    rw [abs_of_nonpos (by linarith : A - B ≤ 0)]
    linarith
  · have h' : |B| / 2 + |A| / 2 ≤ (volume K).toReal := by
      let r : Fin 2 → ℂ := ![q, p]
      have hne : -(b.im - a.im) ≠ 0 ∨ b.re - a.re ≠ 0 := by
        by_contra! hn
        have hzero : A = 0 := by
          dsimp [A]
          simp [show b.im - a.im = 0 by linarith [hn.1], hn.2]
        exact h1 hzero.le
      have hdis : AEDisjoint volume (triangle a b q) (triangle a b p) := by
        apply separated_triangles hne a
        · apply triangle_form_le <;> simp only [coordForm_apply]
          · rfl
          · ring_nf
            exact le_rfl
          · dsimp [B] at h2
            linarith
        · apply triangle_form_ge <;> simp only [coordForm_apply]
          · rfl
          · ring_nf
            exact le_rfl
          · dsimp [A] at h1
            linarith
      have h := triangle_area_sum_le (p := fun _ : Fin 2 ↦ a) (q := fun _ ↦ b) (r := r) hf
        (by
          intro i
          fin_cases i
          · exact triangle_subset hK ha hb hq
          · exact triangle_subset hK ha hb hp)
        (by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hdis
          · exact hdis.symm
          · exact (hij rfl).elim)
      simpa [Fin.sum_univ_two, r, triangle_area, A, B] using h
    rw [abs_of_nonpos h2, abs_of_nonneg (le_of_not_ge h1)] at h'
    rw [abs_of_nonneg (by linarith : 0 ≤ A - B)]
    linarith
  · rw [abs_of_nonneg (le_of_not_ge h1)] at hA
    rw [abs_of_nonneg (le_of_not_ge h2)] at hB
    rw [div_le_iff₀ (by norm_num), abs_le]
    constructor <;> linarith


private def rectPoints : Set ℂ := {⟨0.5, 0⟩, ⟨0.5, 0.25⟩, ⟨0, 0.25⟩, 0}

-- Use the rectangle and one triangle on each side with an extremal point as its apex.
-- At a corner the line toward the corresponding corner of the bounding box separates
-- the two adjacent triangles.
private lemma rectangle_area_of_extrema {K : Set ℂ} (hK : Convex ℝ K)
    (hf : volume K ≠ ⊤) (hR : rectPoints ⊆ K)
    {l r b t : ℂ} (hl : l ∈ K) (hr : r ∈ K) (hb : b ∈ K) (ht : t ∈ K)
    (hL : ∀ z ∈ K, l.re ≤ z.re) (hR' : ∀ z ∈ K, z.re ≤ r.re)
    (hB : ∀ z ∈ K, b.im ≤ z.im) (hT : ∀ z ∈ K, z.im ≤ t.im) :
    (r.re - l.re) / 8 + (t.im - b.im) / 4 ≤ (volume K).toReal := by
  let A : ℂ := 0
  let B : ℂ := ⟨0.5, 0⟩
  let C : ℂ := ⟨0.5, 0.25⟩
  let D : ℂ := ⟨0, 0.25⟩
  have hA : A ∈ K := hR (by simp [A, rectPoints])
  have hB' : B ∈ K := hR (by simp [B, rectPoints])
  have hC : C ∈ K := hR (by simp [C, rectPoints])
  have hD : D ∈ K := hR (by simp [D, rectPoints])
  have hleft : l.re ≤ 0 := hL A hA
  have hright : 0.5 ≤ r.re := hR' B hB'
  have hbottom : b.im ≤ 0 := hB A hA
  have htop : 0.25 ≤ t.im := hT C hC
  let p : Fin 6 → ℂ := ![A, B, A, B, A, D]
  let q : Fin 6 → ℂ := ![B, D, D, C, B, C]
  let u : Fin 6 → ℂ := ![D, C, l, r, b, t]
  have hsub (i : Fin 6) : triangle (p i) (q i) (u i) ⊆ K := by
    fin_cases i <;> exact triangle_subset hK (by assumption) (by assumption) (by assumption)
  have hareas :
      (∑ i, (volume (triangle (p i) (q i) (u i))).toReal) =
        (r.re - l.re) / 8 + (t.im - b.im) / 4 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
    norm_num [p, q, u, triangle_area, A, B, C, D, abs_mul, abs_of_nonpos hleft,
      abs_of_nonpos hbottom]
    rw [abs_of_nonneg (show 0 ≤ r.re - 1 / 2 by linarith),
      abs_of_nonneg (show 0 ≤ t.im - 1 / 4 by linarith)]
    ring
  have hadj (x : ℝ) (o e f a b : ℂ) (m n : ℝ) (hn : n = x ∨ n = -x)
      (ha : coordForm m n o ≤ coordForm m n a)
      (hbb : coordForm m n b ≤ coordForm m n o)
      (he : coordForm m n o ≤ coordForm m n e)
      (hff : coordForm m n f ≤ coordForm m n o)
      (hz : x = 0 → volume (triangle o e a) = 0) :
      AEDisjoint volume (triangle o e a) (triangle o f b) := by
    by_cases hx' : x = 0
    · exact AEDisjoint.of_null_left (hz hx')
    have hne : m ≠ 0 ∨ n ≠ 0 := Or.inr (by rcases hn with rfl | rfl <;> simp [hx'])
    exact (separated_triangles hne o (triangle_form_le le_rfl hff hbb)
      (triangle_form_ge le_rfl he ha)).symm
  have hright' : 1 / 2 ≤ r.re := by linarith
  have htop' : 1 / 4 ≤ t.im := by linarith
  have htop0 : 0 ≤ t.im := by linarith
  have hright0 : 0 ≤ r.re := by linarith
  have hsep (i j : Fin 6) (hij : i < j) :
      AEDisjoint volume (triangle (p i) (q i) (u i)) (triangle (p j) (q j) (u j)) := by
    fin_cases i <;> fin_cases j <;> norm_num at hij
    · apply separated_triangles (a := 1) (b := 2) (by norm_num) B
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals norm_num [p, q, u, coordForm_apply, A, B, C, D]
    · apply AEDisjoint.symm
      apply separated_triangles (a := 1) (b := 0) (by norm_num) A
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · apply separated_triangles (a := 1) (b := 0) (by norm_num) B
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · apply AEDisjoint.symm
      apply separated_triangles (a := 0) (b := 1) (by norm_num) A
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · apply separated_triangles (a := 0) (b := 1) (by norm_num) D
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · apply AEDisjoint.symm
      apply separated_triangles (a := 1) (b := 0) (by norm_num) A
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · apply separated_triangles (a := 1) (b := 0) (by norm_num) B
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · apply AEDisjoint.symm
      apply separated_triangles (a := 0) (b := 1) (by norm_num) A
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · apply separated_triangles (a := 0) (b := 1) (by norm_num) D
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · apply separated_triangles (a := 1) (b := 0) (by norm_num) A
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
    · have h := hadj (-l.re)
        A D B l b (b.im) (-l.re)
        (by left; ring) ?_ ?_ ?_ ?_ ?_
      · simpa [p, q, u, triangle, Set.insert_comm] using h
      all_goals
        first
        | norm_num [coordForm_apply, A, B, C, D]
          nlinarith [hB l hl, hL b hb]
        | intro hz
          rw [← ENNReal.ofReal_toReal (triangle_compact ..).measure_lt_top.ne,
            triangle_area]
          norm_num [A, B, C, D] at hz ⊢
          have hzero' : l.re = 0 := by linarith
          simp [hzero']
    · have h := hadj (-l.re)
        D A C l t (-(t.im - 0.25)) (l.re)
        (by right; ring) ?_ ?_ ?_ ?_ ?_
      · simpa [p, q, u, triangle, Set.insert_comm] using h
      all_goals
        first
        | norm_num [coordForm_apply, A, B, C, D]
          nlinarith [hT l hl, hL t ht]
        | intro hz
          rw [← ENNReal.ofReal_toReal (triangle_compact ..).measure_lt_top.ne,
            triangle_area]
          norm_num [A, B, C, D] at hz ⊢
          have hzero' : l.re = 0 := by linarith
          simp [hzero']
    · have h := hadj (r.re - 0.5)
        B C A r b (-b.im) (r.re - 0.5)
        (by left; ring) ?_ ?_ ?_ ?_ ?_
      · simpa [p, q, u, triangle, Set.insert_comm] using h
      all_goals
        first
        | norm_num [coordForm_apply, A, B, C, D]
          nlinarith [hB r hr, hR' b hb]
        | intro hz
          rw [← ENNReal.ofReal_toReal (triangle_compact ..).measure_lt_top.ne,
            triangle_area]
          norm_num [A, B, C, D] at hz ⊢
          have hzero' : r.re = 1 / 2 := by linarith
          simp [hzero']
    · have h := hadj (r.re - 0.5)
        C B D r t (t.im - 0.25) (-(r.re - 0.5))
        (by right; ring) ?_ ?_ ?_ ?_ ?_
      · simpa [p, q, u, triangle, Set.insert_comm] using h
      all_goals
        first
        | norm_num [coordForm_apply, A, B, C, D]
          nlinarith [hT r hr, hR' t ht]
        | intro hz
          rw [← ENNReal.ofReal_toReal (triangle_compact ..).measure_lt_top.ne,
            triangle_area]
          norm_num [A, B, C, D] at hz ⊢
          have hzero' : r.re = 1 / 2 := by linarith
          simp [hzero']
    · apply separated_triangles (a := 0) (b := 1) (by norm_num) A
      all_goals
        first | apply triangle_form_le | apply triangle_form_ge
        all_goals
          norm_num [p, q, u, coordForm_apply, A, B, C, D, hleft, hright', hbottom, htop',
            htop0, hright0]
  rw [← hareas]
  apply triangle_area_sum_le hf hsub
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hsep i j h
  · exact (hsep j i h).symm

private lemma rectPoints_traced : tracedBy rectPoints 1 ⟨0.5, 0⟩ := by
  have h₁ := tracedBy_insert (e := 0.25) (q := ⟨0, 0.25⟩) (tracedBy_singleton 0)
    (by norm_num) (by norm_num) (by apply norm_le_of_coordinates <;> norm_num)
  have h₂ := tracedBy_insert (e := 0.75) (q := ⟨0.5, 0.25⟩) h₁
    (by norm_num) (by norm_num) (by apply norm_le_of_coordinates <;> norm_num)
  have h₃ := tracedBy_insert (e := 1) (q := ⟨0.5, 0⟩) h₂
    (by norm_num) (by norm_num) (by apply norm_le_of_coordinates <;> norm_num)
  exact h₃

private noncomputable def trianglePoints : Set ℂ :=
  {⟨0.5, 0⟩, ⟨0.25, Real.sqrt 3 / 4⟩, 0}

private lemma trianglePoints_traced : tracedBy trianglePoints 1 ⟨0.5, 0⟩ := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h₁ := tracedBy_insert (e := 0.5) (q := ⟨0.25, Real.sqrt 3 / 4⟩) (tracedBy_singleton 0)
    (by norm_num) (by norm_num)
    (by
      apply norm_le_of_coordinates
      · norm_num
      · norm_num
        nlinarith only [hsq])
  exact tracedBy_insert h₁ (by norm_num) (by norm_num)
    (by
      apply norm_le_of_coordinates
      · norm_num
      · norm_num
        nlinarith only [hsq])

private lemma cover_by_phase {K : Set ℂ} (hK : CoversEveryUnitArc K) (arc : UnitArc) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ b : ℂ, ∀ t, u * arc.path t + b ∈ K := by
  obtain ⟨θ, b, hb⟩ := hK arc
  exact ⟨_, Complex.norm_exp_ofReal_mul_I θ, b, hb⟩

private lemma phase_to_cover {K : Set ℂ} (arc : UnitArc) {u b : ℂ} (hu : ‖u‖ = 1)
    (h : ∀ t, u * arc.path t + b ∈ K) :
    ∃ θ b, ∀ t, move θ b (arc.path t) ∈ K := by
  have he : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
    simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
  exact ⟨Complex.arg u, b, by simpa only [move, he] using h⟩

private lemma convex_affine_preimage (e : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ) {K : Set ℂ}
    (hK : Convex ℝ K) : Convex ℝ ((fun z ↦ e z + b) ⁻¹' K) := by
  intro x hx y hy a c ha hc hac
  have h := hK hx hy ha hc hac
  change e (a • x + c • y) + b ∈ K
  convert h using 1
  simp only [map_add, map_smul, smul_add]
  rw [add_add_add_comm, ← add_smul, hac, one_smul]

private lemma volume_affine_preimage (e : ℂ ≃ₗᵢ[ℝ] ℂ) (b : ℂ) {K : Set ℂ}
    (hK : Convex ℝ K) : volume ((fun z ↦ e z + b) ⁻¹' K) = volume K := by
  change volume (e ⁻¹' ((fun z : ℂ ↦ z + b) ⁻¹' K)) = volume K
  rw [e.measurePreserving.measure_preimage, measure_preimage_add_right]
  exact (convex_affine_preimage (LinearIsometryEquiv.refl ℝ ℂ) b hK).nullMeasurableSet volume

private lemma normalized_cover {Ω : Set ℂ} (hΩ : IsConvexUniversalCover Ω) :
    ∃ K : Set ℂ, IsConvexUniversalCover K ∧ rectPoints ⊆ K ∧ volume K = volume Ω := by
  obtain ⟨θ, b, hb⟩ := cover_tracedBy hΩ rectPoints_traced le_rfl
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hne : u ≠ 0 := Complex.exp_ne_zero _
  let e := rotation (⟨u, by simpa [Submonoid.unitSphere] using hu⟩ : Circle)
  let K := (fun z ↦ e z + b) ⁻¹' Ω
  have hrect : rectPoints ⊆ K := hb
  have hcov : CoversEveryUnitArc K := by
    intro arc
    obtain ⟨v, hv, a, ha⟩ := cover_by_phase hΩ.2.2 arc
    apply phase_to_cover arc (u := u⁻¹ * v) (b := u⁻¹ * (a - b))
    · rw [norm_mul, norm_inv, hu, hv, inv_one, one_mul]
    intro t
    change u * (u⁻¹ * v * arc.path t + u⁻¹ * (a - b)) + b ∈ Ω
    convert ha t using 1
    field_simp [hne]
    ring
  exact ⟨K, ⟨hcov.nonempty, convex_affine_preimage e b hΩ.2.1, hcov⟩, hrect,
    volume_affine_preimage e b hΩ.2.1⟩

private lemma cover_closure {K : Set ℂ} (hK : IsConvexUniversalCover K) :
    IsConvexUniversalCover (closure K) := by
  have hcov : CoversEveryUnitArc (closure K) := by
    intro arc
    obtain ⟨θ, b, hb⟩ := hK.2.2 arc
    exact ⟨θ, b, fun t ↦ subset_closure (hb t)⟩
  exact ⟨hcov.nonempty, hK.2.1.closure, hcov⟩

private lemma compact_of_rectangle {K : Set ℂ} (hK : Convex ℝ K) (hcl : IsClosed K)
    (hfin : volume K ≠ ⊤) (hr : rectPoints ⊆ K) : IsCompact K := by
  have h0 : (0 : ℂ) ∈ K := hr (by simp [rectPoints])
  have hb : (⟨0.5, 0⟩ : ℂ) ∈ K := hr (by simp [rectPoints])
  have hd : (⟨0, 0.25⟩ : ℂ) ∈ K := hr (by simp [rectPoints])
  apply (isCompact_closedBall (0 : ℂ) (12 * (volume K).toReal)).of_isClosed_subset hcl
  intro z hz
  have hi := segment_area hK hfin h0 hb hz h0
  have he := segment_area hK hfin h0 hd hz h0
  norm_num [abs_mul] at hi he
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

private lemma cover_reflect {K : Set ℂ} (hK : CoversEveryUnitArc K) (b : ℂ) :
    CoversEveryUnitArc ((fun z ↦ (conj z : ℂ) + b) ⁻¹' K) := by
  intro arc
  let path : C(ArcParameter, ℂ) :=
    ⟨fun t ↦ conj (arc.path t), Complex.continuous_conj.comp arc.path.continuous⟩
  have hlen : eVariationOn path univ = 1 := by
    refine Eq.trans ?_ arc.length_eq_one
    change eVariationOn (fun t ↦ conj (arc.path t)) univ = eVariationOn arc.path univ
    simp only [eVariationOn, Complex.isometry_conj.edist_eq]
  obtain ⟨v, hv, a, ha⟩ := cover_by_phase hK ⟨path, hlen⟩
  apply phase_to_cover arc (u := conj v) (b := conj (a - b)) (by simpa using hv)
  intro t
  change conj (conj v * arc.path t + conj (a - b)) + b ∈ K
  simpa [path, mul_comm, add_assoc] using ha t

private lemma segment_in_cover {K : Set ℂ} (hK : CoversEveryUnitArc K) :
    ∃ a b : ℂ, a ∈ K ∧ b ∈ K ∧ ‖b - a‖ = 1 := by
  obtain ⟨u, hu, v, hv⟩ := cover_by_phase hK straightUnitArc
  refine ⟨v, u + v, ?_, ?_, by simpa using hu⟩
  · simpa [straightUnitArc, straightPath] using hv 0
  · simpa [straightUnitArc, straightPath] using hv 1

private lemma oriented_cover {K : Set ℂ} (hK : IsConvexUniversalCover K)
    (hR : rectPoints ⊆ K) (hc : IsCompact K) :
    ∃ D : Set ℂ, IsConvexUniversalCover D ∧ rectPoints ⊆ D ∧ IsCompact D ∧ volume D = volume K ∧
      ∃ a b : ℂ, a ∈ D ∧ b ∈ D ∧ ‖b - a‖ = 1 ∧ 0 ≤ (b - a).re ∧ (b - a).im ≤ 0 := by
  obtain ⟨a, b, ha, hb, hnorm⟩ := segment_in_cover hK.2.2
  wlog he : 0 ≤ (b - a).re generalizing a b
  · exact this b a hb ha (by rw [← norm_neg, neg_sub]; exact hnorm)
      (by simp only [Complex.sub_re] at *; linarith)
  by_cases hm : (b - a).im ≤ 0
  · exact ⟨K, hK, hR, hc, rfl, a, b, ha, hb, hnorm, he, hm⟩
  let c : ℂ := ⟨0, 0.25⟩
  let f := fun z : ℂ ↦ conj z + c
  let D := f ⁻¹' K
  have hf : ∀ z : ℂ, f (f z) = z := by
    intro z
    apply Complex.ext <;> simp [f, c]
  have hcov : CoversEveryUnitArc D := cover_reflect hK.2.2 c
  have hD : Convex ℝ D := convex_affine_preimage Complex.conjLIE c hK.2.1
  have hrect : rectPoints ⊆ D := by
    rintro z (rfl | rfl | rfl | rfl) <;> apply hR <;>
      simp [rectPoints, f, c, Complex.ext_iff]
  have hcompact : IsCompact D := by
    have himage : D = f '' K := by
      ext z
      exact ⟨fun hz ↦ ⟨f z, hz, hf z⟩, by
        rintro ⟨w, hw, rfl⟩
        change f (f w) ∈ K
        rwa [hf]⟩
    rw [himage]
    exact hc.image (Complex.continuous_conj.add continuous_const)
  refine ⟨D, ⟨hcov.nonempty, hD, hcov⟩, hrect, hcompact,
    volume_affine_preimage Complex.conjLIE c hK.2.1, f a, f b, ?_, ?_, ?_, ?_, ?_⟩
  · change f (f a) ∈ K
    rwa [hf]
  · change f (f b) ∈ K
    rwa [hf]
  · simpa [f, ← map_sub] using hnorm
  · simpa [f, Complex.sub_re, c] using he
  · simp only [f, Complex.sub_im, Complex.add_im, Complex.conj_im]
    simp only [Complex.sub_im] at hm
    linarith

private noncomputable def sixthTurn : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private lemma sixthTurn_sq : sixthTurn ^ 2 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;> norm_num [pow_two, sixthTurn, Complex.mul_re, Complex.mul_im] <;> nlinarith

private lemma sixthTurn_cube : sixthTurn ^ 3 = -1 := by
  rw [pow_succ, sixthTurn_sq]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;> norm_num [sixthTurn, Complex.mul_re, Complex.mul_im] <;> nlinarith

private lemma sixthTurn_fourth : sixthTurn ^ 4 = -sixthTurn := by
  rw [pow_succ, sixthTurn_cube, neg_one_mul]

private lemma sixthTurn_fifth : sixthTurn ^ 5 = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, sixthTurn_cube, neg_one_mul, sixthTurn_sq]
  apply Complex.ext <;> norm_num

private lemma sixthTurn_sixth : sixthTurn ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, sixthTurn_cube]
  norm_num

private lemma sixthTurn_norm : ‖sixthTurn‖ = 1 := by
  have h := norm_sq_coordinates sixthTurn
  change ‖sixthTurn‖ ^ 2 = (1 / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2 at h
  nlinarith [norm_nonneg sixthTurn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma sixthTurn_mod (n : ℕ) : sixthTurn ^ (n % 6) = sixthTurn ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, sixthTurn_sixth, one_pow, mul_one]

private lemma choose_triangle_axis (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ n : ℕ, let v := sixthTurn ^ n * z
      0 ≤ v.re ∧ |v.im| ≤ 1 / 2 := by
  let S := range (fun i : Fin 6 ↦ sixthTurn ^ (i : ℕ) * z)
  have hS : IsCompact S := (finite_range _).isCompact
  obtain ⟨v, hv, hm⟩ := hS.exists_isMaxOn (range_nonempty _) Complex.continuous_re.continuousOn
  obtain ⟨i, rfl⟩ := hv
  let w := sixthTurn ^ (i : ℕ) * z
  have hmem (n : ℕ) : sixthTurn ^ n * w ∈ S := by
    let j : Fin 6 := ⟨(n + (i : ℕ)) % 6, Nat.mod_lt _ (by decide)⟩
    refine ⟨j, ?_⟩
    change sixthTurn ^ ((n + (i : ℕ)) % 6) * z = _
    rw [sixthTurn_mod, pow_add, mul_assoc]
  have h₁ : (sixthTurn * w).re ≤ w.re := hm (by simpa using hmem 1)
  have h₂ : (sixthTurn ^ 5 * w).re ≤ w.re := hm (hmem 5)
  rw [sixthTurn_fifth] at h₂
  norm_num [sixthTurn, Complex.mul_re] at h₁ h₂
  have hr := Real.sqrt_nonneg (3 : ℝ)
  have hpos : Real.sqrt 3 * |w.im| ≤ w.re := by
    rcases le_total 0 w.im with h | h
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos h]
      linarith
  have hre : 0 ≤ w.re := (mul_nonneg hr (abs_nonneg _)).trans hpos
  refine ⟨i, hre, ?_⟩
  have hw : ‖w‖ = 1 := by
    change ‖sixthTurn ^ (i : ℕ) * z‖ = 1
    rw [norm_mul, norm_pow, sixthTurn_norm, hz, one_pow, one_mul]
  have hcircle : w.re ^ 2 + w.im ^ 2 = 1 := by
    rw [← norm_sq_coordinates, hw, one_pow]
  have hprod : (Real.sqrt 3 * |w.im|) ^ 2 = 3 * w.im ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  have him : w.im ^ 2 ≤ 1 / 4 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hr (abs_nonneg w.im)) hpos 2
    linarith
  by_contra! hn
  nlinarith only [him, sq_abs w.im, mul_pos (sub_pos.mpr hn)
    (by linarith : 0 < |w.im| + 1 / 2)]

private lemma triangle_chord (n : ℕ) :
    ∃ p ∈ trianglePoints, ∃ q ∈ trianglePoints,
      p - q = (0.5 : ℂ) * sixthTurn ^ n := by
  rw [← sixthTurn_mod]
  have hn : n % 6 < 6 := Nat.mod_lt _ (by decide)
  let B : ℂ := ⟨0.5, 0⟩
  let C : ℂ := ⟨0.25, Real.sqrt 3 / 4⟩
  have hB : B ∈ trianglePoints := by simp [B, trianglePoints]
  have hC : C ∈ trianglePoints := by simp [C, trianglePoints]
  have h0 : (0 : ℂ) ∈ trianglePoints := by simp [trianglePoints]
  interval_cases h : n % 6
  · exact ⟨B, hB, 0, h0, by apply Complex.ext <;> norm_num [B]⟩
  · exact ⟨C, hC, 0, h0, by
      apply Complex.ext <;> norm_num [C, sixthTurn, Complex.mul_re, Complex.mul_im]
      ring⟩
  · exact ⟨C, hC, B, hB, by
      apply Complex.ext <;> norm_num [B, C, sixthTurn_sq, Complex.mul_re, Complex.mul_im]
      ring⟩
  · exact ⟨0, h0, B, hB, by apply Complex.ext <;> norm_num [B, sixthTurn_cube]⟩
  · exact ⟨0, h0, C, hC, by
      rw [sixthTurn_fourth]
      apply Complex.ext <;>
        norm_num [C, sixthTurn, Complex.mul_re, Complex.mul_im]
      ring⟩
  · exact ⟨B, hB, C, hC, by
      apply Complex.ext <;>
        norm_num [B, C, sixthTurn_fifth, Complex.mul_re, Complex.mul_im]
      ring⟩

private lemma chosen_chord {K : Set ℂ} {w d : ℂ}
    (htri : ∀ z ∈ trianglePoints, w * z + d ∈ K) (n j : ℕ) :
    ∃ p ∈ K, ∃ q ∈ K, p - q = (0.5 : ℂ) * (sixthTurn ^ n * w) * sixthTurn ^ j := by
  obtain ⟨P, hP, Q, hQ, he⟩ := triangle_chord (n + j)
  refine ⟨_, htri P hP, _, htri Q hQ, ?_⟩
  rw [add_sub_add_right_eq_sub, ← mul_sub, he, pow_add]
  ring

private lemma mul_star_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  have h := norm_sq_coordinates z
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im] <;> nlinarith

private lemma cover_phase_traced {K S : Set ℂ} {d : ℝ} {p : ℂ}
    (hK : IsConvexUniversalCover K) (h : tracedBy S d p) (hd : d ≤ 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∃ b : ℂ, ∀ z ∈ S, w * z + b ∈ K := by
  obtain ⟨θ, b, hb⟩ := cover_tracedBy hK h hd
  exact ⟨_, Complex.norm_exp_ofReal_mul_I θ, b, hb⟩

private lemma cover_vertical_span {K : Set ℂ} (hK : IsConvexUniversalCover K) :
    ∃ p ∈ K, ∃ q ∈ K, 0.4355 ≤ |p.im - q.im| := by
  obtain ⟨w, hw, b, hb⟩ := cover_phase_traced hK broadPoints_traced le_rfl
  let v : ℂ := ⟨w.im, w.re⟩
  have hv : ‖v‖ = 1 := by
    have h := norm_sq_coordinates v
    change ‖v‖ ^ 2 = w.im ^ 2 + w.re ^ 2 at h
    nlinarith only [h, norm_sq_coordinates w, hw, norm_nonneg v]
  obtain ⟨P, hP, Q, hQ, hwidth⟩ := broad_width hv
  refine ⟨_, hb P hP, _, hb Q hQ, ?_⟩
  convert hwidth using 2
  simp only [Complex.add_im, Complex.mul_im]
  dsimp [v]
  ring

private lemma area_of_oriented_cover {K : Set ℂ} (hK : IsConvexUniversalCover K)
    (hr : rectPoints ⊆ K) (hc : IsCompact K)
    {A B : ℂ} (hA : A ∈ K) (hB : B ∈ K)
    (hnorm : ‖B - A‖ = 1) (hre : 0 ≤ (B - A).re) (him : (B - A).im ≤ 0) :
    (0.232239 : ℝ) ≤ (volume K).toReal := by
  let u := B - A
  let c := u.re
  let s := -u.im
  let a := (volume K).toReal
  have hu : u = ⟨c, -s⟩ := by apply Complex.ext <;> simp [c, s]
  have h1 : c ^ 2 + s ^ 2 = 1 := by
    have h := norm_sq_coordinates u
    rw [show ‖u‖ = 1 from hnorm] at h
    simpa [c, s] using h.symm
  have hs : 0 ≤ s := neg_nonneg.mpr him
  have hf : volume K ≠ ⊤ := hc.measure_lt_top.ne
  obtain ⟨w, hw, d, hd⟩ := cover_phase_traced hK trianglePoints_traced le_rfl
  have hz : ‖w * conj u‖ = 1 := by
    rw [norm_mul, hw, Complex.norm_conj, show ‖u‖ = 1 from hnorm, mul_one]
  obtain ⟨n, hx, hy⟩ := choose_triangle_axis (w * conj u) hz
  let v := sixthTurn ^ n * (w * conj u)
  let x := v.re
  let y := v.im
  have hv : ‖v‖ = 1 := by
    change ‖sixthTurn ^ n * (w * conj u)‖ = 1
    rw [norm_mul, norm_pow, sixthTurn_norm, hz, one_pow, one_mul]
  have h2 : x ^ 2 + y ^ 2 = 1 := by
    simpa [x, y, hv] using (norm_sq_coordinates v).symm
  have hrot : sixthTurn ^ n * w = u * v := by
    dsimp [v]
    have h := mul_star_of_norm_one hnorm
    calc
      sixthTurn ^ n * w = (sixthTurn ^ n * w) * 1 := by rw [mul_one]
      _ = (sixthTurn ^ n * w) * (u * conj u) := by rw [h]
      _ = _ := by ring
  obtain ⟨p, hp, q, hq, hplus⟩ := chosen_chord hd n 1
  obtain ⟨P, hP, Q, hQ, hminus⟩ := chosen_chord hd n 2
  rw [hrot, pow_one] at hplus
  rw [hrot, sixthTurn_sq] at hminus
  have hcancel : conj u * u = 1 := by rw [mul_comm, mul_star_of_norm_one hnorm]
  have cancel (g : ℂ) : conj u * ((0.5 : ℂ) * (u * v) * g) = (0.5 : ℂ) * v * g := by
    calc
      _ = (conj u * u) * ((0.5 : ℂ) * v * g) := by ring
      _ = _ := by rw [hcancel, one_mul]
  have himplus : (conj u * (p - q)).im = (Real.sqrt 3 * x + y) / 4 := by
    rw [hplus, cancel]
    norm_num [sixthTurn, Complex.mul_re, Complex.mul_im, x, y]
    ring
  have himminus : (conj u * (P - Q)).im = (Real.sqrt 3 * x - y) / 4 := by
    rw [hminus, cancel]
    norm_num [Complex.mul_re, Complex.mul_im, x, y]
    ring
  have hseg {m n : ℂ} (hm : m ∈ K) (hn : n ∈ K) :
      |(conj u * (m - n)).im| / 2 ≤ a := by
    simpa only [u, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, neg_mul, ← sub_eq_add_neg] using segment_area hK.2.1 hf hA hB hm hn
  have h0 : (0 : ℂ) ∈ K := hr (by simp [rectPoints])
  have hC : (⟨0.5, 0.25⟩ : ℂ) ∈ K := hr (by simp [rectPoints])
  have hrect : c + 2 * s ≤ 8 * a := by
    have h := hseg hC h0
    have hh := (le_abs_self _).trans ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h)
    norm_num [hu, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hh
    linarith
  have htri : Real.sqrt 3 * x + |y| ≤ 8 * a := by
    have h₁ := hseg hp hq
    have h₂ := hseg hP hQ
    rw [himplus] at h₁
    rw [himminus] at h₂
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      linarith [le_abs_self ((Real.sqrt 3 * x + y) / 4)]
    · rw [abs_of_nonpos h]
      linarith [le_abs_self ((Real.sqrt 3 * x - y) / 4)]
  obtain ⟨l, hl, hL⟩ := hc.exists_isMinOn hK.1 Complex.continuous_re.continuousOn
  obtain ⟨r, hr', hR⟩ := hc.exists_isMaxOn hK.1 Complex.continuous_re.continuousOn
  obtain ⟨b, hb, hbot⟩ := hc.exists_isMinOn hK.1 Complex.continuous_im.continuousOn
  obtain ⟨t, ht, htop⟩ := hc.exists_isMaxOn hK.1 Complex.continuous_im.continuousOn
  have hL' (z : ℂ) (hz : z ∈ K) : l.re ≤ z.re := hL hz
  have hR' (z : ℂ) (hz : z ∈ K) : z.re ≤ r.re := hR hz
  have hb' (z : ℂ) (hz : z ∈ K) : b.im ≤ z.im := hbot hz
  have ht' (z : ℂ) (hz : z ∈ K) : z.im ≤ t.im := htop hz
  have ha := rectangle_area_of_extrema hK.2.1 hf hr hl hr' hb ht hL' hR' hb' ht'
  have hxspan : c ≤ r.re - l.re := by
    change B.re - A.re ≤ r.re - l.re
    linarith [hL' A hA, hR' B hB]
  have hspan {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K) : |p.im - q.im| ≤ t.im - b.im := by
    rw [abs_le]
    constructor <;> linarith [hb' p hp, hb' q hq, ht' p hp, ht' q hq]
  obtain ⟨p', hp', q', hq', hwidth⟩ := cover_vertical_span hK
  have hwide : c + 2 * 0.4355 ≤ 8 * a := by
    change _ ≤ 8 * (volume K).toReal
    linarith [hwidth.trans (hspan hp' hq')]
  have hmix : c + (Real.sqrt 3 * x - y) / 2 * c +
      (x + Real.sqrt 3 * y) / 2 * s ≤ 8 * a := by
    have hbnd := (le_abs_self _).trans (hspan hP hQ)
    have him' : P.im - Q.im =
        (c * (Real.sqrt 3 * x - y) + s * (x + Real.sqrt 3 * y)) / 4 := by
      rw [← Complex.sub_im, hminus, hu]
      norm_num [Complex.mul_re, Complex.mul_im, x, y]
      ring
    rw [him'] at hbnd
    change _ ≤ 8 * (volume K).toReal
    linarith only [ha, hxspan, hbnd]
  exact area_bound_of_projections hre hs h1 hx hy h2 hrect htri hmix hwide

end Helpers

/-- **Khandhawit–Pagonakis–Sriswasdi 2013 lower bound on the convex worm cover constant.** Let
$\mu$ be the convex worm cover constant, the infimum of the areas of the nonempty convex sets
$\Omega \subseteq \mathbb{C}$ such that every continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of
length exactly $1$ can be moved into $\Omega$ by a rotation followed by a translation. Then
$0.232239 \le \mu$.

Source: Optimization Problems, constant 13a, closed claim
`lowerBoundKhandhawitPagonakisSriswasdi2013`.
-/
public theorem lowerBoundKhandhawitPagonakisSriswasdi2013_holds :
    lowerBoundKhandhawitPagonakisSriswasdi2013
    := by
  obtain ⟨Ω, hΩ, hμ⟩ := minimalConvexCoverExists_holds
  obtain ⟨K, hK, hR, hvol⟩ := normalized_cover hΩ
  have hcvol : volume (closure K) = volume K :=
    measure_congr (closure_ae_eq_of_null_frontier (hK.2.1.addHaar_frontier volume))
  have hfin : volume (closure K) ≠ ⊤ := by
    rw [hcvol, hvol, hμ]
    exact ENNReal.ofReal_ne_top
  have hR' : rectPoints ⊆ closure K := hR.trans subset_closure
  have hcompact := compact_of_rectangle hK.2.1.closure isClosed_closure hfin hR'
  obtain ⟨D, hD, hrect, hcomp, harea, a, b, ha, hb, hn, hre, him⟩ :=
    oriented_cover (cover_closure hK) hR' hcompact
  have h := area_of_oriented_cover hD hrect hcomp ha hb hn hre him
  rw [harea, hcvol, hvol, hμ,
    ENNReal.toReal_ofReal convexWormCoverConstant_nonneg] at h
  simpa only [lowerBoundKhandhawitPagonakisSriswasdi2013,
    show (0.232239 : ℝ) = 232239 / 1000000 by norm_num] using h

end MoserConvexWormCoverConstant
