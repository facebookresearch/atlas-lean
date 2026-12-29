/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.Degenerate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The area of a lattice polygon from its left and right boundaries

The area of the Newton polygon of a finite set of lattice points is the trapezoid sum of its
right boundary minus that of its left boundary, both sampled at the integer heights.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted
open scoped Pointwise
open MeasureTheory Set

section Basic

variable (S : Finset (Fin 2 → ℤ))

/-- Every exponent of a support `S`, seen as a point of `ℝ²`, lies in the Newton polygon of `S`. -/
theorem cast_mem_newtonPolygon {u : Fin 2 → ℤ} (hu : u ∈ S) :
    (fun i ↦ (u i : ℝ)) ∈ newtonPolygon S :=
  subset_convexHull ℝ _ ⟨u, hu, rfl⟩

private theorem convex_newtonPolygon : Convex ℝ (newtonPolygon S) := convex_convexHull ℝ _

private theorem isCompact_newtonPolygon : IsCompact (newtonPolygon S) := by
  unfold newtonPolygon
  exact (S.finite_toSet.image _).isCompact_convexHull ℝ

variable {S}

/-- Every exponent of a nonempty support `S` has height at least `lo S`. -/
theorem lo_le (hS : S.Nonempty) {u : Fin 2 → ℤ} (hu : u ∈ S) : lo S hS ≤ u 1 := by
  unfold lo
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun u : Fin 2 → ℤ ↦ u 1) hu)

/-- Every exponent of a nonempty support `S` has height at most `hi S`. -/
theorem le_hi (hS : S.Nonempty) {u : Fin 2 → ℤ} (hu : u ∈ S) : u 1 ≤ hi S hS := by
  unfold hi
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun u : Fin 2 → ℤ ↦ u 1) hu)

/-- A nonempty support `S` has an exponent of height `lo S`. -/
theorem exists_mem_lo (hS : S.Nonempty) : ∃ u ∈ S, u 1 = lo S hS := by
  obtain ⟨u, hu, h⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image fun u ↦ u 1) (hS.image _))
  exact ⟨u, hu, h⟩

/-- A nonempty support `S` has an exponent of height `hi S`. -/
theorem exists_mem_hi (hS : S.Nonempty) : ∃ u ∈ S, u 1 = hi S hS := by
  obtain ⟨u, hu, h⟩ := Finset.mem_image.mp (Finset.max'_mem (S.image fun u ↦ u 1) (hS.image _))
  exact ⟨u, hu, h⟩

/-- The lowest height of a nonempty support is at most its highest height. -/
theorem lo_le_hi (hS : S.Nonempty) : lo S hS ≤ hi S hS := by
  obtain ⟨u, hu, -⟩ := exists_mem_lo hS
  exact (lo_le hS hu).trans (le_hi hS hu)

-- Every point of the Newton polygon lies between the lowest and highest heights.
private theorem height_mem_Icc (hS : S.Nonempty) {p : Fin 2 → ℝ} (hp : p ∈ newtonPolygon S) :
    p 1 ∈ Icc (lo S hS : ℝ) (hi S hS) := by
  have hconv : Convex ℝ {p : Fin 2 → ℝ | p 1 ∈ Icc (lo S hS : ℝ) (hi S hS)} := by
    have h1 : Convex ℝ {p : Fin 2 → ℝ | (lo S hS : ℝ) ≤ p 1} :=
      convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).isLinear _
    have h2 : Convex ℝ {p : Fin 2 → ℝ | p 1 ≤ (hi S hS : ℝ)} :=
      convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).isLinear _
    exact h1.inter h2
  refine convexHull_min ?_ hconv hp
  rintro _ ⟨u, hu, rfl⟩
  change (lo S hS : ℝ) ≤ (u 1 : ℝ) ∧ (u 1 : ℝ) ≤ hi S hS
  exact ⟨by exact_mod_cast lo_le hS hu, by exact_mod_cast le_hi hS hu⟩

-- The fiber of the Newton polygon at a height.
private def fiber (j : ℝ) : Set ℝ :=
  (fun p : Fin 2 → ℝ ↦ p 0) '' {p | p ∈ newtonPolygon S ∧ p 1 = j}

private theorem isCompact_fiber (j : ℝ) : IsCompact (fiber (S := S) j) := by
  refine IsCompact.image ?_ (continuous_apply 0)
  change IsCompact (newtonPolygon S ∩ {p : Fin 2 → ℝ | p 1 = j})
  exact (isCompact_newtonPolygon S).inter_right (isClosed_eq (continuous_apply 1) continuous_const)

private theorem fiber_nonempty (hS : S.Nonempty) {j : ℝ} (hj : j ∈ Icc (lo S hS : ℝ) (hi S hS)) :
    (fiber (S := S) j).Nonempty := by
  obtain ⟨u, hu, hul⟩ := exists_mem_lo hS
  obtain ⟨v, hv, hvh⟩ := exists_mem_hi hS
  have hP := convex_newtonPolygon S
  rcases eq_or_lt_of_le (lo_le_hi hS) with heq | hlt
  · refine ⟨u 0, fun i ↦ (u i : ℝ), ⟨cast_mem_newtonPolygon S hu, ?_⟩, rfl⟩
    have : (lo S hS : ℝ) = hi S hS := by exact_mod_cast heq
    simp only
    rw [hul]
    linarith [hj.1, hj.2]
  · have hlt' : (lo S hS : ℝ) < hi S hS := by exact_mod_cast hlt
    set θ : ℝ := (j - lo S hS) / (hi S hS - lo S hS)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hj.1]) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hj.2])
    refine ⟨_, (1 - θ) • (fun i ↦ (u i : ℝ)) + θ • (fun i ↦ (v i : ℝ)),
      ⟨hP (cast_mem_newtonPolygon S hu) (cast_mem_newtonPolygon S hv) (by linarith) hθ0
        (by ring), ?_⟩, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hul, hvh]
    simp only [θ]
    field_simp
    ring

private theorem leftB_mem (hS : S.Nonempty) {j : ℝ} (hj : j ∈ Icc (lo S hS : ℝ) (hi S hS)) :
    leftB S j ∈ fiber (S := S) j :=
  (isCompact_fiber j).sInf_mem (fiber_nonempty hS hj)

private theorem rightB_mem (hS : S.Nonempty) {j : ℝ} (hj : j ∈ Icc (lo S hS : ℝ) (hi S hS)) :
    rightB S j ∈ fiber (S := S) j :=
  (isCompact_fiber j).sSup_mem (fiber_nonempty hS hj)

/-- At the height of a point `p` of the Newton polygon of `S`, the left boundary is at most the
first coordinate of `p`. -/
theorem leftB_le {p : Fin 2 → ℝ} (hp : p ∈ newtonPolygon S) : leftB S (p 1) ≤ p 0 :=
  csInf_le (isCompact_fiber _).bddBelow ⟨p, ⟨hp, rfl⟩, rfl⟩

private theorem le_rightB {p : Fin 2 → ℝ} (hp : p ∈ newtonPolygon S) : p 0 ≤ rightB S (p 1) :=
  le_csSup (isCompact_fiber _).bddAbove ⟨p, ⟨hp, rfl⟩, rfl⟩

/-- Let `S` be a nonempty support and `j` a real number with `lo S ≤ j ≤ hi S`. Then the point
`(leftB S j, j)` of the left boundary lies in the Newton polygon of `S`. -/
theorem leftB_point_mem (hS : S.Nonempty) {j : ℝ} (hj : j ∈ Icc (lo S hS : ℝ) (hi S hS)) :
    (![leftB S j, j] : Fin 2 → ℝ) ∈ newtonPolygon S := by
  obtain ⟨p, ⟨hp, hpj⟩, hp0⟩ := leftB_mem hS hj
  convert hp using 1
  ext i
  fin_cases i
  · exact hp0.symm
  · exact hpj.symm

private theorem rightB_point_mem (hS : S.Nonempty) {j : ℝ} (hj : j ∈ Icc (lo S hS : ℝ) (hi S hS)) :
    (![rightB S j, j] : Fin 2 → ℝ) ∈ newtonPolygon S := by
  obtain ⟨p, ⟨hp, hpj⟩, hp0⟩ := rightB_mem hS hj
  convert hp using 1
  ext i
  fin_cases i
  · exact hp0.symm
  · exact hpj.symm

-- The Newton polygon is the region between its two boundaries.
private theorem mem_newtonPolygon_iff (hS : S.Nonempty) (p : Fin 2 → ℝ) :
    p ∈ newtonPolygon S ↔
      p 1 ∈ Icc (lo S hS : ℝ) (hi S hS) ∧ p 0 ∈ Icc (leftB S (p 1)) (rightB S (p 1)) := by
  refine ⟨fun hp ↦ ⟨height_mem_Icc hS hp, leftB_le hp, le_rightB hp⟩, ?_⟩
  rintro ⟨hj, hl, hr⟩
  have hL := leftB_point_mem hS hj
  have hR := rightB_point_mem hS hj
  rcases eq_or_lt_of_le (hl.trans hr) with heq | hlt
  · convert hL using 1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      linarith
    · simp
  · set θ : ℝ := (p 0 - leftB S (p 1)) / (rightB S (p 1) - leftB S (p 1))
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    convert convex_newtonPolygon S hL hR (by linarith : 0 ≤ 1 - θ) hθ0 (by ring) using 1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      simp only [θ]
      field_simp
      ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      ring

/-- The left boundary of the Newton polygon of a nonempty support `S` is a convex function of the
height on the interval `[lo S, hi S]`. -/
theorem convexOn_leftB (hS : S.Nonempty) :
    ConvexOn ℝ (Icc (lo S hS : ℝ) (hi S hS)) (leftB S) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := convex_newtonPolygon S (leftB_point_mem hS hx) (leftB_point_mem hS hy) ha hb hab
  have := leftB_le h
  simpa using this

-- The right boundary is concave.
private theorem concaveOn_rightB (hS : S.Nonempty) :
    ConcaveOn ℝ (Icc (lo S hS : ℝ) (hi S hS)) (rightB S) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := convex_newtonPolygon S (rightB_point_mem hS hx) (rightB_point_mem hS hy) ha hb hab
  have := le_rightB h
  simpa using this

end Basic

section PL

/-- **Secant inequality.** Let `f` be a real function, convex on a set `s` of real numbers, and let
`x ≤ y ≤ z` with `x` and `z` in `s`. Then `(z - x) f(y) ≤ (z - y) f(x) + (y - x) f(z)`. -/
theorem secant_le_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {x y z : ℝ}
    (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - x) * f y ≤ (z - y) * f x + (y - x) * f z := by
  rcases eq_or_lt_of_le (hxy.trans hyz) with hxz | hxz
  · subst hxz
    have : y = x := le_antisymm hyz hxy
    subst this
    simp
  have hpos : 0 < z - x := by linarith
  have ha : 0 ≤ (z - y) / (z - x) := div_nonneg (by linarith) hpos.le
  have hb : 0 ≤ (y - x) / (z - x) := div_nonneg (by linarith) hpos.le
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
  have key := hf.2 hx hz ha hb hab
  have harg : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [harg] at key
  simp only [smul_eq_mul] at key
  have := mul_le_mul_of_nonneg_left key hpos.le
  calc (z - x) * f y ≤ (z - x) * ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) := this
    _ = (z - y) * f x + (y - x) * f z := by field_simp

variable {S : Finset (Fin 2 → ℤ)}

-- The affine piece through the left boundary at the heights `k` and `k + 1`.
private def leftPiece (S : Finset (Fin 2 → ℤ)) (k : ℤ) (h : ℝ) : ℝ :=
  leftB S k + (h - k) * (leftB S (k + 1) - leftB S k)

private theorem continuous_leftPiece (k : ℤ) : Continuous (leftPiece S k) := by
  unfold leftPiece
  fun_prop

private theorem int_mem_Icc (hS : S.Nonempty) {i : ℤ} (h1 : lo S hS ≤ i) (h2 : i ≤ hi S hS) :
    (i : ℝ) ∈ Icc (lo S hS : ℝ) (hi S hS) :=
  ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem leftPiece_le_leftB (hS : S.Nonempty) {k j : ℤ} (hk : lo S hS ≤ k)
    (hk' : k + 1 ≤ hi S hS) (hj : lo S hS ≤ j) (hj' : j ≤ hi S hS) :
    leftPiece S k j ≤ leftB S j := by
  have hc := convexOn_leftB hS
  unfold leftPiece
  rcases le_or_gt j k with hjk | hjk
  · have h := secant_le_of_convexOn hc (int_mem_Icc hS hj hj') (int_mem_Icc hS (by omega) hk')
      (y := (k : ℝ)) (by exact_mod_cast hjk) (by push_cast; linarith)
    push_cast at h
    nlinarith
  · have h := secant_le_of_convexOn hc (int_mem_Icc hS hk (by omega)) (int_mem_Icc hS hj hj')
      (y := ((k + 1 : ℤ) : ℝ)) (by push_cast; linarith)
      (by exact_mod_cast (show k + 1 ≤ j by omega))
    push_cast at h ⊢
    nlinarith

private theorem leftB_le_leftPiece (hS : S.Nonempty) {k : ℤ} (hk : lo S hS ≤ k)
    (hk' : k + 1 ≤ hi S hS) {h : ℝ} (hh : h ∈ Icc (k : ℝ) (k + 1)) :
    leftB S h ≤ leftPiece S k h := by
  have hc := convexOn_leftB hS
  have h2 := secant_le_of_convexOn hc (int_mem_Icc hS hk (by omega)) (int_mem_Icc hS (by omega) hk')
    hh.1 (by push_cast; exact hh.2)
  unfold leftPiece
  push_cast at h2 ⊢
  nlinarith

-- The piecewise linear function through the left boundary at the integer heights.
private def leftPL (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty)
    (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty) (h : ℝ) : ℝ :=
  (Finset.Ico (lo S hS) (hi S hS)).sup' hne (fun k ↦ leftPiece S k h)

private theorem continuous_leftPL (hS : S.Nonempty)
    (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty) :
    Continuous (leftPL S hS hne) :=
  Continuous.finset_sup'_apply hne fun k _ ↦ continuous_leftPiece k

private theorem convexOn_leftPL (hS : S.Nonempty)
    (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty) :
    ConvexOn ℝ univ (leftPL S hS hne) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [leftPL, smul_eq_mul]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hx := Finset.le_sup' (fun k ↦ leftPiece S k x) hk
  have hy := Finset.le_sup' (fun k ↦ leftPiece S k y) hk
  calc leftPiece S k (a * x + b * y) = a * leftPiece S k x + b * leftPiece S k y := by
        unfold leftPiece
        have hb' : b = 1 - a := by linarith
        subst hb'
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private theorem leftPL_int_le (hS : S.Nonempty) (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty)
    {j : ℤ} (hj : lo S hS ≤ j) (hj' : j ≤ hi S hS) : leftPL S hS hne j ≤ leftB S j := by
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  exact leftPiece_le_leftB hS hk.1 (by omega) hj hj'

private theorem leftPL_le_leftB (hS : S.Nonempty) (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty)
    {h : ℝ} (hh : h ∈ Icc (lo S hS : ℝ) (hi S hS)) : leftPL S hS hne h ≤ leftB S h := by
  classical
  have hp := leftB_point_mem hS hh
  rw [newtonPolygon, ← Finset.coe_image] at hp
  obtain ⟨w, hw0, hw1, hcm⟩ := Finset.mem_convexHull'.mp hp
  have h1 : ∑ y ∈ S.image (fun u : Fin 2 → ℤ ↦ fun i ↦ (u i : ℝ)), w y * y 1 = h := by
    have := congrFun hcm 1
    simpa [Finset.sum_apply] using this
  have h0 : ∑ y ∈ S.image (fun u : Fin 2 → ℤ ↦ fun i ↦ (u i : ℝ)), w y * y 0 = leftB S h := by
    have := congrFun hcm 0
    simpa [Finset.sum_apply] using this
  have bound : ∀ y ∈ S.image (fun u : Fin 2 → ℤ ↦ fun i ↦ (u i : ℝ)),
      leftPL S hS hne (y 1) ≤ y 0 := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact (leftPL_int_le hS hne (lo_le hS hu) (le_hi hS hu)).trans
      (leftB_le (cast_mem_newtonPolygon S hu))
  calc leftPL S hS hne h
      = leftPL S hS hne (∑ y ∈ S.image (fun u : Fin 2 → ℤ ↦ fun i ↦ (u i : ℝ)), w y • y 1) := by
        simp only [smul_eq_mul, h1]
    _ ≤ ∑ y ∈ S.image (fun u : Fin 2 → ℤ ↦ fun i ↦ (u i : ℝ)), w y • leftPL S hS hne (y 1) :=
        (convexOn_leftPL hS hne).map_sum_le hw0 hw1 (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ y ∈ S.image (fun u : Fin 2 → ℤ ↦ fun i ↦ (u i : ℝ)), w y * y 0 :=
        Finset.sum_le_sum fun y hy ↦ by
          rw [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (bound y hy) (hw0 y hy)
    _ = leftB S h := h0

private theorem leftB_le_leftPL (hS : S.Nonempty) (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty)
    {h : ℝ} (hh : h ∈ Icc (lo S hS : ℝ) (hi S hS)) : leftB S h ≤ leftPL S hS hne h := by
  obtain ⟨k0, hk0⟩ := hne
  have hk0' := Finset.mem_Ico.mp hk0
  set k : ℤ := min ⌊h⌋ (hi S hS - 1)
  have hlok : lo S hS ≤ k := by
    have : lo S hS ≤ ⌊h⌋ := Int.le_floor.mpr hh.1
    omega
  have hkhi : k + 1 ≤ hi S hS := by omega
  have hkmem : k ∈ Finset.Ico (lo S hS) (hi S hS) := Finset.mem_Ico.mpr ⟨hlok, by omega⟩
  have hhk : h ∈ Icc (k : ℝ) (k + 1) := by
    rcases le_or_gt ⌊h⌋ (hi S hS - 1) with hfl | hfl
    · have hk : k = ⌊h⌋ := min_eq_left hfl
      rw [hk]
      exact ⟨Int.floor_le h, (Int.lt_floor_add_one h).le⟩
    · have hk : k = hi S hS - 1 := min_eq_right hfl.le
      have h2 : (hi S hS : ℝ) - 1 < h := by
        have : hi S hS ≤ ⌊h⌋ := by omega
        have := (Int.le_floor.mp this)
        linarith
      rw [hk]
      push_cast
      exact ⟨h2.le, by linarith [hh.2]⟩
  exact (leftB_le_leftPiece hS hlok hkhi hhk).trans (Finset.le_sup' (fun k ↦ leftPiece S k h) hkmem)

private theorem leftPL_eq (hS : S.Nonempty) (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty)
    {h : ℝ} (hh : h ∈ Icc (lo S hS : ℝ) (hi S hS)) : leftPL S hS hne h = leftB S h :=
  le_antisymm (leftPL_le_leftB hS hne hh) (leftB_le_leftPL hS hne hh)

private theorem leftPL_eq_piece (hS : S.Nonempty) (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty)
    {k : ℤ} (hk : k ∈ Finset.Ico (lo S hS) (hi S hS)) {h : ℝ} (hh : h ∈ Icc (k : ℝ) (k + 1)) :
    leftPL S hS hne h = leftPiece S k h := by
  have hk' := Finset.mem_Ico.mp hk
  have hmem : h ∈ Icc (lo S hS : ℝ) (hi S hS) := by
    have h1 : (lo S hS : ℝ) ≤ k := by exact_mod_cast hk'.1
    have h2 : (k : ℝ) + 1 ≤ hi S hS := by exact_mod_cast (show k + 1 ≤ hi S hS by omega)
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  refine le_antisymm ?_ (Finset.le_sup' (fun k ↦ leftPiece S k h) hk)
  rw [leftPL_eq hS hne hmem]
  exact leftB_le_leftPiece hS hk'.1 (by omega) hh

end PL

section Reflection

variable {S : Finset (Fin 2 → ℤ)}

/-- The reflection of a nonempty support is nonempty. -/
theorem refl_nonempty (hS : S.Nonempty) : (refl S).Nonempty := hS.map

private theorem image_height_refl (S : Finset (Fin 2 → ℤ)) :
    (refl S).image (fun u ↦ u 1) = S.image (fun u ↦ u 1) := by
  classical
  rw [refl, Finset.map_eq_image, Finset.image_image]
  rfl

/-- The reflection `(i, j) ↦ (-i, j)` preserves the lowest height of a nonempty support. -/
theorem lo_refl (hS : S.Nonempty) : lo (refl S) (refl_nonempty hS) = lo S hS := by
  simp only [lo, image_height_refl]

/-- The reflection `(i, j) ↦ (-i, j)` preserves the highest height of a nonempty support. -/
theorem hi_refl (hS : S.Nonempty) : hi (refl S) (refl_nonempty hS) = hi S hS := by
  simp only [hi, image_height_refl]

-- The real reflection `(p₀, p₁) ↦ (-p₀, p₁)`.
private def realNegFirst : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' !![-1, 0; 0, 1]

private theorem realNegFirst_apply (p : Fin 2 → ℝ) : realNegFirst p = ![-p 0, p 1] := by
  ext i
  fin_cases i <;> simp [realNegFirst, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem newtonPolygon_refl (S : Finset (Fin 2 → ℤ)) :
    newtonPolygon (refl S) = realNegFirst '' newtonPolygon S := by
  rw [newtonPolygon, newtonPolygon, LinearMap.image_convexHull, Set.image_image, refl]
  congr 1
  ext p
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
    exists_exists_and_eq_and]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [realNegFirst_apply]
  constructor <;> rintro rfl <;> ext i <;> fin_cases i <;> simp [negFirst]

private theorem fiber_refl (S : Finset (Fin 2 → ℤ)) (j : ℝ) :
    fiber (S := refl S) j = -fiber (S := S) j := by
  ext x
  simp only [fiber, newtonPolygon_refl, Set.mem_image, Set.mem_ofPred_eq, Set.mem_neg]
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hj⟩, rfl⟩
    rw [realNegFirst_apply] at hj ⊢
    exact ⟨p, ⟨hp, by simpa using hj⟩, by simp⟩
  · rintro ⟨p, ⟨hp, hj⟩, hx⟩
    refine ⟨realNegFirst p, ⟨⟨p, hp, rfl⟩, by simpa [realNegFirst_apply] using hj⟩, ?_⟩
    rw [realNegFirst_apply]
    simp [hx]

private theorem leftB_refl (S : Finset (Fin 2 → ℤ)) (j : ℝ) : leftB (refl S) j = -rightB S j := by
  change sInf (fiber (S := refl S) j) = -sSup (fiber (S := S) j)
  rw [fiber_refl, Real.sInf_neg]

/-- The left trapezoid sum of the reflection of a nonempty support `S` under `(i, j) ↦ (-i, j)` is
the negative of the right trapezoid sum of `S`. -/
theorem Lsum_refl (hS : S.Nonempty) : Lsum (refl S) (refl_nonempty hS) = -Rsum S hS := by
  rw [Lsum, Rsum, lo_refl hS, hi_refl hS, ← Finset.sum_neg_distrib]
  simp only [leftB_refl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end Reflection

section Volume

-- The volume of the closed region between two continuous functions on an interval.
private theorem volume_region_Icc (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (hab : a ≤ b) (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    volume {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (f q.1) (g q.1)} =
      ENNReal.ofReal (∫ x in a..b, (g x - f x)) := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (f q.1) (g q.1)} :=
    measurableSet_region_between_cc hf.measurable hg.measurable measurableSet_Icc
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hfib : (fun x ↦ volume (Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc a b ∧
      q.2 ∈ Icc (f q.1) (g q.1)})) = (Icc a b).indicator fun x ↦ ENNReal.ofReal (g x - f x) := by
    funext x
    rw [indicator_apply]
    split_ifs with hx
    · have : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (f q.1) (g q.1)} =
          Icc (f x) (g x) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
      rw [this, Real.volume_Icc]
    · have : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc (f q.1) (g q.1)} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hx h.1
      rw [this, measure_empty]
  rw [hfib, lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · exact ((hg.sub hf).continuousOn.integrableOn_Icc)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact sub_nonneg.mpr (hfg x hx)

-- The integral of an affine piece over a unit interval.
private theorem integral_leftPiece (S : Finset (Fin 2 → ℤ)) (k : ℤ) :
    ∫ h in (k : ℝ)..(k + 1), leftPiece S k h = (leftB S k + leftB S (k + 1)) / 2 := by
  set D := leftB S (k + 1) - leftB S k
  have hfun : leftPiece S k = fun h ↦ (leftB S k - k * D) + h * D := by
    funext h
    simp only [leftPiece, D]
    ring
  rw [hfun]
  have h1 : ∫ h in (k : ℝ)..(k + 1), ((leftB S k - k * D) + h * D) =
      (∫ _ in (k : ℝ)..(k + 1), (leftB S k - k * D)) + ∫ h in (k : ℝ)..(k + 1), h * D :=
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
  rw [h1, intervalIntegral.integral_mul_const, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul, D]
  ring

private theorem integral_leftPL {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty)
    (hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty) :
    ∫ h in (lo S hS : ℝ)..(hi S hS), leftPL S hS hne h = Lsum S hS := by
  set n := (hi S hS - lo S hS).toNat
  have hn : (n : ℤ) = hi S hS - lo S hS := Int.toNat_of_nonneg (by linarith [lo_le_hi hS])
  have hpiece : ∀ i : ℕ, i < n → ∫ h in ((lo S hS + i : ℤ) : ℝ)..((lo S hS + i : ℤ) + 1),
      leftPL S hS hne h =
        (leftB S ((lo S hS + i : ℤ) : ℝ) + leftB S ((lo S hS + i : ℤ) + 1)) / 2 := by
    intro i hi
    rw [← integral_leftPiece S (lo S hS + i)]
    refine intervalIntegral.integral_congr fun h hh ↦ ?_
    rw [uIcc_of_le (by linarith)] at hh
    exact leftPL_eq_piece hS hne (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hh
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := leftPL S hS hne) (a := fun i : ℕ ↦ ((lo S hS + i : ℤ) : ℝ)) (n := n)
    (fun i _ ↦ (continuous_leftPL hS hne).intervalIntegrable _ _)
  simp only [Nat.cast_zero, add_zero] at hsum
  rw [show ((lo S hS + (n : ℤ) : ℤ) : ℝ) = hi S hS by rw [hn]; push_cast; ring] at hsum
  rw [← hsum, Lsum]
  have h1 : ∀ i ∈ Finset.range n,
      ∫ h in ((lo S hS + i : ℤ) : ℝ)..((lo S hS + ((i + 1 : ℕ) : ℤ) : ℤ) : ℝ), leftPL S hS hne h =
        (leftB S ((lo S hS + i : ℤ) : ℝ) + leftB S ((lo S hS + i : ℤ) + 1)) / 2 := by
    intro i hi
    rw [← hpiece i (Finset.mem_range.mp hi)]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_nbij' (fun i ↦ lo S hS + i) (fun k ↦ (k - lo S hS).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢
    omega
  · intro i _
    simp
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    omega
  · intro i _
    push_cast
    ring_nf

private theorem leftB_le_rightB {S : Finset (Fin 2 → ℤ)} (hS : S.Nonempty) {h : ℝ}
    (hh : h ∈ Icc (lo S hS : ℝ) (hi S hS)) : leftB S h ≤ rightB S h := by
  obtain ⟨x, hx⟩ := fiber_nonempty hS hh
  exact (csInf_le (isCompact_fiber h).bddBelow hx).trans (le_csSup (isCompact_fiber h).bddAbove hx)

/-- **Area of a lattice polygon.** The area of the Newton polygon of a nonempty support `S` is the
trapezoid sum `Rsum S` of its right boundary minus the trapezoid sum `Lsum S` of its left
boundary. -/
theorem volume_newtonPolygon (S : Finset (Fin 2 → ℤ)) (hS : S.Nonempty) :
    (volume (newtonPolygon S)).toReal = Rsum S hS - Lsum S hS := by
  rcases eq_or_lt_of_le (lo_le_hi hS) with heq | hlt
  · have hL : Lsum S hS = 0 := by simp [Lsum, heq]
    have hR : Rsum S hS = 0 := by simp [Rsum, heq]
    rw [hL, hR, sub_zero]
    have hsub : newtonPolygon S ⊆
        {p : Fin 2 → ℝ | (![0, 1] : Fin 2 → ℝ) 0 * p 0 + (![0, 1] : Fin 2 → ℝ) 1 * p 1 =
          (lo S hS : ℝ)} := fun p hp ↦ by
      have h1 := height_mem_Icc hS hp
      have h2 : (lo S hS : ℝ) = hi S hS := by exact_mod_cast heq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul,
        one_mul, zero_add, Set.mem_ofPred_eq]
      linarith [h1.1, h1.2]
    have hν : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 1
      simp at this
    rw [measure_mono_null hsub (volume_line _ hν _)]
    simp
  have hne : (Finset.Ico (lo S hS) (hi S hS)).Nonempty :=
    ⟨lo S hS, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
  have hne' : (Finset.Ico (lo (refl S) (refl_nonempty hS))
      (hi (refl S) (refl_nonempty hS))).Nonempty := by
    rwa [lo_refl, hi_refl]
  set L := leftPL S hS hne
  set R : ℝ → ℝ := fun h ↦ -leftPL (refl S) (refl_nonempty hS) hne' h
  have hLeq : ∀ h ∈ Icc (lo S hS : ℝ) (hi S hS), L h = leftB S h :=
    fun h hh ↦ leftPL_eq hS hne hh
  have hReq : ∀ h ∈ Icc (lo S hS : ℝ) (hi S hS), R h = rightB S h := fun h hh ↦ by
    simp only [R]
    rw [leftPL_eq (refl_nonempty hS) hne' (by rwa [lo_refl, hi_refl]), leftB_refl, neg_neg]
  have hLc : Continuous L := continuous_leftPL hS hne
  have hRc : Continuous R := (continuous_leftPL (refl_nonempty hS) hne').neg
  have hP : newtonPolygon S = (fun p : Fin 2 → ℝ ↦ (p 1, p 0)) ⁻¹'
      {q : ℝ × ℝ | q.1 ∈ Icc (lo S hS : ℝ) (hi S hS) ∧ q.2 ∈ Icc (L q.1) (R q.1)} := by
    ext p
    rw [mem_newtonPolygon_iff hS]
    simp only [mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hx⟩
      exact ⟨hj, by rwa [hLeq _ hj, hReq _ hj]⟩
    · rintro ⟨hj, hx⟩
      exact ⟨hj, by rwa [hLeq _ hj, hReq _ hj] at hx⟩
  have hmp : MeasurePreserving (fun p : Fin 2 → ℝ ↦ (p 1, p 0)) volume volume := by
    have h1 := volume_preserving_finTwoArrow ℝ
    have h2 : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    exact h2.comp h1
  have hlohi : (lo S hS : ℝ) ≤ hi S hS := by exact_mod_cast hlt.le
  have hle : ∀ x ∈ Icc (lo S hS : ℝ) (hi S hS), L x ≤ R x := fun x hx ↦ by
    rw [hLeq x hx, hReq x hx]
    exact leftB_le_rightB hS hx
  rw [hP, hmp.measure_preimage (measurableSet_region_between_cc hLc.measurable hRc.measurable
    measurableSet_Icc).nullMeasurableSet, volume_region_Icc L R hLc hRc hlohi hle,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hlohi fun x hx ↦
      sub_nonneg.mpr (hle x hx)),
    intervalIntegral.integral_sub (hRc.intervalIntegrable _ _) (hLc.intervalIntegrable _ _)]
  simp only [R]
  rw [intervalIntegral.integral_neg, integral_leftPL hS hne]
  have h2 := integral_leftPL (refl_nonempty hS) hne'
  rw [lo_refl hS, hi_refl hS, Lsum_refl hS] at h2
  rw [h2]
  ring

end Volume

end MathlibExt.AlgebraicGeometry.Bernstein
