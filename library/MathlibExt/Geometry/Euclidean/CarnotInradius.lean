/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MetaMathlibExt

/-- In a real inner product space of dimension 2, let `n` be a unit vector orthogonal to a
nonzero vector `u`. Every vector `w` orthogonal to `u` is `⟪w, n⟫ • n`. -/
theorem eq_inner_smul_of_inner_eq_zero_of_finrank_eq_two
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (u n : V) (hu : u ≠ 0) (hn : ‖n‖ = 1) (hun : inner (𝕜 := ℝ) u n = 0)
    (w : V) (hw : inner (𝕜 := ℝ) u w = 0) :
    w = (inner (𝕜 := ℝ) w n) • n := by
  have h2 : Module.finrank ℝ V = 1 + 1 := by have h : Module.finrank ℝ V = 2 := Fact.out; omega
  have : Fact (Module.finrank ℝ V = 1 + 1) := Fact.mk h2
  have hfr := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (E := V) (n := 1) (v := u) hu
  have hfin : Module.finrank ℝ ((ℝ ∙ u)ᗮ) = 1 := hfr
  rw [finrank_eq_one_iff'] at hfin
  obtain ⟨g, hg0, hg⟩ := hfin
  have hnmem : n ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact hun
  have hwmem : w ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact hw
  have hn0 : n ≠ 0 := by intro h0; rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨c, hc⟩ := hg ⟨n, hnmem⟩
  obtain ⟨d, hd⟩ := hg ⟨w, hwmem⟩
  have hnc : c • (g : V) = n := by have := congrArg Subtype.val hc; simpa using this
  have hwd : d • (g : V) = w := by have := congrArg Subtype.val hd; simpa using this
  have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hnc; exact hn0 hnc.symm
  have hnn : inner (𝕜 := ℝ) n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hgw : (g : V) = c⁻¹ • n := by
    have h1 : (c⁻¹ * c) • (g : V) = (g : V) := by rw [inv_mul_cancel₀ hc0, one_smul]
    rw [mul_smul, hnc] at h1; exact h1.symm
  have hw2 : w = (d * c⁻¹) • n := by
    have h1 : (d * c⁻¹) • n = d • (c⁻¹ • n) := by rw [mul_smul]
    rw [h1, ← hgw, ← hwd]
  have hcoeff : d * c⁻¹ = inner (𝕜 := ℝ) w n := by
    rw [hw2, inner_smul_left, hnn]; simp
  rw [← hcoeff]; exact hw2

/-- In a real inner product space of dimension 2, let `p` and `q` be vectors with `‖p‖ = ‖q‖`
and `q - p ≠ 0`, and let `n` be a unit vector with `⟪q - p, n⟫ = 0` and `⟪p, n⟫ = -s`.
Then `p + q = (-2 * s) • n`. -/
private theorem add_eq_smul_of_norm_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (p q n : V) (s : ℝ) (hpq : ‖p‖ = ‖q‖) (hne : q - p ≠ 0) (hn : ‖n‖ = 1)
    (hperp : inner (𝕜 := ℝ) (q - p) n = 0) (hp : inner (𝕜 := ℝ) p n = -s) :
    p + q = (-2 * s) • n := by
  have hsum_perp : inner (𝕜 := ℝ) (q - p) (p + q) = 0 := by
    rw [real_inner_comm, add_comm p q]
    exact (real_inner_add_sub_eq_zero_iff q p).mpr hpq.symm
  have hq : inner (𝕜 := ℝ) q n = -s := by
    rw [inner_sub_left, hp] at hperp
    linarith
  calc p + q = (inner (𝕜 := ℝ) (p + q) n) • n :=
        eq_inner_smul_of_inner_eq_zero_of_finrank_eq_two (q - p) n hne hn hperp (p + q) hsum_perp
    _ = (-2 * s) • n := by rw [inner_add_left, hp, hq]; congr 1; ring

private theorem gram_aux
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (Module.finrank ℝ V = 2)]
    (u n : V) (hu : u ≠ 0) (hn : ‖n‖ = 1) (hun : inner (𝕜 := ℝ) u n = 0)
    (w : V) :
    ‖u‖^2 * ‖w‖^2 = (inner (𝕜 := ℝ) u w)^2 + ‖u‖^2 * (inner (𝕜 := ℝ) w n)^2 := by
  have hunorm : ‖u‖ ≠ 0 := by intro h0; apply hu; rw [← norm_eq_zero]; exact h0
  have hs : (‖u‖^2 : ℝ) ≠ 0 := by positivity
  set s := ‖u‖^2 with hsdef
  set c := (inner (𝕜 := ℝ) u w) / s with hcdef
  set w1 := w - c • u with hw1def
  have huw1 : inner (𝕜 := ℝ) u w1 = 0 := by
    rw [hw1def, inner_sub_right, inner_smul_right]
    rw [real_inner_self_eq_norm_sq]
    rw [hcdef]
    field_simp
    ring
  have hw1eq0 := eq_inner_smul_of_inner_eq_zero_of_finrank_eq_two u n hu hn hun w1 huw1
  have hwn1 : inner (𝕜 := ℝ) w1 n = inner (𝕜 := ℝ) w n := by
    rw [hw1def, inner_sub_left, inner_smul_left]
    simp [hun]
  rw [hwn1] at hw1eq0
  have hwdecomp : w = c • u + (inner (𝕜 := ℝ) w n) • n := by
    have hww1 : w = c • u + w1 := by rw [hw1def]; abel
    conv_lhs => rw [hww1, hw1eq0]
  have horth : inner (𝕜 := ℝ) (c • u) ((inner (𝕜 := ℝ) w n) • n) = 0 := by
    rw [inner_smul_left, inner_smul_right, hun]
    simp
  have hnorm : ‖w‖^2 = ‖c • u‖^2 + ‖(inner (𝕜 := ℝ) w n) • n‖^2 := by
    conv_lhs => rw [hwdecomp]
    rw [norm_add_sq_real, horth]
    ring
  have e1 : ‖c • u‖^2 = c^2 * s := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsdef]
  have e2 : ‖(inner (𝕜 := ℝ) w n) • n‖^2 = (inner (𝕜 := ℝ) w n)^2 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  rw [hnorm, e1, e2]
  rw [hcdef, hsdef]
  field_simp

section

variable {V : Type*} [normed : NormedAddCommGroup V] [ip : InnerProductSpace ℝ V]

-- Compute the area of the same parallelogram using either edge as its base.
private lemma base_mul_height_eq [dim : Fact (Module.finrank ℝ V = 2)]
    {u v n m : V} (hn : ‖n‖ = 1) (hun : inner (𝕜 := ℝ) u n = 0)
    (hvn : 0 < inner (𝕜 := ℝ) v n) (hm : ‖m‖ = 1) (hvm : inner (𝕜 := ℝ) v m = 0)
    (hum : 0 < inner (𝕜 := ℝ) u m) :
    ‖u‖ * inner (𝕜 := ℝ) v n = ‖v‖ * inner (𝕜 := ℝ) u m := by
  have hu : u ≠ 0 := by rintro rfl; simp at hum
  have hv : v ≠ 0 := by rintro rfl; simp at hvn
  have g₁ := gram_aux u n hu hn hun v
  have g₂ := gram_aux v m hv hm hvm u
  rw [real_inner_comm u v] at g₂
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  linear_combination g₂ - g₁

-- Pair twice the chord midpoint vector with the edge from b to a.
private lemma sq_add_sq_sub_sq_of_chord {a b c n : V} {x : ℝ} (hab : ‖a‖ = ‖b‖)
    (hchord : b + c = (-2 * x) • n) :
    ‖a - c‖ ^ 2 + ‖a - b‖ ^ 2 - ‖c - b‖ ^ 2 = 4 * x * inner (𝕜 := ℝ) (a - b) n := by
  have h : inner (𝕜 := ℝ) (a - b) (b + c) = -2 * x * inner (𝕜 := ℝ) (a - b) n := by
    rw [hchord, real_inner_smul_right]
  rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm c b] at h
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hab]
  linear_combination -2 * h

private lemma inner_vsub_eq_sub {P : Type*} [torsor : AddTorsor V P] (o : P) {p q : P} {n : V} :
    inner (𝕜 := ℝ) (p -ᵥ q) n = inner (𝕜 := ℝ) (p -ᵥ o) n - inner (𝕜 := ℝ) (q -ᵥ o) n := by
  rw [← inner_sub_left, vsub_sub_vsub_cancel_right]

private lemma inner_weighted_sum (p : V) (l m k : ℝ) (u v w : V) :
    inner (𝕜 := ℝ) p (l • u + m • v + k • w) =
      l * inner (𝕜 := ℝ) p u + m * inner (𝕜 := ℝ) p v + k * inner (𝕜 := ℝ) p w := by
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]

end

private theorem yz_of_cos (LL MM NN hh kk jj y z R x : ℝ)
    (hYK : 4 * y * kk = LL ^ 2 + NN ^ 2 - MM ^ 2)
    (hZJ : 4 * z * jj = LL ^ 2 + MM ^ 2 - NN ^ 2)
    (hA1 : MM * kk = LL * hh) (hA2 : NN * jj = LL * hh)
    (hMN : MM * NN = 2 * R * hh)
    (hMMNN : MM ^ 2 + NN ^ 2 - LL ^ 2 = 4 * x * hh)
    (hh_ne : hh ≠ 0) :
    LL * (y + z) = (R - x) * (MM + NN) := by
  have hGoal3 : 4 * LL * hh * (y + z) - 4 * hh * (R - x) * (MM + NN) = 0 := by
    linear_combination MM * hYK - 4 * y * hA1 + NN * hZJ - 4 * z * hA2
      - (MM + NN) * hMMNN + 2 * (MM + NN) * hMN
  have hfac : (4 * hh) * (LL * (y + z) - (R - x) * (MM + NN)) = 0 := by
    linear_combination hGoal3
  have h4hh : (4 : ℝ) * hh ≠ 0 := by
    simp [hh_ne]
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd h h4hh
  · linarith

private theorem final_of_data (LL MM NN R r x y z hh : ℝ)
    (hLLpos : 0 < LL) (hMMpos : 0 < MM) (hNNpos : 0 < NN)
    (hL2 : LL ^ 2 = 4 * (R ^ 2 - x ^ 2))
    (hInrad : r * (LL + MM + NN) = LL * hh)
    (hYZ : LL * (y + z) = (R - x) * (MM + NN))
    (hMMNN : MM ^ 2 + NN ^ 2 - LL ^ 2 = 4 * x * hh)
    (hMN : MM * NN = 2 * R * hh) :
    x + y + z = R + r := by
  have hSpos : 0 < LL + MM + NN := by linarith
  have hSne : LL + MM + NN ≠ 0 := ne_of_gt hSpos
  have hPerim : (MM + NN - LL) * (LL + MM + NN) = 4 * (R + x) * hh := by
    linear_combination hMMNN + 2 * hMN
  have hKey : (R - x) * (MM + NN - LL) = LL * r := by
    have hS : LL + MM + NN = MM + NN + LL := by ring
    have h1 : (R - x) * (MM + NN - LL) * (LL + MM + NN)
      = LL * r * (LL + MM + NN) := by
      linear_combination (R - x) * hPerim - LL * hInrad - hh * hL2
    have h2 : ((R - x) * (MM + NN - LL)) * (LL + MM + NN)
      = (LL * r) * (LL + MM + NN) := by
      linear_combination h1
    exact mul_right_cancel₀ hSne h2
  have hEq : LL * (y + z) = LL * (r + R - x) := by
    linear_combination hYZ + hKey
  have hEq2 : y + z = r + R - x := by
    apply mul_left_cancel₀ (ne_of_gt hLLpos) hEq
  linarith

/-- **Carnot's theorem (inradius and circumradius), general form.** Let $A, B, C$ be non-collinear
points of a Euclidean affine plane lying on the circle with center $O$ and radius $R > 0$. Take
unit vectors $n_a$, $n_b$, $n_c$ normal to the sides and pointing toward the opposite vertices:
$n_a \perp C - B$ with $\langle A - B, n_a \rangle > 0$, $n_b \perp A - C$ with
$\langle B - C, n_b \rangle > 0$, and $n_c \perp B - A$ with $\langle C - A, n_c \rangle > 0$.
Let $x = \langle O - B, n_a \rangle$, $y = \langle O - C, n_b \rangle$ and
$z = \langle O - A, n_c \rangle$ be the signed distances from $O$ to the lines $BC$, $CA$, $AB$.
If a point $I$ and a real number $r$ satisfy
$\langle I - B, n_a \rangle = \langle I - C, n_b \rangle = \langle I - A, n_c \rangle = r$
(so $I$ is the incenter and $r$ the inradius), then $x + y + z = R + r$.

This form does not assume $r > 0$ or that $O$ lies in the affine span of $A, B, C$.

Source: https://en.wikipedia.org/wiki/Carnot%27s_theorem_(inradius,_circumradius).
Statement ID: carnot-inradius-s1.
-/
theorem carnot_inradius_circumradius_general
    {V : Type*} {P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)]
    (A B C O I : P) (R r x y z : ℝ)
    (nBC nCA nAB : V)
    (hTri : ¬ Collinear ℝ ({A, B, C} : Set P))
    (hRpos : 0 < R)
    (hA : A ∈ Metric.sphere O R)
    (hB : B ∈ Metric.sphere O R)
    (hC : C ∈ Metric.sphere O R)
    (hnBC_unit : ‖nBC‖ = 1)
    (hnBC_perp : inner (𝕜 := ℝ) (C -ᵥ B) nBC = 0)
    (hnBC_in : 0 < inner (𝕜 := ℝ) (A -ᵥ B) nBC)
    (hnCA_unit : ‖nCA‖ = 1)
    (hnCA_perp : inner (𝕜 := ℝ) (A -ᵥ C) nCA = 0)
    (hnCA_in : 0 < inner (𝕜 := ℝ) (B -ᵥ C) nCA)
    (hnAB_unit : ‖nAB‖ = 1)
    (hnAB_perp : inner (𝕜 := ℝ) (B -ᵥ A) nAB = 0)
    (hnAB_in : 0 < inner (𝕜 := ℝ) (C -ᵥ A) nAB)
    (hx : x = inner (𝕜 := ℝ) (O -ᵥ B) nBC)
    (hy : y = inner (𝕜 := ℝ) (O -ᵥ C) nCA)
    (hz : z = inner (𝕜 := ℝ) (O -ᵥ A) nAB)
    (hIr1 : inner (𝕜 := ℝ) (I -ᵥ B) nBC = r)
    (hIr2 : inner (𝕜 := ℝ) (I -ᵥ C) nCA = r)
    (hIr3 : inner (𝕜 := ℝ) (I -ᵥ A) nAB = r) :
    x + y + z = R + r := by
  let a := A -ᵥ O
  let b := B -ᵥ O
  let c := C -ᵥ O
  set u : V := c - b with hu_def
  set v : V := a - b with hv_def
  set LL : ℝ := ‖u‖ with hLL
  set MM : ℝ := ‖v - u‖ with hMM
  set NN : ℝ := ‖v‖ with hNN
  set hh : ℝ := inner (𝕜 := ℝ) v nBC with hhh
  set kk : ℝ := inner (𝕜 := ℝ) (b - c) nCA with hkk
  set jj : ℝ := inner (𝕜 := ℝ) (c - a) nAB with hjj
  set pp : ℝ := inner (𝕜 := ℝ) u v with hpp
  have h12 : A ≠ B := ne₁₂_of_not_collinear hTri
  have h13 : A ≠ C := ne₁₃_of_not_collinear hTri
  have h23 : B ≠ C := ne₂₃_of_not_collinear hTri
  have hCB : C -ᵥ B = u := (vsub_sub_vsub_cancel_right C B O).symm
  have hABv : A -ᵥ B = v := (vsub_sub_vsub_cancel_right A B O).symm
  have hvu_ac : v - u = a - c := sub_sub_sub_cancel_right a c b
  have hACvu : A -ᵥ C = v - u := by rw [hvu_ac]; exact (vsub_sub_vsub_cancel_right A C O).symm
  have hbc_bc : b - c = B -ᵥ C := vsub_sub_vsub_cancel_right B C O
  have hba_ba : b - a = B -ᵥ A := vsub_sub_vsub_cancel_right B A O
  have hca_ca : c - a = C -ᵥ A := vsub_sub_vsub_cancel_right C A O
  have haR : ‖a‖ = R := (dist_eq_norm_vsub V A O).symm.trans (Metric.mem_sphere.mp hA)
  have hbR : ‖b‖ = R := (dist_eq_norm_vsub V B O).symm.trans (Metric.mem_sphere.mp hB)
  have hcR : ‖c‖ = R := (dist_eq_norm_vsub V C O).symm.trans (Metric.mem_sphere.mp hC)
  have hu_ne : u ≠ 0 := by rw [← hCB]; exact vsub_ne_zero.mpr h23.symm
  have hv_ne : v ≠ 0 := by rw [← hABv]; exact vsub_ne_zero.mpr h12
  have hvu_ne : v - u ≠ 0 := by rw [← hACvu]; exact vsub_ne_zero.mpr h13
  have hubc : inner (𝕜 := ℝ) u nBC = 0 := hCB ▸ hnBC_perp
  have hh_pos : 0 < hh := by rw [hhh, ← hABv]; exact hnBC_in
  have hvCA : inner (𝕜 := ℝ) (v - u) nCA = 0 := hACvu ▸ hnCA_perp
  have kk_pos : 0 < kk := by rw [hkk, hbc_bc]; exact hnCA_in
  have hvAB0 : inner (𝕜 := ℝ) v nAB = 0 := by
    rw [← hABv]; exact inner_vsub_left_eq_zero_symm.mp hnAB_perp
  have jj_pos : 0 < jj := by rw [hjj, hca_ca]; exact hnAB_in
  -- Apply the same chord identity cyclically to the three sides.
  rw [← neg_vsub_eq_vsub_rev, inner_neg_left] at hx hy hz
  have chord1 : b + c = (-2 * x) • nBC :=
    add_eq_smul_of_norm_eq b c nBC x (hbR.trans hcR.symm) hu_ne hnBC_unit hubc
      (neg_eq_iff_eq_neg.mp hx.symm)
  have chord2 : c + a = (-2 * y) • nCA := by
    rw [hvu_ac] at hvCA hvu_ne
    exact add_eq_smul_of_norm_eq c a nCA y (hcR.trans haR.symm) hvu_ne hnCA_unit hvCA
      (neg_eq_iff_eq_neg.mp hy.symm)
  have chord3 : a + b = (-2 * z) • nAB :=
    add_eq_smul_of_norm_eq a b nAB z (haR.trans hbR.symm)
      (by rw [hba_ba]; exact vsub_ne_zero.mpr h12.symm) hnAB_unit (by rwa [hba_ba])
      (neg_eq_iff_eq_neg.mp hz.symm)
  have hMMNN : MM ^ 2 + NN ^ 2 - LL ^ 2 = 4 * x * hh := by
    rw [hMM, hvu_ac]
    exact sq_add_sq_sub_sq_of_chord (haR.trans hbR.symm) chord1
  have hYK : 4 * y * kk = LL ^ 2 + NN ^ 2 - MM ^ 2 := by
    rw [hMM, hvu_ac, hLL, hu_def, norm_sub_rev c b, hNN, hv_def, norm_sub_rev a b, add_comm]
    exact (sq_add_sq_sub_sq_of_chord (hbR.trans hcR.symm) chord2).symm
  have hZJ : 4 * z * jj = LL ^ 2 + MM ^ 2 - NN ^ 2 := by
    rw [hMM, hvu_ac, norm_sub_rev a c, hNN, hv_def, norm_sub_rev a b]
    exact (sq_add_sq_sub_sq_of_chord (hcR.trans haR.symm) chord3).symm
  have hbc_norm : ‖b + c‖ ^ 2 = 4 * x ^ 2 := by
    rw [chord1, norm_smul, hnBC_unit, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hL2 : LL ^ 2 = 4 * (R ^ 2 - x ^ 2) := by
    have hpara := parallelogram_law_with_norm ℝ c b
    rw [add_comm c b, hbc_norm, ← hu_def, ← hLL, hcR, hbR] at hpara
    linear_combination hpara
  have hLLpos : 0 < LL := norm_pos_iff.mpr hu_ne
  have hMMpos : 0 < MM := norm_pos_iff.mpr hvu_ne
  have hNNpos : 0 < NN := norm_pos_iff.mpr hv_ne
  have hu_nAB : inner (𝕜 := ℝ) u nAB = jj := by
    rw [← hCB, inner_vsub_eq_sub A, hnAB_perp, sub_zero, hjj, hca_ca]
  have hArea1 : MM * kk = LL * hh := by
    have hbc : inner (𝕜 := ℝ) (b - c) nBC = 0 := by
      rw [hbc_bc]; exact inner_vsub_left_eq_zero_symm.mp hnBC_perp
    have hca : inner (𝕜 := ℝ) (v - u) nBC = hh := by rw [inner_sub_left, hubc, sub_zero, hhh]
    have h := base_mul_height_eq hnCA_unit hvCA kk_pos hnBC_unit hbc (by rwa [hca])
    rw [norm_sub_rev b c, hca] at h
    exact h
  have hArea2 : NN * jj = LL * hh := by
    rw [← hu_nAB]
    exact base_mul_height_eq hnAB_unit hvAB0 (by rwa [hu_nAB]) hnBC_unit hubc hh_pos
  have g1 : LL ^ 2 * NN ^ 2 = pp ^ 2 + LL ^ 2 * hh ^ 2 :=
    gram_aux u nBC hu_ne hnBC_unit hubc v
  have hlaw : MM ^ 2 = NN ^ 2 + LL ^ 2 - 2 * pp := by
    rw [hMM, norm_sub_sq_real, real_inner_comm u v, hNN, hLL, hpp]
    ring
  have hN2p : NN ^ 2 - pp = 2 * x * hh := by
    linear_combination hMMNN / 2 - hlaw / 2
  have hsqN : (NN ^ 2 - pp) ^ 2 = (2 * x * hh) ^ 2 := by rw [hN2p]
  have hMNsq : MM ^ 2 * NN ^ 2 = (2 * R * hh) ^ 2 := by
    linear_combination NN ^ 2 * hlaw + g1 + hsqN + hh ^ 2 * hL2
  have hMN : MM * NN = 2 * R * hh :=
    (sq_eq_sq₀ (mul_pos hMMpos hNNpos).le (by positivity)).mp
      (by linear_combination hMNsq)
  -- The sum of the three unit normals weighted by side length vanishes.
  set wcomb : V := LL • nBC + MM • nCA + NN • nAB with hwcomb
  have hv_nCA : inner (𝕜 := ℝ) v nCA = -kk := by
    rw [← hABv, inner_vsub_eq_sub C, hnCA_perp, zero_sub, hkk, hbc_bc]
  have hu_nCA : inner (𝕜 := ℝ) u nCA = -kk := by
    rw [hu_def, ← neg_sub b c, inner_neg_left, hkk]
  have hwv : inner (𝕜 := ℝ) v wcomb = 0 := by
    rw [hwcomb, inner_weighted_sum, ← hhh, hv_nCA, hvAB0]
    linear_combination -hArea1
  have hwu : inner (𝕜 := ℝ) u wcomb = 0 := by
    rw [hwcomb, inner_weighted_sum, hubc, hu_nCA, hu_nAB]
    linear_combination hArea2 - hArea1
  have hwcomb0 : wcomb = 0 := by
    have hdecomp :=
      eq_inner_smul_of_inner_eq_zero_of_finrank_eq_two u nBC hu_ne hnBC_unit hubc wcomb hwu
    rw [hdecomp, real_inner_smul_right, ← hhh] at hwv
    rw [(mul_eq_zero.mp hwv).resolve_right hh_pos.ne', zero_smul] at hdecomp
    exact hdecomp
  -- Pair the normal sum with I - B directly: only the CA term needs a height correction.
  have hInrad : r * (LL + MM + NN) = LL * hh := by
    have hiCA : inner (𝕜 := ℝ) (I -ᵥ B) nCA = r - kk := by
      rw [inner_vsub_eq_sub C, hIr2, hkk, hbc_bc]
    have hiAB : inner (𝕜 := ℝ) (I -ᵥ B) nAB = r := by
      rw [inner_vsub_eq_sub A, hIr3, hnAB_perp, sub_zero]
    have h := inner_weighted_sum (I -ᵥ B) LL MM NN nBC nCA nAB
    rw [← hwcomb, hwcomb0, inner_zero_right, hIr1, hiCA, hiAB] at h
    linear_combination -h + hArea1
  have hYZ : LL * (y + z) = (R - x) * (MM + NN) :=
    yz_of_cos LL MM NN hh kk jj y z R x hYK hZJ hArea1 hArea2 hMN hMMNN
      (ne_of_gt hh_pos)
  exact final_of_data LL MM NN R r x y z hh hLLpos hMMpos hNNpos
    hL2 hInrad hYZ hMMNN hMN

set_option linter.unusedVariables false in
/-- **Carnot's theorem (inradius and circumradius).** Let $A, B, C$ be non-collinear points of a
Euclidean affine plane lying on the circle with center $O$ and radius $R > 0$, and suppose $O$
lies in the affine span of $A, B, C$. Take unit vectors $n_a$, $n_b$, $n_c$ normal to the sides
and pointing toward the opposite vertices: $n_a \perp C - B$ with $\langle A - B, n_a \rangle > 0$,
$n_b \perp A - C$ with $\langle B - C, n_b \rangle > 0$, and $n_c \perp B - A$ with
$\langle C - A, n_c \rangle > 0$. Let $x = \langle O - B, n_a \rangle$,
$y = \langle O - C, n_b \rangle$ and $z = \langle O - A, n_c \rangle$ be the signed distances
from $O$ to the lines $BC$, $CA$, $AB$. If a point $I$ and a real number $r > 0$ satisfy
$\langle I - B, n_a \rangle = \langle I - C, n_b \rangle = \langle I - A, n_c \rangle = r$
(so $I$ is the incenter and $r$ the inradius), then $x + y + z = R + r$.

The hypotheses $r > 0$ and that $O$ lies in the affine span of $A, B, C$ are not used; the
general form of the theorem drops them.

Proves `Wanted` entry `carnot_inradius_circumradius`.

Source: https://en.wikipedia.org/wiki/Carnot%27s_theorem_(inradius,_circumradius).
Statement ID: carnot-inradius-s1.
-/
theorem carnot_inradius_circumradius
    {V : Type*} {P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)]
    (A B C O I : P) (R r x y z : ℝ)
    (nBC nCA nAB : V)
    (hTri : ¬ Collinear ℝ ({A, B, C} : Set P))
    (hRpos : 0 < R)
    (hOplane : O ∈ affineSpan ℝ {A, B, C})
    (hA : A ∈ Metric.sphere O R)
    (hB : B ∈ Metric.sphere O R)
    (hC : C ∈ Metric.sphere O R)
    (hnBC_unit : ‖nBC‖ = 1)
    (hnBC_perp : inner (𝕜 := ℝ) (C -ᵥ B) nBC = 0)
    (hnBC_in : 0 < inner (𝕜 := ℝ) (A -ᵥ B) nBC)
    (hnCA_unit : ‖nCA‖ = 1)
    (hnCA_perp : inner (𝕜 := ℝ) (A -ᵥ C) nCA = 0)
    (hnCA_in : 0 < inner (𝕜 := ℝ) (B -ᵥ C) nCA)
    (hnAB_unit : ‖nAB‖ = 1)
    (hnAB_perp : inner (𝕜 := ℝ) (B -ᵥ A) nAB = 0)
    (hnAB_in : 0 < inner (𝕜 := ℝ) (C -ᵥ A) nAB)
    (hx : x = inner (𝕜 := ℝ) (O -ᵥ B) nBC)
    (hy : y = inner (𝕜 := ℝ) (O -ᵥ C) nCA)
    (hz : z = inner (𝕜 := ℝ) (O -ᵥ A) nAB)
    (hrpos : 0 < r)
    (hIr1 : inner (𝕜 := ℝ) (I -ᵥ B) nBC = r)
    (hIr2 : inner (𝕜 := ℝ) (I -ᵥ C) nCA = r)
    (hIr3 : inner (𝕜 := ℝ) (I -ᵥ A) nAB = r) :
    x + y + z = R + r :=
  carnot_inradius_circumradius_general A B C O I R r x y z nBC nCA nAB hTri hRpos hA hB hC
    hnBC_unit hnBC_perp hnBC_in hnCA_unit hnCA_perp hnCA_in
    hnAB_unit hnAB_perp hnAB_in hx hy hz hIr1 hIr2 hIr3

end MetaMathlibExt
end
