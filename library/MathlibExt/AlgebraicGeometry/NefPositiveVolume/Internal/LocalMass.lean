/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.LocalProblem

/-!
# Extension of functions from a chart ball

Let `𝒞` be a chart cover of `M` and `a` a point of `M`. For `χ > 0` of type (1,1), let `g` be smooth
on `ℂⁿ`, with `|g| ≤ B` and `ballForm 𝒞 χ a + d dᶜ g > 0` on the closed ball of radius `1 / 2`.
`extendFromBall` with parameter `4 * (B + 1)` gives a smooth function `b` on `M` agreeing with `g`
in rescaled coordinates where `𝒞.θ a ≥ 3 / 8`. If `d dᶜ (wideBump 𝒞 a) ≥ -C₁ χ` for `C₁ ≥ 0`, then
`d dᶜ b ≥ -(1 + 4 * (B + 1) * C₁) χ` (`extendFromBall_psd`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

private theorem Pos.of_pull {L : En n →L[ℂ] En n} (hL : (linMat L).det ≠ 0) {A : TwoForm n}
    (hA1 : OneOne A) (hA : Pos (Internal.pull L A)) : Pos A := by
  refine ⟨hA1, fun v hv ↦ ?_⟩
  have hu : IsUnit (linMat L).det := isUnit_iff_ne_zero.mpr hL
  have h1 : L (linOfMat (linMat L)⁻¹ v) = v := by
    ext i
    rw [← linMat_mulVec, ← linMat_mulVec, linMat_linOfMat, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := hA.2 (linOfMat (linMat L)⁻¹ v) fun h0 ↦ hv (by rw [← h1, h0, map_zero])
  rwa [pull_apply, map_smul, h1] at h2

private theorem ddcEuclid_smoothMax_psd {a b : En n → ℝ} {z : En n} (ha2 : ContDiffAt ℝ 2 a z)
    (hb2 : ContDiffAt ℝ 2 b z) {ε : ℝ} (hε : 0 < ε) :
    Psd (ddcEuclid (fun y ↦ smoothMax ε (a y) (b y)) z - ((1 - smoothMaxWeight ε (a z) (b z)) •
          ddcEuclid b z + smoothMaxWeight ε (a z) (b z) • ddcEuclid a z)) := by
  have hg : ContDiffAt ℝ 2 (fun y ↦ smoothMax ε (a y) (b y)) z :=
    smoothMax_contDiffAt (m := 2) ha2 hb2 ε
  refine ⟨(ddcEuclid_oneOne hg).sub (((ddcEuclid_oneOne hb2).smul _).add
    ((ddcEuclid_oneOne ha2).smul _)),
    fun u ↦ ?_⟩
  have h1 := secondDeriv_smoothMax ha2 hb2 hε u
  have h2 := secondDeriv_smoothMax ha2 hb2 hε (I • u)
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply, ddcEuclid_quad hg,
    ddcEuclid_quad ha2, ddcEuclid_quad hb2, smul_eq_mul, smul_eq_mul]
  linarith

-- The number `smoothPosPart 1 - 1`. It is the difference between the smooth maximum of `a` and `b`
-- at scale `1` and `a`, for `b + 1 ≤ a`.
def smoothMaxDefect : ℝ := smoothPosPart 1 - 1

private theorem smoothPosPart_eq {t : ℝ} (ht : 1 ≤ t) : smoothPosPart t = t + smoothMaxDefect := by
  have h1 : ∫ s in (1 : ℝ)..t, smoothStep s = smoothPosPart t - smoothPosPart 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_smoothPosPart s)
      (smoothStep_contDiff.continuous.intervalIntegrable _ _)
  have h2 : ∫ s in (1 : ℝ)..t, smoothStep s = ∫ s in (1 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    exact smoothStep_one hs.1
  rw [h2, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  rw [smoothMaxDefect]; linarith

private theorem smoothMax_one_left {a b : ℝ} (h : b + 1 ≤ a) : smoothMax 1 a b =
    a + smoothMaxDefect := by
  rw [smoothMax, smoothPosPart_eq (by rw [div_one]; linarith)]; ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] (𝒞 : ChartCover n M)

-- The smooth function `smoothTransition (8 * θ a - 2)` on the manifold. It vanishes where
-- `θ a ≤ 1 / 4` and equals `1` where `θ a ≥ 3 / 8`.
def wideBump (a : M) (x : M) : ℝ := Real.smoothTransition (8 * 𝒞.θ a x - 2)

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] [IsManifold 𝓘(ℝ, En n) ∞ M]
  [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem wideBump_smooth (a : M) : Smooth n (wideBump 𝒞 a) := by
  have h1 : Smooth n fun x ↦ 8 * 𝒞.θ a x - 2 :=
    ContMDiff.sub_const 2 (contMDiff_const.mul (𝒞.smooth a))
  exact (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp h1

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem wideBump_zero {a x : M} (hx : 𝒞.θ a x ≤ 1 / 4) : wideBump 𝒞 a x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem wideBump_one {a x : M} (hx : 3 / 8 ≤ 𝒞.θ a x) : wideBump 𝒞 a x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

-- The extension to the manifold of a function `g` on the unit ball, for a large number `N`. Where
-- `θ a ≠ 0` it is the smooth maximum at scale `1` of `g + N * wideBump 𝒞 a`, with `g` read in the
-- rescaled chart at `a`, and of `N / 2`, lowered by `N + smoothMaxDefect`. Elsewhere it is the
-- constant `N / 2 - (N + smoothMaxDefect)`.
def extendFromBall (a : M) (g : En n → ℝ) (N : ℝ) (x : M) : ℝ :=
  (open Classical in if 𝒞.θ a x = 0 then N / 2 else
    smoothMax 1 (g (unscale (realChart n a a) (8 * 𝒞.ρ a) (realChart n a x)) + N * wideBump 𝒞 a x)
      (N / 2)) - (N + smoothMaxDefect)

section Extension

variable {a : M} {g : En n → ℝ} {B : ℝ} (hB : 0 ≤ B) (hg : ContDiff ℝ ∞ g)
  (hgb : ∀ z, ‖z‖ ≤ 1 / 2 → |g z| ≤ B)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem bump_coord {x : M} (hx : 𝒞.θ a x ≠ 0) : x ∈ (realChart n a).source ∧
    ‖unscale (realChart n a a) (8 * 𝒞.ρ a) (realChart n a x)‖ ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := 𝒞.supp a x (subset_tsupport _ hx)
  refine ⟨h1, (norm_unscale (ballRadius_pos 𝒞 a)).mpr ?_⟩
  have e : 8 * 𝒞.ρ a * (1 / 4) = 2 * 𝒞.ρ a := by ring
  rwa [e]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
include hB hgb in
private theorem extendFromBall_const {x : M} (hx : 𝒞.θ a x ≤ 1 / 4) :
    extendFromBall 𝒞 a g (4 * (B + 1)) x = 4 * (B + 1) / 2 - (4 * (B + 1) + smoothMaxDefect) := by
  rw [extendFromBall]
  congr 1
  by_cases h0 : 𝒞.θ a x = 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0, wideBump_zero 𝒞 hx]
    refine smoothMax_eq_right one_pos ?_
    have h1 := (abs_le.mp (hgb _ ((bump_coord 𝒞 h0).2.trans (by norm_num)))).2
    linarith

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
include hB hgb in
theorem extendFromBall_eq {x : M} (hx : 3 / 8 ≤ 𝒞.θ a x) :
    extendFromBall 𝒞 a g (4 * (B + 1)) x =
      g (unscale (realChart n a a) (8 * 𝒞.ρ a) (realChart n a x)) := by
  have h0 : 𝒞.θ a x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  have h1 := (abs_le.mp (hgb _ ((bump_coord 𝒞 h0).2.trans (by norm_num)))).1
  rw [extendFromBall, ite_eq_right h0, wideBump_one 𝒞 hx, smoothMax_one_left (by linarith)]
  ring

-- The extension read in the chart where the bump function does not vanish.
private def extendInChart (a : M) (g : En n → ℝ) (N : ℝ) (y : En n) : ℝ :=
  smoothMax 1 (g (unscale (realChart n a a) (8 * 𝒞.ρ a) y) + N * inChart n (wideBump 𝒞 a) a y)
    (N / 2) - (N + smoothMaxDefect)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem extendFromBall_near {x : M} (hx : 𝒞.θ a x ≠ 0) (N : ℝ) :
    ∀ᶠ y in 𝓝 x, extendFromBall 𝒞 a g N y = extendInChart 𝒞 a g N (realChart n a y) := by
  have h1 : ∀ᶠ y in 𝓝 x, 𝒞.θ a y ≠ 0 := (𝒞.smooth a).continuous.continuousAt.eventually_ne hx
  filter_upwards [h1] with y hy
  rw [extendFromBall, ite_eq_right hy, extendInChart, inChart,
    (realChart n a).left_inv (bump_coord 𝒞 hy).1]

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hg in
private theorem inner_smooth {x : M} (hx : 𝒞.θ a x ≠ 0) (N : ℝ) : ContDiffAt ℝ ∞
    (fun y ↦ g (unscale (realChart n a a) (8 * 𝒞.ρ a) y) + N * inChart n (wideBump 𝒞 a) a y)
      (realChart n a x) :=
  (hg.comp (unscale_contDiff _ _)).contDiffAt.add (contDiffAt_const.mul
    ((wideBump_smooth 𝒞 a).inChart_contDiffAt ((realChart n a).map_source (bump_coord 𝒞 hx).1)))

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hg in
private theorem extendInChart_smooth {x : M} (hx : 𝒞.θ a x ≠ 0) (N : ℝ) :
    ContDiffAt ℝ ∞ (extendInChart 𝒞 a g N) (realChart n a x) :=
  (smoothMax_contDiffAt (m := ⊤) (inner_smooth 𝒞 hg hx N) contDiffAt_const 1).sub contDiffAt_const

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hB hg hgb in
theorem extendFromBall_smooth : Smooth n (extendFromBall 𝒞 a g (4 * (B + 1))) := by
  intro x
  by_cases hx : 𝒞.θ a x < 1 / 4
  · have h1 : ∀ᶠ y in 𝓝 x, 𝒞.θ a y < 1 / 4 :=
      (𝒞.smooth a).continuous.continuousAt.eventually (gt_mem_nhds hx)
    refine (contMDiffAt_const (c := 4 *
      (B + 1) / 2 - (4 * (B + 1) + smoothMaxDefect))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y hy using extendFromBall_const 𝒞 hB hgb hy.le
  · have h0 : 𝒞.θ a x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
    exact contMDiffAt_of_inChart (bump_coord 𝒞 h0).1 (extendInChart_smooth 𝒞 hg h0 _)
      (extendFromBall_near 𝒞 h0 _)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem ddcEuclid_unscale {z : En n} (hg : ContDiff ℝ ∞ g) :
    ddcEuclid g z = ((8 * 𝒞.ρ a) ^ 2) •
        ddcEuclid (fun y ↦ g (unscale (realChart n a a) (8 * 𝒞.ρ a) y)) (ballChart 𝒞 a z) := by
  have h1 := ddcEuclid_rescale (c := realChart n a a) (τ := 8 * 𝒞.ρ a)
    (h := fun y ↦ g (unscale (realChart n a a) (8 * 𝒞.ρ a) y)) (z := z)
    (hg.comp (unscale_contDiff _ _)).contDiffAt
  have h2 : (fun y ↦ g (unscale (realChart n a a) (8 * 𝒞.ρ a) y)) ∘ rescale (realChart n a a)
    (8 * 𝒞.ρ a) = g := by
    funext y; simp only [Function.comp, unscale_rescale (ballRadius_pos 𝒞 a)]
  rwa [h2] at h1

variable (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x))
  (hgp : ∀ z : En n, ‖z‖ ≤ 1 / 2 → Pos (ballForm 𝒞 χ a z + ddcEuclid g z))

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
include hg hgp in
private theorem inner_pos {x : M} (hx : 𝒞.θ a x ≠ 0) :
    Pos (chartForm ℝ (En n) M χ.val a (realChart n a x) +
    ddcEuclid (fun y ↦ g (unscale (realChart n a a) (8 * 𝒞.ρ a) y)) (realChart n a x)) := by
  have h1 := hgp (unscale (realChart n a a) (8 * 𝒞.ρ a) (realChart n a x))
    ((bump_coord 𝒞 hx).2.trans (by norm_num))
  have hr := ballRadius_pos 𝒞 a
  rw [ddcEuclid_unscale 𝒞 (a := a) hg, ballForm, ballChart, rescale_unscale hr, ← smul_add] at h1
  have h2 := h1.smul (c := ((8 * 𝒞.ρ a) ^ 2)⁻¹) (by positivity)
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h2

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
theorem chart_add_ddcAt {b : M → ℝ} (hb : Smooth n b) {x : M} (hx : x ∈ (realChart n a).source)
    (c : ℝ) :
    c • chartForm ℝ (En n) M χ.val a (realChart n a x) +
      ddcEuclid (inChart n b a) (realChart n a x) =
      pull (chartTransition a (realChart n a x)) (c • formAt χ.val x + ddcAt (n := n) b x) := by
  have hz := (realChart n a).map_source hx
  have h1 := pull_ddcAt hb hz
  rw [(realChart n a).left_inv hx] at h1
  rw [pull_add, pull_smul, h1, chartForm_eq _ hz, (realChart n a).left_inv hx]
  rfl

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hB hg hgb hχ hgp in
theorem extendFromBall_psd {C1 : ℝ} (hC1 : 0 ≤ C1)
    (hC1b : ∀ x, Psd (C1 • formAt χ.val x + ddcAt (n := n) (wideBump 𝒞 a) x)) (x : M) :
    Psd ((1 + 4 * (B + 1) * C1) • formAt χ.val x +
      ddcAt (n := n) (extendFromBall 𝒞 a g (4 * (B + 1))) x) := by
  set N := 4 * (B + 1) with hN
  have hN0 : 0 ≤ N := by positivity
  have hsm := extendFromBall_smooth 𝒞 (a := a) hB hg hgb
  by_cases hx : 𝒞.θ a x < 1 / 4
  · have h1 : ∀ᶠ y in 𝓝 x, 𝒞.θ a y < 1 / 4 :=
      (𝒞.smooth a).continuous.continuousAt.eventually (gt_mem_nhds hx)
    have h2 : ddcAt (n := n) (extendFromBall 𝒞 a g N) x = 0 := by
      rw [ddcAt_congr (w := fun _ ↦ N / 2 - (N + smoothMaxDefect)) (by
        filter_upwards [h1] with y hy using extendFromBall_const 𝒞 hB hgb hy.le), ddcAt_const]
    rw [h2, add_zero]
    exact (hχ x).psd.smul (by positivity)
  · have h0 : 𝒞.θ a x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
    have hxs := (bump_coord 𝒞 h0).1
    have hz := (realChart n a).map_source hxs
    refine Psd.of_pull (chartTransition_det hz) (((hχ x).1.smul _).add (ddcAt_oneOne hsm x)) ?_
    rw [← chart_add_ddcAt χ hsm hxs,
      ddcEuclid_congr (inChart_eventually hxs (extendFromBall_near 𝒞 h0 N))]
    set z := realChart n a x with hzd
    set i1 : En n → ℝ := fun y ↦ g (unscale (realChart n a a) (8 * 𝒞.ρ a) y) with hi1
    have c1 : ContDiffAt ℝ 2 i1 z := ((hg.comp (unscale_contDiff _ _)).of_le (by simp)).contDiffAt
    have c2 : ContDiffAt ℝ 2 (inChart n (wideBump 𝒞 a) a) z :=
      ((wideBump_smooth 𝒞 a).inChart_contDiffAt hz).of_le (by simp)
    have c3 : ContDiffAt ℝ 2 (fun y ↦ i1 y + N * inChart n (wideBump 𝒞 a) a y) z :=
      c1.add (contDiffAt_const.mul c2)
    have e1 : ddcEuclid (extendInChart 𝒞 a g N) z =
        ddcEuclid (fun y ↦ smoothMax 1 (i1 y + N * inChart n (wideBump 𝒞 a) a y) (N / 2)) z :=
      ddcEuclid_sub_const (smoothMax_contDiffAt (m := 2) c3 contDiffAt_const 1)
        (N + smoothMaxDefect)
    have e2 : ddcEuclid (fun y ↦ i1 y + N * inChart n (wideBump 𝒞 a) a y) z =
        ddcEuclid i1 z + N • ddcEuclid (inChart n (wideBump 𝒞 a) a) z := by
      have e3 : ddcEuclid (fun y ↦ i1 y + N * inChart n (wideBump 𝒞 a) a y) z = _ :=
        ddcEuclid_add c1 (contDiffAt_const.mul c2)
      have e4 : ddcEuclid (fun y ↦ N * inChart n (wideBump 𝒞 a) a y) z = _ :=
        ddcEuclid_const_smul N c2
      rw [e3, e4]
    have k1 := ddcEuclid_smoothMax_psd c3 (contDiffAt_const (c := N / 2)) one_pos
    rw [ddcEuclid_const, smul_zero, zero_add, e2] at k1
    set q := smoothMaxWeight 1 (i1 z + N * inChart n (wideBump 𝒞 a) a z) (N / 2) with hq
    have hq0 : 0 ≤ q := smoothStep_nonneg _
    have hq1 : q ≤ 1 := smoothStep_le_one _
    have k2 := (inner_pos 𝒞 hg χ hgp h0).psd.smul hq0
    have k3 :
        Psd (C1 • chartForm ℝ (En n) M χ.val a z + ddcEuclid (inChart n (wideBump 𝒞 a) a) z) := by
      rw [chart_add_ddcAt χ (wideBump_smooth 𝒞 a) hxs]; exact (hC1b x).pull _
    have k4 := k3.smul (mul_nonneg hq0 hN0)
    have k5 := (chart_pos χ hχ hz).psd.smul (c := (1 - q) * (1 + N * C1))
      (mul_nonneg (by linarith) (by positivity))
    have k6 := ((k1.add k2).add k4).add k5
    rw [e1]
    convert k6 using 1
    module

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hB hg hgb hχ hgp in
theorem extendFromBall_pos {x : M} (hx : 3 / 8 < 𝒞.θ a x) :
    Pos (formAt χ.val x + ddcAt (n := n) (extendFromBall 𝒞 a g (4 * (B + 1))) x) := by
  have hsm := extendFromBall_smooth 𝒞 (a := a) hB hg hgb
  have h0 : 𝒞.θ a x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  have hxs := (bump_coord 𝒞 h0).1
  have hz := (realChart n a).map_source hxs
  refine Pos.of_pull (chartTransition_det hz) ((hχ x).1.add (ddcAt_oneOne hsm x)) ?_
  have h1 := chart_add_ddcAt (a := a) χ hsm hxs 1
  rw [one_smul, one_smul] at h1
  have h2 : ∀ᶠ y in 𝓝 x, extendFromBall 𝒞 a g (4 * (B + 1)) y =
      (fun y ↦ g (unscale (realChart n a a) (8 * 𝒞.ρ a) y)) (realChart n a y) := by
    filter_upwards [(𝒞.smooth a).continuous.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      using extendFromBall_eq 𝒞 hB hgb hy.le
  rw [← h1, ddcEuclid_congr (inChart_eventually
    (g := fun y ↦ g (unscale (realChart n a a) (8 * 𝒞.ρ a) y)) hxs h2)]
  exact inner_pos 𝒞 hg χ hgp h0

end Extension

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
