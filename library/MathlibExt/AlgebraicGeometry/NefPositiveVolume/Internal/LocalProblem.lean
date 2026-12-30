/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.LocalComparison

/-!
# The local problem attached to a nearly maximal subsolution

On a Hausdorff complex manifold, fix a positive (1,1)-form `χ`, a positive top form `μ`,
`lam, κ > 0` and a subsolution `v` such that every subsolution `w` satisfies `w ≤ v + κ / 2`. For
`n > 0`, `κ ≤ 1` and `|v| ≤ C₀`, each rescaled chart ball of a chart cover `𝒞` gives a `BallProblem`
with logarithmic density `lam * (v + 2 * κ) + ballLogDensity` and envelope within `C₃ * κ` of `v` on
the closed unit ball, with `C₃` independent of `κ, v` (`exists_problem`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M]

variable (𝒞 : ChartCover n M) (R : RealCoordinateMap n) (χ : Forms n M 2)
  (hχ : ∀ x, Pos (formAt χ.val x)) {p : ℕ}
  (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x)

-- The affine map `z ↦ c + (8 * ρ a) • z` from the closed unit ball to the closed ball of radius
-- `8 * ρ a` around the coordinate `c` of `a` in the chart at `a`.
abbrev ballChart (a : M) : En n → En n := rescale (realChart n a a) (8 * 𝒞.ρ a)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem ballRadius_pos (a : M) : 0 < 8 * 𝒞.ρ a := by linarith [𝒞.ρ_pos a]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem ballChart_mem {a : M} {z : En n} (hz : ‖z‖ ≤ 1) :
    ballChart 𝒞 a z ∈ Metric.closedBall (realChart n a a) (8 * 𝒞.ρ a) := by
  have := (rescale_mem (ballRadius_pos 𝒞 a) (c := realChart n a a) (s := 1)).mpr hz
  rwa [mul_one] at this

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem ballRadius_target (a : M) : Metric.closedBall (realChart n a a) (8 * 𝒞.ρ a) ⊆
    (realChart n a).target :=
  (Metric.closedBall_subset_closedBall (by linarith [𝒞.ρ_pos a])).trans (𝒞.ball a)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem ballChart_target {a : M} {z : En n} (hz : z ∈ Metric.closedBall (0 : En n) 1) :
    ballChart 𝒞 a z ∈ (realChart n a).target :=
      ballRadius_target 𝒞 a (ballChart_mem 𝒞 (by simpa using hz))

-- The logarithm of the density of `μ` in the chart at `a`, taken at `ballChart 𝒞 a z`, plus
-- `n * log ((8 * ρ a) ^ 2)`.
def ballLogDensity (a : M) (z : En n) : ℝ :=
  Real.log (chartTopDensity h μ a (ballChart 𝒞 a z)) + n * Real.log ((8 * 𝒞.ρ a) ^ 2)

-- The chart expression of `χ` at `ballChart 𝒞 a z`, multiplied by `(8 * ρ a) ^ 2`: the pullback of
-- `χ` to the unit ball.
def ballForm (a : M) (z : En n) : TwoForm n :=
  ((8 * 𝒞.ρ a) ^ 2) • chartForm ℝ (En n) M χ.val a (ballChart 𝒞 a z)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem ballForm_smooth {a : M} {z : En n} (hz : z ∈ Metric.closedBall (0 : En n) 1) :
    ContDiffAt ℝ ∞ (ballForm 𝒞 χ a) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ chartForm ℝ (En n) M χ.val a (ballChart 𝒞 a y)) z :=
    ContDiffAt.comp z (g := chartForm ℝ (En n) M χ.val a)
      (chartForm_contDiffAt χ (ballChart_target 𝒞 hz)) (rescale_contDiff _ _).contDiffAt
  exact h1.const_smul _

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hχ in
private theorem ballForm_pos (a : M) {z : En n} (hz : z ∈ Metric.closedBall (0 : En n) 1) :
    Pos (ballForm 𝒞 χ a z) :=
  (chart_pos χ hχ (ballChart_target 𝒞 hz)).smul (by have := ballRadius_pos 𝒞 a; positivity)

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include R hμ in
private theorem ballLogDensity_smooth {a : M} {z : En n} (hz : z ∈ Metric.closedBall (0 : En n) 1) :
    ContDiffAt ℝ ∞ (ballLogDensity 𝒞 h μ a) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ chartTopDensity h μ a y) (ballChart 𝒞 a z) :=
    (ContinuousAlternatingMap.apply ℝ (En n) ℝ (topFrame h)).contDiff.contDiffAt.comp _
      (chartForm_contDiffAt μ (ballChart_target 𝒞 hz))
  have h2 : ContDiffAt ℝ ∞ (fun z ↦ chartTopDensity h μ a (ballChart 𝒞 a z)) z :=
    ContDiffAt.comp z (g := fun y ↦ chartTopDensity h μ a y) h1 (rescale_contDiff _ _).contDiffAt
  exact (h2.log (chartTopDensity_pos R h μ hμ (ballChart_target 𝒞 hz)).ne').add contDiffAt_const

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
private theorem locs_smooth {v : M → ℝ} (hv : Smooth n v) {a : M} {z : En n}
    (hz : z ∈ Metric.closedBall (0 : En n) 1) : ContDiffAt ℝ ∞ (inChart n v a ∘ ballChart 𝒞 a) z :=
  ContDiffAt.comp z (hv.inChart_contDiffAt (ballChart_target 𝒞 hz))
    (rescale_contDiff _ _).contDiffAt

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include R hμ in
private theorem exists_ballLogDensity_bound (a : M) :
    ∃ L, 0 ≤ L ∧ ∀ z ∈ Metric.closedBall (0 : En n) 1, |ballLogDensity 𝒞 h μ a z| ≤ L := by
  have hc : ContinuousOn (ballLogDensity 𝒞 h μ a) (Metric.closedBall 0 1) := fun z hz ↦
    (ballLogDensity_smooth 𝒞 R h μ hμ hz).continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : En n) 1).exists_bound_of_continuousOn hc
  exact ⟨max L 0, le_max_right _ _, fun z hz ↦ (hL z hz).trans (le_max_left _ _)⟩

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include R hχ hμ in
private theorem sub_rescaled {lam : ℝ} {v : M → ℝ} (hv : IsSubsolution χ h μ lam v) (a : M)
    {z : En n} (hz : z ∈ Metric.closedBall (0 : En n) 1) :
    (ballForm 𝒞 χ a z + ddcEuclid (inChart n v a ∘ ballChart 𝒞 a) z,
      lam * inChart n v a (ballChart 𝒞 a z) + ballLogDensity 𝒞 h μ a z) ∈ mongeAmpereSet n := by
  have h1 : IsSubsolutionInChart χ h μ lam a (inChart n v a) (ballChart 𝒞 a z) :=
    (isSubsolutionAt_iff_isSubsolutionInChart R χ (fun x ↦ (hχ x).1) h μ hμ lam hv.1
      (ballChart_target 𝒞 hz)).mp (hv.2 _)
  have h2 := (mongeAmpereSet_scale (c := (8 * 𝒞.ρ a) ^ 2)
    (by have := ballRadius_pos 𝒞 a; positivity)).mpr h1
  rw [ddcEuclid_rescale (hv.1.inChart_contDiffAt (ballChart_target 𝒞 hz)), ballForm, ballLogDensity,
    ← smul_add, ← add_assoc]
  exact h2

private theorem ddcEuclid_lin {f : En n → ℝ} {z : En n} (hf : ContDiffAt ℝ 2 f z) (a b c : ℝ) :
    ddcEuclid (fun y ↦ a * f y + b * ‖y - 0‖ ^ 2 + c) z =
      a • ddcEuclid f z + (4 * b) • stdForm n := by
  have h1 : ContDiffAt ℝ 2 (fun y ↦ a * f y) z := contDiffAt_const.mul hf
  have h2 : ContDiffAt ℝ 2 (fun y : En n ↦ b * ‖y - 0‖ ^ 2) z :=
    ((contDiff_const.mul (contDiff_normSq 0)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
  have h3 : ddcEuclid (fun y ↦ a * f y + b * ‖y - 0‖ ^ 2) z = _ := ddcEuclid_add h1 h2
  have h4 : ddcEuclid (fun y ↦ a * f y) z = _ := ddcEuclid_const_smul a hf
  have h5 : ContDiffAt ℝ 2 (fun y ↦ a * f y + b * ‖y - 0‖ ^ 2) z := h1.add h2
  rw [ddcEuclid_add_const h5, h3, h4, ddcEuclid_normSq]

private theorem lin_smooth {f : En n → ℝ} {z : En n} (hf : ContDiffAt ℝ ∞ f z) (a b c : ℝ) :
    ContDiffAt ℝ ∞ (fun y ↦ a * f y + b * ‖y - 0‖ ^ 2 + c) z :=
  ((contDiffAt_const.mul hf).add (contDiff_const.mul (contDiff_normSq 0)).contDiffAt).add
    contDiffAt_const

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hχ in
private theorem big_stdForm (hn : 0 < n) (a : M) {z : En n}
    (hz : z ∈ Metric.closedBall (0 : En n) 1) {K s : ℝ} (hK : 1 ≤ K) (hs : Real.exp s ≤ K) :
    (ballForm 𝒞 χ a z + K • stdForm n, s) ∈ mongeAmpereSet n := by
  have h1 : (K • stdForm n, s) ∈ mongeAmpereSet n := by
    refine ⟨stdForm_pos.psd.smul (by linarith), ?_⟩
    simp only
    rw [formDet_const_smul, formDet_stdForm, mul_one]
    exact hs.trans (le_self_pow₀ hK hn.ne')
  have h2 := mongeAmpereSet_add_psd h1 (ballForm_pos 𝒞 χ hχ a hz).psd
  rwa [add_comm] at h2

omit [WedgeTheory n M] [ExteriorTheory ℝ (En n) M] in
include hχ hμ R in
private theorem fam_le [T2Space M] {lam : ℝ} (hlam : 0 < lam) {v : M → ℝ}
    (hv : IsSubsolution χ h μ lam v) {κ : ℝ} (hκ : 0 < κ)
    (hmax : ∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ v x + κ / 2) {a : M} {g : En n → ℝ}
    (hg : g ∈ LocalFamily (ballForm 𝒞 χ a)
      (fun z ↦ lam * (inChart n v a (ballChart 𝒞 a z) + 2 * κ) + ballLogDensity 𝒞 h μ a z)
      (inChart n v a ∘ ballChart 𝒞 a)) :
    ∀ z ∈ Metric.closedBall (0 : En n) 1, g z ≤ inChart n v a (ballChart 𝒞 a z) + κ := by
  set c := realChart n a a with hc
  set τ := 8 * 𝒞.ρ a with hτ
  have hτ0 : 0 < τ := ballRadius_pos 𝒞 a
  have hS : ∀ y, y ∈ Metric.closedBall c τ ↔ unscale c τ y ∈ Metric.closedBall (0 : En n) 1 :=
    fun y ↦ by rw [mem_closedBall_zero_iff, norm_unscale hτ0, mul_one]
  have hcomp : ∀ y, unscale c τ (rescale c τ y) = y := fun y ↦ unscale_rescale hτ0 y
  have hG : (g ∘ unscale c τ) ∘ rescale c τ = g := by funext y; simp only [Function.comp, hcomp]
  have hnorm : ∀ y, ‖y - c‖ = τ * ‖unscale c τ y‖ := fun y ↦ by
    rw [unscale, norm_smul, norm_inv, Real.norm_of_nonneg hτ0.le]; field_simp
  have key := local_le R χ hχ h μ hμ hlam hv hκ hmax hτ0 (ballRadius_target 𝒞 a)
    (g := g ∘ unscale c τ)
    (hg.1.comp (unscale_contDiff c τ).continuous.continuousOn fun y hy ↦ (hS y).mp hy)
    (fun y hy ↦ by
      have h1 : unscale c τ y ∈ Metric.ball (0 : En n) 1 := by
        rw [mem_ball_zero_iff]
        have h2 : ‖y - c‖ < τ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
        rw [hnorm] at h2
        by_contra h3
        nlinarith
      obtain ⟨h2, h3⟩ := hg.2.1 _ h1
      have h4 : ContDiffAt ℝ ∞ (g ∘ unscale c τ) y :=
        ContDiffAt.comp y h2 (unscale_contDiff c τ).contDiffAt
      refine ⟨h4, ?_⟩
      have h5 : ddcEuclid g (unscale c τ y) = (τ ^ 2) • ddcEuclid (g ∘ unscale c τ) y := by
        have h6 := ddcEuclid_rescale (c := c) (τ := τ) (h := g ∘ unscale c τ) (z := unscale c τ y)
          (by rw [rescale_unscale hτ0]; exact h4)
        rwa [hG, rescale_unscale hτ0] at h6
      have h7 : ballChart 𝒞 a (unscale c τ y) = y := rescale_unscale hτ0 y
      have h8 : (ballForm 𝒞 χ a (unscale c τ y) + ddcEuclid g (unscale c τ y),
        lam * (inChart n v a (ballChart 𝒞 a (unscale c τ y)) + 2 * κ) + ballLogDensity 𝒞 h μ a
          (unscale c τ y)) ∈ mongeAmpereSet n := h3
      rw [h5, ballForm, ballLogDensity, h7, ← smul_add, ← add_assoc] at h8
      exact (mongeAmpereSet_scale (by positivity)).mp h8)
    (fun y hy ↦ by
      have h1 : unscale c τ y ∈ Metric.sphere (0 : En n) 1 := by
        rw [mem_sphere_zero_iff_norm]
        have h2 : ‖y - c‖ = τ := by rwa [Metric.mem_sphere, dist_eq_norm] at hy
        rw [hnorm] at h2
        exact mul_left_cancel₀ hτ0.ne' (by rw [h2, mul_one])
      have h2 := hg.2.2 _ h1
      have h7 : ballChart 𝒞 a (unscale c τ y) = y := rescale_unscale hτ0 y
      simp only [Function.comp] at h2 ⊢
      rwa [h7] at h2)
  intro z hz
  have h1 := key (rescale c τ z) (by rw [hS, hcomp]; exact hz)
  simp only [Function.comp, hcomp] at h1
  exact h1

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hχ hμ R in
theorem exists_problem [T2Space M] (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (a : M) : ∃ C₃, 0 ≤ C₃ ∧ ∀ κ, 0 < κ → κ ≤ 1 → ∀ v, IsSubsolution χ h μ lam v →
      (∀ x, |v x| ≤ C0) →
      (∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ v x + κ / 2) →
      ∃ P : BallProblem n, P.X = ballForm 𝒞 χ a ∧
        (P.G = fun z ↦ lam * (inChart n v a (ballChart 𝒞 a z) + 2 * κ) + ballLogDensity 𝒞 h μ a z) ∧
        ∀ z ∈ Metric.closedBall (0 : En n) 1, |P.envelope z - inChart n v a (ballChart 𝒞 a z)| ≤
          C₃ * κ := by
  obtain ⟨L, hL, hLb⟩ := exists_ballLogDensity_bound 𝒞 R h μ hμ a
  set s₂ := lam * (C0 + 2) + L + 1 with hs₂
  have hs₂0 : 0 ≤ s₂ := by positivity
  set E := Real.exp s₂ with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hs₂0
  set K := (E + 1) / 4 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * C0 + K + 1, by positivity, fun κ hκ hκ1 v hv hvb hmax ↦ ?_⟩
  set φ : En n → ℝ := inChart n v a ∘ ballChart 𝒞 a with hφ
  set G : En n → ℝ := fun z ↦ lam * (inChart n v a (ballChart 𝒞 a z) + 2 * κ) +
    ballLogDensity 𝒞 h μ a z with hG
  have hφb : ∀ z, |φ z| ≤ C0 := fun z ↦ hvb _
  have hφs : ∀ z ∈ Metric.closedBall (0 : En n) 1, ContDiffAt ℝ ∞ φ z := fun z hz ↦
    locs_smooth 𝒞 hv.1 hz
  have hsub := fun z (hz : z ∈ Metric.closedBall (0 : En n) 1) ↦
    sub_rescaled 𝒞 R χ hχ h μ hμ hv a hz
  have hfam := fun g hg ↦ fam_le 𝒞 R χ hχ h μ hμ hlam hv hκ hmax (a := a) (g := g) hg
  let P : BallProblem n :=
    { X := ballForm 𝒞 χ a
      G := G
      φ := φ
      h₀ := fun y ↦ 1 * φ y + K * ‖y - 0‖ ^ 2 + (-K)
      B := C0 + K + 1
      X_smooth := fun z hz ↦ ballForm_smooth 𝒞 χ hz
      X_type := fun z hz ↦ (ballForm_pos 𝒞 χ hχ a hz).1
      G_smooth := fun z hz ↦ (contDiffAt_const.mul ((hφs z hz).add contDiffAt_const)).add
        (ballLogDensity_smooth 𝒞 R h μ hμ hz)
      φ_smooth := hφs
      h₀_smooth := fun z hz ↦ lin_smooth (hφs z hz) _ _ _
      h₀_le := fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz
        simp only [sub_zero, hz]; linarith
      h₀_sub := fun z hz ↦ by
        have hz' := Metric.ball_subset_closedBall hz
        rw [ddcEuclid_lin ((hφs z hz').of_le (by simp)), one_smul]
        have h1 : ((4 * K - 1) • stdForm n, G z + 1) ∈ mongeAmpereSet n := by
          refine ⟨stdForm_pos.psd.smul (by rw [hK]; linarith), ?_⟩
          simp only
          rw [formDet_const_smul, formDet_stdForm, mul_one]
          have h2 : 4 * K - 1 = E := by rw [hK]; ring
          rw [h2]
          refine le_trans ?_ (le_self_pow₀ hE1 hn.ne')
          rw [hE, Real.exp_le_exp]
          have k1 := (abs_le.mp (hφb z)).2
          have k2 := (abs_le.mp (hLb z hz')).2
          have k3 : lam * (φ z + 2 * κ) ≤ lam * (C0 + 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hlam.le
          have k4 : G z = lam * (φ z + 2 * κ) + ballLogDensity 𝒞 h μ a z := rfl
          rw [k4, hs₂]; linarith
        have h3 := mongeAmpereSet_add_psd h1 (hsub z hz').1
        have e : (4 * K - 1) • stdForm n +
          (ballForm 𝒞 χ a z + ddcEuclid (inChart n v a ∘ ballChart 𝒞 a) z) =
            ballForm 𝒞 χ a z + (ddcEuclid φ z + (4 * K) • stdForm n) - stdForm n := by
          rw [← hφ]; module
        rw [e] at h3
        exact h3
      h₀_bd := fun z hz ↦ by
        have k1 := abs_le.mp (hφb z)
        have k2 : ‖z - 0‖ ^ 2 ≤ 1 := by
          rw [sub_zero]; exact pow_le_one₀ (norm_nonneg _) (by simpa using hz)
        have k3 : K * ‖z - 0‖ ^ 2 ≤ K * 1 := mul_le_mul_of_nonneg_left k2 hK0.le
        have k4 : 0 ≤ K * ‖z - 0‖ ^ 2 := by positivity
        rw [abs_le]; constructor <;> linarith
      bdd := fun g hg z hz ↦ by
        have k1 := hfam g hg z hz
        have k2 : inChart n v a (ballChart 𝒞 a z) ≤ C0 := (abs_le.mp (hφb z)).2
        linarith }
  refine ⟨P, rfl, rfl, fun z hz ↦ ?_⟩
  have hup : P.envelope z ≤ φ z + κ := P.envelope_le fun g hg ↦ hfam g hg z hz
  let cm : En n → ℝ := fun y ↦ (1 - κ) * φ y + κ * K * ‖y - 0‖ ^ 2 + (-(κ * (K + C0)))
  have hcm : cm ∈ LocalFamily P.X P.G P.φ := by
    refine ⟨fun y hy ↦ (lin_smooth (hφs y hy) _ _ _).continuousAt.continuousWithinAt,
      fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hy' := Metric.ball_subset_closedBall hy
      refine ⟨lin_smooth (hφs y hy') _ _ _, ?_⟩
      have h1 := hsub y hy'
      have h2 : (ballForm 𝒞 χ a y + (4 * K) • stdForm n, s₂) ∈ mongeAmpereSet n :=
        big_stdForm 𝒞 χ hχ hn a hy' (by rw [hK]; linarith) (by rw [hK]; linarith)
      have h3 := convex_mongeAmpereSet h1 h2 (by linarith : 0 ≤ 1 - κ) hκ.le (by ring)
      have h4 : ddcEuclid cm y = (1 - κ) • ddcEuclid φ y + (4 * (κ * K)) • stdForm n :=
        ddcEuclid_lin ((hφs y hy').of_le (by simp)) _ _ _
      have h5 : ballForm 𝒞 χ a y + ddcEuclid cm y =
          (1 - κ) • (ballForm 𝒞 χ a y + ddcEuclid (inChart n v a ∘ ballChart 𝒞 a) y) +
            κ • (ballForm 𝒞 χ a y + (4 * K) • stdForm n) := by
        rw [h4, ← hφ]; module
      change (ballForm 𝒞 χ a y + ddcEuclid cm y, G y) ∈ mongeAmpereSet n
      rw [h5]
      refine mongeAmpereSet_mono
        (s := (1 - κ) * (lam * inChart n v a (ballChart 𝒞 a y) + ballLogDensity 𝒞 h μ a y) +
          κ * s₂) h3 ?_
      have k1 := (abs_le.mp (hφb y)).2
      have k2 := (abs_le.mp (hLb y hy')).2
      have k3 : lam * φ y ≤ lam * C0 := mul_le_mul_of_nonneg_left k1 hlam.le
      have k4 : G y = lam * (φ y + 2 * κ) + ballLogDensity 𝒞 h μ a y := rfl
      have k5 : 0 ≤ κ * (s₂ - lam * φ y - ballLogDensity 𝒞 h μ a y - 2 * lam) :=
        mul_nonneg hκ.le (by rw [hs₂]; linarith)
      have k6 : inChart n v a (ballChart 𝒞 a y) = φ y := rfl
      rw [k4, k6]
      linarith
    · rw [mem_sphere_zero_iff_norm] at hy
      have k1 := (abs_le.mp (hφb y)).1
      have k2 : 0 ≤ κ * (φ y + C0) := mul_nonneg hκ.le (by linarith)
      change cm y ≤ φ y
      simp only [cm, sub_zero, hy]
      linarith
  have hlow : cm z ≤ P.envelope z := P.le_envelope hcm hz
  have k1 := abs_le.mp (hφb z)
  have k2 : κ * φ z ≤ κ * C0 := mul_le_mul_of_nonneg_left k1.2 hκ.le
  have k3 : 0 ≤ κ * K * ‖z - 0‖ ^ 2 := by positivity
  have k4 : cm z = (1 - κ) * φ z + κ * K * ‖z - 0‖ ^ 2 + (-(κ * (K + C0))) := rfl
  have k5 : inChart n v a (ballChart 𝒞 a z) = φ z := rfl
  rw [k5, abs_le]
  have k6 : 0 ≤ κ * C0 := by positivity
  have k7 : 0 ≤ κ * K := by positivity
  constructor <;> linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
