/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.LocalMass

/-!
# The Monge-Ampère mass of a nearly maximal subsolution near a chart ball

On a compact Hausdorff complex manifold of dimension `n = k + 1`, assume `orientConst R k hk > 0`
and fix a positive (1,1)-form `χ`, a positive top form `μ`, `lam > 0`, `C₀ ≥ 0`, a chart cover `𝒞`,
a point `a` and a smooth nonnegative `ψ` supported where `𝒞.θ a ≥ 1 / 2`. For every `δ > 0` and all
sufficiently small `κ > 0`, if `v` is a subsolution with `|v| ≤ C₀` and every subsolution `w`
satisfies `w ≤ v + κ / 2`, there is a smooth `b` with `|v - b| ≤ δ` on the support of `ψ` and
`∫ ψ (χ + d dᶜ b) ^ n ≤ orientConst R k hk * n * ∫ ψ exp (lam * (v + 2 * κ)) μ + δ` (`local_mass`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] (𝒞 : ChartCover n M)

omit [ExteriorTheory ℝ (En n) M] in
private theorem chartTopDensity_power (R : RealCoordinateMap n) (k : ℕ) (hk : 2 * k + 2 = n * 2)
    (η : Forms n M 2) {a : M} {y : En n} (hy : y ∈ (realChart n a).target)
    (hη : Pos (formAt η.val ((realChart n a).symm y))) :
    chartTopDensity (p := 2 * (k + 1)) hk (wedgePower n M η (k + 1)) a y =
      orientConst R k hk * n * formDet (chartForm ℝ (En n) M η.val a y) := by
  have h0 : formAt (wedgePower n M η (k + 1)).val ((realChart n a).symm y)
      (topFrame (p := 2 * (k + 1)) hk) =
        orientConst R k hk * (formDet (formAt η.val ((realChart n a).symm y)) * n) := by
    refine (formAt_wedgePower_top k hk η _).trans ?_
    rw [mixedTop_orientConst R k hk hη hη.1, formTrace_self hη]
  refine (chart_top R (p := 2 * (k + 1)) hk _ hy).trans ?_
  rw [h0]
  have h1 : chartForm ℝ (En n) M η.val a y =
      pull (chartTransition a y) (formAt η.val ((realChart n a).symm y)) :=
        by rw [chartForm_eq _ hy]; rfl
  rw [h1, formDet_pull _ hη.1]
  ring

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem chartTopDensity_off {p : ℕ} (h : p = n * 2) (α : Forms n M p) {a : M} {y : En n}
    (hy : y ∉ (realChart n a).target) : chartTopDensity h α a y = 0 := by
  have hy' : y ∉ chartDomain ℝ (En n) M ⊤ a := by rwa [realChart_domain]
  simp only [chartTopDensity, chartForm, dite_eq_right hy']
  rfl

section Weight

variable {a : M} {ψ : M → ℝ} (hψ : Smooth n ψ) (hψs : ∀ x, ψ x ≠ 0 → 1 / 2 ≤ 𝒞.θ a x)

-- The weight in rescaled coordinates.
private def ballWeight (a : M) (ψ : M → ℝ) (z : En n) : ℝ := cutInChart 𝒞 ψ a (ballChart 𝒞 a z)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
include hψs in
private theorem ballWeight_ne {z : En n} (hz : ballWeight 𝒞 a ψ z ≠ 0) : ‖z‖ ≤ 1 / 4 ∧
    ballWeight 𝒞 a ψ z = ψ ((realChart n a).symm (ballChart 𝒞 a z)) ∧
      𝒞.θ a ((realChart n a).symm (ballChart 𝒞 a z)) ≠ 0 := by
  have h1 : inChart n ψ a (ballChart 𝒞 a z) ≠ 0 := right_ne_zero_of_mul hz
  have h2 : chartCutoff 𝒞 a (ballChart 𝒞 a z) ≠ 0 := left_ne_zero_of_mul hz
  have h3 : ballChart 𝒞 a z ∈ (realChart n a).target := by
    have h4 : ballChart 𝒞 a z ∈ Metric.ball (realChart n a a) (9 * 𝒞.ρ a) := by
      have h5 : ballChart 𝒞 a z ∈ Function.support (chartCutoff 𝒞 a) := h2
      rwa [(chartCutoff 𝒞 a).support_eq] at h5
    exact 𝒞.ball a (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [𝒞.ρ_pos a])) h4)
  have h4 : 𝒞.θ a ((realChart n a).symm (ballChart 𝒞 a z)) ≠ 0 := by
    have := hψs _ h1
    intro h; rw [h] at this; norm_num at this
  have h5 := (bump_coord 𝒞 h4).2
  rw [(realChart n a).right_inv h3, unscale_rescale (ballRadius_pos 𝒞 a)] at h5
  refine ⟨h5, ?_, h4⟩
  have h6 : ballChart 𝒞 a z ∈ Metric.closedBall (realChart n a a) (8 * 𝒞.ρ a) :=
    ballChart_mem 𝒞 (by linarith)
  have h7 : chartCutoff 𝒞 a (ballChart 𝒞 a z) = 1 := (chartCutoff 𝒞 a).one_of_mem_closedBall h6
  rw [ballWeight, cutInChart, h7, one_mul]; rfl

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hψ in
private theorem ballWeight_cont : Continuous (ballWeight 𝒞 a ψ) :=
  (cutInChart_contDiff 𝒞 hψ a).continuous.comp (rescale_contDiff _ _).continuous

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
include hψs in
private theorem ballWeight_zero {z : En n} (hz : 1 / 2 < ‖z‖) : ballWeight 𝒞 a ψ z = 0 := by
  by_contra h
  have := (ballWeight_ne 𝒞 hψs h).1
  linarith

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
private theorem ballWeight_nonneg (hψ0 : ∀ x, 0 ≤ ψ x) (z : En n) : 0 ≤ ballWeight 𝒞 a ψ z :=
  mul_nonneg (chartCutoff 𝒞 a).nonneg (hψ0 _)

omit [ExteriorTheory ℝ (En n) M] [WedgeTheory n M] in
include hψs in
private theorem chartTopDensity_weight {p : ℕ} (h : p = n * 2) (α : Forms n M p) {z : En n} {t : ℝ}
    (ht : ballWeight 𝒞 a ψ z ≠ 0 → chartTopDensity h α a (ballChart 𝒞 a z) = t) :
    chartTopDensity h (mulForm ψ hψ α) a (ballChart 𝒞 a z) = ballWeight 𝒞 a ψ z * t := by
  by_cases hy : ballChart 𝒞 a z ∈ (realChart n a).target
  · have e : chartTopDensity h (mulForm ψ hψ α) a (ballChart 𝒞 a z) =
        ψ ((realChart n a).symm (ballChart 𝒞 a z)) * chartTopDensity h α a (ballChart 𝒞 a z) := by
      rw [chartTopDensity, chart_mulForm hψ α hy]; rfl
    by_cases hw : ballWeight 𝒞 a ψ z = 0
    · have h1 : ψ ((realChart n a).symm (ballChart 𝒞 a z)) = 0 := by
        by_contra h2
        have h3 : 𝒞.θ a ((realChart n a).symm (ballChart 𝒞 a z)) ≠ 0 := by
          have := hψs _ h2
          intro h; rw [h] at this; norm_num at this
        have h4 := (bump_coord 𝒞 h3).2
        rw [(realChart n a).right_inv hy, unscale_rescale (ballRadius_pos 𝒞 a)] at h4
        have h6 : ballChart 𝒞 a z ∈ Metric.closedBall (realChart n a a) (8 * 𝒞.ρ a) :=
          ballChart_mem 𝒞 (by linarith)
        have h7 : chartCutoff 𝒞 a (ballChart 𝒞 a z) = 1 :=
          (chartCutoff 𝒞 a).one_of_mem_closedBall h6
        rw [ballWeight, cutInChart, h7, one_mul] at hw
        exact h2 hw
      rw [e, h1, hw, zero_mul, zero_mul]
    · rw [e, ht hw, (ballWeight_ne 𝒞 hψs hw).2.1]
  · have hw : ballWeight 𝒞 a ψ z = 0 := by
      by_contra hw
      exact hy (ballRadius_target 𝒞 a (ballChart_mem 𝒞 (by linarith [(ballWeight_ne 𝒞 hψs hw).1])))
    rw [chartTopDensity_off h _ hy, hw, zero_mul]

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

omit [IntegrationTheory n M R A] [WedgeTheory n M] [ExteriorTheory ℝ (En n) M] in
private theorem exists_weight_integral [CompactSpace M] (a : M) :
    ∃ J : ℝ, 0 < J ∧ ∀ (ψ : M → ℝ) (hψ : Smooth n ψ), (∀ x, ψ x ≠ 0 → 1 / 2 ≤ 𝒞.θ a x) →
      ∀ {p : ℕ} (h : p = n * 2) (α : Forms n M p),
        topIntegral R A h (mulForm ψ hψ α) =
          J * ∫ z, chartTopDensity h (mulForm ψ hψ α) a (ballChart 𝒞 a z) := by
  obtain ⟨J, hJ, hJb⟩ := exists_scale R (realChart n a a) (ballRadius_pos 𝒞 a)
  refine ⟨J, hJ, fun ψ hψ hψs p h α ↦ ?_⟩
  let S : Set M := {x | 1 / 2 ≤ 𝒞.θ a x}
  have hS : IsCompact S :=
    (isClosed_le continuous_const (𝒞.smooth a).continuous).isCompact
  rw [topIntegral_chart R A h (mulForm ψ hψ α) hS (fun x hx ↦ (bump_coord 𝒞 (by
    intro h0
    have h1 : 1 / 2 ≤ 𝒞.θ a x := hx
    rw [h0] at h1; norm_num at h1)).1) fun x hx ↦ ?_]
  · exact hJb _
  · have h1 : ψ x = 0 := by
      by_contra h2; exact hx (hψs x h2)
    rw [topDensity, formAt_mulForm, h1, zero_mul]

end Weight

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem smooth_exp_mul_add {v : M → ℝ} (hv : Smooth n v) (lam c : ℝ) :
    Smooth n fun x ↦ Real.exp (lam * (v x + c)) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (hv.add contMDiff_const))

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]
  (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x)) {p : ℕ}
  (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x)

omit [IntegrationTheory n M R A] in
include hχ hμ in
theorem local_mass [T2Space M] [CompactSpace M] {k : ℕ} (hk : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k hk) {lam : ℝ} (hlam : 0 < lam) {C0 : ℝ} (hC0 : 0 ≤ C0) (a : M)
    {ψ : M → ℝ} (hψ : Smooth n ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψs : ∀ x, ψ x ≠ 0 → 1 / 2 ≤ 𝒞.θ a x) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ δ : ℝ, 0 < δ → ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ ≤ 1 ∧ ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ (v : M → ℝ) (hv : IsSubsolution χ h μ lam v), (∀ x, |v x| ≤ C0) →
      (∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ v x + κ / 2) → ∃ (b : M → ℝ) (hb : Smooth n b),
      (∀ x ∈ tsupport ψ, |v x - b x| ≤ δ) ∧
      (∀ x ∈ tsupport ψ, Pos (formAt χ.val x + ddcAt (n := n) b x)) ∧
      (∀ x, Psd (K' • formAt χ.val x + ddcAt (n := n) b x)) ∧ topIntegral R A (p := 2 * (k + 1)) hk
        (mulForm ψ hψ (wedgePower n M (χ + ddcForm b hb) (k + 1))) ≤
        orientConst R k hk * n * topIntegral R A h (mulForm ψ hψ
              (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ))) (smooth_exp_mul_add hv.1 lam _) μ))
            + δ := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨J, hJ, hJb⟩ := exists_weight_integral 𝒞 R A a
  obtain ⟨C₃, hC₃, hprob⟩ := exists_problem 𝒞 R χ hχ h μ hμ hn hlam hC0 a
  obtain ⟨C1, hC1, hC1b⟩ := exists_ddcAt_bound χ hχ (wideBump_smooth 𝒞 a)
  set B := C0 + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  set τ := 8 * 𝒞.ρ a with hτ
  have hτ0 : 0 < τ := ballRadius_pos 𝒞 a
  set T : ℝ := ((τ ^ 2) ^ n)⁻¹ with hT
  have hT0 : 0 < T := by positivity
  set Q := J * (orientConst R k hk * n) * T with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨1 + 4 * (B + 1) * C1, by positivity, fun δ hδ ↦ ?_⟩
  set ε := min (min (δ / 2) (1 / 2)) (δ / Q) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : Q * ε ≤ δ := by
    calc Q * ε ≤ Q * (δ / Q) := mul_le_mul_of_nonneg_left (min_le_right _ _) hQ0.le
      _ = δ := by field_simp
  refine ⟨min 1 (ε / (C₃ + 1)), by positivity, min_le_left _ _, fun κ hκ hκ1 v hv hvb hmax ↦ ?_⟩
  have hκ2 : κ ≤ 1 := hκ1.trans (min_le_left _ _)
  have hκ3 : C₃ * κ ≤ ε := by
    have h1 : κ ≤ ε / (C₃ + 1) := hκ1.trans (min_le_right _ _)
    calc C₃ * κ ≤ C₃ * (ε / (C₃ + 1)) := mul_le_mul_of_nonneg_left h1 hC₃
      _ = ε * (C₃ / (C₃ + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by positivity)]; linarith) hε0.le
      _ = ε := mul_one ε
  obtain ⟨P, hPX, hPG, hPe⟩ := hprob κ hκ hκ2 v hv hvb hmax
  obtain ⟨g, hg, hg1, hg2, hg3⟩ := P.envelope_final (r := 1 / 2) (by norm_num) (by norm_num)
    (ψ := ballWeight 𝒞 a ψ) (ballWeight_cont 𝒞 hψ) (ballWeight_nonneg 𝒞 hψ0)
      (fun z hz ↦ ballWeight_zero 𝒞 hψs hz) hε0
  rw [hPX] at hg2 hg3
  have hgv : ∀ z : En n, ‖z‖ ≤ 1 / 2 → |g z - inChart n v a (ballChart 𝒞 a z)| ≤ 2 * ε :=
    fun z hz ↦ by
    have h1 := abs_le.mp (hg1 z hz)
    have h2 := abs_le.mp (hPe z (by rw [mem_closedBall_zero_iff]; linarith))
    rw [abs_le]; constructor <;> linarith
  have hgb : ∀ z : En n, ‖z‖ ≤ 1 / 2 → |g z| ≤ B := fun z hz ↦ by
    have h1 := abs_le.mp (hgv z hz)
    have h2 := abs_le.mp (hvb ((realChart n a).symm (ballChart 𝒞 a z)))
    have h3 : inChart n v a (ballChart 𝒞 a z) = v ((realChart n a).symm (ballChart 𝒞 a z)) := rfl
    rw [abs_le, hB]; constructor <;> linarith
  set b := extendFromBall 𝒞 a g (4 * (B + 1)) with hbd
  have hb : Smooth n b := extendFromBall_smooth 𝒞 hB0 hg hgb
  have hsup : ∀ x ∈ tsupport ψ, 1 / 2 ≤ 𝒞.θ a x := by
    have h1 : tsupport ψ ⊆ {x | 1 / 2 ≤ 𝒞.θ a x} :=
      closure_minimal (fun x hx ↦ hψs x hx)
        (isClosed_le continuous_const (𝒞.smooth a).continuous)
    exact fun x hx ↦ h1 hx
  refine ⟨b, hb, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, ?_⟩
  · have h1 := hsup x hx
    have h0 : 𝒞.θ a x ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
    have h2 := extendFromBall_eq 𝒞 (g := g) hB0 hgb (show 3 / 8 ≤ 𝒞.θ a x by linarith)
    have h3 := hgv _ ((bump_coord 𝒞 h0).2.trans (by norm_num))
    rw [ballChart, rescale_unscale hτ0, inChart, (realChart n a).left_inv (bump_coord 𝒞 h0).1] at h3
    rw [hbd, h2, abs_sub_comm]
    linarith
  · exact extendFromBall_pos 𝒞 hB0 hg hgb χ hχ hg2 (by linarith [hsup x hx])
  · exact extendFromBall_psd 𝒞 hB0 hg hgb χ hχ hg2 hC1 (fun x ↦ (hC1b x).1) x
  · have hbs : ∀ z, ballWeight 𝒞 a ψ z ≠ 0 → ballChart 𝒞 a z ∈ (realChart n a).target := fun z hz ↦
      ballRadius_target 𝒞 a (ballChart_mem 𝒞 (by linarith [(ballWeight_ne 𝒞 hψs hz).1]))
    have hψn : ∀ z, ballWeight 𝒞 a ψ z ≠ 0 → ψ ((realChart n a).symm (ballChart 𝒞 a z)) ≠ 0 :=
      fun z hz ↦ by
      rw [← (ballWeight_ne 𝒞 hψs hz).2.1]; exact hz
    have e1 : ∀ z, chartTopDensity (p := 2 * (k + 1)) hk
        (mulForm ψ hψ (wedgePower n M (χ + ddcForm b hb) (k + 1))) a (ballChart 𝒞 a z) =
        ballWeight 𝒞 a ψ z * (orientConst R k hk * n * T *
          formDet (ballForm 𝒞 χ a z + ddcEuclid g z)) := fun z ↦ by
      refine chartTopDensity_weight 𝒞 hψ hψs (p := 2 * (k + 1)) hk _ fun hz ↦ ?_
      have h1 := hbs z hz
      set x := (realChart n a).symm (ballChart 𝒞 a z) with hx
      have hxs : x ∈ (realChart n a).source := (realChart n a).map_target h1
      have hxz : realChart n a x = ballChart 𝒞 a z := (realChart n a).right_inv h1
      have h2 : 3 / 8 < 𝒞.θ a x := by linarith [hψs x (hψn z hz)]
      have h3 : formAt (χ + ddcForm b hb).val x = formAt χ.val x + ddcAt (n := n) b x := by
        rw [← formAt_ddcForm hb]; rfl
      rw [chartTopDensity_power R k hk _ h1
        (by rw [← hx, h3]; exact extendFromBall_pos 𝒞 hB0 hg hgb χ hχ hg2 h2)]
      have h4 : chartForm ℝ (En n) M (χ + ddcForm b hb).val a (ballChart 𝒞 a z) =
          chartForm ℝ (En n) M χ.val a (ballChart 𝒞 a z) +
            ddcEuclid (fun y ↦ g (unscale (realChart n a a) τ y)) (ballChart 𝒞 a z) := by
        have h5 : chartForm ℝ (En n) M (χ + ddcForm b hb).val a (ballChart 𝒞 a z) =
            pull (chartTransition a (ballChart 𝒞 a z)) (formAt (χ + ddcForm b hb).val x) := by
          rw [chartForm_eq _ h1]; rfl
        have h6 := chart_add_ddcAt (a := a) χ hb hxs 1
        rw [one_smul, one_smul, hxz] at h6
        have h7 : ∀ᶠ y in 𝓝 x, b y = (fun y ↦ g (unscale (realChart n a a) τ y))
          (realChart n a y) := by
          filter_upwards [(𝒞.smooth a).continuous.continuousAt.eventually (lt_mem_nhds h2)]
            with y hy
            using extendFromBall_eq 𝒞 hB0 hgb hy.le
        have h8 := ddcEuclid_congr
          (inChart_eventually (g := fun y ↦ g (unscale (realChart n a a) τ y)) hxs h7)
        rw [hxz] at h8
        rw [h5, h3, ← h6, h8]
      have h9 : ballForm 𝒞 χ a z + ddcEuclid g z =
        (τ ^ 2) • chartForm ℝ (En n) M (χ + ddcForm b hb).val a
          (ballChart 𝒞 a z) := by
        rw [h4, smul_add, ballForm, ddcEuclid_unscale 𝒞 (a := a) hg]
      rw [h9, formDet_const_smul, hT]
      field_simp
    have e2 : ∀ z, chartTopDensity h (mulForm ψ hψ
        (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ))) (smooth_exp_mul_add hv.1 lam _) μ)) a
          (ballChart 𝒞 a z) = ballWeight 𝒞 a ψ z * (T * Real.exp (P.G z)) := fun z ↦ by
      refine chartTopDensity_weight 𝒞 hψ hψs h _ fun hz ↦ ?_
      have h1 := hbs z hz
      have h2 : chartTopDensity h
          (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ))) (smooth_exp_mul_add hv.1 lam _) μ)
            a (ballChart 𝒞 a z) =
          Real.exp (lam * (inChart n v a (ballChart 𝒞 a z) + 2 * κ)) *
            chartTopDensity h μ a (ballChart 𝒞 a z) := by
        rw [chartTopDensity, chart_mulForm _ μ h1]; rfl
      rw [h2, hPG]
      simp only
      rw [Real.exp_add, ballLogDensity, Real.exp_add, ← Real.log_pow,
        Real.exp_log (chartTopDensity_pos R h μ hμ h1),
        ← hτ, Real.exp_log (by positivity), hT]
      field_simp
    rw [hJb ψ hψ hψs (p := 2 * (k + 1)) hk, hJb ψ hψ hψs h]
    simp only [e1, e2]
    have i1 : ∫ z, ballWeight 𝒞 a ψ z *
          (orientConst R k hk * n * T * formDet (ballForm 𝒞 χ a z + ddcEuclid g z)) =
        orientConst R k hk * n * T *
          ∫ z, ballWeight 𝒞 a ψ z * formDet (ballForm 𝒞 χ a z + ddcEuclid g z) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only; ring)
    have i2 : ∫ z, ballWeight 𝒞 a ψ z * (T * Real.exp (P.G z)) =
        T * ∫ z, ballWeight 𝒞 a ψ z * Real.exp (P.G z) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only; ring)
    rw [i1, i2]
    have h1 := mul_le_mul_of_nonneg_left hg3 hQ0.le
    rw [hQ] at h1 hε3
    linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
