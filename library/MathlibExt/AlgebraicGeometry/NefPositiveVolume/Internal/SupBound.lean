/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SmoothingLocal
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The supremum of a quasi-plurisubharmonic function is controlled by its mean

On a compact connected complex manifold, for fixed `χ` and a top form `μ` of positive density, there
is a constant `C ≥ 0` such that `(max v) ∫ μ ≤ ∫ v μ + C` for every smooth `v` with `χ + d dᶜ v ≥ 0`
(`exists_sup_bound`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

private theorem ball_integral_le {z y₀ : En n} {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) {G : En n → ℝ}
    (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G) (hG0 : ∀ y, G y ≤ 0)
    (hy : y₀ ∈ Metric.ball z s)
    (hL : ∀ y ∈ Metric.closedBall z (5 * s), ∀ u,
      -C * ‖u‖ ^ 2 ≤ secondDeriv G y u + secondDeriv G y (I • u)) :
    ∫ y in Metric.ball z s, -G y ≤
        (4 * s) ^ (2 * n) * (kernelMass n * -G y₀ + C * n * kernelCube n * (4 * s) ^ 2) := by
  have hS : 0 < 4 * s := by positivity
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have mv := mean_value hG (z := y₀) (s := 4 * s) (C := C) hS.le hC fun y hy2 u ↦ hL y (by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy2 ⊢
    calc ‖y - z‖ ≤ ‖y - y₀‖ + ‖y₀ - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 5 * s := by linarith) u
  have hfin : Module.finrank ℝ (En n) = 2 * n := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  let f : En n → ℝ := (Metric.ball z s).indicator fun y ↦ -G y
  have hGi : Integrable G := hG.continuous.integrable_of_hasCompactSupport hGc
  have hfi : Integrable f := hGi.neg.indicator Metric.isOpen_ball.measurableSet
  have h1 : ∫ y in Metric.ball z s, -G y = ∫ y, f y :=
    (integral_indicator Metric.isOpen_ball.measurableSet).symm
  have h2 : ∫ y, f y = ∫ y, f (y₀ + y) := (integral_add_left_eq_self f y₀).symm
  have h3 := Measure.integral_comp_smul (volume : Measure (En n)) (fun y ↦ f (y₀ + y)) (4 * s)
  rw [hfin, abs_of_nonneg (by positivity), smul_eq_mul] at h3
  have h4 : ∫ y, f y = (4 * s) ^ (2 * n) * ∫ y, f (y₀ + (4 * s) • y) := by
    rw [h2, h3, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hfi2 : Integrable fun y ↦ f (y₀ + (4 * s) • y) :=
    (hfi.comp_add_left y₀).comp_smul hS.ne'
  have hi : Integrable fun y : En n ↦ 6 * truncParaboloid y ^ 2 * -G (y₀ + (4 * s) • y) := by
    refine (integrable_truncParaboloid (n := n) (k := 2) (by norm_num)
      (g := fun y ↦ 6 * -G (y₀ + (4 * s) • y)) ?_).congr (Eventually.of_forall fun y ↦ by ring)
    exact continuous_const.mul (hG.continuous.comp (by fun_prop)).neg
  have h5 : ∫ y, f (y₀ + (4 * s) • y) ≤
      ∫ y : En n, 6 * truncParaboloid y ^ 2 * -G (y₀ + (4 * s) • y) := by
    refine integral_mono hfi2 hi fun y ↦ ?_
    simp only [f]
    by_cases hyb : y₀ + (4 * s) • y ∈ Metric.ball z s
    · rw [indicator_of_mem hyb]
      rw [Metric.mem_ball, dist_eq_norm] at hyb
      have e1 : ‖(4 * s) • y‖ < 2 * s := by
        calc ‖(4 * s) • y‖ = ‖(y₀ + (4 * s) • y - z) - (y₀ - z)‖ := by congr 1; abel
          _ ≤ ‖y₀ + (4 * s) • y - z‖ + ‖y₀ - z‖ := norm_sub_le _ _
          _ < 2 * s := by linarith
      rw [norm_smul, Real.norm_of_nonneg hS.le] at e1
      have e2 : ‖y‖ ≤ 1 / 2 := by
        by_contra hc
        push Not at hc
        nlinarith
      have e3 : 3 / 4 ≤ truncParaboloid y := by
        refine le_trans ?_ (le_max_right _ _)
        have : ‖y‖ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
        linarith
      have e4 : 1 ≤ 6 * truncParaboloid y ^ 2 := by nlinarith
      exact le_mul_of_one_le_left (neg_nonneg.mpr (hG0 _)) e4
    · rw [indicator_of_notMem hyb]
      exact mul_nonneg (by positivity) (neg_nonneg.mpr (hG0 _))
  have h6 : ∫ y : En n, 6 * truncParaboloid y ^ 2 * -G (y₀ + (4 * s) • y) =
      -∫ y : En n, 6 * truncParaboloid y ^ 2 * G (y₀ + (4 * s) • y) := by
    rw [← integral_neg]; congr 1; funext y; ring
  rw [h1, h4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [h6] at h5
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]

omit [ExteriorTheory ℝ (En n) M] in
private theorem exists_L1 (χ : Forms n M 2) {a : M} {z : En n} {s : ℝ} (hs : 0 < s)
    (hb : Metric.closedBall z (8 * s) ⊆ (realChart n a).target) :
      ∃ C, 0 ≤ C ∧ ∀ v, IsAdmissible χ v →
      (∀ x, v x ≤ 0) → ∀ y ∈ Metric.ball z s,
        ∫ w in Metric.ball z s, -inChart n v a w ≤ C * (1 + -inChart n v a y) := by
  have hXc : ContinuousOn (chartForm ℝ (En n) M χ.val a) (Metric.closedBall z (8 * s)) :=
    fun y hy ↦ (chartForm_contDiffAt χ (hb hy)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hXc
  set C := max B 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  let cut : ContDiffBump z := ⟨6 * s, 7 * s, by positivity, by linarith⟩
  have hk := kernelMass_pos (n := n)
  have hk2 := kernelCube_nonneg (n := n)
  refine ⟨(4 * s) ^ (2 * n) * (kernelMass n + C * n * kernelCube n * (4 * s) ^ 2), by positivity,
    fun v hv hv0 y hy ↦ ?_⟩
  let G : En n → ℝ := fun w ↦ cut w * inChart n v a w
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ (realChart n a).target
    · exact cut.contDiffAt.mul (hv.1.inChart_contDiffAt hw)
    · have h1 : w ∉ Metric.closedBall z (7 * s) := fun h ↦ hw (hb
        (Metric.closedBall_subset_closedBall (by linarith) h))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with y hy
      have : cut y = 0 := cut.zero_of_le_dist (by
        rw [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
        exact hy.le)
      simp only [G]; rw [this, zero_mul]
  have hGeq : ∀ w ∈ Metric.ball z (6 * s), G =ᶠ[𝓝 w] inChart n v a := fun w hw ↦ by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
    have : cut y = 1 := cut.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [G]; rw [this, one_mul]
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z (7 * s)) ?_
    intro w hw
    by_contra hcon
    rw [Metric.mem_closedBall, not_le] at hcon
    refine hw ?_
    have : cut w = 0 := cut.zero_of_le_dist hcon.le
    simp only [G]; rw [this, zero_mul]
  have hG0 : ∀ w, G w ≤ 0 := fun w ↦ mul_nonpos_of_nonneg_of_nonpos cut.nonneg (hv0 _)
  have h1 := ball_integral_le hs hC0 (hGs.of_le (by simp)) hGc hG0 hy fun w hw u ↦ by
    have hw6 : w ∈ Metric.ball z (6 * s) := Metric.closedBall_subset_ball (by linarith) hw
    have hw8 : w ∈ Metric.closedBall z (8 * s) :=
      Metric.closedBall_subset_closedBall (by linarith) hw
    rw [secondDeriv_congr (hGeq w hw6), secondDeriv_congr (hGeq w hw6)]
    have e1 := hv.levi (hb hw8) u
    have e2 := (le_abs_self _).trans (abs_two_apply_I_le (chartForm ℝ (En n) M χ.val a w) u)
    have e3 := mul_le_mul_of_nonneg_right ((hB w hw8).trans (le_max_left B 0)) (sq_nonneg ‖u‖)
    rw [← hC] at e3
    linarith
  have h2 : ∀ w ∈ Metric.ball z s, G w = inChart n v a w := fun w hw ↦
    (hGeq w (Metric.ball_subset_ball (by linarith) hw)).self_of_nhds
  rw [setIntegral_congr_fun (g := fun w ↦ -inChart n v a w) Metric.isOpen_ball.measurableSet
    fun w hw ↦ by simp only; rw [h2 w hw], h2 y hy] at h1
  have h3 : 0 ≤ -inChart n v a y := neg_nonneg.mpr (hv0 _)
  have h4 : 0 ≤ C * n * kernelCube n * (4 * s) ^ 2 := by positivity
  have h5 : kernelMass n * -inChart n v a y + C * n * kernelCube n * (4 * s) ^ 2 ≤
      (kernelMass n + C * n * kernelCube n * (4 * s) ^ 2) * (1 + -inChart n v a y) := by nlinarith
  calc _ ≤ _ := h1
    _ ≤ (4 * s) ^ (2 * n) * ((kernelMass n + C * n * kernelCube n * (4 * s) ^ 2) *
      (1 + -inChart n v a y)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
private theorem exists_L2 {a : M} {z : En n} {s : ℝ}
    (hb : Metric.closedBall z (8 * s) ⊆ (realChart n a).target) (hs : 0 < s) {O : Set (En n)}
    (hO : IsOpen O) (hOn : O.Nonempty) (hOs : O ⊆ Metric.ball z s) : ∃ C, 0 ≤ C ∧
      ∀ v : M → ℝ, Smooth n v → (∀ x, v x ≤ 0) →
        ∃ y ∈ O, -inChart n v a y ≤ C * ∫ w in Metric.ball z s, -inChart n v a w := by
  have hfin : (volume : Measure (En n)) O ≠ ⊤ :=
    ((measure_mono hOs).trans_lt measure_ball_lt_top).ne
  have hpos : (volume : Measure (En n)) O ≠ 0 := (hO.measure_pos volume hOn).ne'
  refine ⟨((volume : Measure (En n)).real O)⁻¹, by positivity, fun v hv hv0 ↦ ?_⟩
  have hc : ContinuousOn (fun w ↦ -inChart n v a w) (Metric.closedBall z s) := fun w hw ↦
    ((hv.inChart_contDiffAt (hb (Metric.closedBall_subset_closedBall (by linarith)
      hw))).continuousAt.neg).continuousWithinAt
  have hi : IntegrableOn (fun w ↦ -inChart n v a w) (Metric.ball z s) :=
    (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  obtain ⟨y, hy, hy2⟩ := exists_le_setAverage hpos hfin (hi.mono_set hOs)
  refine ⟨y, hy, hy2.trans ?_⟩
  rw [setAverage_eq, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set hi (Eventually.of_forall fun w ↦ neg_nonneg.mpr (hv0 _))
    (Eventually.of_forall hOs)

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M)

private theorem exists_coord_factor : ∃ c : ℝ, 0 ≤ c ∧ ∀ g : En n → ℝ, Integrable g →
    Integrable (fun z : RealCoordinates n ↦ g (R.map z)) ∧
      ∫ z : RealCoordinates n, g (R.map z) = c * ∫ y, g y := by
  let e : RealCoordinates n ≃ₜ En n := R.map.toHomeomorph
  let ν : Measure (En n) := Measure.map R.map volume
  have : ν.IsAddHaarMeasure := R.map.isAddHaarMeasure_map volume
  obtain ⟨c, hc⟩ : ∃ c : NNReal, ν = c • (volume : Measure (En n)) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul ν volume⟩
  have he : MeasurableEmbedding R.map := e.measurableEmbedding
  refine ⟨c, c.2, fun g hg ↦ ⟨?_, ?_⟩⟩
  · have h1 : Integrable g ν := by rw [hc]; exact hg.smul_measure_nnreal
    exact (he.integrable_map_iff).mp h1
  · have h1 : ∫ y, g y ∂ν = ∫ z : RealCoordinates n, g (R.map z) := he.integral_map g
    rw [← h1, hc, integral_smul_nnreal_measure]
    rfl

variable [ConnectedSpace M] [WedgeTheory n M] [IntegrationTheory n M R A]

omit [WedgeTheory n M] in
private theorem exists_mean_bound (χ : Forms n M 2) {p : ℕ} (h : p = n * 2) (μ : Forms n M p)
    (hμ : ∀ x, 0 < topDensity h μ x) :
      ∃ C, 0 ≤ C ∧ ∀ v (_ : IsAdmissible χ v) (hs : Smooth n fun x ↦ -v x),
      (∀ x, v x ≤ 0) → (∃ x, v x = 0) → topIntegral R A h (mulForm (fun x ↦ -v x) hs μ) ≤ C := by
  classical
  subst h
  let c : Fin A.count → M := A.centre
  let K : Fin A.count → Set (En n) :=
    fun i ↦ realChart n (c i) '' closure (Function.support (A.weight i))
  have hKs : ∀ i, closure (Function.support (A.weight i)) ⊆ (realChart n (c i)).source := A.support
  have hKc : ∀ i, IsCompact (K i) := fun i ↦
    (A.compact i).image_of_continuousOn ((continuousOn_extChartAt (c i)).mono (hKs i))
  have hKt : ∀ i, K i ⊆ (realChart n (c i)).target := fun i ↦ by
    rintro y ⟨x, hx, rfl⟩; exact (realChart n (c i)).map_source (hKs i hx)
  have hrad : ∀ (i : Fin A.count) (z : En n), ∃ s : ℝ, 0 < s ∧
      (z ∈ K i → Metric.closedBall z (8 * s) ⊆ (realChart n (c i)).target) := fun i z ↦ by
    by_cases hz : z ∈ K i
    · obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
        (extChartAt_target_mem_nhds' (hKt i hz))
      exact ⟨ε / 8, by positivity, fun _ ↦ by rwa [mul_div_cancel₀ _ (by norm_num)]⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hz⟩
  choose s hs hsb using hrad
  have hcov := fun i ↦ (hKc i).elim_nhds_subcover (fun z ↦ Metric.ball z (s i z))
    fun z _ ↦ Metric.ball_mem_nhds z (hs i z)
  choose F hF1 hF2 using hcov
  let N : Fin A.count → En n → Set M := fun i z ↦
    (realChart n (c i)).source ∩ realChart n (c i) ⁻¹' Metric.ball z (s i z)
  have hNo : ∀ i z, IsOpen (N i z) := fun i z ↦
    (continuousOn_extChartAt (c i)).isOpen_inter_preimage (isOpen_extChartAt_source (c i))
      Metric.isOpen_ball
  have hNc : ∀ x, ∃ i, ∃ z ∈ F i, x ∈ N i z := fun x ↦ by
    have h1 : ∃ i, A.weight i x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := A.sum_one x
      simp [hcon] at this
    obtain ⟨i, hi⟩ := h1
    have h2 : x ∈ closure (Function.support (A.weight i)) := subset_closure hi
    have h3 := hF2 i ⟨x, h2, rfl⟩
    simp only [mem_iUnion, exists_prop] at h3
    obtain ⟨z, hz, hxz⟩ := h3
    exact ⟨i, z, hz, hKs i h2, hxz⟩
  let II : Fin A.count → En n → (M → ℝ) → ℝ := fun i z v ↦
    ∫ w in Metric.ball z (s i z), -inChart n v (c i) w
  have hL1 := fun (i : Fin A.count) (z : En n) (hz : z ∈ F i) ↦
    exists_L1 χ (a := c i) (z := z) (hs i z) (hsb i z (hF1 i z hz))
  have hchain : ∀ (i₀ : Fin A.count) (z₀ : En n), z₀ ∈ F i₀ → ∀ i, ∀ z ∈ F i, ∃ C, 0 ≤ C ∧
      ∀ v, IsAdmissible χ v → (∀ x, v x ≤ 0) → (∃ x ∈ N i₀ z₀, v x = 0) → II i z v ≤ C := by
    intro i₀ z₀ hz₀
    let P : Fin A.count → En n → Prop := fun i z ↦ ∃ C, 0 ≤ C ∧
      ∀ v, IsAdmissible χ v → (∀ x, v x ≤ 0) → (∃ x ∈ N i₀ z₀, v x = 0) → II i z v ≤ C
    have hP0 : P i₀ z₀ := by
      obtain ⟨C, hC, hCb⟩ := hL1 i₀ z₀ hz₀
      refine ⟨C, hC, fun v hv hv0 ⟨x, hx, hx0⟩ ↦ ?_⟩
      have := hCb v hv hv0 _ hx.2
      simp only [inChart] at this
      rw [(realChart n (c i₀)).left_inv hx.1, hx0, neg_zero, add_zero, mul_one] at this
      exact this
    by_contra hcon
    push Not at hcon
    obtain ⟨i₁, z₁, hz₁, hP1⟩ := hcon
    have hP1' : ¬ P i₁ z₁ := by
      rintro ⟨C, hC, hCb⟩
      obtain ⟨v, hv, hv0, hx, hlt⟩ := hP1 C hC
      exact absurd (hCb v hv hv0 hx) (not_le.mpr hlt)
    let U : Set M := ⋃ j ∈ {j : Fin A.count × En n | j.2 ∈ F j.1 ∧ P j.1 j.2}, N j.1 j.2
    let V : Set M := ⋃ j ∈ {j : Fin A.count × En n | j.2 ∈ F j.1 ∧ ¬ P j.1 j.2}, N j.1 j.2
    have hNn : ∀ i, ∀ z ∈ F i, (N i z).Nonempty := fun i z hz ↦ by
      obtain ⟨x, hx, hxz⟩ := hF1 i z hz
      exact ⟨x, hKs i hx, by rw [mem_preimage, hxz]; exact Metric.mem_ball_self (hs i z)⟩
    have hUo : IsOpen U := isOpen_biUnion fun j _ ↦ hNo _ _
    have hVo : IsOpen V := isOpen_biUnion fun j _ ↦ hNo _ _
    have hUV : univ ⊆ U ∪ V := fun x _ ↦ by
      obtain ⟨i, z, hz, hx⟩ := hNc x
      by_cases hPi : P i z
      · exact Or.inl (mem_biUnion (show (i, z) ∈ _ from ⟨hz, hPi⟩) hx)
      · exact Or.inr (mem_biUnion (show (i, z) ∈ _ from ⟨hz, hPi⟩) hx)
    have hUn : (univ ∩ U).Nonempty := by
      obtain ⟨x, hx⟩ := hNn i₀ z₀ hz₀
      exact ⟨x, mem_univ x, mem_biUnion (show (i₀, z₀) ∈ _ from ⟨hz₀, hP0⟩) hx⟩
    have hVn : (univ ∩ V).Nonempty := by
      obtain ⟨x, hx⟩ := hNn i₁ z₁ hz₁
      exact ⟨x, mem_univ x, mem_biUnion (show (i₁, z₁) ∈ _ from ⟨hz₁, hP1'⟩) hx⟩
    obtain ⟨x, -, hxU, hxV⟩ := isPreconnected_univ U V hUo hVo hUV hUn hVn
    simp only [U, V, mem_iUnion, exists_prop, mem_ofPred_eq] at hxU hxV
    obtain ⟨⟨i, z⟩, ⟨hz, C1, hC1, hC1b⟩, hxi⟩ := hxU
    obtain ⟨⟨k, w⟩, ⟨hw, hnP⟩, hxk⟩ := hxV
    simp only at hz hC1b hxi hw hnP hxk
    refine hnP ?_
    let O : Set (En n) := Metric.ball z (s i z) ∩ ((realChart n (c i)).target ∩
      (realChart n (c i)).symm ⁻¹' N k w)
    have hOo : IsOpen O := Metric.isOpen_ball.inter
      ((continuousOn_extChartAt_symm (c i)).isOpen_inter_preimage
        (isOpen_extChartAt_target (c i)) (hNo k w))
    have hOn : O.Nonempty := ⟨realChart n (c i) x, hxi.2, (realChart n (c i)).map_source hxi.1, by
      rw [mem_preimage, (realChart n (c i)).left_inv hxi.1]; exact hxk⟩
    obtain ⟨C2, hC2, hC2b⟩ := exists_L2 (hsb i z (hF1 i z hz)) (hs i z) hOo hOn inter_subset_left
    obtain ⟨C3, hC3, hC3b⟩ := hL1 k w hw
    refine ⟨C3 * (1 + C2 * C1), by positivity, fun v hv hv0 hvx ↦ ?_⟩
    obtain ⟨y, hyO, hy⟩ := hC2b v hv.1 hv0
    have h1 := hC1b v hv hv0 hvx
    have h2 := hC3b v hv hv0 _ hyO.2.2.2
    have h3 : inChart n v (c k) (realChart n (c k) ((realChart n (c i)).symm y)) =
      inChart n v (c i) y := by
      simp only [inChart]; rw [(realChart n (c k)).left_inv hyO.2.2.1]
    rw [h3] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC3)
    have h4 := mul_le_mul_of_nonneg_left h1 hC2
    have h5 : C2 * (∫ w in Metric.ball z (s i z), -inChart n v (c i) w) ≤ C2 * C1 := h4
    linarith
  have hB : ∀ i, ∃ B, 0 ≤ B ∧ ∀ y ∈ K i, chartTopDensity rfl μ (c i) y ≤ B := fun i ↦ by
    have hc1 : ContinuousOn (fun y ↦ chartTopDensity rfl μ (c i) y) (K i) := fun y hy ↦
      ((ContinuousAlternatingMap.apply ℝ (En n) ℝ (topFrame rfl)).continuous.continuousAt.comp
        (chartForm_contDiffAt μ (hKt i hy)).continuousAt).continuousWithinAt
    obtain ⟨B, hB⟩ := (hKc i).exists_bound_of_continuousOn hc1
    exact ⟨max B 0, le_max_right _ _, fun y hy ↦
      ((le_abs_self _).trans (hB y hy)).trans (le_max_left _ _)⟩
  choose B hB0 hBb using hB
  obtain ⟨cR, hcR, hcRb⟩ := exists_coord_factor R
  -- a uniform constant for the finitely many balls and starting balls
  have huni : ∃ C, 0 ≤ C ∧ ∀ v, IsAdmissible χ v → (∀ x, v x ≤ 0) → (∃ x, v x = 0) →
      ∀ i, ∀ z ∈ F i, II i z v ≤ C := by
    choose! D hD0 hDb using hchain
    refine ⟨∑ i₀, ∑ z₀ ∈ F i₀, ∑ i, ∑ z ∈ F i, D i₀ z₀ i z, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i₀ _ ↦ Finset.sum_nonneg fun z₀ hz₀ ↦
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun z hz ↦ hD0 i₀ z₀ hz₀ i z hz
    · intro v hv hv0 ⟨x, hx0⟩ i z hz
      obtain ⟨i₀, z₀, hz₀, hx⟩ := hNc x
      refine (hDb i₀ z₀ hz₀ i z hz v hv hv0 ⟨x, hx, hx0⟩).trans ?_
      have k1 : ∀ i₀, ∀ z₀ ∈ F i₀, 0 ≤ ∑ i, ∑ z ∈ F i, D i₀ z₀ i z := fun i₀ z₀ hz₀ ↦
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun z hz ↦ hD0 i₀ z₀ hz₀ i z hz
      calc D i₀ z₀ i z ≤ ∑ z ∈ F i, D i₀ z₀ i z :=
            Finset.single_le_sum (f := fun z ↦ D i₀ z₀ i z)
              (fun z hz ↦ hD0 i₀ z₀ hz₀ i z hz) hz
        _ ≤ ∑ i, ∑ z ∈ F i, D i₀ z₀ i z :=
            Finset.single_le_sum (f := fun i ↦ ∑ z ∈ F i, D i₀ z₀ i z)
              (fun i _ ↦ Finset.sum_nonneg fun z hz ↦ hD0 i₀ z₀ hz₀ i z hz) (Finset.mem_univ i)
        _ ≤ ∑ z₀ ∈ F i₀, ∑ i, ∑ z ∈ F i, D i₀ z₀ i z :=
            Finset.single_le_sum (f := fun z₀ ↦ ∑ i, ∑ z ∈ F i, D i₀ z₀ i z)
              (fun z₀ hz₀ ↦ k1 i₀ z₀ hz₀) hz₀
        _ ≤ _ := Finset.single_le_sum (f := fun i₀ ↦ ∑ z₀ ∈ F i₀, ∑ i, ∑ z ∈ F i, D i₀ z₀ i z)
              (fun i₀ _ ↦ Finset.sum_nonneg fun z₀ hz₀ ↦ k1 i₀ z₀ hz₀) (Finset.mem_univ i₀)
  obtain ⟨C, hC, hCb⟩ := huni
  refine ⟨∑ i, cR * ∑ _z ∈ F i, B i * C, Finset.sum_nonneg fun i _ ↦ mul_nonneg hcR
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hB0 i) hC), fun v hv hsm hv0 hvx ↦ ?_⟩
  change ∑ i, ∫ z : RealCoordinates n, chartDensity n M R A (mulForm (fun x ↦ -v x) hsm μ) i z ≤ _
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let g : En n → ℝ := fun y ↦ ∑ z ∈ F i, (Metric.ball z (s i z)).indicator
    (fun w ↦ B i * -inChart n v (c i) w) y
  have hint : ∀ z ∈ F i, IntegrableOn (fun w ↦ B i * -inChart n v (c i) w)
      (Metric.ball z (s i z)) := fun z hz ↦ by
    have hc : ContinuousOn (fun w ↦ B i * -inChart n v (c i) w) (Metric.closedBall z (s i z)) :=
      fun w hw ↦ (continuousAt_const.mul (hv.1.inChart_contDiffAt (hsb i z (hF1 i z hz)
        (Metric.closedBall_subset_closedBall (by linarith [hs i z]) hw))).continuousAt.neg)
        |>.continuousWithinAt
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hgi : ∀ z ∈ F i, Integrable ((Metric.ball z (s i z)).indicator
      fun w ↦ B i * -inChart n v (c i) w) := fun z hz ↦
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hint z hz)
  have hg : Integrable g := integrable_finsetSum _ hgi
  have hg0 : ∀ y, ∀ z ∈ F i, 0 ≤ (Metric.ball z (s i z)).indicator
      (fun w ↦ B i * -inChart n v (c i) w) y := fun y z _ ↦
    indicator_nonneg (fun w _ ↦ mul_nonneg (hB0 i) (neg_nonneg.mpr (hv0 _))) y
  obtain ⟨hgR, hgR2⟩ := hcRb g hg
  have hle : ∫ z : RealCoordinates n, chartDensity n M R A (mulForm (fun x ↦ -v x) hsm μ) i z ≤
      ∫ z : RealCoordinates n, g (R.map z) := by
    refine integral_mono (IntegrationTheory.integrable _ i) hgR fun z ↦ ?_
    simp only [chartDensity]
    set y := R.map z with hy
    by_cases hyK : y ∈ K i
    · have hyt := hKt i hyK
      have h1 : chartForm ℝ (En n) M (mulForm (fun x ↦ -v x) hsm μ).val (c i) y
        (standardRealFrame n) =
          -inChart n v (c i) y * chartTopDensity rfl μ (c i) y := by
        rw [chart_mulForm hsm μ hyt]; rfl
      have h2 := hF2 i hyK
      simp only [mem_iUnion, exists_prop] at h2
      obtain ⟨z', hz', hyz⟩ := h2
      have h3 : B i * -inChart n v (c i) y ≤ g y := by
        have := Finset.single_le_sum (f := fun z ↦ (Metric.ball z (s i z)).indicator
          (fun w ↦ B i * -inChart n v (c i) w) y) (hg0 y) hz'
        simp only [indicator_of_mem hyz] at this
        exact this
      have hw0 := A.nonnegative i ((realChart n (c i)).symm y)
      have hw1 : A.weight i ((realChart n (c i)).symm y) ≤ 1 := by
        rw [← A.sum_one ((realChart n (c i)).symm y)]
        exact Finset.single_le_sum (f := fun j ↦ A.weight j ((realChart n (c i)).symm y))
          (fun j _ ↦ A.nonnegative j _) (Finset.mem_univ i)
      have hv1 : 0 ≤ -inChart n v (c i) y := neg_nonneg.mpr (hv0 _)
      have hd0 : 0 < chartTopDensity rfl μ (c i) y := chartTopDensity_pos R rfl μ hμ hyt
      calc _ = A.weight i ((realChart n (c i)).symm y) *
        (-inChart n v (c i) y * chartTopDensity rfl μ (c i) y) := by
            rw [← h1]
        _ ≤ 1 * (-inChart n v (c i) y * chartTopDensity rfl μ (c i) y) :=
            mul_le_mul_of_nonneg_right hw1 (mul_nonneg hv1 hd0.le)
        _ = -inChart n v (c i) y * chartTopDensity rfl μ (c i) y := one_mul _
        _ ≤ -inChart n v (c i) y * B i := mul_le_mul_of_nonneg_left (hBb i y hyK) hv1
        _ ≤ g y := by rw [mul_comm]; exact h3
    · have h0 : A.weight i ((realChart n (c i)).symm y) *
          chartForm ℝ (En n) M (mulForm (fun x ↦ -v x) hsm μ).val (c i) y (standardRealFrame n) =
            0 := by
        by_cases hyt : y ∈ (realChart n (c i)).target
        · have : A.weight i ((realChart n (c i)).symm y) = 0 := by
            by_contra hne
            exact hyK ⟨(realChart n (c i)).symm y, subset_closure hne,
              (realChart n (c i)).right_inv hyt⟩
          rw [this, zero_mul]
        · have hyt' : y ∉ chartDomain ℝ (En n) M ⊤ (c i) := by rwa [realChart_domain]
          simp only [chartForm, dite_eq_right hyt']
          exact mul_zero _
      exact h0.le.trans (Finset.sum_nonneg (hg0 y))
  refine hle.trans ?_
  rw [hgR2]
  refine mul_le_mul_of_nonneg_left ?_ hcR
  rw [integral_finsetSum _ hgi]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hCb v hv hv0 hvx i z hz) (hB0 i)

omit [WedgeTheory n M] in
theorem exists_sup_bound (χ : Forms n M 2) {p : ℕ} (h : p = n * 2) (μ : Forms n M p)
    (hμ : ∀ x, 0 < topDensity h μ x) :
    ∃ C, 0 ≤ C ∧ ∀ v (hv : IsAdmissible χ v) (m : ℝ), (∀ x, v x ≤ m) → (∃ x, v x = m) →
      m * topIntegral R A h μ ≤ topIntegral R A h (mulForm v hv.1 μ) + C := by
  obtain ⟨C, hC, hCb⟩ := exists_mean_bound R A χ h μ hμ
  refine ⟨C, hC, fun v hv m hm ⟨x, hx⟩ ↦ ?_⟩
  have hvm : IsAdmissible χ fun x ↦ v x - m := by
    refine ⟨hv.1.sub_const m, fun y ↦ ?_⟩
    have h1 : ddcAt (n := n) (fun y ↦ v y - m) y = ddcAt (n := n) v y :=
      ddcEuclid_sub_const ((hv.1.inChart_contDiffAt (mem_extChartAt_target y)).of_le (by simp)) m
    rw [h1]; exact hv.2 y
  have hs : Smooth n fun x ↦ -(v x - m) := hvm.1.neg
  have h1 := hCb _ hvm hs (fun y ↦ by linarith [hm y]) ⟨x, by rw [hx]; ring⟩
  have h2 : topIntegral R A h (mulForm (fun x ↦ -(v x - m)) hs μ) =
      topIntegral R A h (m • μ + (-1 : ℝ) • mulForm v hv.1 μ) := by
    refine topIntegral_eq R A h h _ _ fun y ↦ ?_
    rw [formAt_mulForm, formAt_add, formAt_smul, formAt_smul, formAt_mulForm]; ring
  rw [h2, topIntegral_add, topIntegral_smul, topIntegral_smul] at h1
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
