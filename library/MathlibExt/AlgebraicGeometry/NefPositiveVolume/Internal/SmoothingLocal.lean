/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.ChartCover

/-!
# Mollifications of subsolutions in charts

Admissible functions are the smooth functions `v` with `χ + d dᶜ v ≥ 0`. On a compact manifold, as
the common mollification radius tends to zero, the mollifications of uniformly bounded admissible
functions become uniformly close on intersections of the cutoff supports of the finite cover
(`chartMollify_cross`). For `χ` positive of type (1,1) and `μ` of positive density the mollified
subsolution inequality holds on the closed chart ball of radius `2 * 𝒞.ρ a` for all sufficiently
small positive radii, with `χ` replaced by `(1 + κ) χ` and the log-density decreased by any fixed
`κ > 0` (`chartMollify_sub`).

The comparison of two charts follows Z. Błocki and S. Kołodziej, *On regularization of
plurisubharmonic functions on manifolds*, Proc. Amer. Math. Soc. 135 (2007), Lemma 4.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

theorem abs_two_apply_le (A : TwoForm n) (u w : En n) : |A ![u, w]| ≤ ‖A‖ * (‖u‖ * ‖w‖) := by
  have h := A.le_opNorm ![u, w]
  simpa [Fin.prod_univ_two] using h

theorem abs_two_apply_I_le (A : TwoForm n) (u : En n) : |A ![u, I • u]| ≤ ‖A‖ * ‖u‖ ^ 2 := by
  have h := abs_two_apply_le A u (I • u)
  rw [norm_I_smul] at h
  rwa [pow_two]

theorem Pos.lower {A : TwoForm n} (hA : Pos A) (u : En n) :
    ‖u‖ ^ 2 ≤ formTrace A (stdForm n) * A ![u, I • u] := by
  have h := (psd_formTrace_smul_sub hA stdForm_pos.psd).2 u
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, stdForm_quad,
    smul_eq_mul] at h
  linarith

theorem Psd.of_pull {L : En n →L[ℂ] En n} (hL : (linMat L).det ≠ 0) {A : TwoForm n} (hA1 : OneOne A)
    (hA : Psd (Internal.pull L A)) : Psd A := by
  refine ⟨hA1, fun v ↦ ?_⟩
  have hu : IsUnit (linMat L).det := isUnit_iff_ne_zero.mpr hL
  have h1 : L (linOfMat (linMat L)⁻¹ v) = v := by
    ext i
    rw [← linMat_mulVec, ← linMat_mulVec, linMat_linOfMat, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := hA.2 (linOfMat (linMat L)⁻¹ v)
  rwa [pull_apply, map_smul, h1] at h2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] in
private theorem pull_ddcV' {v : M → ℝ} {a : M} {z : En n} (hz : z ∈ (realChart n a).target)
    (hv : ContDiffAt ℝ ∞ (inChart n v ((realChart n a).symm z))
      (realChart n ((realChart n a).symm z) ((realChart n a).symm z))) :
    pull (chartTransition a z) (ddcAt (n := n) v ((realChart n a).symm z)) =
      ddcEuclid (inChart n v a) z := by
  have hb := mem_extChartAt_source (I := 𝓘(ℝ, En n)) ((realChart n a).symm z)
  have h2 := transition_contDiffAt (n := n) hz hb
  rw [ddcEuclid_congr (inChart_eventuallyEq_comp v hz hb), ddcEuclid_comp h2 hv]
  rfl

variable [ExteriorTheory ℝ (En n) M]

-- A smooth function `v` on the manifold is admissible for the two-form `χ` if `χ + d dᶜ v` is
-- nonnegative of type (1,1) at every point.
def IsAdmissible (χ : Forms n M 2) (v : M → ℝ) : Prop :=
  Smooth n v ∧ ∀ x, Psd (formAt χ.val x + ddcAt (n := n) v x)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem IsSubsolution.adm {χ : Forms n M 2} {p : ℕ} {h : p = n * 2} {μ : Forms n M p} {lam : ℝ}
    {v : M → ℝ} (hv : IsSubsolution χ h μ lam v) : IsAdmissible χ v := ⟨hv.1, fun x ↦ (hv.2 x).1⟩

omit [ExteriorTheory ℝ (En n) M] in
theorem IsAdmissible.levi {χ : Forms n M 2} {v : M → ℝ} (hv : IsAdmissible χ v) {a : M} {z : En n}
    (hz : z ∈ (realChart n a).target) (u : En n) :
    -(chartForm ℝ (En n) M χ.val a z ![u, I • u]) ≤
      secondDeriv (inChart n v a) z u + secondDeriv (inChart n v a) z (I • u) := by
  have h1 : chartForm ℝ (En n) M χ.val a z + ddcEuclid (inChart n v a) z =
      pull (chartTransition a z) (formAt χ.val ((realChart n a).symm z) + ddcAt (n := n) v
        ((realChart n a).symm z)) := by
    rw [pull_add, pull_ddcAt hv.1 hz, chartForm_eq _ hz]; rfl
  have h2 := ((hv.2 ((realChart n a).symm z)).pull (chartTransition a z)).2 u
  rw [← h1, ContinuousAlternatingMap.add_apply,
    ddcEuclid_quad ((hv.1.inChart_contDiffAt hz).of_le (by simp))] at h2
  linarith

omit [ExteriorTheory ℝ (En n) M] in
theorem mongeAmpereSet_transfer (R : RealCoordinateMap n) (χ : Forms n M 2)
    (hχ : ∀ x, OneOne (formAt χ.val x))
    {p : ℕ} (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x) {c s : ℝ} {g : M → ℝ}
    {a : M} {z : En n} (hz : z ∈ (realChart n a).target)
    (hg : ContDiffAt ℝ ∞ (inChart n g ((realChart n a).symm z))
      (realChart n ((realChart n a).symm z) ((realChart n a).symm z)))
    (hK : (c • chartForm ℝ (En n) M χ.val a z + ddcEuclid (inChart n g a) z,
      s + Real.log (chartTopDensity h μ a z)) ∈ mongeAmpereSet n) :
    (c • formAt χ.val ((realChart n a).symm z) + ddcAt (n := n) g ((realChart n a).symm z),
      s + Real.log (topDensity h μ ((realChart n a).symm z))) ∈ mongeAmpereSet n := by
  have hdet := chartTransition_det (n := n) hz
  have h1 : c • chartForm ℝ (En n) M χ.val a z + ddcEuclid (inChart n g a) z =
      pull (chartTransition a z) (c • formAt χ.val ((realChart n a).symm z) + ddcAt (n := n) g
        ((realChart n a).symm z)) := by
    rw [pull_add, pull_ddcV' hz hg, chartForm_eq _ hz]; rfl
  have h2 : s + Real.log (chartTopDensity h μ a z) =
      (s + Real.log (topDensity h μ ((realChart n a).symm z))) +
        Real.log (Complex.normSq (linMat (chartTransition a z)).det) := by
    rw [show chartTopDensity h μ a z = _ * topDensity h μ _ from chart_top R h μ hz,
      Real.log_mul (Complex.normSq_pos.mpr hdet).ne' (hμ _).ne']
    ring
  rw [h1, h2] at hK
  exact mongeAmpereSet_of_pull hdet (((hχ _).smul c).add (ddcEuclid_oneOne (hg.of_le (by simp)))) hK

variable (𝒞 : ChartCover n M)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
private theorem exists_chart_bound {q : ℕ} (α : Forms n M q) (a : M) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ Metric.closedBall (realChart n a a) (8 * 𝒞.ρ a),
      ‖chartForm ℝ (En n) M α.val a z‖ ≤ C := by
  have hc : ContinuousOn (chartForm ℝ (En n) M α.val a)
      (Metric.closedBall (realChart n a a) (8 * 𝒞.ρ a)) := fun z hz ↦
    (chartForm_contDiffAt α (𝒞.ball a (Metric.closedBall_subset_closedBall
      (by linarith [𝒞.ρ_pos a]) hz))).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun z hz ↦ (hC z hz).trans (le_max_left _ _)⟩

private theorem tendsto_err (K C : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun r : ℝ ↦ K / Real.log (R / r) + C * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ R / r) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hR
  have h2 : Tendsto (fun r : ℝ ↦ K / Real.log (R / r)) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_log_atTop.comp h1).const_div_atTop K
  have h3 : Tendsto (fun r : ℝ ↦ C * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun r : ℝ ↦ C * r ^ 2) 0 := by fun_prop
    have h4 := this.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  simpa using h2.add h3

omit [ExteriorTheory ℝ (En n) M] in
private theorem chartMollify_compare (χ : Forms n M 2) {C0 : ℝ} (hC0 : 0 ≤ C0) {A : ℝ} (hA : 1 ≤ A)
    (a : M)
    {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (hr : 0 < r) (v : M → ℝ), IsAdmissible χ v →
      (∀ x, |v x| ≤ C0) → ∀ z ∈ Metric.closedBall (realChart n a a) (2 * 𝒞.ρ a),
        (∀ y ∈ Metric.closedBall z r, inChart n v a y ≤ chartMollify 𝒞 r hr v a z + κ) ∧
        ∃ y ∈ Metric.closedBall z (r / A), chartMollify 𝒞 r hr v a z ≤ inChart n v a y + κ := by
  obtain ⟨C, hC, hCb⟩ := exists_chart_bound 𝒞 χ a
  have hρ := 𝒞.ρ_pos a
  have hR : 0 < 5 * 𝒞.ρ a := by positivity
  obtain ⟨K, hK, hKb⟩ := avg_compare (n := n) (Λ := kernelConst n) (C0 := C0) (C := C)
    (R := 5 * 𝒞.ρ a) (A := A) kernelConst_nonneg hC0 hC hR hA
  have h1 := (tendsto_err K C hR).eventually (eventually_le_nhds hκ)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 8 * r ≤ 5 * 𝒞.ρ a := by
    have : ∀ᶠ r in 𝓝 (0 : ℝ), 8 * r ≤ 5 * 𝒞.ρ a := by
      have hc : ContinuousAt (fun r : ℝ ↦ 8 * r) 0 := by fun_prop
      exact hc.eventually (eventually_le_nhds (by simpa using hR))
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2] with r hr1 hr2 hr v hv hvb z hz
  have hball : ∀ y ∈ Metric.closedBall z (5 * 𝒞.ρ a),
    y ∈ Metric.ball (realChart n a a) (8 * 𝒞.ρ a) :=
    fun y hy ↦ by
      rw [Metric.mem_closedBall] at hy hz
      rw [Metric.mem_ball]
      linarith [dist_triangle y z (realChart n a a)]
  have htar : ∀ y ∈ Metric.ball (realChart n a a) (8 * 𝒞.ρ a), y ∈ (realChart n a).target :=
    fun y hy ↦
    𝒞.ball a (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy))
  have hr5 : r ≤ 5 * 𝒞.ρ a := by linarith
  have hval : ∀ y ∈ Metric.closedBall z (5 * 𝒞.ρ a), cutInChart 𝒞 v a y = inChart n v a y :=
    fun y hy ↦
    (cutInChart_eq 𝒞 v (hball y hy)).self_of_nhds
  obtain ⟨k1, k2⟩ := hKb r z (cutInChart 𝒞 v a) (mollifier n r hr) hr hr2
    ((cutInChart_contDiff 𝒞 hv.1 a).of_le (by simp)) (fun y _ ↦ abs_cutInChart_le 𝒞 hvb a y)
    (fun y hy u ↦ by
      rw [secondDeriv_congr (cutInChart_eq 𝒞 v (hball y hy)),
        secondDeriv_congr (cutInChart_eq 𝒞 v (hball y hy))]
      have e1 := hv.levi (htar y (hball y hy)) u
      have e2 := (le_abs_self _).trans (abs_two_apply_I_le (chartForm ℝ (En n) M χ.val a y) u)
      have e3 := mul_le_mul_of_nonneg_right
        (hCb y (Metric.ball_subset_closedBall (hball y hy))) (sq_nonneg ‖u‖)
      linarith)
    (mollifier_contDiff hr).continuous (mollifier_nonneg hr) (fun y hy ↦ mollifier_zero hr hy)
      (mollifier_integral hr)
    (mollifier_le hr)
  constructor
  · intro y hy
    have := k1 y hy
    rw [hval y (Metric.closedBall_subset_closedBall hr5 hy)] at this
    change inChart n v a y ≤ (∫ q, mollifier n r hr q * cutInChart 𝒞 v a (z - q)) + κ
    linarith
  · obtain ⟨y, hy, hy2⟩ := k2
    have hrA : r / A ≤ 5 * 𝒞.ρ a := (div_le_self hr.le hA).trans hr5
    refine ⟨y, hy, ?_⟩
    rw [hval y (Metric.closedBall_subset_closedBall hrA hy)] at hy2
    change (∫ q, mollifier n r hr q * cutInChart 𝒞 v a (z - q)) ≤ inChart n v a y + κ
    linarith

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
private theorem exists_transition_lip [CompactSpace M] :
    ∃ A, 1 ≤ A ∧ ∀ a ∈ 𝒞.t, ∀ b ∈ 𝒞.t, ∀ x, x ∈ tsupport (𝒞.θ a) → x ∈ tsupport (𝒞.θ b) →
      ∀ r, 0 < r → r ≤ 1 / A → ∀ y, ‖y - realChart n a x‖ ≤ r / A →
        y ∈ (realChart n a).target ∧ (realChart n a).symm y ∈ (realChart n b).source ∧
        ‖realChart n b ((realChart n a).symm y) - realChart n b x‖ ≤ r := by
  have key : ∀ a b : M, ∃ A, ∀ x, x ∈ tsupport (𝒞.θ a) → x ∈ tsupport (𝒞.θ b) →
      ∀ r, 0 < r → r ≤ 1 / max A 1 → ∀ y, ‖y - realChart n a x‖ ≤ r / max A 1 →
        y ∈ (realChart n a).target ∧
        (realChart n a).symm y ∈ (realChart n b).source ∧
          ‖realChart n b ((realChart n a).symm y) - realChart n b x‖ ≤ r := by
    intro a b
    refine exists_const_of_locally (P := fun x A ↦ x ∈ tsupport (𝒞.θ a) → x ∈ tsupport (𝒞.θ b) →
      ∀ r, 0 < r → r ≤ 1 / max A 1 → ∀ y, ‖y - realChart n a x‖ ≤ r / max A 1 →
        y ∈ (realChart n a).target ∧
        (realChart n a).symm y ∈ (realChart n b).source ∧
          ‖realChart n b ((realChart n a).symm y) - realChart n b x‖ ≤ r) ?_ ?_
    · intro x A A' hAA' h h1 h2 r hr hr1 y hy
      have h3 : max A 1 ≤ max A' 1 := max_le_max_right 1 hAA'
      have h4 : (0 : ℝ) < max A 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      exact h h1 h2 r hr (hr1.trans (one_div_le_one_div_of_le h4 h3)) y
        (hy.trans (div_le_div_of_nonneg_left hr.le h4 h3))
    · intro x₀
      by_cases h1 : x₀ ∈ tsupport (𝒞.θ a)
      swap
      · refine ⟨0, ?_⟩
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1] with x hx h2
        exact absurd h2 hx
      by_cases h2 : x₀ ∈ tsupport (𝒞.θ b)
      swap
      · refine ⟨0, ?_⟩
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h2] with x hx _ h3
        exact absurd h3 hx
      have hsa := (𝒞.supp a x₀ h1).1
      have hsb := (𝒞.supp b x₀ h2).1
      set z₀ := realChart n a x₀ with hz₀
      have hz₀t : z₀ ∈ (realChart n a).target := (realChart n a).map_source hsa
      have hz₀s : (realChart n a).symm z₀ = x₀ := (realChart n a).left_inv hsa
      have hτ : ContDiffAt ℝ 1 (fun y ↦ realChart n b ((realChart n a).symm y)) z₀ :=
        (transition_contDiffAt_real (n := n) hz₀t (by rw [hz₀s]; exact hsb)).of_le (by simp)
      obtain ⟨K, T, hT, hK⟩ := hτ.exists_lipschitzOnWith
      have hc : ContinuousAt (realChart n a).symm z₀ := continuousAt_extChartAt_symm'' hz₀t
      have hN :
          T ∩ ((realChart n a).target ∩ (realChart n a).symm ⁻¹' (realChart n b).source) ∈ 𝓝 z₀ :=
        inter_mem hT (inter_mem (extChartAt_target_mem_nhds' hz₀t)
          (hc.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds (by rw [hz₀s]; exact hsb))))
      obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp hN
      refine ⟨max K (2 / s), ?_⟩
      have hcont : ContinuousAt (realChart n a) x₀ := continuousAt_extChartAt' hsa
      filter_upwards [hcont.eventually (Metric.ball_mem_nhds z₀ (half_pos hs)),
        (isOpen_extChartAt_source a).mem_nhds hsa] with x hx hxs _ _ r hr hr1 y hy
      set A := max (max (K : ℝ) (2 / s)) 1 with hA
      have hA1 : 1 ≤ A := le_max_right _ _
      have hAK : (K : ℝ) ≤ A := (le_max_left _ _).trans (le_max_left _ _)
      have hAs : 2 / s ≤ A := (le_max_right _ _).trans (le_max_left _ _)
      have hA0 : 0 < A := by linarith
      have h5 : r / A ≤ s / 2 := by
        rw [div_le_iff₀ hA0]
        have h6 : r ≤ 1 := hr1.trans (by rw [div_le_one hA0]; exact hA1)
        have h7 : 1 ≤ s / 2 * A := by
          have := mul_le_mul_of_nonneg_left hAs (half_pos hs).le
          have e : s / 2 * (2 / s) = 1 := by field_simp
          linarith
        linarith
      have hxb : realChart n a x ∈ Metric.ball z₀ (s / 2) := hx
      have hyb : y ∈ Metric.ball z₀ s := by
        rw [Metric.mem_ball] at hxb ⊢
        have h9 := dist_triangle y (realChart n a x) z₀
        rw [dist_eq_norm y (realChart n a x)] at h9
        linarith
      have hxb' : realChart n a x ∈ Metric.ball z₀ s := Metric.ball_subset_ball (by linarith) hxb
      have m1 := hsN hyb
      have m2 := hsN hxb'
      refine ⟨m1.2.1, m1.2.2, ?_⟩
      have h8 := hK.dist_le_mul y m1.1 (realChart n a x) m2.1
      rw [dist_eq_norm, dist_eq_norm, (realChart n a).left_inv hxs] at h8
      calc _ ≤ (K : ℝ) * ‖y - realChart n a x‖ := h8
        _ ≤ A * (r / A) := by gcongr
        _ = r := by field_simp
  choose A hA using key
  set S : ℝ := 1 + ∑ a ∈ 𝒞.t, ∑ b ∈ 𝒞.t, max (A a b) 1 with hS
  have hpos : ∀ a b, (0 : ℝ) ≤ max (A a b) 1 := fun a b ↦ zero_le_one.trans (le_max_right _ _)
  have hS1 : 1 ≤ S := by
    have : 0 ≤ ∑ a ∈ 𝒞.t, ∑ b ∈ 𝒞.t, max (A a b) 1 :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hpos a b
    linarith
  refine ⟨S, hS1, fun a ha b hb x h1 h2 r hr hr1 y hy ↦ ?_⟩
  have h3 : max (A a b) 1 ≤ S := by
    have e1 : max (A a b) 1 ≤ ∑ b ∈ 𝒞.t, max (A a b) 1 :=
      Finset.single_le_sum (f := fun b ↦ max (A a b) 1) (fun b _ ↦ hpos a b) hb
    have e2 : ∑ b ∈ 𝒞.t, max (A a b) 1 ≤ ∑ a ∈ 𝒞.t, ∑ b ∈ 𝒞.t, max (A a b) 1 :=
      Finset.single_le_sum (f := fun a ↦ ∑ b ∈ 𝒞.t, max (A a b) 1)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hpos a b) ha
    linarith
  have h4 : (0 : ℝ) < max (A a b) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  exact hA a b x h1 h2 r hr (hr1.trans (one_div_le_one_div_of_le h4 h3)) y
    (hy.trans (div_le_div_of_nonneg_left hr.le h4 h3))

omit [ExteriorTheory ℝ (En n) M] in
theorem chartMollify_cross [CompactSpace M] (χ : Forms n M 2) {C0 : ℝ} (hC0 : 0 ≤ C0) {κ : ℝ}
    (hκ : 0 < κ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (hr : 0 < r) (v : M → ℝ), IsAdmissible χ v →
      (∀ x, |v x| ≤ C0) → ∀ a ∈ 𝒞.t, ∀ x ∈ tsupport (𝒞.θ a),
      v x ≤ chartMollify 𝒞 r hr v a (realChart n a x) + κ ∧ ∀ b ∈ 𝒞.t, x ∈ tsupport (𝒞.θ b) →
      chartMollify 𝒞 r hr v a (realChart n a x) ≤
        chartMollify 𝒞 r hr v b (realChart n b x) + κ := by
  obtain ⟨A, hA, hAt⟩ := exists_transition_lip 𝒞
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ 𝒞.t, ∀ (hr : 0 < r) (v : M → ℝ), IsAdmissible χ v →
      (∀ x, |v x| ≤ C0) → ∀ z ∈ Metric.closedBall (realChart n a a) (2 * 𝒞.ρ a),
        (∀ y ∈ Metric.closedBall z r, inChart n v a y ≤ chartMollify 𝒞 r hr v a z + κ / 2) ∧
        ∃ y ∈ Metric.closedBall z (r / A), chartMollify 𝒞 r hr v a z ≤ inChart n v a y + κ / 2 :=
    (Filter.eventually_all_finset 𝒞.t).mpr fun a _ ↦
      chartMollify_compare 𝒞 χ hC0 hA a (half_pos hκ)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 / A :=
    (eventually_le_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, h2] with r hr1 hr2 hr v hv hvb a ha x hx
  have hxa := 𝒞.supp a x hx
  constructor
  · have := (hr1 a ha hr v hv hvb _ hxa.2).1 _ (Metric.mem_closedBall_self hr.le)
    simp only [inChart] at this
    rw [(realChart n a).left_inv hxa.1] at this
    linarith
  · intro b hb hxb'
    have hxb := 𝒞.supp b x hxb'
    obtain ⟨y, hy, hy2⟩ := (hr1 a ha hr v hv hvb _ hxa.2).2
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    obtain ⟨e1, e2, e3⟩ := hAt a ha b hb x hx hxb' r hr hr2 y hy
    have h3 := (hr1 b hb hr v hv hvb _ hxb.2).1 (realChart n b ((realChart n a).symm y))
      (by rwa [Metric.mem_closedBall, dist_eq_norm])
    simp only [inChart] at h3 hy2
    rw [(realChart n b).left_inv e2] at h3
    linarith

theorem continuous_ddcEuclid {U : En n → ℝ} (hU : ContDiff ℝ 2 U) : Continuous (ddcEuclid U) := by
  have h1 : ddcEuclid U = fun z ↦ ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ
    (En n) ℝ
      ((dcHessian n).comp (fderiv ℝ (fderiv ℝ U) z)) := by
    funext z; exact ddcEuclid_eq hU.contDiffAt
  rw [h1]
  have h2 : Continuous (fderiv ℝ (fderiv ℝ U)) :=
    (hU.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact (ContinuousLinearMap.continuous _).comp (continuous_const.clm_comp h2)

theorem mollifier_tsupport {r : ℝ} (hr : 0 < r) :
    tsupport (mollifier n r hr) ⊆ Metric.closedBall 0 r := by
  refine closure_minimal (fun q hq ↦ ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hq (mollifier_zero hr (not_le.mp h))

theorem integrable_kernel_smul {p : En n → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : En n → G}
    (hg : ContinuousOn g (tsupport p)) : Integrable fun q ↦ p q • g q := by
  have h1 : IntegrableOn (fun q ↦ p q • g q) (tsupport p) :=
    (hp.continuousOn.smul hg).integrableOn_compact hpc.isCompact
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp h1
  intro q hq
  refine subset_tsupport _ fun h0 ↦ hq ?_
  simp only; rw [h0, zero_smul]

private theorem exists_lower_compact {K : Set (En n)} (hK : IsCompact K) {X : En n → TwoForm n}
    (hX : ContinuousOn X K) (hpos : ∀ z ∈ K, Pos (X z)) :
    ∃ m, 0 < m ∧ ∀ z ∈ K, ∀ u, m * ‖u‖ ^ 2 ≤ X z ![u, I • u] := by
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : En n) 1) := hK.prod (isCompact_sphere _ _)
  have hc : ContinuousOn (fun y : En n × En n ↦ X y.1 ![y.2, I • y.2])
      (K ×ˢ Metric.sphere (0 : En n) 1) := by
    have h1 : ContinuousOn (fun y : En n × En n ↦ X y.1) (K ×ˢ Metric.sphere (0 : En n) 1) :=
      hX.comp continuousOn_fst fun y hy ↦ hy.1
    have h2 : Continuous fun y : En n × En n ↦ (![y.2, I • y.2] : Fin 2 → En n) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_snd
      · exact continuous_snd.const_smul I
    have h3 : Continuous fun y : TwoForm n × (Fin 2 → En n) ↦ y.1 y.2 := continuous_eval
    exact h3.comp_continuousOn (h1.prodMk h2.continuousOn)
  have hscale : ∀ (z u : En n) (c : ℝ), X z ![c • u, I • (c • u)] = c ^ 2 * X z ![u, I • u] := by
    intro z u c
    rw [smul_comm I c u, ContinuousAlternatingMap.vecCons_smul, two_smul_right, smul_eq_mul]; ring
  have hu0 : ∀ u : En n, u ≠ 0 → ‖u‖⁻¹ • u ∈ Metric.sphere (0 : En n) 1 := fun u hu ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  by_cases hne : (K ×ˢ Metric.sphere (0 : En n) 1).Nonempty
  · obtain ⟨y, hy, hmin⟩ := hS.exists_isMinOn hne hc
    have hy2 : y.2 ≠ 0 := by
      intro h0
      have := hy.2
      rw [h0] at this; simp at this
    refine ⟨X y.1 ![y.2, I • y.2], (hpos _ hy.1).2 _ hy2, fun z hz u ↦ ?_⟩
    by_cases hu : u = 0
    · subst hu; simp [(X z).map_coord_zero (m := ![0, 0]) 0 rfl]
    · have h1 := hmin (show (z, ‖u‖⁻¹ • u) ∈ K ×ˢ Metric.sphere (0 : En n) 1 from ⟨hz, hu0 u hu⟩)
      simp only [mem_ofPred_eq] at h1
      rw [hscale] at h1
      have h2 : 0 < ‖u‖ := norm_pos_iff.mpr hu
      calc _ ≤ (‖u‖⁻¹ ^ 2 * X z ![u, I • u]) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = X z ![u, I • u] := by field_simp
  · refine ⟨1, one_pos, fun z hz u ↦ ?_⟩
    by_cases hu : u = 0
    · subst hu; simp [(X z).map_coord_zero (m := ![0, 0]) 0 rfl]
    · exact absurd ⟨(z, ‖u‖⁻¹ • u), hz, hu0 u hu⟩ hne

omit [ExteriorTheory ℝ (En n) M] in
theorem chartMollify_sub (R : RealCoordinateMap n) (χ : Forms n M 2)
    (hχ : ∀ x, Pos (formAt χ.val x)) {p : ℕ}
    (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x) {lam : ℝ} (a : M) {κ : ℝ}
    (hκ : 0 < κ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (hr : 0 < r) (v : M → ℝ), IsSubsolution χ h μ lam v →
      ∀ z ∈ Metric.closedBall (realChart n a a) (2 * 𝒞.ρ a),
        ((1 + κ) • chartForm ℝ (En n) M χ.val a z + ddcEuclid (chartMollify 𝒞 r hr v a) z,
          lam * chartMollify 𝒞 r hr v a z + Real.log (chartTopDensity h μ a z) - κ)
            ∈ mongeAmpereSet n := by
  have hρ := 𝒞.ρ_pos a
  set K := Metric.closedBall (realChart n a a) (3 * 𝒞.ρ a) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKt : K ⊆ (realChart n a).target := (Metric.closedBall_subset_closedBall (by linarith)).trans
    (𝒞.ball a)
  have hX : ContinuousOn (chartForm ℝ (En n) M χ.val a) K := fun z hz ↦
    (chartForm_contDiffAt χ (hKt hz)).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun z ↦ chartTopDensity h μ a z) K := fun z hz ↦
    ((ContinuousAlternatingMap.apply ℝ (En n) ℝ (topFrame h)).continuous.continuousAt.comp
      (chartForm_contDiffAt μ (hKt hz)).continuousAt).continuousWithinAt
  have hL : ContinuousOn (fun z ↦ Real.log (chartTopDensity h μ a z)) K :=
    hD.log fun z hz ↦ (chartTopDensity_pos R h μ hμ (hKt hz)).ne'
  obtain ⟨m, hm, hmK⟩ := exists_lower_compact hKc hX fun z hz ↦ chart_pos χ hχ (hKt hz)
  obtain ⟨r1, hr1, hu1⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hX) (κ * m) (by positivity)
  obtain ⟨r2, hr2, hu2⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hL) κ hκ
  have e1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r1 := (eventually_lt_nhds hr1).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r2 := (eventually_lt_nhds hr2).filter_mono nhdsWithin_le_nhds
  have e3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 𝒞.ρ a :=
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds
  filter_upwards [e1, e2, e3] with r hr1 hr2 hr3 hr v hv z hz
  set P := mollifier n r hr with hP
  have hPc : Continuous P := (mollifier_contDiff hr).continuous
  have hPs : HasCompactSupport P := mollifier_compact hr
  have hP1 : ∫ q, P q = 1 := mollifier_integral hr
  set U := cutInChart 𝒞 v a with hU
  have cU : ContDiff ℝ ∞ U := cutInChart_contDiff 𝒞 hv.1 a
  have cU2 : ContDiff ℝ 2 U := cU.of_le (by simp)
  have hzK : z ∈ K := Metric.closedBall_subset_closedBall (by linarith) hz
  have hq : ∀ q, q ∈ tsupport P → ‖q‖ ≤ r := fun q hq ↦ by
    simpa using mollifier_tsupport hr hq
  have hqK : ∀ q, q ∈ tsupport P → z - q ∈ K := fun q hq1 ↦ by
    have h1 := hq q hq1
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖z - q - realChart n a a‖ = ‖(z - realChart n a a) - q‖ := by congr 1; abel
      _ ≤ ‖z - realChart n a a‖ + ‖q‖ := norm_sub_le _ _
      _ ≤ 3 * 𝒞.ρ a := by linarith
  have hqd : ∀ q, q ∈ tsupport P → dist (z - q) z ≤ r := fun q hq1 ↦ by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hq q hq1
  have hqB : ∀ y ∈ K, y ∈ Metric.ball (realChart n a a) (8 * 𝒞.ρ a) := fun y hy ↦
    Metric.closedBall_subset_ball (by linarith) hy
  have cont1 : ContinuousOn (fun q ↦ z - q) (tsupport P) := by fun_prop
  have hA : ContinuousOn (fun q ↦ chartForm ℝ (En n) M χ.val a (z - q) + ddcEuclid U (z - q))
      (tsupport P) := (hX.comp cont1 fun q hq1 ↦ hqK q hq1).add
        ((continuous_ddcEuclid cU2).comp_continuousOn cont1)
  have hUz : Continuous fun q ↦ U (z - q) := cU.continuous.comp (by fun_prop)
  have hs : ContinuousOn (fun q ↦ lam * U (z - q) + Real.log (chartTopDensity h μ a (z - q)))
      (tsupport P) := (continuousOn_const.mul hUz.continuousOn).add
        (hL.comp cont1 fun q hq1 ↦ hqK q hq1)
  have key := mongeAmpereSet_average hPc hPs (mollifier_nonneg hr) hP1 hA hs fun q hq0 ↦ by
    have hq1 := hqK q (subset_tsupport _ hq0)
    have h1 := (isSubsolutionAt_iff_isSubsolutionInChart R χ (fun x ↦ (hχ x).1) h μ hμ lam hv.1
      (hKt hq1)).mp (hv.2 _)
    have h2 := cutInChart_eq 𝒞 v (hqB _ hq1)
    rw [IsSubsolutionInChart, ← ddcEuclid_congr h2, ← h2.self_of_nhds] at h1
    exact h1
  refine mongeAmpereSet_mono
    (s := ∫ q, P q * (lam * U (z - q) + Real.log (chartTopDensity h μ a (z - q)))) ?_ ?_
  · have hpsd : Psd ((1 + κ) • chartForm ℝ (En n) M χ.val a z +
        ddcEuclid (chartMollify 𝒞 r hr v a) z -
        ∫ q, P q • (chartForm ℝ (En n) M χ.val a (z - q) + ddcEuclid U (z - q))) := by
      have cm : ContDiff ℝ 2 (chartMollify 𝒞 r hr v a) :=
        (chartMollify_contDiff 𝒞 hr hv.1 a).of_le (by simp)
      refine ⟨(((chart_pos χ hχ (hKt hzK)).1.smul _).add (ddcEuclid_oneOne cm.contDiffAt)).sub
        key.1.1,
        fun u ↦ ?_⟩
      have h1 : (∫ q, P q • (chartForm ℝ (En n) M χ.val a (z - q) + ddcEuclid U (z - q)))
        ![u, I • u] =
          ∫ q, P q * (chartForm ℝ (En n) M χ.val a (z - q) ![u, I • u] +
            ddcEuclid U (z - q) ![u, I • u]) := by
        have h2 := (ContinuousAlternatingMap.apply ℝ (En n) ℝ
          (![u, I • u] : Fin 2 → En n)).integral_comp_comm (integrable_kernel_smul hPc hPs hA)
        exact h2.symm
      have cd : ∀ w : En n, Continuous fun y ↦ secondDeriv U y w := fun w ↦ by
        have h3 : Continuous (fderiv ℝ (fderiv ℝ U)) :=
          (cU2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
        exact (h3.clm_apply continuous_const).clm_apply continuous_const
      have i1 : ∀ w : En n, Integrable fun q ↦ P q * secondDeriv U (z - q) w := fun w ↦
        mollify_integrable hPc hPs ((cd w).comp (by fun_prop))
      have i2 : Integrable fun q ↦ P q * ((1 + κ) * chartForm ℝ (En n) M χ.val a z ![u, I • u]) :=
        mollify_integrable hPc hPs continuous_const
      have h4 : ((1 + κ) • chartForm ℝ (En n) M χ.val a z + ddcEuclid (chartMollify 𝒞 r hr v a) z)
          ![u, I • u] = ∫ q, P q * ((1 + κ) * chartForm ℝ (En n) M χ.val a z ![u, I • u] +
            ddcEuclid U (z - q) ![u, I • u]) := by
        have h5 : ∀ q, P q * ((1 + κ) * chartForm ℝ (En n) M χ.val a z ![u, I • u] +
                  ddcEuclid U (z - q) ![u, I • u]) =
              P q * ((1 + κ) * chartForm ℝ (En n) M χ.val a z ![u, I • u]) +
                (P q * secondDeriv U (z - q) u + P q * secondDeriv U (z - q) (I • u)) := fun q ↦ by
          rw [ddcEuclid_quad cU2.contDiffAt]; ring
        have i3 : Integrable fun q ↦ P q * secondDeriv U (z - q) u + P q * secondDeriv U (z - q)
          (I • u) :=
          (i1 u).add (i1 (I • u))
        rw [integral_congr_ae (Eventually.of_forall h5), integral_add i2 i3,
          integral_add (i1 u) (i1 (I • u)), integral_mul_const, hP1, one_mul,
          ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
          ddcEuclid_quad cm.contDiffAt, chartMollify, secondDeriv_mollify (mollifier_contDiff hr)
            hPs cU2,
          secondDeriv_mollify (mollifier_contDiff hr) hPs cU2]
        rfl
      rw [ContinuousAlternatingMap.sub_apply, h1, h4, sub_nonneg]
      have ev2 : ∀ B : TwoForm n, B ![u, I • u] = ContinuousAlternatingMap.apply ℝ (En n) ℝ
        (![u, I • u] : Fin 2 → En n) B := fun B ↦ rfl
      refine integral_mono (integrable_kernel_smul (G := ℝ) hPc hPs ?_)
        (mollify_integrable hPc hPs ?_) fun q ↦ ?_
      · exact ((ContinuousAlternatingMap.apply ℝ (En n) ℝ
          (![u, I • u] : Fin 2 → En n)).continuous.comp_continuousOn
            (hX.comp cont1 fun q hq1 ↦ hqK q hq1)).add
          (((continuous_eval_const ![u, I • u]).comp (continuous_ddcEuclid cU2)).comp_continuousOn
            cont1)
      · exact continuous_const.add (((continuous_eval_const ![u, I • u]).comp
          (continuous_ddcEuclid cU2)).comp (by fun_prop))
      · simp only
        by_cases hq0 : P q = 0
        · rw [hq0, zero_mul, zero_mul]
        have hq1 := subset_tsupport _ hq0
        refine mul_le_mul_of_nonneg_left ?_ (mollifier_nonneg hr q)
        have h6 := hu1 (z - q) (hqK q hq1) z hzK ((hqd q hq1).trans_lt hr1)
        rw [dist_eq_norm] at h6
        have h7 := (le_abs_self _).trans (abs_two_apply_I_le (chartForm ℝ (En n) M χ.val a (z - q) -
          chartForm ℝ (En n) M χ.val a z) u)
        rw [ContinuousAlternatingMap.sub_apply] at h7
        have h8 := hmK z hzK u
        have h9 := mul_le_mul_of_nonneg_right h6.le (sq_nonneg ‖u‖)
        have h10 := mul_le_mul_of_nonneg_left h8 hκ.le
        linarith
    have h11 := mongeAmpereSet_add_psd key hpsd
    rwa [add_sub_cancel] at h11
  · have h12 : lam * chartMollify 𝒞 r hr v a z + Real.log (chartTopDensity h μ a z) - κ =
        ∫ q, P q * (lam * U (z - q) + (Real.log (chartTopDensity h μ a z) - κ)) := by
      have h13 : ∀ q, P q * (lam * U (z - q) + (Real.log (chartTopDensity h μ a z) - κ)) =
          lam * (P q * U (z - q)) + P q * (Real.log (chartTopDensity h μ a z) - κ) :=
            fun q ↦ by ring
      rw [integral_congr_ae (Eventually.of_forall h13),
        integral_add ((mollify_integrable hPc hPs hUz).const_mul _)
          (mollify_integrable hPc hPs continuous_const), integral_const_mul, integral_mul_const,
            hP1,
        one_mul]
      change lam * (∫ q, P q * U (z - q)) + _ - κ = _
      ring
    rw [h12]
    refine integral_mono (mollify_integrable hPc hPs
      ((continuous_const.mul hUz).add continuous_const))
      (integrable_kernel_smul (G := ℝ) hPc hPs hs) fun q ↦ ?_
    simp only
    by_cases hq0 : P q = 0
    · rw [hq0, zero_mul, zero_mul]
    have hq1 := subset_tsupport _ hq0
    refine mul_le_mul_of_nonneg_left ?_ (mollifier_nonneg hr q)
    have h6 := hu2 (z - q) (hqK q hq1) z hzK ((hqd q hq1).trans_lt hr2)
    rw [Real.dist_eq] at h6
    linarith [(abs_lt.mp h6).1]

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
