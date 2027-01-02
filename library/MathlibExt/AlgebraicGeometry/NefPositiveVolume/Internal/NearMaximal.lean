/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SmoothingGlobal

/-!
# Nearly maximal smooth subsolutions

On a nonempty compact complex manifold with a chart cover, fix a positive (1,1)-form `χ`, a top form
`μ` with positive density and `lam > 0`. If the smooth subsolutions have a common upper bound, then
for every `κ > 0` there is a smooth subsolution `v` such that every smooth subsolution is at most
`v + κ` (`exists_near_max`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ}

private theorem abs_exp_sub_le {s t B : ℝ} (hs : s ≤ B) (ht : t ≤ B) :
    |Real.exp s - Real.exp t| ≤ Real.exp B * |s - t| := by
  have key : ∀ a b : ℝ, a ≤ B → Real.exp a - Real.exp b ≤ Real.exp B * |a - b| := fun a b ha ↦ by
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
    rw [← h2] at h3
    have h4 : Real.exp a * (a - b) ≤ Real.exp a * |a - b| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos a).le
    have h5 : Real.exp a * |a - b| ≤ Real.exp B * |a - b| :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (abs_nonneg _)
    linarith
  rw [abs_le]
  constructor
  · have := key t s ht
    rw [abs_sub_comm] at this
    linarith
  · exact key s t hs

private theorem abs_log_sub_le {A B m : ℝ} (hm : 0 < m) (hA : m ≤ A) (hB : m ≤ B) :
    |Real.log A - Real.log B| ≤ |A - B| / m := by
  have key : ∀ a b : ℝ, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := fun a b ha hb ↦ by
    have ha0 : 0 < a := hm.trans_le ha
    have hb0 : 0 < b := hm.trans_le hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    have h3 : (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
    have h4 : |a - b| / b ≤ |a - b| / m := by gcongr
    linarith
  rw [abs_le]
  constructor
  · have := key B A hB hA
    rw [abs_sub_comm] at this
    linarith
  · exact key A B hA hB

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  (𝒞 : ChartCover n M)

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
private theorem expGlue_equi {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (C0 : ℝ) (a₀ : M) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a₀, ∀ v, Smooth n v → (∀ x, |v x| ≤ C0) →
      |expGlue 𝒞 δ r hr v x - expGlue 𝒞 δ r hr v a₀| ≤ ε := by
  set E := Real.exp (δ⁻¹ * C0) with hE
  have key : ∀ a ∈ 𝒞.t, ∀ᶠ x in 𝓝 a₀, ∀ v, Smooth n v → (∀ x, |v x| ≤ C0) →
      |𝒞.θ a x * 𝒞.θ a x * Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a x)) -
        𝒞.θ a a₀ * 𝒞.θ a a₀ * Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a a₀))| ≤
          ε / (𝒞.t.card + 1) := by
    intro a _
    by_cases h1 : a₀ ∈ tsupport (𝒞.θ a)
    swap
    · filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1] with x hx v _ _
      rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport h1]
      simp only [zero_mul, sub_zero, abs_zero]
      positivity
    · have hs := (𝒞.supp a a₀ h1).1
      set z₀ := realChart n a a₀ with hz₀
      obtain ⟨L, hL, hLb⟩ := mollify_equi (n := n) hr C0 z₀
      let B : M → ℝ := fun x ↦ |𝒞.θ a x * 𝒞.θ a x - 𝒞.θ a a₀ * 𝒞.θ a a₀| * E +
        E * (δ⁻¹ * (L * ‖realChart n a x - z₀‖))
      have cch : ContinuousAt (realChart n a) a₀ := continuousAt_extChartAt' hs
      have cθ : ContinuousAt (𝒞.θ a) a₀ := (𝒞.smooth a).continuous.continuousAt
      have cB : ContinuousAt B a₀ :=
        ((((cθ.mul cθ).sub continuousAt_const).abs).mul continuousAt_const).add
          (continuousAt_const.mul (continuousAt_const.mul
            (continuousAt_const.mul (cch.sub continuousAt_const).norm)))
      have hB0 : B a₀ = 0 := by simp [B, hz₀]
      have e1 : ∀ᶠ x in 𝓝 a₀, B x < ε / (𝒞.t.card + 1) :=
        cB.eventually (gt_mem_nhds (by rw [hB0]; positivity))
      have e2 : ∀ᶠ x in 𝓝 a₀, ‖realChart n a x - z₀‖ < 1 :=
        ((cch.sub continuousAt_const).norm).eventually (gt_mem_nhds (by simp))
      filter_upwards [e1, e2] with x hx1 hx2 v hv hvb
      refine le_trans ?_ hx1.le
      have hUc := (cutInChart_contDiff 𝒞 hv a).continuous
      have hUb := abs_cutInChart_le 𝒞 hvb a
      have k1 := hLb _ hUc hUb (realChart n a x) hx2.le
      have b1 : ∀ z, δ⁻¹ * chartMollify 𝒞 r hr v a z ≤ δ⁻¹ * C0 := fun z ↦
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_mollify_le hr hUc hUb z))
          (by positivity)
      have k2 := abs_exp_sub_le (b1 (realChart n a x)) (b1 z₀)
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hδ)] at k2
      have k3 : 𝒞.θ a x * 𝒞.θ a x * Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a x)) -
          𝒞.θ a a₀ * 𝒞.θ a a₀ * Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a z₀) =
          (𝒞.θ a x * 𝒞.θ a x - 𝒞.θ a a₀ * 𝒞.θ a a₀) *
            Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a x)) +
            𝒞.θ a a₀ * 𝒞.θ a a₀ * (Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a x)) -
                Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a z₀)) := by ring
      rw [k3]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (b1 _)) (abs_nonneg _)
      · rw [abs_mul]
        have k4 : |𝒞.θ a a₀ * 𝒞.θ a a₀| ≤ 1 := by
          rw [abs_of_nonneg (mul_self_nonneg _)]
          exact (mul_le_of_le_one_left (𝒞.nonneg a a₀) (𝒞.le_one a a₀)).trans (𝒞.le_one a a₀)
        calc _ ≤ 1 * |Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a (realChart n a x)) -
              Real.exp (δ⁻¹ * chartMollify 𝒞 r hr v a z₀)| :=
              mul_le_mul_of_nonneg_right k4 (abs_nonneg _)
          _ ≤ E * (δ⁻¹ * |chartMollify 𝒞 r hr v a (realChart n a x)
            - chartMollify 𝒞 r hr v a z₀|) := by
              rw [one_mul]; exact k2
          _ ≤ E * (δ⁻¹ * (L * ‖realChart n a x - z₀‖)) := by
              have : (0 : ℝ) ≤ δ⁻¹ := by positivity
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 this)
                (Real.exp_pos _).le
  filter_upwards [(Filter.eventually_all_finset 𝒞.t).mpr key] with x hx v hv hvb
  rw [expGlue, expGlue, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun a ha ↦ hx a ha v hv hvb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < 𝒞.t.card + 1 := by positivity
  rw [mul_div_assoc', div_le_iff₀ this]
  nlinarith

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
private theorem glueSmooth_equi {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (C0 : ℝ) (a₀ : M) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 a₀, ∀ v, Smooth n v → (∀ x, |v x| ≤ C0) →
      |glueSmooth 𝒞 δ r hr v x - glueSmooth 𝒞 δ r hr v a₀| ≤ ε := by
  set m := Real.exp (δ⁻¹ * -C0) with hm
  have hm0 : 0 < m := Real.exp_pos _
  filter_upwards [expGlue_equi 𝒞 hδ hr C0 a₀ (show 0 < ε * m / δ by positivity)] with x hx v hv hvb
  have hlow : ∀ y, m ≤ expGlue 𝒞 δ r hr v y := fun y ↦ by
    obtain ⟨b, hb, hby⟩ := 𝒞.cover y
    refine le_trans ?_ (exp_le_expGlue 𝒞 δ r hr v hb hby)
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (abs_le.mp (abs_mollify_le hr (cutInChart_contDiff 𝒞 hv b).continuous
      (abs_cutInChart_le 𝒞 hvb b) _)).1
  have h1 := abs_log_sub_le hm0 (hlow x) (hlow a₀)
  rw [glueSmooth, glueSmooth, ← mul_sub, abs_mul, abs_of_pos hδ]
  calc δ * |Real.log (expGlue 𝒞 δ r hr v x) - Real.log (expGlue 𝒞 δ r hr v a₀)| ≤
        δ * ((ε * m / δ) / m) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) hδ.le
          exact div_le_div_of_nonneg_right (hx v hv hvb) hm0.le
    _ = ε := by field_simp

variable (R : RealCoordinateMap n) (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x)) {p : ℕ}
  (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x)

include 𝒞 R hχ hμ

private theorem exists_smoothing [CompactSpace M] {lam : ℝ} (hlam : 0 < lam) {C0 : ℝ} (hC0 : 0 ≤ C0)
    {κ : ℝ} (hκ : 0 < κ) : ∃ Φ : (M → ℝ) → M → ℝ,
      (∀ v, IsSubsolution χ h μ lam v → (∀ x, |v x| ≤ C0) →
        IsSubsolution χ h μ lam (Φ v) ∧ ∀ x, v x ≤ Φ v x + κ) ∧
      ∀ a₀, ∀ᶠ x in 𝓝 a₀, ∀ v, Smooth n v → (∀ x, |v x| ≤ C0) → |Φ v x - Φ v a₀| ≤ κ := by
  have hθ1 : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ (∀ x, Psd (C • formAt χ.val x + ddcAt (n := n) (𝒞.θ a) x)) ∧
      ∀ x, Psd (C • formAt χ.val x - ddcAt (n := n) (fun y ↦ 𝒞.θ a y * 𝒞.θ a y) x) := fun a ↦ by
    obtain ⟨C, hC, h1⟩ := exists_ddcAt_bound χ hχ (𝒞.smooth a)
    obtain ⟨C', hC', h2⟩ := exists_ddcAt_bound χ hχ ((𝒞.smooth a).mul (𝒞.smooth a))
    refine ⟨C + C', by positivity, fun x ↦ ?_, fun x ↦ ?_⟩
    · have := (h1 x).1.add ((hχ x).psd.smul hC')
      convert this using 1; module
    · have := (h2 x).2.add ((hχ x).psd.smul hC)
      convert this using 1
      have e : (𝒞.θ a * 𝒞.θ a) = fun y ↦ 𝒞.θ a y * 𝒞.θ a y := rfl
      rw [e]; module
  choose Cθ hCθ0 hCθ1 hCθ2 using hθ1
  set C : ℝ := ∑ a ∈ 𝒞.t, Cθ a with hC
  have hCa : ∀ a ∈ 𝒞.t, Cθ a ≤ C := fun a ha ↦
    Finset.single_le_sum (f := Cθ) (fun a _ ↦ hCθ0 a) ha
  have hC0' : 0 ≤ C := Finset.sum_nonneg fun a _ ↦ hCθ0 a
  have hC1 : ∀ a ∈ 𝒞.t, ∀ x, Psd (C • formAt χ.val x + ddcAt (n := n) (𝒞.θ a) x) := fun a ha x ↦ by
    have := (hCθ1 a x).add ((hχ x).psd.smul (sub_nonneg.mpr (hCa a ha)))
    convert this using 1; module
  have hC2 : ∀ a ∈ 𝒞.t, ∀ x,
      Psd (C • formAt χ.val x - ddcAt (n := n) (fun y ↦ 𝒞.θ a y * 𝒞.θ a y) x) := fun a ha x ↦ by
    have := (hCθ2 a x).add ((hχ x).psd.smul (sub_nonneg.mpr (hCa a ha)))
    convert this using 1; module
  obtain ⟨Cl, hCl0, hCl⟩ := exists_abs_log_ratio_le R χ hχ h μ hμ
  set N : ℝ := ((𝒞.t.card : ℕ) : ℝ) with hN
  set LN := Real.log N with hLN
  set C2 : ℝ := 1 + 5 * N * Real.exp 1 * C with hC2d
  have hC2pos : 0 < C2 := by positivity
  let c : ℝ → ℝ := fun δ ↦ δ * (1 + LN) + (δ + 2 * (C2 * δ) * (n * Real.log 2 + Cl)) / lam
  let err : ℝ → ℝ := fun δ ↦ δ + 2 * (C2 * δ) * (C0 + 1 + LN) + c δ
  have herr : ContinuousAt err 0 := by fun_prop
  have herr0 : err 0 = 0 := by simp [err, c]
  have hη : ContinuousAt (fun δ : ℝ ↦ C2 * δ) 0 := by fun_prop
  have ev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), err δ < κ :=
    (herr.eventually (gt_mem_nhds (by rw [herr0]; exact hκ))).filter_mono nhdsWithin_le_nhds
  have ev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C2 * δ < 1 / 4 :=
    (hη.eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  have ev3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 :=
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨⟨hδ1, hδ2⟩, hδ3⟩, hδ⟩ := (((ev1.and ev2).and ev3).and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  have er1 := chartMollify_cross 𝒞 χ hC0 hδ
  have er2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ 𝒞.t, ∀ (hr : 0 < r) (v : M → ℝ),
    IsSubsolution χ h μ lam v →
      ∀ z ∈ Metric.closedBall (realChart n a a) (2 * 𝒞.ρ a),
        ((1 + δ) • chartForm ℝ (En n) M χ.val a z + ddcEuclid (chartMollify 𝒞 r hr v a) z,
          lam * chartMollify 𝒞 r hr v a z + Real.log (chartTopDensity h μ a z) - δ)
            ∈ mongeAmpereSet n :=
    (Filter.eventually_all_finset 𝒞.t).mpr fun a _ ↦ chartMollify_sub 𝒞 R χ hχ h μ hμ a hδ
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := ((er1.and er2).and self_mem_nhdsWithin).exists
  replace hr : 0 < r := hr
  set η := C2 * δ with hηd
  set s := 2 * η with hs
  have hη0 : 0 < η := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by linarith
  refine ⟨fun v x ↦ (1 - s) * glueSmooth 𝒞 δ r hr v x - c δ, fun v hv hvb ↦ ⟨⟨?_, fun x ↦ ?_⟩,
    fun x ↦ ?_⟩, fun a₀ ↦ ?_⟩
  · exact (contMDiff_const.mul (glueSmooth_smooth 𝒞 δ r hr hv.1)).sub_const _
  · obtain ⟨P, hP0, hP1, hP2⟩ := glueSmooth_sub 𝒞 R χ hχ h μ hμ hC0' hC1 hC2 hδ hr hv
      (fun a ha x hx b hb hxb ↦ (hr1 hr v hv.adm hvb a ha x hx).2 b hb hxb)
      (fun a ha z hz ↦ hr2 a ha hr v hv z hz) hvb x
    set T := glueSmooth 𝒞 δ r hr v with hT
    have hTs : Smooth n T := glueSmooth_smooth 𝒞 δ r hr hv.1
    have hT2 : ContDiffAt ℝ 2 (inChart n T x) (realChart n x x) :=
      (hTs.inChart_contDiffAt (mem_extChartAt_target x)).of_le (by simp)
    have hdd : ddcAt (n := n) (fun y ↦ (1 - s) * T y) x = (1 - s) • ddcAt (n := n) T x :=
      ddcEuclid_const_smul (1 - s) hT2
    have hK2 : ((1 / 2 + η) • formAt χ.val x,
      n * Real.log (1 / 2) + Real.log (formDet (formAt χ.val x))) ∈
        mongeAmpereSet n := by
      refine ⟨(hχ x).psd.smul (by positivity), ?_⟩
      rw [formDet_const_smul, Real.exp_add, Real.exp_log (hχ x).formDet_pos, ← Real.log_pow,
        Real.exp_log (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (hχ x).formDet_pos.le
      exact pow_le_pow_left₀ (by norm_num) (by linarith) n
    have hK3 := convex_mongeAmpereSet hP2 hK2 (by linarith : 0 ≤ 1 - s) hs0 (by ring)
    have hsm : Smooth n fun y ↦ (1 - s) * T y := contMDiff_const.mul hTs
    refine isSubsolutionAt_sub_const (v := fun y ↦ (1 - s) * T y) hsm
      (s := (1 - s) * (lam * P + Real.log (topDensity h μ x) - δ) +
        s * (n * Real.log (1 / 2) + Real.log (formDet (formAt χ.val x)))) ?_ ?_
    · rw [hdd]
      convert hK3 using 1
      refine Prod.ext ?_ rfl
      change _ = (1 - s) • ((1 + C2 * δ) • formAt χ.val x + ddcAt (n := n) T x) +
        s • ((1 / 2 + η) • formAt χ.val x)
      rw [← hηd, hs]
      module
    · have k1 := (abs_le.mp (hCl x)).1
      have k2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have k3 := mul_le_mul_of_nonneg_left hP1 (by positivity : 0 ≤ lam)
      have k4 := mul_le_mul_of_nonneg_left k3 (by linarith : 0 ≤ 1 - s)
      have k5 := mul_le_mul_of_nonneg_left k1 hs0
      have k6 : lam * c δ = lam * (δ * (1 + LN)) + (δ + s * (n * Real.log 2 + Cl)) := by
        simp only [c]; rw [mul_add, mul_div_cancel₀ _ hlam.ne']
      have k7 : 0 ≤ LN := by
        have : (1 : ℝ) ≤ N := by
          obtain ⟨b, hb, -⟩ := 𝒞.cover x
          rw [hN]; exact_mod_cast Finset.card_pos.mpr ⟨b, hb⟩
        exact Real.log_nonneg this
      have k8 : 0 ≤ s * (lam * (δ * (1 + LN))) := by positivity
      have k9 : 0 ≤ s * δ := by positivity
      rw [k2, mul_sub, k6]
      linarith
  · obtain ⟨P, hP0, hP1, -⟩ := glueSmooth_sub 𝒞 R χ hχ h μ hμ hC0' hC1 hC2 hδ hr hv
      (fun a ha x hx b hb hxb ↦ (hr1 hr v hv.adm hvb a ha x hx).2 b hb hxb)
      (fun a ha z hz ↦ hr2 a ha hr v hv z hz) hvb x
    obtain ⟨b, hb, hbx⟩ := 𝒞.cover x
    have h1 := (hr1 hr v hv.adm hvb b hb x (subset_tsupport _ (by simp [hbx]))).1
    have h2 := chartMollify_le_glueSmooth 𝒞 hδ hr v hb hbx
    have k7 : 0 ≤ LN := by
      have : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Finset.card_pos.mpr ⟨b, hb⟩
      exact Real.log_nonneg this
    have h3 : glueSmooth 𝒞 δ r hr v x ≤ C0 + 1 + LN := by
      have : δ * (1 + LN) ≤ 1 * (1 + LN) := mul_le_mul_of_nonneg_right hδ3.le (by linarith)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hs0
    have h5 : err δ = δ + s * (C0 + 1 + LN) + c δ := rfl
    change v x ≤ (1 - s) * glueSmooth 𝒞 δ r hr v x - c δ + κ
    linarith
  · filter_upwards [glueSmooth_equi 𝒞 hδ hr C0 a₀ hκ] with x hx v hv hvb
    have h1 := hx v hv hvb
    have h2 : (1 - s) * glueSmooth 𝒞 δ r hr v x - c δ - ((1 - s) * glueSmooth 𝒞 δ r hr v a₀ - c δ) =
        (1 - s) * (glueSmooth 𝒞 δ r hr v x - glueSmooth 𝒞 δ r hr v a₀) := by ring
    rw [h2, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
    calc _ ≤ 1 * κ := mul_le_mul (by linarith) h1 (abs_nonneg _) zero_le_one
      _ = κ := one_mul κ

theorem exists_near_max [CompactSpace M] [Nonempty M] {lam : ℝ} (hlam : 0 < lam) {B : ℝ}
    (hB : ∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ B) {κ : ℝ} (hκ : 0 < κ) :
    ∃ v, IsSubsolution χ h μ lam v ∧ ∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ v x + κ := by
  obtain ⟨C, hC, hCs⟩ := exists_isSubsolution_const R χ hχ h μ hμ hlam
  set κ' := κ / 8 with hκ'
  have hκ0 : 0 < κ' := by positivity
  set ε := min (κ' / 4) 1 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ κ' / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 := min_le_right _ _
  set C0 := max B (C + 1) with hC0
  have hC00 : 0 ≤ C0 := (by linarith : 0 ≤ C + 1).trans (le_max_right _ _)
  let hat : (M → ℝ) → M → ℝ := fun w x ↦ smoothMax ε (w x) (-C) - ε
  have hhat : ∀ w, IsSubsolution χ h μ lam w → IsSubsolution χ h μ lam (hat w) := fun w hw ↦
    hw.smoothMax hlam.le hCs hε0
  have hhat1 : ∀ w x, w x ≤ hat w x + 2 * ε := fun w x ↦ by
    have := le_smoothMax_left (a := w x) (b := -C) hε0
    simp only [hat]; linarith
  have hhatb : ∀ w, IsSubsolution χ h μ lam w → ∀ x, |hat w x| ≤ C0 := fun w hw x ↦ by
    rw [abs_le]
    constructor
    · have := le_smoothMax_right (a := w x) (b := -C) hε0
      have h2 : C + 1 ≤ C0 := le_max_right _ _
      simp only [hat]; linarith
    · exact (hB _ (hhat w hw) x).trans (le_max_left _ _)
  obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_smoothing 𝒞 R χ hχ h μ hμ hlam hC00 hκ0
  have hsup : ∀ a : M, ∃ v, IsSubsolution χ h μ lam v ∧ ∀ w, IsSubsolution χ h μ lam w →
      w a ≤ v a + κ' := fun a ↦ by
    set S : Set ℝ := {t | ∃ w, IsSubsolution χ h μ lam w ∧ w a = t} with hS
    have hne : S.Nonempty := ⟨_, _, hCs, rfl⟩
    have hbd : BddAbove S := ⟨B, by rintro t ⟨w, hw, rfl⟩; exact hB w hw a⟩
    obtain ⟨t, ⟨v, hv, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hκ0)
    exact ⟨v, hv, fun w hw ↦ by linarith [le_csSup hbd ⟨w, hw, rfl⟩]⟩
  choose V hV1 hV2 using hsup
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun a ↦ {x | ∀ v, Smooth n v → (∀ x, |v x| ≤ C0) → |Φ v x - Φ v a| ≤ κ'}) fun a _ ↦ hΦ2 a
  have htne : t.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty M›
    have := ht.2 (mem_univ x)
    simp only [mem_iUnion, exists_prop] at this
    obtain ⟨a, ha, -⟩ := this
    exact ⟨a, ha⟩
  obtain ⟨v, hv, hvt⟩ := IsSubsolution.exists_finset hlam.le t htne (f := fun a ↦ Φ (hat (V a)))
    (fun a _ ↦ (hΦ1 _ (hhat _ (hV1 a)) (hhatb _ (hV1 a))).1) hκ0
  refine ⟨v, hv, fun w hw x ↦ ?_⟩
  have := ht.2 (mem_univ x)
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at this
  obtain ⟨a, ha, hx⟩ := this
  have k1 := hhat1 w x
  have k2 := (hΦ1 _ (hhat w hw) (hhatb w hw)).2 x
  have k3 := (abs_le.mp (hx _ (hhat w hw).1 (hhatb w hw))).2
  have k4 := hV2 a _ (hΦ1 _ (hhat w hw) (hhatb w hw)).1
  have k5 := hhat1 (V a) a
  have k6 := (hΦ1 _ (hhat _ (hV1 a)) (hhatb _ (hV1 a))).2 a
  have k7 := (abs_le.mp (hx _ (hhat _ (hV1 a)).1 (hhatb _ (hV1 a)))).1
  have k8 := hvt a ha x
  have : κ = 8 * κ' := by rw [hκ']; ring
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
