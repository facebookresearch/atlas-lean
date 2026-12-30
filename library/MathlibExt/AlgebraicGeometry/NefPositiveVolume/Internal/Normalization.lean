/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.GlobalMass
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.SupBound

/-!
# Subsolutions whose exponential is nearly constant in the mean

On a compact connected Hausdorff complex manifold of dimension `n = k + 1`, take a closed positive
(1,1)-form `χ` with `∫ χ ^ n > 0` and a top form `μ` of positive density. Assume
`orientConst R k hk > 0` and set `V1 = (∫ χ ^ n) / (orientConst R k hk * n)`. For every `ε > 0`
there are `lam > 0` and a smooth subsolution `v` with maximum `m` such that `∫ exp (lam * v) μ` is
at least `(1 - ε) * V1` and `exp (lam * m) * ∫ μ` is at most `(1 + ε) * V1` (`exists_normalized`).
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

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
theorem smooth_exp_mul {v : M → ℝ} (hv : Smooth n v) (lam : ℝ) :
    Smooth n fun x ↦ Real.exp (lam * v x) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hv)

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]
  (χ : Forms n M 2) (hχ : ∀ x, Pos (formAt χ.val x)) (hχc : d ℝ (En n) M 2 χ = 0) {p : ℕ}
  (h : p = n * 2) (μ : Forms n M p) (hμ : ∀ x, 0 < topDensity h μ x)

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem topDensity_power {k : ℕ} (hk : 2 * k + 2 = n * 2) {β : Forms n M 2} {x : M}
    (hβ : Pos (formAt β.val x)) :
    formAt (wedgePower n M β (k + 1)).val x (topFrame (p := 2 * (k + 1)) hk) =
      orientConst R k hk * n * formDet (formAt β.val x) := by
  rw [formAt_wedgePower_top, mixedTop_orientConst R k hk hβ hβ.1, formTrace_self hβ]; ring

include hχ hμ in
theorem topIntegral_pos [CompactSpace M] {k : ℕ} (hk : 2 * k + 2 = n * 2)
    (hor : 0 < orientConst R k hk)
    (hV : 0 < topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1))) :
    0 < topIntegral R A h μ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨C, hC, hCb⟩ := exists_abs_log_ratio_le R χ hχ h μ hμ
  have h1 : topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) ≤
      topIntegral R A h ((orientConst R k hk * n * Real.exp C) • μ) := by
    refine topIntegral_mono R A (p := 2 * (k + 1)) hk h _ _ fun x ↦ ?_
    rw [topDensity_power R hk (hχ x), formAt_smul]
    have h2 := (abs_le.mp (hCb x)).2
    have h3 : formDet (formAt χ.val x) ≤ Real.exp C * topDensity h μ x := by
      rw [← Real.exp_log (hχ x).formDet_pos, ← Real.exp_log (hμ x), ← Real.exp_add, Real.exp_le_exp]
      linarith
    calc orientConst R k hk * n * formDet (formAt χ.val x) ≤
      orientConst R k hk * n * (Real.exp C * topDensity h μ x) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  rw [topIntegral_smul] at h1
  have h2 : 0 < orientConst R k hk * n * Real.exp C := by positivity
  by_contra h3
  push Not at h3
  have h4 := mul_nonpos_of_nonneg_of_nonpos h2.le h3
  linarith

include hχc in
private theorem sub_mass_le {k : ℕ} (hk : 2 * k + 2 = n * 2) (hor : 0 < orientConst R k hk)
    {lam : ℝ} {w : M → ℝ} (hw : IsSubsolution χ h μ lam w) (hμ : ∀ x, 0 < topDensity h μ x) :
    orientConst R k hk * n *
      topIntegral R A h (mulForm (fun x ↦ Real.exp (lam * w x)) (smooth_exp_mul hw.1 lam) μ) ≤
      topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [← topIntegral_smul, ← topIntegral_wedgePower_add_exact R A hχc (dcForm w hw.1) hk]
  refine topIntegral_mono R A h (q := 2 * (k + 1)) hk _ _ fun x ↦ ?_
  have h1 : formAt (χ + d ℝ (En n) M 1 (dcForm w hw.1)).val x =
    formAt χ.val x + ddcAt (n := n) w x := by
    rw [← formAt_ddcForm hw.1]; rfl
  have h2 : Pos (formAt (χ + d ℝ (En n) M 1 (dcForm w hw.1)).val x) := by
    rw [h1]; exact mem_mongeAmpereSet_pos (hw.2 x)
  rw [formAt_smul, formAt_mulForm, topDensity_power R hk h2, h1]
  have h3 := (hw.2 x).2
  simp only at h3
  rw [Real.exp_add, Real.exp_log (hμ x)] at h3
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

include hχ hχc hμ in
theorem exists_normalized [T2Space M] [CompactSpace M] [ConnectedSpace M] {k : ℕ}
    (hk : 2 * k + 2 = n * 2) (hor : 0 < orientConst R k hk) {V1 : ℝ}
    (hV1 : topIntegral R A (p := 2 * (k + 1)) hk (wedgePower n M χ (k + 1)) =
      orientConst R k hk * n * V1)
    (hV : 0 < V1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (lam : ℝ) (v : M → ℝ) (hv : IsSubsolution χ h μ lam v) (m : ℝ), 0 < lam ∧ (∀ x, v x ≤ m) ∧
      (∃ x, v x = m) ∧
      (1 - ε) * V1 ≤ topIntegral R A h
        (mulForm (fun x ↦ Real.exp (lam * v x)) (smooth_exp_mul hv.1 lam) μ) ∧
      Real.exp (lam * m) * topIntegral R A h μ ≤ (1 + ε) * V1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn : 0 < orientConst R k hk * n := by positivity
  set I0 := topIntegral R A h μ with hI0
  have hI : 0 < I0 := topIntegral_pos R A χ hχ h μ hμ hk hor (by rw [hV1]; positivity)
  obtain ⟨C, hC, hCb⟩ := exists_sup_bound R A χ h μ hμ
  have hl : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  set lam := Real.log (1 + ε) * I0 / (C + 1) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamC : Real.exp (lam * C / I0) ≤ 1 + ε := by
    rw [← Real.exp_log (show 0 < 1 + ε by linarith), Real.exp_le_exp, hlam]
    rw [show Real.log (1 + ε) * I0 / (C + 1) * C / I0 = Real.log (1 + ε) * (C / (C + 1)) by
      field_simp]
    refine mul_le_of_le_one_right hl.le ?_
    rw [div_le_one (by positivity)]; linarith
  -- the mean value estimate for subsolutions
  have key : ∀ w (hw : IsSubsolution χ h μ lam w) m, (∀ x, w x ≤ m) → (∃ x, w x = m) →
      Real.exp (lam * m) * I0 ≤ (1 + ε) * V1 := by
    intro w hw m hm hmx
    have h1 := hCb w hw.adm m hm hmx
    have h2 := sub_mass_le R A χ hχc h μ hk hor hw hμ
    rw [hV1] at h2
    have h3 := le_of_mul_le_mul_left h2 hkn
    set J := topIntegral R A h (mulForm w hw.adm.1 μ) with hJ
    set s := lam * J / I0 with hs
    have h4 : Real.exp s * I0 ≤
        topIntegral R A h (mulForm (fun x ↦ Real.exp (lam * w x)) (smooth_exp_mul hw.1 lam) μ) := by
      have h5 : topIntegral R A h ((Real.exp s * (1 - s)) • μ +
          (Real.exp s * lam) • mulForm w hw.adm.1 μ) ≤
            topIntegral R A h
              (mulForm (fun x ↦ Real.exp (lam * w x)) (smooth_exp_mul hw.1 lam) μ) := by
        refine topIntegral_mono R A h h _ _ fun x ↦ ?_
        rw [formAt_add, formAt_smul, formAt_smul, formAt_mulForm, formAt_mulForm]
        have h6 := Real.add_one_le_exp (lam * w x - s)
        have h7 : Real.exp (lam * w x) = Real.exp s * Real.exp (lam * w x - s) := by
          rw [← Real.exp_add]; congr 1; ring
        have h8 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos s).le
        rw [← h7] at h8
        have h9 := mul_le_mul_of_nonneg_right h8 (hμ x).le
        have h10 : topDensity h μ x = formAt μ.val x (topFrame h) := rfl
        rw [h10] at h9
        linarith
      rw [topIntegral_add, topIntegral_smul, topIntegral_smul, ← hI0, ← hJ] at h5
      have h6 : Real.exp s * (1 - s) * I0 + Real.exp s * lam * J = Real.exp s * I0 := by
        have : lam * J = s * I0 := by rw [hs]; field_simp
        calc _ = Real.exp s * ((1 - s) * I0 + lam * J) := by ring
          _ = _ := by rw [this]; ring
      rwa [h6] at h5
    have h5 : lam * m ≤ s + lam * C / I0 := by
      rw [hs, ← add_div, ← mul_add, le_div_iff₀ hI, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hlam0.le
    calc Real.exp (lam * m) * I0 ≤ Real.exp (s + lam * C / I0) * I0 :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h5) hI.le
      _ = Real.exp (lam * C / I0) * (Real.exp s * I0) := by rw [Real.exp_add]; ring
      _ ≤ (1 + ε) * V1 := mul_le_mul hlamC (h4.trans h3) (by positivity) (by linarith)
  have hmax : ∀ w, Smooth n w → ∃ m, (∀ x, w x ≤ m) ∧ ∃ x, w x = m := fun w hw ↦ by
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := M))
      hw.continuous.continuousOn
    exact ⟨w x, fun y ↦ hx (mem_univ y), x, rfl⟩
  have hB : ∀ w, IsSubsolution χ h μ lam w → ∀ x, w x ≤ Real.log ((1 + ε) * V1 / I0) / lam := by
    intro w hw x
    obtain ⟨m, hm, hmx⟩ := hmax w hw.1
    have h1 := key w hw m hm hmx
    have h2 : Real.exp (lam * m) ≤ (1 + ε) * V1 / I0 := by rw [le_div_iff₀ hI]; exact h1
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at h3
    refine (hm x).trans ?_
    rw [le_div_iff₀ hlam0]; linarith
  have hcont : ContinuousAt (fun δ : ℝ ↦
      Real.exp (-(2 * lam * δ)) * (V1 - δ / (orientConst R k hk * n))) 0 := by fun_prop
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 - ε) * V1 <
      Real.exp (-(2 * lam * δ)) * (V1 - δ / (orientConst R k hk * n)) :=
    (hcont.eventually (lt_mem_nhds (by simp; nlinarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ1, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  obtain ⟨κ, v, hv, hκ, hκ1, hmass⟩ := global_mass R A χ hχ hχc h μ hμ hk hor hlam0 hB hδ
  obtain ⟨m, hm, hmx⟩ := hmax v hv.1
  refine ⟨lam, v, hv, m, hlam0, hm, hmx, ?_, key v hv m hm hmx⟩
  set X := topIntegral R A h (mulForm (fun x ↦ Real.exp (lam * v x)) (smooth_exp_mul hv.1 lam) μ)
    with hX
  have h1 : topIntegral R A h (mulForm (fun x ↦ Real.exp (lam * (v x + 2 * κ)))
      (smooth_exp_mul_add hv.1 lam _) μ) ≤ Real.exp (2 * lam * δ) * X := by
    rw [hX, ← topIntegral_smul]
    refine topIntegral_mono R A h h _ _ fun x ↦ ?_
    rw [formAt_mulForm, formAt_smul, formAt_mulForm, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hμ x).le
    have : lam * κ ≤ lam * δ := mul_le_mul_of_nonneg_left hκ1 hlam0.le
    linarith
  have h2 : V1 - δ / (orientConst R k hk * n) ≤ Real.exp (2 * lam * δ) * X := by
    have h3 : orientConst R k hk * n * V1 ≤
        orientConst R k hk * n * (Real.exp (2 * lam * δ) * X) + δ := by
      rw [← hV1]
      have := mul_le_mul_of_nonneg_left h1 hkn.le
      linarith
    have h4 : V1 ≤ Real.exp (2 * lam * δ) * X + δ / (orientConst R k hk * n) := by
      have h5 :
          orientConst R k hk * n * (Real.exp (2 * lam * δ) * X + δ / (orientConst R k hk * n)) =
            orientConst R k hk * n * (Real.exp (2 * lam * δ) * X) + δ := by field_simp
      rw [← h5] at h3
      exact le_of_mul_le_mul_left h3 hkn
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(2 * lam * δ))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h3
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
