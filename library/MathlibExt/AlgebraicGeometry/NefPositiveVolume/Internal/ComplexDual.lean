/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.IntegrationByParts

/-!
# The complex structure on forms and the adjoint of `d dᶜ`

The form `ddcAdjoint β` is the exterior derivative of `dβ` composed with multiplication by `i`. For
a form `β` of complementary degree and a smooth function `v` the integral of `d dᶜ v ∧ β` is minus
the integral of `v • ddcAdjoint β` (`topIntegral_ddc_wedge`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]

-- The smooth global form whose value on `(v₁, …, v_p)` is the value of `β` on
-- `(c • v₁, …, c • v_p)`, for a complex number `c`.
def rotateForm {p : ℕ} (c : ℂ) (β : Forms n M p) : Forms n M p :=
  ⟨fun x ↦ (β.val x).compContinuousLinearMap
      ((c • ContinuousLinearMap.id ℂ (En n)).restrictScalars ℝ), by
    intro a
    rw [realChart_domain]
    have h1 : ∀ z ∈ (realChart n a).target,
      chartForm ℝ (En n) M (fun x : (⊤ : TopologicalSpace.Opens M) ↦
        (β.val x).compContinuousLinearMap
          ((c • ContinuousLinearMap.id ℂ (En n)).restrictScalars ℝ)) a z =
        (chartForm ℝ (En n) M β.val a z).compContinuousLinearMap
          ((c • ContinuousLinearMap.id ℂ (En n)).restrictScalars ℝ) := by
      intro z hz
      rw [chartForm_eq _ hz, chartForm_eq _ hz]
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      change (β.val _) _ = (β.val _) _
      congr 1
      funext i
      simp only [Function.comp]
      change c • (chartTransition a z) (v i) = (chartTransition a z) (c • v i)
      rw [map_smul]
    have h2 : ContDiffOn ℝ ∞ (chartForm ℝ (En n) M β.val a) (realChart n a).target := by
      have := β.property a; rwa [realChart_domain] at this
    exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin p) (F := ℝ)
      ((c • ContinuousLinearMap.id ℂ (En n)).restrictScalars ℝ)).contDiff.comp_contDiffOn
        h2).congr h1⟩

private theorem formAt_rotateForm {p : ℕ} (c : ℂ) (β : Forms n M p) (x : M) (v : Fin p → En n) :
    formAt (rotateForm c β).val x v = formAt β.val x (fun i ↦ c • v i) := by
  change (formAt β.val x).compContinuousLinearMap _ v = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1

-- A function as a form of degree zero.
private def zeroForm [WedgeTheory n M] (v : M → ℝ) (hv : Smooth n v) : Forms n M 0 :=
    mulForm v hv WedgeTheory.unit

variable [ExteriorTheory ℝ (En n) M] [WedgeTheory n M]

omit [ExteriorTheory ℝ (En n) M] in
private theorem formAt_zeroForm {v : M → ℝ} (hv : Smooth n v) (x : M) (w : Fin 0 → En n) :
    formAt (zeroForm v hv).val x w = v x := by rw [zeroForm, formAt_mulForm, formAt_unit, mul_one]

private theorem formAt_d_zeroForm {v : M → ℝ} (hv : Smooth n v) (x : M) (w : Fin (0 + 1) → En n) :
    formAt (d ℝ (En n) M 0 (zeroForm v hv)).val x w =
      fderiv ℝ (inChart n v x) (realChart n x x) (w 0) := by
  rw [formAt_d_altSum, altSum]
  have h1 : HasFDerivAt (chartForm ℝ (En n) M (zeroForm v hv).val x) _ (realChart n x x) :=
    ((chartForm_contDiffAt (zeroForm v hv) (mem_extChartAt_target x)).differentiableAt
      (by simp)).hasFDerivAt
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul]
  set w' : Fin 0 → En n := fun j ↦ w (Fin.succAbove 0 j) with hw'
  have h2 : HasFDerivAt (fun y ↦ chartForm ℝ (En n) M (zeroForm v hv).val x y w')
      ((ContinuousAlternatingMap.apply ℝ (En n) ℝ w').comp
        (fderiv ℝ (chartForm ℝ (En n) M (zeroForm v hv).val x) (realChart n x x)))
          (realChart n x x) :=
    (ContinuousAlternatingMap.apply ℝ (En n) ℝ w').hasFDerivAt.comp _ h1
  have h3 : (fun y ↦ chartForm ℝ (En n) M (zeroForm v hv).val x y w') =ᶠ[𝓝 (realChart n x x)]
      inChart n v x := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, En n)) x] with y hy
    rw [chartForm_eq _ hy, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact formAt_zeroForm hv _ _
  rw [← h3.fderiv_eq, h2.fderiv]
  rfl

private theorem formAt_dcForm_I {v : M → ℝ} (hv : Smooth n v) (x : M) (w : Fin (0 + 1) → En n) :
    formAt (dcForm v hv).val x (fun i ↦ I • w i) =
      formAt (d ℝ (En n) M 0 (zeroForm v hv)).val x w := by
  rw [formAt_d_zeroForm]
  have h1 : formAt (dcForm v hv).val x (fun i ↦ I • w i) =
      dcEuclid (inChart n v x) (realChart n x x) (fun i ↦ I • w i) := rfl
  rw [h1, dcEuclid_apply, I_smul_I, map_neg, neg_neg]

theorem apply_smul_topFrame (R : RealCoordinateMap n) {p : ℕ} (h : p = n * 2)
    (F : En n [⋀^Fin p]→ₗ[ℝ] ℝ) {c : ℂ} (hc : Complex.normSq c = 1) :
    F (fun i ↦ c • topFrame h i) = F (topFrame h) := by
  have h1 := top_pull R h F (c • ContinuousLinearMap.id ℂ (En n))
  have h2 : linMat (c • ContinuousLinearMap.id ℂ (En n)) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [linMat, stdVec]
    · simp [linMat, stdVec, hij]
  rw [h2, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, map_pow, hc, one_pow,
    one_mul] at h1
  rw [← h1]
  congr 1

-- The exterior derivative of `dβ` with its arguments multiplied by `i`, a form of degree `q + 2`
-- for `β` of degree `q`. Up to the sign it is the adjoint of `d dᶜ`, by `topIntegral_ddc_wedge`.
def ddcAdjoint {q : ℕ} (β : Forms n M q) : Forms n M (q + 1 + 1) :=
  d ℝ (En n) M (q + 1) (rotateForm I (d ℝ (En n) M q β))

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

theorem topIntegral_ddc_wedge {q : ℕ} (h : 2 + q = n * 2) (h' : q + 1 + 1 = n * 2) {v : M → ℝ}
    (hv : Smooth n v) (β : Forms n M q) :
    topIntegral R A h (WedgeTheory.wedge 2 q (ddcForm v hv) β) =
      - topIntegral R A h' (mulForm v hv (ddcAdjoint β)) := by
  set γ := rotateForm I (d ℝ (En n) M q β) with hγ
  have h1 : 1 + (q + 1) = n * 2 := by omega
  have h0 : 1 + q + 1 = n * 2 := by omega
  have h2 : 0 + (q + 1) + 1 = n * 2 := by omega
  have h3 : 0 + 1 + (q + 1) = n * 2 := by omega
  have h4 : 0 + (q + 1 + 1) = n * 2 := by omega
  -- first integration by parts
  have k1 : topIntegral R A h (WedgeTheory.wedge 2 q (ddcForm v hv) β) =
      topIntegral R A h1 (WedgeTheory.wedge 1 (q + 1) (dcForm v hv) (d ℝ (En n) M q β)) := by
    have e1 := topIntegral_d R A h0 (WedgeTheory.wedge 1 q (dcForm v hv) β)
    have e2 : topIntegral R A h0 (d ℝ (En n) M (1 + q) (WedgeTheory.wedge 1 q (dcForm v hv) β)) =
        topIntegral R A h (WedgeTheory.wedge 2 q (ddcForm v hv) β) +
          (-1) * topIntegral R A h1 (WedgeTheory.wedge 1 (q + 1) (dcForm v hv)
            (d ℝ (En n) M q β)) := by
      have e3 : topIntegral R A h1 (WedgeTheory.wedge 1 (q + 1) (dcForm v hv) (d ℝ (En n) M q β)) =
          topIntegral R A h (castForm n M (h1.trans h.symm)
            (WedgeTheory.wedge 1 (q + 1) (dcForm v hv) (d ℝ (En n) M q β))) :=
        topIntegral_eq R A h1 h _ _ fun x ↦ by rw [formAt_castForm]; rfl
      rw [e3, ← topIntegral_smul, ← topIntegral_add]
      refine topIntegral_eq R A h0 h _ _ fun x ↦ ?_
      rw [formAt_d_wedge, formAt_add, formAt_smul, formAt_castForm, formAt_wedge, formAt_wedge,
        pow_one]
      rfl
    rw [e1] at e2; linarith
  -- the complex structure
  have k2 : topIntegral R A h1 (WedgeTheory.wedge 1 (q + 1) (dcForm v hv) (d ℝ (En n) M q β)) =
      topIntegral R A h3
        (WedgeTheory.wedge (0 + 1) (q + 1) (d ℝ (En n) M 0 (zeroForm v hv)) γ) := by
    refine topIntegral_eq R A h1 h3 _ _ fun x ↦ ?_
    rw [formAt_wedge, formAt_wedge]
    have e1 := apply_smul_topFrame R h1 ((formAt (dcForm v hv).val x).toAlternatingMap.wedgeFin
      (formAt (d ℝ (En n) M q β).val x).toAlternatingMap) (c := I) (by simp)
    rw [wedgeFin_eq_wedgeVal, wedgeFin_eq_wedgeVal] at e1
    refine e1.symm.trans ?_
    have e2 : (⇑(formAt (d ℝ (En n) M 0 (zeroForm v hv)).val x) : (Fin (0 + 1) → En n) → ℝ) =
        fun w ↦ formAt (dcForm v hv).val x (fun i ↦ I • w i) := by
      funext w; exact (formAt_dcForm_I hv x w).symm
    have e3 : (⇑(formAt γ.val x) : (Fin (q + 1) → En n) → ℝ) =
        fun w ↦ formAt (d ℝ (En n) M q β).val x (fun i ↦ I • w i) := by
      funext w; exact formAt_rotateForm I _ x w
    rw [e2, e3]
    rfl
  -- second integration by parts
  have k3 :
      topIntegral R A h3 (WedgeTheory.wedge (0 + 1) (q + 1) (d ℝ (En n) M 0 (zeroForm v hv)) γ) =
        - topIntegral R A h' (mulForm v hv (ddcAdjoint β)) := by
    have e1 := topIntegral_d R A h2 (WedgeTheory.wedge 0 (q + 1) (zeroForm v hv) γ)
    have e2 : topIntegral R A h2 (d ℝ (En n) M (0 + (q + 1))
      (WedgeTheory.wedge 0 (q + 1) (zeroForm v hv) γ)) =
        topIntegral R A h3 (WedgeTheory.wedge (0 + 1) (q + 1) (d ℝ (En n) M 0 (zeroForm v hv)) γ) +
          topIntegral R A h' (mulForm v hv (ddcAdjoint β)) := by
      have e3 : topIntegral R A h' (mulForm v hv (ddcAdjoint β)) =
          topIntegral R A h3 (castForm n M (h'.trans h3.symm) (mulForm v hv (ddcAdjoint β))) :=
        topIntegral_eq R A h' h3 _ _ fun x ↦ by rw [formAt_castForm]; rfl
      rw [e3, ← topIntegral_add]
      refine topIntegral_eq R A h2 h3 _ _ fun x ↦ ?_
      rw [formAt_d_wedge, formAt_add, formAt_castForm, formAt_wedge, formAt_mulForm, pow_zero,
        one_mul]
      congr 1
      have e4 : (⇑(formAt (zeroForm v hv).val x) : (Fin 0 → En n) → ℝ) = fun _ ↦ v x * 1 := by
        funext w; rw [formAt_zeroForm, mul_one]
      rw [e4]
      refine (wedgeVal_smul_left 0 (q + 1 + 1) (v x) (fun _ ↦ 1) _ _).trans ?_
      congr 1
      refine (wedgeVal_one_left (q + 1 + 1) (formAt (d ℝ (En n) M (q + 1) γ).val x) _).trans ?_
      change formAt (ddcAdjoint β).val x _ = _
      congr 1
      funext i
      simp only [topFrame, Function.comp]
      congr 1
      apply Fin.ext; simp
    rw [e1] at e2; linarith
  rw [k1, k2, k3]

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
