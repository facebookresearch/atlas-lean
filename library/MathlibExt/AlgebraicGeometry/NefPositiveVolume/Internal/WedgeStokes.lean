/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.ManifoldForms

/-!
# Wedge products, exterior derivatives and Stokes' theorem on a complex manifold

The Leibniz rule for the exterior derivative of a wedge product (`formAt_d_wedge`), the integral
`topIntegral` of forms whose degree equals the real dimension, and its invariance: in complex
dimension `n > 0` the integrals of `α ^ n` and of `α ^ (n - 1) ∧ β` for closed two-forms do not
change when an exact form is added to `α` (`topIntegral_wedgePower_add_exact`,
`topIntegral_mixedPower_add_exact`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]

theorem formAt_castForm {p q : ℕ} (h : p = q) (α : Forms n M p) (x : M) (v : Fin q → En n) :
    formAt (castForm n M h α).val x v = formAt α.val x (v ∘ Fin.cast h) := by
  subst h; rfl

private theorem castForm_add {p q : ℕ} (h : p = q) (α β : Forms n M p) :
    castForm n M h (α + β) = castForm n M h α + castForm n M h β := by subst h; rfl

private theorem castForm_smul {p q : ℕ} (h : p = q) (c : ℝ) (α : Forms n M p) :
    castForm n M h (c • α) = c • castForm n M h α := by subst h; rfl

variable [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_add {p : ℕ} (α β : Forms n M p) (x : M) (v : Fin p → En n) :
    formAt (α + β).val x v = formAt α.val x v + formAt β.val x v := rfl

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_smul {p : ℕ} (c : ℝ) (α : Forms n M p) (x : M) (v : Fin p → En n) :
    formAt (c • α).val x v = c * formAt α.val x v := rfl

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_zero {p : ℕ} (x : M) (v : Fin p → En n) :
    formAt (0 : Forms n M p).val x v = 0 := rfl

variable [WedgeTheory n M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_wedge {p q : ℕ} (α : Forms n M p) (β : Forms n M q) (x : M)
    (v : Fin (p + q) → En n) :
    formAt (WedgeTheory.wedge p q α β).val x v = wedgeVal p q (formAt α.val x) (formAt β.val x) v :=
  WedgeTheory.value p q α β x v

omit [ExteriorTheory ℝ (En n) M] in
theorem chart_wedge {p q : ℕ} (α : Forms n M p) (β : Forms n M q) {a : M} {z : En n}
    (hz : z ∈ (realChart n a).target) (v : Fin (p + q) → En n) :
    chartForm ℝ (En n) M (WedgeTheory.wedge p q α β).val a z v =
      wedgeVal p q (chartForm ℝ (En n) M α.val a z) (chartForm ℝ (En n) M β.val a z) v := by
  rw [chartForm_eq _ hz, chartForm_eq _ hz, chartForm_eq _ hz]
  exact formAt_wedge α β _ _

theorem formAt_d_wedge {p q : ℕ} (α : Forms n M p) (β : Forms n M q) (x : M)
    (v : Fin (p + q + 1) → En n) :
    formAt (d ℝ (En n) M (p + q) (WedgeTheory.wedge p q α β)).val x v =
      wedgeVal (p + 1) q (formAt (d ℝ (En n) M p α).val x) (formAt β.val x)
        (v ∘ Fin.cast (by omega)) +
      (-1) ^ p * wedgeVal p (q + 1) (formAt α.val x) (formAt (d ℝ (En n) M q β).val x) v := by
  rw [formAt_d_altSum]
  have ha : HasFDerivAt (chartForm ℝ (En n) M α.val x) _ (realChart n x x) :=
    ((chartForm_contDiffAt α (mem_extChartAt_target x)).differentiableAt (by simp)).hasFDerivAt
  have hb : HasFDerivAt (chartForm ℝ (En n) M β.val x) _ (realChart n x x) :=
    ((chartForm_contDiffAt β (mem_extChartAt_target x)).differentiableAt (by simp)).hasFDerivAt
  have hw : HasFDerivAt (chartForm ℝ (En n) M (WedgeTheory.wedge p q α β).val x)
    _ (realChart n x x) :=
    ((chartForm_contDiffAt (WedgeTheory.wedge p q α β) (mem_extChartAt_target x)).differentiableAt
      (by simp)).hasFDerivAt
  have key : ∀ u (w : Fin (p + q) → En n),
      fderiv ℝ (chartForm ℝ (En n) M (WedgeTheory.wedge p q α β).val x) (realChart n x x) u w =
        wedgeVal p q (fderiv ℝ (chartForm ℝ (En n) M α.val x) (realChart n x x) u)
            (formAt β.val x) w +
          wedgeVal p q (formAt α.val x)
            (fderiv ℝ (chartForm ℝ (En n) M β.val x) (realChart n x x) u) w := by
    intro u w
    obtain ⟨L, hL, hLu⟩ := hasFDerivAt_wedgeVal ha hb w
    have h1 : HasFDerivAt (fun y ↦ chartForm ℝ (En n) M (WedgeTheory.wedge p q α β).val x y w)
        ((ContinuousAlternatingMap.apply ℝ (En n) ℝ w).comp
          (fderiv ℝ (chartForm ℝ (En n) M (WedgeTheory.wedge p q α β).val x) (realChart n x x)))
        (realChart n x x) := (ContinuousAlternatingMap.apply ℝ (En n) ℝ w).hasFDerivAt.comp _ hw
    have h2 : (fun y ↦ chartForm ℝ (En n) M (WedgeTheory.wedge p q α β).val x y w)
        =ᶠ[𝓝 (realChart n x x)] fun y ↦
          wedgeVal p q (chartForm ℝ (En n) M α.val x y) (chartForm ℝ (En n) M β.val x y) w := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, En n)) x] with y hy
        using chart_wedge α β hy w
    have h3 := (hL.congr_of_eventuallyEq h2).unique h1
    have h4 := congrArg (fun T : En n →L[ℝ] ℝ ↦ T u) h3
    simp only [hLu, chartForm_self] at h4
    exact h4.symm
  simp only [key]
  rw [altSum_wedgeVal]
  congr 2
  · funext w; rw [formAt_d_altSum]
  · congr 1
    funext w; rw [formAt_d_altSum]

private theorem formAt_d_wedge_closed_right {p q : ℕ} (α : Forms n M p) (β : Forms n M q)
    (hβ : d ℝ (En n) M q β = 0) (x : M) (v : Fin (p + q + 1) → En n) :
    formAt (d ℝ (En n) M (p + q) (WedgeTheory.wedge p q α β)).val x v =
      wedgeVal (p + 1) q (formAt (d ℝ (En n) M p α).val x) (formAt β.val x)
        (v ∘ Fin.cast (by omega)) := by
  rw [formAt_d_wedge, hβ]
  have : (fun w ↦ formAt (0 : Forms n M (q + 1)).val x w) = fun _ ↦ (0 : ℝ) := by
    funext w; exact formAt_zero x w
  rw [show (⇑(formAt (0 : Forms n M (q + 1)).val x)) = fun _ ↦ (0 : ℝ) from this,
    wedgeVal_zero_right]
  ring

private theorem formAt_d_wedge_closed_left {p q : ℕ} (α : Forms n M p) (β : Forms n M q)
    (hα : d ℝ (En n) M p α = 0) (x : M) (v : Fin (p + q + 1) → En n) :
    formAt (d ℝ (En n) M (p + q) (WedgeTheory.wedge p q α β)).val x v =
      (-1) ^ p * wedgeVal p (q + 1) (formAt α.val x) (formAt (d ℝ (En n) M q β).val x) v := by
  rw [formAt_d_wedge, hα]
  have : (fun w ↦ formAt (0 : Forms n M (p + 1)).val x w) = fun _ ↦ (0 : ℝ) := by
    funext w; exact formAt_zero x w
  rw [show (⇑(formAt (0 : Forms n M (p + 1)).val x)) = fun _ ↦ (0 : ℝ) from this,
    wedgeVal_zero_left]
  ring

private theorem d_wedge_closed {p q : ℕ} {α : Forms n M p} {β : Forms n M q}
    (hα : d ℝ (En n) M p α = 0) (hβ : d ℝ (En n) M q β = 0) :
    d ℝ (En n) M (p + q) (WedgeTheory.wedge p q α β) = 0 := by
  refine forms_ext fun x v ↦ ?_
  rw [formAt_d_wedge_closed_left α β hα, hβ]
  have : (fun w ↦ formAt (0 : Forms n M (q + 1)).val x w) = fun _ ↦ (0 : ℝ) := by
    funext w; exact formAt_zero x w
  rw [show (⇑(formAt (0 : Forms n M (q + 1)).val x)) = fun _ ↦ (0 : ℝ) from this,
    wedgeVal_zero_right,
    formAt_zero]
  ring

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_unit (x : M) (v : Fin 0 → En n) :
    formAt (WedgeTheory.unit : Forms n M 0).val x v = 1 := by
  have := WedgeTheory.unit_value (n := n) (M := M) x
  rw [Subsingleton.elim v (fun i : Fin 0 ↦ Fin.elim0 i)]
  exact this

private theorem d_unit : d ℝ (En n) M 0 (WedgeTheory.unit : Forms n M 0) = 0 := by
  refine forms_ext fun x v ↦ ?_
  rw [formAt_d_altSum, formAt_zero, altSum]
  have h : chartForm ℝ (En n) M (WedgeTheory.unit : Forms n M 0).val x =ᶠ[𝓝 (realChart n x x)]
      fun _ ↦ chartForm ℝ (En n) M (WedgeTheory.unit : Forms n M 0).val x (realChart n x x) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, En n)) x] with y hy
    ext w
    rw [chartForm_eq _ hy, chartForm_eq _ (mem_extChartAt_target x)]
    exact (formAt_unit _ _).trans (formAt_unit _ _).symm
  rw [h.fderiv_eq]
  simp

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_wedgePower_succ (α : Forms n M 2) (p : ℕ) (x : M) (v : Fin (2 * (p + 1)) → En n) :
    formAt (wedgePower n M α (p + 1)).val x v =
      wedgeVal (2 * p) 2 (formAt (wedgePower n M α p).val x) (formAt α.val x) v :=
  formAt_wedge (wedgePower n M α p) α x v

private theorem d_wedgePower {α : Forms n M 2} (hα : d ℝ (En n) M 2 α = 0) (p : ℕ) :
    d ℝ (En n) M (2 * p) (wedgePower n M α p) = 0 := by
  induction p with
  | zero => exact d_unit
  | succ p ih => exact d_wedge_closed ih hα

private theorem exists_primitive {α : Forms n M 2} (hα : d ℝ (En n) M 2 α = 0) (θ : Forms n M 1)
    (k : ℕ) :
    ∃ Θ : Forms n M (2 * k + 1), ∀ (x : M) (v : Fin (2 * k + 1 + 1) → En n),
      formAt (wedgePower n M (α + d ℝ (En n) M 1 θ) (k + 1)).val x v =
        formAt (wedgePower n M α (k + 1)).val x v +
          formAt (d ℝ (En n) M (2 * k + 1) Θ).val x v := by
  have hdd : d ℝ (En n) M 2 (α + d ℝ (En n) M 1 θ) = 0 := by
    rw [map_add, hα, zero_add]
    exact Subtype.ext (ExteriorTheory.square_zero 1 θ)
  induction k with
  | zero =>
    refine ⟨θ, fun x v ↦ ?_⟩
    rw [formAt_wedgePower_succ, formAt_wedgePower_succ]
    have h1 : ∀ β : Forms n M 2,
        (⇑(formAt (wedgePower n M β 0).val x) : (Fin (2 * 0) → En n) → ℝ) = fun _ ↦ 1 := by
      intro β; funext w; exact formAt_unit x w
    have h2 : (⇑(formAt (α + d ℝ (En n) M 1 θ).val x) : (Fin 2 → En n) → ℝ) =
      fun w ↦ formAt α.val x w + formAt (d ℝ (En n) M 1 θ).val x w := rfl
    rw [h1, h1, h2]
    refine (wedgeVal_add_right (2 * 0) 2 _ _ _ v).trans ?_
    congr 1
    refine (wedgeVal_one_left 2 (formAt (d ℝ (En n) M 1 θ).val x) v).trans ?_
    congr 1
    funext i; congr 1; apply Fin.ext; simp
  | succ k ih =>
    obtain ⟨Θ, hΘ⟩ := ih
    refine ⟨(WedgeTheory.wedge (2 * k + 1) 2 Θ (α + d ℝ (En n) M 1 θ) : Forms n M (2 * k + 1 + 2)) +
      (WedgeTheory.wedge (2 * (k + 1)) 1 (wedgePower n M α (k + 1)) θ :
        Forms n M (2 * (k + 1) + 1)), fun x v ↦ ?_⟩
    rw [formAt_wedgePower_succ, formAt_wedgePower_succ, map_add]
    have h1 := formAt_d_wedge_closed_right Θ (α + d ℝ (En n) M 1 θ) hdd x v
    have h2 := formAt_d_wedge_closed_left (wedgePower n M α (k + 1)) θ (d_wedgePower hα (k + 1)) x v
    have h3 : formAt (d ℝ (En n) M (2 * k + 1 + 2)
        (WedgeTheory.wedge (2 * k + 1) 2 Θ (α + d ℝ (En n) M 1 θ)) +
        d ℝ (En n) M (2 * (k + 1) + 1) (WedgeTheory.wedge (2 * (k + 1)) 1
          (wedgePower n M α (k + 1)) θ)).val x v =
      wedgeVal (2 * k + 1 + 1) 2 (formAt (d ℝ (En n) M (2 * k + 1) Θ).val x)
        (formAt (α + d ℝ (En n) M 1 θ).val x) v +
      wedgeVal (2 * (k + 1)) 2 (formAt (wedgePower n M α (k + 1)).val x)
        (formAt (d ℝ (En n) M 1 θ).val x) v := by
      refine (congrArg₂ (· + ·) h1 h2).trans ?_
      congr 1
      rw [pow_mul]; simp
    refine Eq.trans ?_ (congrArg _ h3.symm)
    have h4 : (⇑(formAt (wedgePower n M (α + d ℝ (En n) M 1 θ) (k + 1)).val x) :
        (Fin (2 * (k + 1)) → En n) → ℝ) = fun w ↦ formAt (wedgePower n M α (k + 1)).val x w +
          formAt (d ℝ (En n) M (2 * k + 1) Θ).val x w := by
      funext w; exact hΘ x w
    rw [h4, wedgeVal_add_left]
    have h5 : (⇑(formAt (α + d ℝ (En n) M 1 θ).val x) : (Fin 2 → En n) → ℝ) =
      fun w ↦ formAt α.val x w + formAt (d ℝ (En n) M 1 θ).val x w := rfl
    have h6 : wedgeVal (2 * (k + 1)) 2 (formAt (wedgePower n M α (k + 1)).val x)
        (formAt (α + d ℝ (En n) M 1 θ).val x) v =
        wedgeVal (2 * (k + 1)) 2 (formAt (wedgePower n M α (k + 1)).val x) (formAt α.val x) v +
        wedgeVal (2 * (k + 1)) 2 (formAt (wedgePower n M α (k + 1)).val x)
          (formAt (d ℝ (En n) M 1 θ).val x) v := by rw [h5, wedgeVal_add_right]
    refine (congrArg (· + _) h6).trans ?_
    exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))

section Integrals

variable (R : RealCoordinateMap n) (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

-- The integral of a smooth global form whose degree `p` equals the real dimension `n * 2`.
def topIntegral {p : ℕ} (h : p = n * 2) (α : Forms n M p) : ℝ := integral n M R A (castForm n M h α)

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [WedgeTheory n M] in
theorem topIntegral_add {p : ℕ} (h : p = n * 2) (α β : Forms n M p) :
    topIntegral R A h (α + β) = topIntegral R A h α + topIntegral R A h β := by
  rw [topIntegral, castForm_add, IntegrationTheory.add]; rfl

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [WedgeTheory n M] in
theorem topIntegral_smul {p : ℕ} (h : p = n * 2) (c : ℝ) (α : Forms n M p) :
    topIntegral R A h (c • α) = c * topIntegral R A h α := by
  rw [topIntegral, castForm_smul, IntegrationTheory.smul]; rfl

omit [IsManifold 𝓘(ℂ, En n) ∞ M] [WedgeTheory n M] in
theorem topIntegral_d {p : ℕ} (h : p + 1 = n * 2) (α : Forms n M p) :
    topIntegral R A h (d ℝ (En n) M p α) = 0 := IntegrationTheory.stokes p h α

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] [IntegrationTheory n M R A] in
private theorem topIntegral_congr {p q : ℕ} (h : p = n * 2) (h' : q = n * 2) (α : Forms n M p)
    (β : Forms n M q)
    (hαβ : ∀ x (v : Fin q → En n), formAt α.val x (v ∘ Fin.cast (h.trans h'.symm)) =
      formAt β.val x v) :
    topIntegral R A h α = topIntegral R A h' β := by
  rw [topIntegral, topIntegral]
  congr 1
  refine forms_ext fun x v ↦ ?_
  rw [formAt_castForm, formAt_castForm, ← hαβ]
  rfl

theorem topIntegral_wedgePower_add_exact {α : Forms n M 2} (hα : d ℝ (En n) M 2 α = 0)
    (θ : Forms n M 1) {k : ℕ} (h : 2 * (k + 1) = n * 2) :
    topIntegral R A h (wedgePower n M (α + d ℝ (En n) M 1 θ) (k + 1)) =
      topIntegral R A h (wedgePower n M α (k + 1)) := by
  obtain ⟨Θ, hΘ⟩ := exists_primitive hα θ k
  have h1 := topIntegral_d R A (p := 2 * k + 1) h Θ
  have h2 : (wedgePower n M (α + d ℝ (En n) M 1 θ) (k + 1) : Forms n M (2 * (k + 1))) =
      wedgePower n M α (k + 1) + (d ℝ (En n) M (2 * k + 1) Θ : Forms n M (2 * k + 1 + 1)) :=
    forms_ext hΘ
  rw [h2, topIntegral_add]
  exact (congrArg _ h1).trans (add_zero _)

-- The form `α ^ k ∧ β` of degree `2 * k + 2`, for two-forms `α` and `β`.
def mixedPower (k : ℕ) (α β : Forms n M 2) : Forms n M (2 * k + 2) :=
  WedgeTheory.wedge (2 * k) 2 (wedgePower n M α k) β

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem formAt_mixedPower (k : ℕ) (α β : Forms n M 2) (x : M) (v : Fin (2 * k + 2) → En n) :
    formAt (mixedPower k α β).val x v = wedgeVal (2 * k) 2 (formAt (wedgePower n M α k).val x)
      (formAt β.val x) v :=
  formAt_wedge _ _ x v

theorem topIntegral_mixedPower_exact {α : Forms n M 2} (hα : d ℝ (En n) M 2 α = 0)
    (θ : Forms n M 1) {k : ℕ} (h : 2 * k + 2 = n * 2) :
    topIntegral R A h (mixedPower k α (d ℝ (En n) M 1 θ)) = 0 := by
  have h1 := topIntegral_d R A (p := 2 * k + 1) h
    (WedgeTheory.wedge (2 * k) 1 (wedgePower n M α k) θ)
  rw [← h1]
  refine congrArg _ (forms_ext fun x v ↦ ?_)
  rw [formAt_mixedPower]
  have h2 := formAt_d_wedge_closed_left (wedgePower n M α k) θ (d_wedgePower hα k) x v
  refine Eq.trans ?_ h2.symm
  rw [pow_mul]; simp

theorem topIntegral_mixedPower_add_exact {α β : Forms n M 2} (hα : d ℝ (En n) M 2 α = 0)
    (hβ : d ℝ (En n) M 2 β = 0) (θ : Forms n M 1) {k : ℕ} (h : 2 * k + 2 = n * 2) :
    topIntegral R A h (mixedPower k (α + d ℝ (En n) M 1 θ) β) =
      topIntegral R A h (mixedPower k α β) := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨Θ, hΘ⟩ := exists_primitive hα θ k
    have h1 := topIntegral_d R A (p := 2 * k + 1 + 2) h (WedgeTheory.wedge (2 * k + 1) 2 Θ β)
    have h2 : mixedPower (k + 1) (α + d ℝ (En n) M 1 θ) β = mixedPower (k + 1) α β +
        (d ℝ (En n) M (2 * k + 1 + 2) (WedgeTheory.wedge (2 * k + 1) 2 Θ β) :
          Forms n M (2 * k + 1 + 2 + 1)) := by
      refine forms_ext fun x v ↦ ?_
      rw [formAt_mixedPower]
      have h3 := formAt_d_wedge_closed_right Θ β hβ x v
      have h4 : (⇑(formAt (wedgePower n M (α + d ℝ (En n) M 1 θ) (k + 1)).val x) :
          (Fin (2 * (k + 1)) → En n) → ℝ) = fun w ↦ formAt (wedgePower n M α (k + 1)).val x w +
          formAt (d ℝ (En n) M (2 * k + 1) Θ).val x w := by
        funext w; exact hΘ x w
      rw [h4, wedgeVal_add_left]
      exact congrArg₂ (· + ·) (formAt_mixedPower (k + 1) α β x v).symm h3.symm
    rw [h2, topIntegral_add]
    exact (congrArg _ h1).trans (add_zero _)

theorem topIntegral_closed_wedge_d {q : ℕ} {α : Forms n M 2} (hα : d ℝ (En n) M 2 α = 0)
    (γ : Forms n M q) (h : 2 + (q + 1) = n * 2) :
    topIntegral R A h (WedgeTheory.wedge 2 (q + 1) α (d ℝ (En n) M q γ)) = 0 := by
  have h' : 2 + q + 1 = n * 2 := by omega
  rw [← topIntegral_d R A h' (WedgeTheory.wedge 2 q α γ)]
  refine topIntegral_congr R A h h' _ _ fun x v ↦ ?_
  rw [formAt_d_wedge_closed_left α γ hα, formAt_wedge]
  norm_num

end Integrals

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
