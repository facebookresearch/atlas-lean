/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.CurrentConstruct

/-!
# Kähler currents from a lower bound on nonnegative forms

On a compact Hausdorff complex manifold of positive dimension, under `ExteriorTheory`,
`WedgeTheory`, `IntegrationTheory` and `CurrentDifferentialTheory`, let `α` be a closed real
two-form, `θ` a one-form, `η` of type (1,1) and `μ₀` a positive top form. Suppose for fixed `ε` and
`C ≥ 0` that `ε ∫ η ∧ β ≤ ∫ (α + dθ) ∧ β + s C` for every `β` satisfying `IsWedgeNonneg` and every
`s` with `|ddcAdjoint β| ≤ s μ₀`. Then a closed (1,1)-current `T` representing `α` satisfies
`ε ∫ η ∧ β ≤ T β` on that cone (`exists_current`).

This is a form of the duality of A. Lamari, *Courants kählériens et surfaces compactes*, Ann. Inst.
Fourier 49 (1999), Lemme 3.3, where the lower bound is needed only for `ddcAdjoint β = 0`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals AnalyticCurrents
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
private theorem castFormLinear_eq {p q : ℕ} (h : p = q) (α : Forms n M p) :
    castFormLinear n M h α = castForm n M h α := by subst h; rfl

omit [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem d_cast_d {p q : ℕ} (h : p + 1 = q) (γ : Forms n M p) :
    d ℝ (En n) M q (castForm n M h (d ℝ (En n) M p γ)) = 0 := by
  subst h
  exact Subtype.ext (ExteriorTheory.square_zero p γ)

private theorem d_rotateForm_cast {p q r : ℕ} (h₂ : p = q) (h₁ : q + 1 = r) (h₃ : p + 1 = r) (c : ℂ)
    (γ : Forms n M p) : castForm n M h₁ (d ℝ (En n) M q (rotateForm c (castForm n M h₂ γ))) =
      castForm n M h₃ (d ℝ (En n) M p (rotateForm c γ)) := by
  subst h₂; rfl

-- The adjoint of `d dᶜ` as a linear map.
private def ddcAdjointL {q : ℕ} : Forms n M q →ₗ[ℝ] Forms n M (q + 1 + 1) :=
  (d ℝ (En n) M (q + 1)) ∘ₗ (rotateFormL I) ∘ₗ (d ℝ (En n) M q)

variable [WedgeTheory n M] (R : RealCoordinateMap n) (A : IntegrationAtlas n M)
  [IntegrationTheory n M R A]

-- The linear functional `γ ↦ ∫ α ∧ γ` on the smooth forms of complementary degree to `α`.
def wedgeIntegralL {r q : ℕ} (hq : r + q = n * 2) (α : Forms n M r) : Forms n M q →ₗ[ℝ] ℝ where
  toFun γ := topIntegral R A hq (WedgeTheory.wedge r q α γ)
  map_add' γ γ' := by
    rw [← topIntegral_add]
    refine topIntegral_eq R A hq hq _ _ fun x ↦ ?_
    rw [formAt_add, formAt_wedge, formAt_wedge, formAt_wedge, ← wedgeVal_add_right]
    rfl
  map_smul' c γ := by
    rw [RingHom.id_apply, smul_eq_mul, ← topIntegral_smul]
    refine topIntegral_eq R A hq hq _ _ fun x ↦ ?_
    rw [formAt_smul, formAt_wedge, formAt_wedge, ← wedgeVal_smul_right]
    rfl

theorem wedgeIntegralL_apply {r q : ℕ} (hq : r + q = n * 2) (α : Forms n M r) (γ : Forms n M q) :
    wedgeIntegralL R A hq α γ = topIntegral R A hq (WedgeTheory.wedge r q α γ) := rfl

private theorem wedgeIntegralL_exact {q q' : ℕ} (hq : 2 + q = n * 2) (h1 : q + 1 = q')
    (hq' : 1 + q' = n * 2) (θ : Forms n M 1) (β : Forms n M q) :
    wedgeIntegralL R A hq' θ (castForm n M h1 (d ℝ (En n) M q β)) =
      wedgeIntegralL R A hq (d ℝ (En n) M 1 θ) β := by
  subst h1
  have h0 : 1 + q + 1 = n * 2 := by omega
  have e1 := topIntegral_d R A h0 (WedgeTheory.wedge 1 q θ β)
  have e2 : topIntegral R A h0 (d ℝ (En n) M (1 + q) (WedgeTheory.wedge 1 q θ β)) =
      topIntegral R A hq (WedgeTheory.wedge 2 q (d ℝ (En n) M 1 θ) β) +
        (-1) * topIntegral R A hq' (WedgeTheory.wedge 1 (q + 1) θ (d ℝ (En n) M q β)) := by
    have e3 := topIntegral_cast R A hq' hq
      (WedgeTheory.wedge 1 (q + 1) θ (d ℝ (En n) M q β) : Forms n M (1 + (q + 1)))
    rw [← e3, ← topIntegral_smul, ← topIntegral_add]
    refine topIntegral_eq R A h0 hq _ _ fun x ↦ ?_
    rw [formAt_d_wedge, formAt_add, formAt_smul, formAt_castForm, formAt_wedge, formAt_wedge,
      pow_one]
    rfl
  rw [wedgeIntegralL_apply, wedgeIntegralL_apply]
  change topIntegral R A hq' (WedgeTheory.wedge 1 (q + 1) θ (d ℝ (En n) M q β)) = _
  rw [e1] at e2; linarith

private theorem wedgeIntegralL_closed {q q' : ℕ} (h1 : q + 1 = q') (hq' : 2 + q' = n * 2)
    {α : Forms n M 2} (hα : d ℝ (En n) M 2 α = 0) (γ : Forms n M q) :
    wedgeIntegralL R A hq' α (castForm n M h1 (d ℝ (En n) M q γ)) = 0 := by
  subst h1
  exact topIntegral_closed_wedge_d R A hα γ hq'

private theorem OneOne.rot {B : TwoForm n} (hB : OneOne B) {c : ℂ} (hc : Complex.normSq c = 1)
    (u w : En n) : B ![c • u, c • w] = B ![u, w] := by
  have h1 := hB.left u w
  have h2 := hB u w
  rw [Complex.normSq_apply] at hc
  rw [smul_complex c u, smul_complex c w, B.vecCons_add, two_add_right, two_add_right,
    B.vecCons_smul, B.vecCons_smul, B.vecCons_smul, B.vecCons_smul, two_smul_right, two_smul_right,
    two_smul_right, two_smul_right, h1, h2]
  simp only [smul_eq_mul]
  linear_combination B ![u, w] * hc

include R in
private theorem wedgeVal_rot {q : ℕ} (hq : 2 + q = n * 2) {B : TwoForm n} (hB : OneOne B)
    (b : En n [⋀^Fin q]→L[ℝ] ℝ) {c : ℂ} (hc : Complex.normSq c = 1) :
    wedgeVal 2 q B (fun v ↦ b (fun i ↦ c • v i)) (topFrame hq) =
      wedgeVal 2 q B b (topFrame hq) := by
  have e1 := apply_smul_topFrame R hq (B.toAlternatingMap.wedgeFin b.toAlternatingMap) hc
  rw [wedgeFin_eq_wedgeVal, wedgeFin_eq_wedgeVal] at e1
  refine Eq.trans ?_ e1
  have e2 : (⇑B : (Fin 2 → En n) → ℝ) = fun v ↦ B (fun i ↦ c • v i) := by
    funext v
    have e3 : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    have e4 : (fun i ↦ c • v i) = ![c • v 0, c • v 1] := by funext i; fin_cases i <;> rfl
    rw [e4, hB.rot hc, ← e3]
  conv_lhs => rw [e2]
  rfl

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M]
  [WedgeTheory n M] in
include R in
private theorem wedgeVal_rotation {q : ℕ} (hq : 2 + q = n * 2) {β γ : Forms n M q} {t : ℝ}
    (hγ : γ.val = rotation n M q t β) (x : M) {B : TwoForm n} (hB : OneOne B) :
    wedgeVal 2 q B (formAt γ.val x) (topFrame hq) =
      wedgeVal 2 q B (formAt β.val x) (topFrame hq) := by
  set c : ℂ := ⟨Real.cos t, Real.sin t⟩ with hc
  have hc1 : Complex.normSq c = 1 := by
    rw [Complex.normSq_apply]
    have := Real.cos_sq_add_sin_sq t
    simp only [hc]; nlinarith
  have hev : ∀ v : Fin q → En n, formAt γ.val x v = formAt β.val x fun i ↦ c • v i := by
    intro v
    rw [hγ]
    change (β.val _) _ = (β.val _) _
    congr 1
    funext i
    change Real.cos t • v i + Real.sin t • (I • v i) = c • v i
    rw [smul_complex c (v i)]
  have e : (⇑(formAt γ.val x) : (Fin q → En n) → ℝ) = fun v ↦ formAt β.val x fun i ↦ c • v i := by
    funext v; exact hev v
  rw [e]; exact wedgeVal_rot R hq hB _ hc1

private theorem typeOneOne_of_lower [CompactSpace M] (hq : 2 + (n * 2 - 2) = n * 2)
    {η : Forms n M 2} (hη : ∀ x, OneOne (formAt η.val x)) {ε : ℝ} (T : Current n M 2)
    (hTl : ∀ β : Forms n M (n * 2 - 2), IsWedgeNonneg hq β →
      ε * wedgeIntegralL R A hq η β ≤ T.functional β) : IsTypeOneOneCurrent n M T := by
  intro β γ t hγ
  have hzero := fun x (B : TwoForm n) (hB : OneOne B) ↦ wedgeVal_rotation R hq hγ x hB
  have key : ∀ β' γ' : Forms n M (n * 2 - 2), (∀ x (B : TwoForm n), OneOne B →
      wedgeVal 2 (n * 2 - 2) B (formAt γ'.val x) (topFrame hq) =
        wedgeVal 2 (n * 2 - 2) B (formAt β'.val x) (topFrame hq)) →
      T.functional β' ≤ T.functional γ' := by
    intro β' γ' hz
    have hw : ∀ x (B : TwoForm n), OneOne B →
        wedgeVal 2 (n * 2 - 2) B (formAt (γ' + (-1 : ℝ) • β').val x) (topFrame hq) = 0 := by
      intro x B hB
      have e : (⇑(formAt (γ' + (-1 : ℝ) • β').val x) : (Fin (n * 2 - 2) → En n) → ℝ) =
        fun w ↦ formAt γ'.val x w + (-1) * formAt β'.val x w := rfl
      rw [e, wedgeVal_add_right, wedgeVal_smul_right, hz x B hB]; ring
    have h1 := hTl (γ' + (-1 : ℝ) • β') fun x B hB ↦ (hw x B hB.1).ge
    have h2 : wedgeIntegralL R A hq η (γ' + (-1 : ℝ) • β') = 0 := by
      have h4 : topIntegral R A hq (WedgeTheory.wedge 2 (n * 2 - 2) η (γ' + (-1 : ℝ) • β')) =
          topIntegral R A hq ((0 : ℝ) • WedgeTheory.wedge 2 (n * 2 - 2) η β') := by
        refine topIntegral_eq R A hq hq _ _ fun x ↦ ?_
        rw [formAt_smul, zero_mul, formAt_wedge]; exact hw x _ (hη x)
      rw [wedgeIntegralL_apply, h4, topIntegral_smul, zero_mul]
    rw [h2, mul_zero, map_add, map_smul, smul_eq_mul] at h1
    linarith
  exact le_antisymm (key γ β fun x B hB ↦ (hzero x B hB).symm) (key β γ hzero)

variable [T2Space M] [CompactSpace M] [CurrentDifferentialTheory n M]

theorem exists_current (hn : 0 < n) (hq : 2 + (n * 2 - 2) = n * 2) (hq' : n * 2 - 2 + 1 + 1 = n * 2)
    (α : ClosedTwoForms n M) (η : Forms n M 2) (hη : ∀ x, OneOne (formAt η.val x)) (θ : Forms n M 1)
    {p : ℕ} (h : p = n * 2) (μ₀ : Forms n M p) (hμ₀ : ∀ x, 0 < topDensity h μ₀ x) {C ε : ℝ}
    (hC : 0 ≤ C)
    (hlow : ∀ β : Forms n M (n * 2 - 2), IsWedgeNonneg hq β → ∀ s : ℝ,
      (∀ x, |topDensity hq' (ddcAdjoint β) x| ≤ s * topDensity h μ₀ x) →
      ε * wedgeIntegralL R A hq η β ≤ wedgeIntegralL R A hq (α.val + d ℝ (En n) M 1 θ) β + s * C) :
    ∃ T : Current n M 2, IsTypeOneOneCurrent n M T ∧ IsClosedCurrent n M T ∧
      Represents n M R A hn T α ∧ ∀ β : Forms n M (n * 2 - 2), IsWedgeNonneg hq β →
      ε * wedgeIntegralL R A hq η β ≤ T.functional β := by
  have hαc : d ℝ (En n) M 2 α.val = 0 := α.property
  obtain ⟨𝒞⟩ := exists_chartCover (n := n) (M := M)
  obtain ⟨C₁, hC₁, hden⟩ := exists_topDensity_le 𝒞 R h μ₀ hμ₀
  set ζ := α.val + d ℝ (En n) M 1 θ with hζ
  have hζc : d ℝ (En n) M 2 ζ = 0 := by
    rw [hζ, map_add, hαc, zero_add]; exact Subtype.ext (ExteriorTheory.square_zero 1 θ)
  let D : Forms n M (n * 2 - 2) →ₗ[ℝ] Forms n M (n * 2) := castFormLinear n M hq' ∘ₗ ddcAdjointL
  have hD : ∀ β, D β = castForm n M hq' (ddcAdjoint β) := fun β ↦ castFormLinear_eq hq' _
  -- the extension
  obtain ⟨Ψ, hΨ, hΨl⟩ := exists_linear_sandwich {β : Forms n M (n * 2 - 2) | IsWedgeNonneg hq β}
    (fun x B _ ↦ by
      have e : (⇑(formAt (0 : Forms n M (n * 2 - 2)).val x) : (Fin (n * 2 - 2) → En n) → ℝ) =
        fun _ ↦ 0 := by funext w; exact formAt_zero x w
      rw [e, wedgeVal_zero_right])
    (fun β hβ β' hβ' x B hB ↦ by
      have e : (⇑(formAt (β + β').val x) : (Fin (n * 2 - 2) → En n) → ℝ) =
        fun w ↦ formAt β.val x w + formAt β'.val x w := rfl
      rw [e, wedgeVal_add_right]; exact add_nonneg (hβ x B hB) (hβ' x B hB))
    (fun c hc β hβ x B hB ↦ by
      have e : (⇑(formAt (c • β).val x) : (Fin (n * 2 - 2) → En n) → ℝ) =
        fun w ↦ c * formAt β.val x w := rfl
      rw [e, wedgeVal_smul_right]; exact mul_nonneg hc.le (hβ x B hB))
    D (ε • wedgeIntegralL R A hq η - wedgeIntegralL R A hq ζ) (fun y ↦ C₁ * coverNorm 𝒞 y * C)
    (fun y y' ↦ by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coverNorm_add 𝒞 y y') hC₁) hC
      linarith)
    (fun c y ↦ by rw [coverNorm_smul]; ring)
    (fun β hβ ↦ by
      have h1 := hlow β hβ (C₁ * coverNorm 𝒞 (D β)) (fun x ↦ by
        have h2 := hden rfl (D β) (coverNorm 𝒞 (D β)) (fun i z hz ↦
          (chartTopDensity_le_norm rfl (D β) _ z).trans (norm_le_coverNorm 𝒞 (D β) i hz)) x
        have h3 : topDensity (rfl : n * 2 = n * 2) (D β) x = topDensity hq' (ddcAdjoint β) x := by
          rw [hD]; exact topDensity_cast hq' rfl (ddcAdjoint β) x
        rwa [h3] at h2)
      change ε * wedgeIntegralL R A hq η β - wedgeIntegralL R A hq ζ β ≤ _
      linarith)
  -- the current of degree zero
  let Ψc : Current n M 0 := ⟨Ψ, ⟨𝒞.t.card, coverCentre 𝒞, coverCompact 𝒞, 0, C₁ * C, by positivity,
    fun i ↦ ⟨coverCompact_compact 𝒞 i, by rw [realChart_domain]; exact coverCompact_target 𝒞 i⟩,
      fun y ↦ by
      refine (hΨ y).trans (le_of_eq ?_)
      change C₁ * coverNorm 𝒞 (p := n * 2) y * C = C₁ * C * coverNorm 𝒞 (p := n * 2) y
      ring⟩, Nat.zero_le _⟩
  have h01 : 0 + 1 ≤ n * 2 := by omega
  have hΨd := CurrentDifferentialTheory.bounded (n := n) (M := M) 0 Ψc h01
  have hθq : 1 + (n * 2 - 1) = n * 2 := by omega
  obtain ⟨Cθ, hCθ, hθb⟩ := exists_form_current 𝒞 R A h μ₀ hμ₀ hθq θ
  obtain ⟨Cα, hCα, hαb⟩ := exists_form_current 𝒞 R A h μ₀ hμ₀ hq α.val
  let S₂ : Forms n M (n * 2 - 1) →ₗ[ℝ] ℝ :=
    (-1 : ℝ) • ((differentialFunctional n M Ψc h01) ∘ₗ rotateFormL I)
  let S : Current n M 1 := ⟨wedgeIntegralL R A hθq θ + S₂, isDistribution_add
    ⟨𝒞.t.card, coverCentre 𝒞, coverCompact 𝒞, 0, Cθ, hCθ, fun i ↦ ⟨coverCompact_compact 𝒞 i, by
      rw [realChart_domain]; exact coverCompact_target 𝒞 i⟩, hθb⟩
    (isDistribution_smul (-1) (isDistribution_comp_rotateFormL I hΨd)), by omega⟩
  have h12 : 1 + 1 ≤ n * 2 := by omega
  let dS := differential n M S h12
  let T : Current n M 2 := ⟨wedgeIntegralL R A hq α.val + dS.functional, isDistribution_add
    ⟨𝒞.t.card, coverCentre 𝒞, coverCompact 𝒞, 0, Cα, hCα, fun i ↦ ⟨coverCompact_compact 𝒞 i, by
      rw [realChart_domain]; exact coverCompact_target 𝒞 i⟩, hαb⟩ dS.bounded, by omega⟩
  have hTv : ∀ β, T.functional β = wedgeIntegralL R A hq ζ β + Ψ (D β) := fun β ↦ by
    have hc : n * 2 - 2 + 1 = n * 2 - 1 := by omega
    have hc2 : n * 2 - 1 + 1 = n * 2 := by omega
    have e1 : T.functional β = wedgeIntegralL R A hq α.val β +
        (-1 : ℝ) ^ (1 + 1) * (wedgeIntegralL R A hθq θ (castFormLinear n M hc (d ℝ (En n) M _ β)) +
          (-1 : ℝ) * ((-1 : ℝ) ^ (0 + 1) * Ψ (castFormLinear n M hc2 (d ℝ (En n) M _
            (rotateForm I (castFormLinear n M hc (d ℝ (En n) M _ β))))))) := rfl
    rw [e1, castFormLinear_eq, castFormLinear_eq, wedgeIntegralL_exact R A hq hc hθq,
      d_rotateForm_cast hc hc2 hq', hD]
    have e2 : wedgeIntegralL R A hq ζ β = wedgeIntegralL R A hq α.val β + wedgeIntegralL R A hq
      (d ℝ (En n) M 1 θ) β := by
      rw [wedgeIntegralL_apply, wedgeIntegralL_apply, wedgeIntegralL_apply, ← topIntegral_add]
      refine topIntegral_eq R A hq hq _ _ fun x ↦ ?_
      rw [formAt_add, formAt_wedge, formAt_wedge, formAt_wedge, ← wedgeVal_add_left]; rfl
    rw [e2]
    change _ = _ + Ψ (castForm n M hq' (d ℝ (En n) M _ (rotateForm I (d ℝ (En n) M _ β))))
    ring
  have hTl : ∀ β, IsWedgeNonneg hq β → ε * wedgeIntegralL R A hq η β ≤ T.functional β :=
    fun β hβ ↦ by
    have h1 := hΨl β hβ
    change ε * wedgeIntegralL R A hq η β - wedgeIntegralL R A hq ζ β ≤ _ at h1
    rw [hTv]; linarith
  refine ⟨T, typeOneOne_of_lower R A hq hη T hTl, fun h3 ↦ ?_, ⟨S, fun β ↦ ?_⟩, hTl⟩
  · -- closedness
    ext γ
    have hc : n * 2 - (2 + 1) + 1 = n * 2 - 2 := by omega
    change (-1 : ℝ) ^ (2 + 1) * T.functional (castFormLinear n M hc (d ℝ (En n) M _ γ)) = 0
    rw [castFormLinear_eq, hTv, wedgeIntegralL_closed R A hc hq hζc, hD]
    have e1 : ddcAdjoint (castForm n M hc (d ℝ (En n) M _ γ)) = 0 := by
      rw [ddcAdjoint, d_cast_d]
      have e2 : rotateForm I (0 : Forms n M (n * 2 - 2 + 1)) = 0 := map_zero (rotateFormL I)
      rw [e2, map_zero]
    have e3 : castForm n M hq' (0 : Forms n M (n * 2 - 2 + 1 + 1)) = 0 := by
      rw [← castFormLinear_eq, map_zero]
    rw [e1, e3, map_zero]; ring
  · -- the class
    change (wedgeIntegralL R A hq α.val β + dS.functional β) - wedgeIntegralL R A hq α.val β =
      dS.functional β
    ring

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
