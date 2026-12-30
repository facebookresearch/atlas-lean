/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.CurrentBounds

/-!
# Currents defined by forms and by functionals of order zero

Functionals on forms which are bounded by finitely many chart seminorms are closed under sums and
multiples. Given a finite chart cover and a top form of positive density, integration against a
fixed form is bounded on complementary forms by a constant times `coverNorm`
(`exists_form_current`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals AnalyticCurrents
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]

-- The map `rotateForm c` on smooth global forms of degree `p`, as a real linear map.
def rotateFormL {p : ℕ} (c : ℂ) : Forms n M p →ₗ[ℝ] Forms n M p where
  toFun := rotateForm c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Dist

variable [CompactSpace M] [ExteriorTheory ℝ (En n) M]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem isDistribution_add {p : ℕ} {T T' : Forms n M p →ₗ[ℝ] ℝ} (hT : IsDistribution n M p T)
    (hT' : IsDistribution n M p T') : IsDistribution n M p (T + T') := by
  obtain ⟨r, a, K, m, C, hC, hK, h⟩ := hT
  obtain ⟨r', a', K', m', C', hC', hK', h'⟩ := hT'
  refine ⟨r + r', Fin.append a a', Fin.append K K', max m m', C + C', by positivity, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact hK i
    · rw [Fin.append_right, Fin.append_right]; exact hK' i
  · intro α
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    set S := ∑ i, derivativeSeminorm n M p (a i) (K i) (max m m') α with hS
    set S' := ∑ i, derivativeSeminorm n M p (a' i) (K' i) (max m m') α with hS'
    have k0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ derivSeminorm_nonneg α _
    have k0' : 0 ≤ S' := Finset.sum_nonneg fun i _ ↦ derivSeminorm_nonneg α _
    have k1 : |T α| ≤ C * S := (h α).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun i _ ↦ derivSeminorm_mono (hK i).1 (by have := (hK i).2; rwa [realChart_domain] at this) α
        (le_max_left _ _)) hC)
    have k2 : |T' α| ≤ C' * S' := (h' α).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
      fun i _ ↦ derivSeminorm_mono (hK' i).1 (by have := (hK' i).2; rwa [realChart_domain] at this)
        α
        (le_max_right _ _)) hC')
    have k3 : |(T + T') α| ≤ |T α| + |T' α| := abs_add_le _ _
    nlinarith [mul_nonneg hC k0', mul_nonneg hC' k0]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] [ExteriorTheory ℝ (En n) M] in
theorem isDistribution_smul {p : ℕ} (c : ℝ) {T : Forms n M p →ₗ[ℝ] ℝ}
    (hT : IsDistribution n M p T) : IsDistribution n M p (c • T) := by
  obtain ⟨r, a, K, m, C, hC, hK, h⟩ := hT
  refine ⟨r, a, K, m, |c| * C, by positivity, hK, fun α ↦ ?_⟩
  change |c * T α| ≤ _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h α) (abs_nonneg c)

omit [ExteriorTheory ℝ (En n) M] in
theorem isDistribution_comp_rotateFormL {p : ℕ} (c : ℂ) {T : Forms n M p →ₗ[ℝ] ℝ}
    (hT : IsDistribution n M p T) : IsDistribution n M p (T ∘ₗ rotateFormL c) := by
  obtain ⟨r, a, K, m, C, hC, hK, h⟩ := hT
  obtain ⟨L, hL, hLb⟩ := derivSeminorm_rotateForm (n := n) (M := M) (p := p) c
  refine ⟨r, a, K, m, C * L, by positivity, hK, fun α ↦ ?_⟩
  refine (h (rotateForm c α)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hLb _ _ (hK i).1
    (by have := (hK i).2; rwa [realChart_domain] at this) m α) hC).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, mul_assoc]

end Dist

section Cover

variable (𝒞 : ChartCover n M)

-- The points of the finite set of a cover by chart balls, indexed by a finite ordinal.
def coverCentre (i : Fin 𝒞.t.card) : M := (𝒞.t.equivFin.symm i).1

-- The closed ball of radius `2 * ρ a` around the coordinate of `a` in the chart at `a`, for the
-- point `a` with index `i` of the cover.
def coverCompact (i : Fin 𝒞.t.card) : Set (En n) :=
  Metric.closedBall (realChart n (coverCentre 𝒞 i) (coverCentre 𝒞 i)) (2 * 𝒞.ρ (coverCentre 𝒞 i))

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem coverCompact_compact (i : Fin 𝒞.t.card) : IsCompact (coverCompact 𝒞 i) :=
    isCompact_closedBall _ _

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem coverCompact_target (i : Fin 𝒞.t.card) :
    coverCompact 𝒞 i ⊆ (realChart n (coverCentre 𝒞 i)).target :=
  (Metric.closedBall_subset_closedBall (by linarith [𝒞.ρ_pos (coverCentre 𝒞 i)])).trans
    (𝒞.ball (coverCentre 𝒞 i))

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem cv_cover (x : M) : ∃ i, x ∈ (realChart n (coverCentre 𝒞 i)).source ∧
    realChart n (coverCentre 𝒞 i) x ∈ coverCompact 𝒞 i := by
  obtain ⟨a, ha, hax⟩ := 𝒞.cover x
  refine ⟨𝒞.t.equivFin ⟨a, ha⟩, ?_⟩
  have h1 : coverCentre 𝒞 (𝒞.t.equivFin ⟨a, ha⟩) = a := by simp [coverCentre]
  rw [coverCompact, h1]
  exact 𝒞.supp a x (subset_tsupport _ (by simp [hax]))

-- The sum over the points `a` of the cover of the suprema over the compact sets `coverCompact` of
-- the norm of the expression of a form in the chart at `a`.
def coverNorm {p : ℕ} (γ : Forms n M p) : ℝ :=
  ∑ i, derivativeSeminorm n M p (coverCentre 𝒞 i) (coverCompact 𝒞 i) 0 γ

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
private theorem coverNorm_nonneg {p : ℕ} (γ : Forms n M p) : 0 ≤ coverNorm 𝒞 γ :=
  Finset.sum_nonneg fun _ _ ↦ derivSeminorm_nonneg γ 0

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem coverNorm_add {p : ℕ} (γ γ' : Forms n M p) : coverNorm 𝒞 (γ + γ') ≤
    coverNorm 𝒞 γ + coverNorm 𝒞 γ' := by
  rw [coverNorm, coverNorm, coverNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ derivSeminorm_add (coverCompact_compact 𝒞 i)
    (coverCompact_target 𝒞 i) γ γ'

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem coverNorm_smul {p : ℕ} (c : ℝ) (γ : Forms n M p) : coverNorm 𝒞 (c • γ) =
    |c| * coverNorm 𝒞 γ := by
  rw [coverNorm, coverNorm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ derivSeminorm_smul (coverCompact_compact 𝒞 i)
    (coverCompact_target 𝒞 i) c γ

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem norm_le_coverNorm {p : ℕ} (γ : Forms n M p) (i : Fin 𝒞.t.card) {z : En n}
    (hz : z ∈ coverCompact 𝒞 i) :
    ‖chartForm ℝ (En n) M γ.val (coverCentre 𝒞 i) z‖ ≤ coverNorm 𝒞 γ :=
  (norm_le_derivSeminorm (coverCompact_compact 𝒞 i) (coverCompact_target 𝒞 i) γ 0 hz).trans
    (Finset.single_le_sum (f := fun i ↦ derivativeSeminorm n M p (coverCentre 𝒞 i)
      (coverCompact 𝒞 i) 0 γ)
      (fun _ _ ↦ derivSeminorm_nonneg γ 0) (Finset.mem_univ i))

private theorem norm_topFrame {p : ℕ} (h : p = n * 2) (i : Fin p) : ‖topFrame h i‖ = 1 := by
  simp only [topFrame, Function.comp, standardRealFrame]
  split_ifs <;> simp

omit [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M] in
theorem chartTopDensity_le_norm {p : ℕ} (h : p = n * 2) (y : Forms n M p) (a : M) (z : En n) :
    |chartTopDensity h y a z| ≤ ‖chartForm ℝ (En n) M y.val a z‖ := by
  have h1 := (chartForm ℝ (En n) M y.val a z).le_opNorm (topFrame h)
  simp only [norm_topFrame, Finset.prod_const_one, mul_one] at h1
  exact h1

variable [ExteriorTheory ℝ (En n) M] (R : RealCoordinateMap n)
include R

omit [ExteriorTheory ℝ (En n) M] in
theorem exists_topDensity_le {p : ℕ} (h : p = n * 2) (μ₀ : Forms n M p)
    (hμ₀ : ∀ x, 0 < topDensity h μ₀ x) :
    ∃ C, 0 ≤ C ∧ ∀ {q : ℕ} (hq : q = n * 2) (y : Forms n M q) (B : ℝ), (∀ i, ∀ z ∈ coverCompact 𝒞 i,
      |chartTopDensity hq y (coverCentre 𝒞 i) z| ≤ B) → ∀ x, |topDensity hq y x| ≤
        C * B * topDensity h μ₀ x := by
  have h1 : ∀ i : Fin 𝒞.t.card, ∃ C : ℝ, ∀ z ∈ coverCompact 𝒞 i,
      ‖(chartTopDensity h μ₀ (coverCentre 𝒞 i) z)⁻¹‖ ≤ C := fun i ↦ by
    refine (coverCompact_compact 𝒞 i).exists_bound_of_continuousOn fun z hz ↦ ?_
    have hz' := coverCompact_target 𝒞 i hz
    have h2 : ContinuousAt (fun z ↦ chartTopDensity h μ₀ (coverCentre 𝒞 i) z) z :=
      (ContinuousAlternatingMap.apply ℝ (En n) ℝ (topFrame h)).continuous.continuousAt.comp
        (chartForm_contDiffAt μ₀ hz').continuousAt
    exact (h2.inv₀ (chartTopDensity_pos R h μ₀ hμ₀ hz').ne').continuousWithinAt
  choose C hC using h1
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun {q} hq y B hB x ↦ ?_⟩
  obtain ⟨i, hxs, hxK⟩ := cv_cover 𝒞 x
  set a := coverCentre 𝒞 i
  set z := realChart n a x with hz
  have hzt := coverCompact_target 𝒞 i hxK
  have hxz : (realChart n a).symm z = x := (realChart n a).left_inv hxs
  have e1 : chartTopDensity hq y a z = _ * topDensity hq y _ := chart_top R hq y hzt
  have e2 : chartTopDensity h μ₀ a z = _ * topDensity h μ₀ _ := chart_top R h μ₀ hzt
  rw [hxz] at e1 e2
  set J := Complex.normSq (linMat (chartTransition a z)).det
  have hJ : 0 < J := Complex.normSq_pos.mpr (chartTransition_det hzt)
  have h3 : (chartTopDensity h μ₀ a z)⁻¹ ≤ ∑ i, |C i| :=
    ((le_abs_self _).trans (hC i z hxK)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  have h4 : 0 < chartTopDensity h μ₀ a z := chartTopDensity_pos R h μ₀ hμ₀ hzt
  have h5 := hB i z hxK
  have hB0 : 0 ≤ B := (abs_nonneg _).trans h5
  have h6 : |topDensity hq y x| =
      (chartTopDensity h μ₀ a z)⁻¹ * |chartTopDensity hq y a z| * topDensity h μ₀ x := by
    rw [e1, e2, abs_mul, abs_of_pos hJ]
    have := (hμ₀ x).ne'
    field_simp
  rw [h6]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h5 (abs_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)) (hμ₀ x).le

variable [WedgeTheory n M] (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

omit [WedgeTheory n M] in
private theorem abs_topIntegral_le {p q : ℕ} (h : p = n * 2) (hq : q = n * 2) (μ₀ : Forms n M p)
    (y : Forms n M q) {s : ℝ} (hs : ∀ x, |topDensity hq y x| ≤ s * topDensity h μ₀ x) :
    |topIntegral R A hq y| ≤ s * topIntegral R A h μ₀ := by
  rw [abs_le]
  constructor
  · rw [← neg_mul, ← topIntegral_smul]
    refine topIntegral_mono R A h hq _ _ fun x ↦ ?_
    have := (abs_le.mp (hs x)).1
    rw [formAt_smul]
    have e1 : topDensity h μ₀ x = formAt μ₀.val x (topFrame h) := rfl
    have e2 : topDensity hq y x = formAt y.val x (topFrame hq) := rfl
    rw [e1, e2] at this
    linarith
  · rw [← topIntegral_smul]
    refine topIntegral_mono R A hq h _ _ fun x ↦ ?_
    rw [formAt_smul]
    exact (abs_le.mp (hs x)).2

omit R in
private theorem abs_wedgeVal_le {p q : ℕ} (a : En n [⋀^Fin p]→L[ℝ] ℝ) (b : En n [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (p + q) → En n) (hv : ∀ i, ‖v i‖ = 1) :
    |wedgeVal p q a b v| ≤ (p + q).factorial * ‖a‖ * ‖b‖ := by
  rw [wedgeVal, abs_mul]
  have h1 : |((p.factorial : ℝ) * q.factorial)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    refine inv_le_one_of_one_le₀ ?_
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast p.factorial_pos)
      (by exact_mod_cast q.factorial_pos)
  have h2 : |∑ σ : Equiv.Perm (Fin (p + q)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      a (fun i ↦ v (σ (Fin.castAdd q i))) * b (fun i ↦ v (σ (Fin.natAdd p i)))| ≤
      ∑ _σ : Equiv.Perm (Fin (p + q)), ‖a‖ * ‖b‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    have k1 := a.le_opNorm fun i ↦ v (σ (Fin.castAdd q i))
    have k2 := b.le_opNorm fun i ↦ v (σ (Fin.natAdd p i))
    simp only [hv, Finset.prod_const_one, mul_one] at k1 k2
    have k3 : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
    rw [abs_mul, abs_mul, k3, one_mul]
    exact mul_le_mul k1 k2 (abs_nonneg _) (norm_nonneg _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h2
  calc _ ≤ 1 * ((p + q).factorial * (‖a‖ * ‖b‖)) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = _ := by ring

theorem exists_form_current {p : ℕ} (h : p = n * 2) (μ₀ : Forms n M p)
    (hμ₀ : ∀ x, 0 < topDensity h μ₀ x) {r q : ℕ} (hq : r + q = n * 2) (α : Forms n M r) :
    ∃ C, 0 ≤ C ∧ ∀ γ : Forms n M q,
      |topIntegral R A hq (WedgeTheory.wedge r q α γ)| ≤ C * coverNorm 𝒞 γ := by
  obtain ⟨C, hC, hCb⟩ := exists_topDensity_le 𝒞 R h μ₀ hμ₀
  set I0 := topIntegral R A h μ₀ with hI0
  have hα0 := coverNorm_nonneg 𝒞 α
  refine ⟨C * ((r + q).factorial * coverNorm 𝒞 α) * |I0|, by positivity, fun γ ↦ ?_⟩
  have h1 := hCb hq (WedgeTheory.wedge r q α γ) ((r + q).factorial * coverNorm 𝒞 α * coverNorm 𝒞 γ)
    fun i z hz ↦ by
      rw [chartTopDensity, chart_wedge α γ (coverCompact_target 𝒞 i hz)]
      refine (abs_wedgeVal_le _ _ _ (norm_topFrame hq)).trans ?_
      have k1 := norm_le_coverNorm 𝒞 α i hz
      have k2 := norm_le_coverNorm 𝒞 γ i hz
      have k3 := coverNorm_nonneg 𝒞 α
      gcongr
  refine (abs_topIntegral_le R A h hq μ₀ _ h1).trans ?_
  have k3 := coverNorm_nonneg 𝒞 α
  have k4 := coverNorm_nonneg 𝒞 γ
  have h2 : C * ((r + q).factorial * coverNorm 𝒞 α * coverNorm 𝒞 γ) * I0 ≤
      C * ((r + q).factorial * coverNorm 𝒞 α * coverNorm 𝒞 γ) * |I0| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  refine h2.trans (le_of_eq ?_)
  ring

end Cover

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
