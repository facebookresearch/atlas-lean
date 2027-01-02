/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticCurrents
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.CurrentInequality
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Seminorm bounds for functionals on forms

If `l` and `D` are linear on a real vector space and `l x ≤ N (D x)` on a convex cone containing
zero, with `N` a seminorm, there is a linear `Ψ` with `|Ψ| ≤ N` and `l x ≤ Ψ (D x)` on the cone
(`exists_linear_sandwich`). On compact subsets of chart targets the chart seminorms of forms are
monotone in the order and controlled under complex scaling of all arguments; at order zero we prove
subadditivity and absolute homogeneity.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals AnalyticCurrents
open Complex Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

theorem exists_linear_sandwich {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (P : Set X) (h0 : (0 : X) ∈ P) (hadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x ∈ P, c • x ∈ P) (D : X →ₗ[ℝ] Y) (l : X →ₗ[ℝ] ℝ) (N : Y → ℝ)
    (Nadd : ∀ y y', N (y + y') ≤ N y + N y') (Nsmul : ∀ (c : ℝ) y, N (c • y) = |c| * N y)
    (hle : ∀ x ∈ P, l x ≤ N (D x)) :
    ∃ Ψ : Y →ₗ[ℝ] ℝ, (∀ y, |Ψ y| ≤ N y) ∧ ∀ x ∈ P, l x ≤ Ψ (D x) := by
  have N0 : N 0 = 0 := by simpa using Nsmul 0 0
  have Nneg : ∀ y, N (-y) = N y := fun y ↦ by simpa using Nsmul (-1) y
  let F : Y → Set ℝ := fun y ↦ (fun x ↦ N (y + D x) - l x) '' P
  let p : Y → ℝ := fun y ↦ sInf (F y)
  have hne : ∀ y, (F y).Nonempty := fun y ↦ ⟨_, 0, h0, rfl⟩
  have hlow : ∀ y, ∀ t ∈ F y, -N y ≤ t := by
    rintro y t ⟨x, hx, rfl⟩
    have h1 := Nadd (y + D x) (-y)
    rw [Nneg, add_neg_cancel_comm] at h1
    have h2 := hle x hx
    simp only; linarith
  have hbd : ∀ y, BddBelow (F y) := fun y ↦ ⟨-N y, hlow y⟩
  have hple : ∀ y, ∀ x ∈ P, p y ≤ N (y + D x) - l x := fun y x hx ↦
    csInf_le (hbd y) ⟨x, hx, rfl⟩
  have hpN : ∀ y, p y ≤ N y := fun y ↦ by
    have := hple y 0 h0
    simpa using this
  have hadd' : ∀ y y', p (y + y') ≤ p y + p y' := by
    intro y y'
    have h1 : ∀ t ∈ F y, ∀ t' ∈ F y', p (y + y') ≤ t + t' := by
      rintro t ⟨x, hx, rfl⟩ t' ⟨x', hx', rfl⟩
      have h2 := hple (y + y') (x + x') (hadd x hx x' hx')
      have h3 := Nadd (y + D x) (y' + D x')
      have h4 : y + y' + D (x + x') = y + D x + (y' + D x') := by rw [map_add]; abel
      rw [h4, map_add] at h2
      simp only; linarith
    have h2 : ∀ t ∈ F y, p (y + y') - t ≤ p y' := fun t ht ↦
      le_csInf (hne y') fun t' ht' ↦ by linarith [h1 t ht t' ht']
    have h3 : p (y + y') - p y' ≤ p y := le_csInf (hne y) fun t ht ↦ by linarith [h2 t ht]
    linarith
  have hsm1 : ∀ c : ℝ, 0 < c → ∀ y, p (c • y) ≤ c * p y := by
    intro c hc y
    rw [← div_le_iff₀' hc]
    refine le_csInf (hne y) ?_
    rintro t ⟨x, hx, rfl⟩
    rw [div_le_iff₀' hc]
    have h1 := hple (c • y) (c • x) (hsmul c hc x hx)
    have h2 : c • y + D (c • x) = c • (y + D x) := by rw [map_smul, smul_add]
    rw [h2, Nsmul, abs_of_pos hc, map_smul, smul_eq_mul] at h1
    simp only; linarith
  have hsm : ∀ c : ℝ, 0 < c → ∀ y, p (c • y) = c * p y := by
    intro c hc y
    refine le_antisymm (hsm1 c hc y) ?_
    have h1 := hsm1 c⁻¹ (inv_pos.mpr hc) (c • y)
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h2
  have hp0 : 0 ≤ p 0 := le_csInf (hne 0) fun t ht ↦ by
    have := hlow 0 t ht
    rwa [N0, neg_zero] at this
  obtain ⟨Ψ, -, hΨ⟩ := exists_extension_of_le_sublinear
    (⟨⊥, 0⟩ : Y →ₗ.[ℝ] ℝ) p hsm hadd' (by
      rintro ⟨x, hx⟩
      have hx0 : x = 0 := by simpa using hx
      subst hx0
      exact hp0)
  have hΨN : ∀ y, Ψ y ≤ N y := fun y ↦ (hΨ y).trans (hpN y)
  refine ⟨Ψ, fun y ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := hΨN (-y)
    rw [map_neg, Nneg] at h1
    rw [abs_le]; exact ⟨by linarith, hΨN y⟩
  · have h1 := (hΨ (-(D x))).trans (hple (-(D x)) x hx)
    rw [neg_add_cancel, N0, map_neg] at h1
    linarith

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]

section Seminorm

variable {p : ℕ} {a : M} {K : Set (En n)} (hK : IsCompact K) (hKa : K ⊆ (realChart n a).target)

include hK hKa in
private theorem derivSeminorm_bdd (α : Forms n M p) (m : ℕ) :
    BddAbove {r : ℝ | ∃ (j : ℕ), j ≤ m ∧ ∃ z ∈ K,
    r = ‖iteratedFDeriv ℝ j (chartForm ℝ (Coordinates n) M α.val a) z‖} := by
  have hc : ∀ j : ℕ, ∃ C, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (chartForm ℝ (Coordinates n) M α.val a) z‖ ≤ C := fun j ↦ by
    refine hK.exists_bound_of_continuousOn fun z hz ↦ ?_
    have h1 : ContDiffAt ℝ j (chartForm ℝ (En n) M α.val a) z :=
      (chartForm_contDiffAt α (hKa hz)).of_le (by exact_mod_cast le_top)
    exact (h1.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  choose C hC using hc
  refine ⟨∑ j ∈ Finset.range (m + 1), |C j|, ?_⟩
  rintro r ⟨j, hj, z, hz, rfl⟩
  exact ((hC j z hz).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun j ↦ |C j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega)))

theorem derivSeminorm_nonneg (α : Forms n M p) (m : ℕ) : 0 ≤ derivativeSeminorm n M p a K m α :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ norm_nonneg _

include hK hKa in
private theorem le_derivSeminorm (α : Forms n M p) {m j : ℕ} (hj : j ≤ m) {z : En n} (hz : z ∈ K) :
    ‖iteratedFDeriv ℝ j (chartForm ℝ (Coordinates n) M α.val a) z‖ ≤
      derivativeSeminorm n M p a K m α :=
        le_csSup (derivSeminorm_bdd hK hKa α m) ⟨j, hj, z, hz, rfl⟩

include hK hKa in
theorem norm_le_derivSeminorm (α : Forms n M p) (m : ℕ) {z : En n} (hz : z ∈ K) :
    ‖chartForm ℝ (Coordinates n) M α.val a z‖ ≤ derivativeSeminorm n M p a K m α := by
  have := le_derivSeminorm hK hKa α (Nat.zero_le m) hz
  rwa [norm_iteratedFDeriv_zero] at this

private theorem derivSeminorm_le {α : Forms n M p} {m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ≤ m, ∀ z ∈ K,
    ‖iteratedFDeriv ℝ j (chartForm ℝ (Coordinates n) M α.val a) z‖ ≤ C) :
    derivativeSeminorm n M p a K m α ≤ C :=
  Real.sSup_le (by rintro r ⟨j, hj, z, hz, rfl⟩; exact h j hj z hz) hC

include hK hKa in
theorem derivSeminorm_mono (α : Forms n M p) {m m' : ℕ} (hm : m ≤ m') :
    derivativeSeminorm n M p a K m α ≤ derivativeSeminorm n M p a K m' α :=
  derivSeminorm_le (derivSeminorm_nonneg α m') fun _ hj _ hz ↦
    le_derivSeminorm hK hKa α (hj.trans hm) hz

include hK hKa in
theorem derivSeminorm_add (α β : Forms n M p) : derivativeSeminorm n M p a K 0 (α + β) ≤
    derivativeSeminorm n M p a K 0 α + derivativeSeminorm n M p a K 0 β := by
  refine derivSeminorm_le (add_nonneg (derivSeminorm_nonneg α 0) (derivSeminorm_nonneg β 0))
    fun j hj z hz ↦ ?_
  obtain rfl : j = 0 := by omega
  rw [norm_iteratedFDeriv_zero]
  have e : chartForm ℝ (Coordinates n) M (α + β).val a z =
      chartForm ℝ (Coordinates n) M α.val a z + chartForm ℝ (Coordinates n) M β.val a z :=
    congrFun (chartForm_add ℝ (Coordinates n) M α.val β.val a) z
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_le_derivSeminorm hK hKa α 0 hz)
    (norm_le_derivSeminorm hK hKa β 0 hz))

include hK hKa in
private theorem derivSeminorm_smul_le (c : ℝ) (α : Forms n M p) :
    derivativeSeminorm n M p a K 0 (c • α) ≤
    |c| * derivativeSeminorm n M p a K 0 α := by
  refine derivSeminorm_le (mul_nonneg (abs_nonneg c) (derivSeminorm_nonneg α 0)) fun j hj z hz ↦ ?_
  obtain rfl : j = 0 := by omega
  rw [norm_iteratedFDeriv_zero]
  have e : chartForm ℝ (Coordinates n) M (c • α).val a z =
      c • chartForm ℝ (Coordinates n) M α.val a z :=
    congrFun (chartForm_smul ℝ (Coordinates n) M c α.val a) z
  rw [e, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_derivSeminorm hK hKa α 0 hz) (abs_nonneg c)

include hK hKa in
theorem derivSeminorm_smul (c : ℝ) (α : Forms n M p) : derivativeSeminorm n M p a K 0 (c • α) =
    |c| * derivativeSeminorm n M p a K 0 α := by
  refine le_antisymm (derivSeminorm_smul_le hK hKa c α) ?_
  by_cases hc : c = 0
  · subst hc; rw [abs_zero, zero_mul]; exact derivSeminorm_nonneg _ _
  · have h1 := derivSeminorm_smul_le hK hKa c⁻¹ (c • α)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    rwa [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul] at h2

end Seminorm

variable [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]

private theorem chart_rotateForm {p : ℕ} (c : ℂ) (γ : Forms n M p) (a : M) :
    chartForm ℝ (Coordinates n) M (rotateForm c γ).val a =
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin p) (F := ℝ)
        ((c • ContinuousLinearMap.id ℂ (En n)).restrictScalars ℝ)) ∘
        chartForm ℝ (Coordinates n) M γ.val a := by
  funext z
  by_cases hz : z ∈ (realChart n a).target
  · simp only [Function.comp]
    rw [chartForm_eq _ hz, chartForm_eq _ hz]
    ext v
    change (γ.val _) _ = (γ.val _) _
    congr 1
    funext i
    change c • (chartTransition a z) (v i) = (chartTransition a z) (c • v i)
    rw [map_smul]
  · have hz' : z ∉ chartDomain ℝ (En n) M ⊤ a := by rwa [realChart_domain]
    simp only [Function.comp, chartForm, dite_eq_right hz', map_zero]

theorem derivSeminorm_rotateForm {p : ℕ} (c : ℂ) : ∃ C, 0 ≤ C ∧ ∀ (a : M) (K : Set (En n)),
    IsCompact K →
    K ⊆ (realChart n a).target → ∀ (m : ℕ) (γ : Forms n M p),
      derivativeSeminorm n M p a K m (rotateForm c γ) ≤ C * derivativeSeminorm n M p a K m γ := by
  set L := ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin p) (F := ℝ)
    ((c • ContinuousLinearMap.id ℂ (En n)).restrictScalars ℝ) with hL
  refine ⟨‖L‖, norm_nonneg L, fun a K hK hKa m γ ↦ ?_⟩
  refine derivSeminorm_le (mul_nonneg (norm_nonneg L) (derivSeminorm_nonneg γ m)) fun j hj z hz ↦ ?_
  rw [chart_rotateForm]
  refine (L.norm_iteratedFDeriv_comp_left (chartForm_contDiffAt γ (hKa hz))
    (by exact_mod_cast le_top)).trans ?_
  exact mul_le_mul_of_nonneg_left (le_derivSeminorm hK hKa γ hj hz) (norm_nonneg L)

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
