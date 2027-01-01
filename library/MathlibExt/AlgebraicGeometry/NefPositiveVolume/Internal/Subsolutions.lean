/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.Mollify
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.IntegrationByParts
public import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Smooth subsolutions of a complex Monge-Ampère equation

Let `χ` be a two-form of type (1,1) and `μ` a top form whose density `m` on the standard real frame
is positive. A smooth function `v` is a subsolution (`IsSubsolution χ h μ lam v`) if at every point
`χ + d dᶜ v` is nonnegative and `formDet (χ + d dᶜ v) ≥ exp (lam * v) * m`. Here `formDet` is the
determinant of the complex matrix of the form; the density of the top power of a positive form is a
constant multiple of it. The condition does not depend on the chart in which it is read
(`isSubsolutionAt_iff_isSubsolutionInChart`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals
open Complex Set Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ}

theorem mongeAmpereSet_add_psd {A B : TwoForm n} {s : ℝ} (hA : (A, s) ∈ mongeAmpereSet n)
    (hB : Psd B) : (A + B, s) ∈ mongeAmpereSet n :=
  ⟨hA.1.add hB, hA.2.trans (formDet_mono (mem_mongeAmpereSet_pos hA) hB)⟩

theorem mongeAmpereSet_mono {A : TwoForm n} {s t : ℝ} (hA : (A, s) ∈ mongeAmpereSet n) (h : t ≤ s) :
    (A, t) ∈ mongeAmpereSet n :=
  ⟨hA.1, (Real.exp_le_exp.mpr h).trans hA.2⟩

theorem pull_add (L : En n →L[ℂ] En n) (A B : TwoForm n) : pull L (A + B) = pull L A + pull L B :=
    rfl

theorem pull_smul (L : En n →L[ℂ] En n) (c : ℝ) (A : TwoForm n) : pull L (c • A) = c • pull L A :=
    rfl

theorem mongeAmpereSet_pull {L : En n →L[ℂ] En n} (hL : (linMat L).det ≠ 0) {A : TwoForm n} {s : ℝ}
    (hA : (A, s) ∈ mongeAmpereSet n) :
    (pull L A, s + Real.log (Complex.normSq (linMat L).det)) ∈ mongeAmpereSet n := by
  have h0 : 0 < Complex.normSq (linMat L).det := Complex.normSq_pos.mpr hL
  refine ⟨hA.1.pull L, ?_⟩
  rw [formDet_pull L hA.1.1, Real.exp_add, Real.exp_log h0, mul_comm]
  exact mul_le_mul_of_nonneg_left hA.2 h0.le

theorem mongeAmpereSet_of_pull {L : En n →L[ℂ] En n} (hL : (linMat L).det ≠ 0) {A : TwoForm n}
    (hA1 : OneOne A)
    {s : ℝ} (hA : (pull L A, s + Real.log (Complex.normSq (linMat L).det)) ∈ mongeAmpereSet n) :
    (A, s) ∈ mongeAmpereSet n := by
  have hu : IsUnit (linMat L).det := isUnit_iff_ne_zero.mpr hL
  have h0 : 0 < Complex.normSq (linMat L).det := Complex.normSq_pos.mpr hL
  constructor
  · have h1 := hA.1.pull (linOfMat (linMat L)⁻¹)
    have h2 : pull (linOfMat (linMat L)⁻¹) (pull L A) = A := by
      refine oneOne_ext ((hA1.pull _).pull _) hA1 ?_
      rw [formMat_pull _ (hA1.pull _), formMat_pull _ hA1, linMat_linOfMat]
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, ← Matrix.mul_assoc,
        ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.conjTranspose_one,
        Matrix.one_mul]
    rwa [h2] at h1
  · have h1 := hA.2
    rw [formDet_pull L hA1, Real.exp_add, Real.exp_log h0, mul_comm] at h1
    exact le_of_mul_le_mul_left h1 h0

variable {M : Type} [TopologicalSpace M] [ChartedSpace (En n) M]
  [IsManifold 𝓘(ℝ, En n) ∞ M] [IsManifold 𝓘(ℂ, En n) ∞ M]

theorem linMat_comp (L L' : En n →L[ℂ] En n) : linMat (L.comp L') = linMat L * linMat L' := by
  ext i j
  have h : L' (stdVec j) = ∑ k, L' (stdVec j) k • stdVec k := sum_stdVec _
  simp only [linMat, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  conv_lhs => rw [h, map_sum]
  simp [mul_comm]

theorem linMat_id : linMat (ContinuousLinearMap.id ℂ (En n)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [linMat, stdVec]
  · simp [linMat, stdVec, h]

omit [IsManifold 𝓘(ℝ, En n) ∞ M] in
private theorem transition_det {a b : M} {z : En n} (hz : z ∈ (realChart n a).target)
    (hb : (realChart n a).symm z ∈ (realChart n b).source) :
    (linMat (fderiv ℂ (fun y ↦ realChart n b ((realChart n a).symm y)) z)).det ≠ 0 := by
  set w : En n := realChart n b ((realChart n a).symm z) with hw
  have hwt : w ∈ (realChart n b).target := (realChart n b).map_source hb
  have hwb : (realChart n b).symm w = (realChart n a).symm z := (realChart n b).left_inv hb
  have hwa : (realChart n b).symm w ∈ (realChart n a).source :=
    by rw [hwb]; exact (realChart n a).map_target hz
  have h1 := (transition_contDiffAt (n := n) hz hb).differentiableAt (by simp)
  have h2 := (transition_contDiffAt (n := n) hwt hwa).differentiableAt (by simp)
  have h3 : (fun y ↦ realChart n a ((realChart n b).symm (realChart n b ((realChart n a).symm y))))
    =ᶠ[𝓝 z] id := by
    have hc : ContinuousAt (realChart n a).symm z := continuousAt_extChartAt_symm'' hz
    filter_upwards [extChartAt_target_mem_nhds' hz,
      hc.preimage_mem_nhds ((isOpen_extChartAt_source b).mem_nhds hb)] with y hy hy2
    rw [(realChart n b).left_inv hy2, (realChart n a).right_inv hy]; rfl
  have h4 := fderiv_comp z (g := fun y ↦ realChart n a ((realChart n b).symm y))
    (f := fun y ↦ realChart n b ((realChart n a).symm y)) h2 h1
  have h5 : fderiv ℂ ((fun y ↦ realChart n a ((realChart n b).symm y)) ∘ fun y ↦
    realChart n b ((realChart n a).symm y)) z =
      ContinuousLinearMap.id ℂ (En n) := by
    have : ((fun y ↦ realChart n a ((realChart n b).symm y)) ∘ fun y ↦
      realChart n b ((realChart n a).symm y)) =ᶠ[𝓝 z] id := h3
    rw [this.fderiv_eq]; exact fderiv_id
  rw [h5] at h4
  have h6 := congrArg (fun T ↦ (linMat T).det) h4
  simp only [linMat_comp, linMat_id, Matrix.det_mul, Matrix.det_one] at h6
  intro h0
  rw [h0, mul_zero] at h6
  exact one_ne_zero h6

omit [IsManifold 𝓘(ℝ, En n) ∞ M] in
theorem chartTransition_det {a : M} {z : En n} (hz : z ∈ (realChart n a).target) :
    (linMat (chartTransition a z)).det ≠ 0 :=
  transition_det hz (mem_extChartAt_source _)

variable [ExteriorTheory ℝ (En n) M]

-- The density of a top form `μ` at `x`: its value at `x` on the standard real frame of `ℂⁿ`.
abbrev topDensity {p : ℕ} (h : p = n * 2) (μ : Forms n M p) (x : M) : ℝ :=
    formAt μ.val x (topFrame h)

-- The density of a top form `μ` in the chart at `a`: the value at the coordinate `z` of its chart
-- expression on the standard real frame of `ℂⁿ`.
abbrev chartTopDensity {p : ℕ} (h : p = n * 2) (μ : Forms n M p) (a : M) (z : En n) : ℝ :=
  chartForm ℝ (En n) M μ.val a z (topFrame h)

-- The condition at `x` for a subsolution of the equation
-- `formDet (χ + d dᶜ v) = exp (lam * v) * m`, where `m` is the density of `μ` on the standard real
-- frame: at `x` the form `χ + d dᶜ v` is nonnegative of type (1,1) and
-- `formDet (χ + d dᶜ v) ≥ exp (lam * v x + log m)`. If `m > 0`, the right-hand side is
-- `exp (lam * v x) * m`. The condition is meant for positive densities: since `Real.log 0 = 0`, the
-- right-hand side is `exp (lam * v x)` if `m = 0`.
def IsSubsolutionAt (χ : Forms n M 2) {p : ℕ} (h : p = n * 2) (μ : Forms n M p) (lam : ℝ)
    (v : M → ℝ) (x : M) : Prop :=
  (formAt χ.val x + ddcAt (n := n) v x, lam * v x + Real.log (topDensity h μ x)) ∈ mongeAmpereSet n

-- The condition `IsSubsolutionAt` read in the chart at `a`, at the coordinate `z`, for a function
-- `g` of the coordinate: `χ + d dᶜ g` is nonnegative of type (1,1) at `z` and
-- `formDet (χ + d dᶜ g) ≥ exp (lam * g z + log m)`, with `χ` and the density `m` of `μ` read in
-- this chart.
def IsSubsolutionInChart (χ : Forms n M 2) {p : ℕ} (h : p = n * 2) (μ : Forms n M p) (lam : ℝ)
    (a : M) (g : En n → ℝ) (z : En n) : Prop :=
  (chartForm ℝ (En n) M χ.val a z + ddcEuclid g z, lam * g z + Real.log (chartTopDensity h μ a z))
    ∈ mongeAmpereSet n

variable (R : RealCoordinateMap n)
include R

omit [ExteriorTheory ℝ (En n) M] in
theorem chartTopDensity_pos {p : ℕ} (h : p = n * 2) (μ : Forms n M p)
    (hμ : ∀ x, 0 < topDensity h μ x) {a : M} {z : En n} (hz : z ∈ (realChart n a).target) :
    0 < chartTopDensity h μ a z :=
  (mul_pos (Complex.normSq_pos.mpr (chartTransition_det hz)) (hμ _)).trans_eq
    (chart_top R h μ hz).symm

omit [ExteriorTheory ℝ (En n) M] in
theorem isSubsolutionAt_iff_isSubsolutionInChart (χ : Forms n M 2)
    (hχ : ∀ x, OneOne (formAt χ.val x)) {p : ℕ} (h : p = n * 2) (μ : Forms n M p)
    (hμ : ∀ x, 0 < topDensity h μ x) (lam : ℝ) {v : M → ℝ} (hv : Smooth n v) {a : M} {z : En n}
    (hz : z ∈ (realChart n a).target) :
    IsSubsolutionAt χ h μ lam v ((realChart n a).symm z) ↔
      IsSubsolutionInChart χ h μ lam a (inChart n v a) z := by
  have hdet := chartTransition_det (n := n) hz
  have h1 : chartForm ℝ (En n) M χ.val a z + ddcEuclid (inChart n v a) z =
      pull (chartTransition a z) (formAt χ.val ((realChart n a).symm z) + ddcAt (n := n) v
        ((realChart n a).symm z)) := by
    rw [pull_add, pull_ddcAt hv hz, chartForm_eq _ hz]; rfl
  have h2 : lam * inChart n v a z + Real.log (chartTopDensity h μ a z) =
      (lam * v ((realChart n a).symm z) + Real.log (topDensity h μ ((realChart n a).symm z))) +
        Real.log (Complex.normSq (linMat (chartTransition a z)).det) := by
    rw [show chartTopDensity h μ a z = _ * topDensity h μ _ from chart_top R h μ hz,
      Real.log_mul (Complex.normSq_pos.mpr hdet).ne' (hμ _).ne']
    simp only [inChart]; ring
  rw [IsSubsolutionAt, IsSubsolutionInChart, h1, h2]
  exact ⟨fun hK ↦ mongeAmpereSet_pull hdet hK, fun hK ↦ mongeAmpereSet_of_pull hdet
    ((hχ _).add (ddcAt_oneOne hv _)) hK⟩

omit R

-- A smooth function `v` on the manifold is a subsolution of the equation
-- `formDet (χ + d dᶜ v) = exp (lam * v) * m`, for a top form `μ` with density `m` on the standard
-- real frame, if it satisfies `IsSubsolutionAt` at every point. If `m` is positive, this says that
-- `χ + d dᶜ v` is nonnegative of type (1,1) with `formDet (χ + d dᶜ v) ≥ exp (lam * v) * m`; where
-- `m = 0`, the convention `Real.log 0 = 0` makes the lower bound `exp (lam * v)`.
def IsSubsolution (χ : Forms n M 2) {p : ℕ} (h : p = n * 2) (μ : Forms n M p) (lam : ℝ)
    (v : M → ℝ) : Prop := Smooth n v ∧ ∀ x, IsSubsolutionAt χ h μ lam v x

theorem exists_const_of_locally [CompactSpace M] {P : M → ℝ → Prop}
    (hmono : ∀ x a b, a ≤ b → P x a → P x b) (hloc : ∀ a : M, ∃ C, ∀ᶠ x in 𝓝 a, P x C) :
    ∃ C, ∀ x, P x C := by
  choose C hC using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun a ↦ {x | P x (C a)}) fun a _ ↦ hC a
  by_cases hne : t.Nonempty
  · refine ⟨t.sup' hne C, fun x ↦ ?_⟩
    have := ht.2 (mem_univ x)
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at this
    obtain ⟨a, ha, hx⟩ := this
    exact hmono x _ _ (Finset.le_sup' C ha) hx
  · refine ⟨0, fun x ↦ ?_⟩
    have := ht.2 (mem_univ x)
    rw [Finset.not_nonempty_iff_eq_empty.mp hne] at this
    simp at this

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
