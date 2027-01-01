/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Splitting
import Mathlib.Tactic.Ring

/-!
# The flat Hermitian form and the Hodge metric

The rational comparison determines how the polarization behaves under conjugation.
Conjugating its first argument and multiplying by a fixed phase gives a Hermitian form
with alternating signs on the Hodge pieces. On the upper half-plane, composing in the
second argument with the sign operator gives a positive definite form.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x y : EuclideanSpace ℂ (Fin r)}

private theorem real_form (u v : C.complexSpace) :
    H.polarization.complexForm (C.conjugation u) (C.conjugation v) =
      star (H.polarization.complexForm u v) := by
  induction u using C.baseChange.inductionOn with
  | tmul a =>
    induction v using C.baseChange.inductionOn with
    | tmul b =>
      rw [C.rational_fixed, C.rational_fixed, H.polarization.comparison]
      simp
    | smul c y h => rw [map_smulₛₗ, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul,
        star_mul, starRingEnd_apply, mul_comm]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, star_add]
  | smul c y h =>
    rw [map_smulₛₗ, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      h, smul_eq_mul, smul_eq_mul, star_mul, starRingEnd_apply, mul_comm]
  | add x y hx hy => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      hx, hy, star_add]

/-- The phase used with conjugation of the first argument to convert the weight-`w` bilinear
polarization to a Hermitian form. -/
def phase (w : ℤ) := Complex.I ^ (-w) * (-1 : ℂ) ^ (w * (w - 1) / 2)

private theorem phase_star : star (phase w) * (-1 : ℂ) ^ w = phase w := by
  unfold phase
  rw [Complex.star_def, map_mul, map_zpow₀, map_zpow₀]
  simp only [map_neg, map_one, Complex.conj_I]
  rw [show -Complex.I = (-1 : ℂ) * Complex.I by simp, mul_zpow]
  have hh : (-1 : ℂ) ^ (-w) * (-1 : ℂ) ^ w = 1 := by
    rw [← zpow_add₀ (by simp : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
  calc
    _ = (-1 : ℂ) ^ (-w) * (-1 : ℂ) ^ w *
        (Complex.I ^ (-w) * (-1 : ℂ) ^ (w * (w - 1) / 2)) := by ring
    _ = _ := by rw [hh, one_mul]

/-- The fixed sesquilinear form in Euclidean coordinates. The first argument is
conjugate linear. The scalar factor is `i^(-w) (-1)^(w(w-1)/2)`. -/
def flatForm : E →ₛₗ[starRingEnd ℂ] E →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => phase w * H.polarization.complexForm (e.symm y) (C.conjugation (e.symm x))
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp [mul_left_comm] }
  map_add' := by
    intro x y
    ext1 v
    simp [mul_add]
  map_smul' := by
    intro c x
    ext1 v
    simp [map_smulₛₗ, mul_left_comm]

/-- The flat form of a polarized period variation is Hermitian. -/
theorem flatForm_star (x y : E) : star (flatForm H x y) = flatForm H y x := by
  change star (phase w * H.polarization.complexForm (e.symm y) (C.conjugation (e.symm x))) =
    phase w * H.polarization.complexForm (e.symm x) (C.conjugation (e.symm y))
  rw [star_mul, ← real_form H, C.involutive, H.polarization.parity (C.conjugation _),
    mul_comm, ← mul_assoc, phase_star]

private theorem conjugate_mem (hx : x ∈ opposite H p z) :
    C.conjugation (e.symm x) ∈ H.F z (w + 1 - p) := by
  have h := (mem_level H).mp ((mem_opposite H).mp hx)
  change e.symm (e (C.conjugation (e.symm x))) ∈ _ at h
  rwa [LinearEquiv.symm_apply_apply] at h

/-- The flat form curried as a real linear family of continuous complex-linear functionals. -/
def flatFamily : E →ₗ[ℝ] E →L[ℂ] ℂ :=
    { toFun := fun v => (flatForm H v).toContinuousLinearMap
      map_add' := fun u v => by rw [map_add, map_add]
      map_smul' := fun c v => by
        ext1 x
        change flatForm H (c • v) x = c • flatForm H v x
        rw [← Complex.coe_smul, map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply,
          Complex.star_def, Complex.conj_ofReal, Complex.coe_smul] }

/-- At a point of the upper half-plane, each level is orthogonal to its opposite for
the flat form. -/
theorem flatForm_orthogonal (hz : 0 < z.im) (hx : x ∈ opposite H p z)
    (hy : y ∈ level H p z) : flatForm H x y = 0 := by
  change phase w * H.polarization.complexForm (e.symm y) (C.conjugation (e.symm x)) = 0
  rw [H.polarization.orthogonal z hz p _ _ ((mem_level H).mp hy) (conjugate_mem H hx), mul_zero]

/-- Distinct Hodge pieces are orthogonal for the flat form on the upper half-plane. -/
theorem piece_orthogonal (hz : 0 < z.im) (hx : x ∈ piece H p z)
    (hy : y ∈ piece H q z) (hpq : p ≠ q) : flatForm H x y = 0 := by
  rcases lt_or_gt_of_ne hpq with h | h
  · exact flatForm_orthogonal H hz (opposite_mono H hz (show p + 1 ≤ q by omega) hx.2) hy.1
  rw [← flatForm_star H y x, flatForm_orthogonal H hz
    (opposite_mono H hz (show q + 1 ≤ p by omega) hy.2) hx.1, star_zero]

/-- At positive height the real part of the flat form on each nonzero vector of grade `p` is
strictly positive after multiplication by `(-1)^p`. -/
theorem piece_positive (hz : 0 < z.im) (hx : x ∈ piece H p z) (hne : x ≠ 0) :
    0 < ((-1 : ℂ) ^ p * flatForm H x x).re := by
  have hq := conjugate_mem H hx.2
  rw [show w + 1 - (p + 1) = w - p by omega] at hq
  have h := H.polarization.positive z hz p (w - p) (by omega) (e.symm x)
    (by simpa) ((mem_level H).mp hx.1) ⟨_, hq, C.involutive _⟩
  have he : Complex.I ^ (p - (w - p)) * (-1 : ℂ) ^ (w * (w - 1) / 2) =
      (-1 : ℂ) ^ p * phase w := by
    rw [show p - (w - p) = 2 * p + -w by omega, zpow_add₀ Complex.I_ne_zero, zpow_mul,
      show Complex.I ^ (2 : ℤ) = -1 by norm_num, phase, mul_assoc]
  rw [he, mul_assoc] at h
  exact h

/-- Over the upper half-plane the diagonal operator given by real coefficients at every index
is self-adjoint for the flat Hermitian form. -/
theorem diagonal_symmetric (hz : 0 < z.im) {c : ℤ → ℂ} (hc : ∀ p, star (c p) = c p)
    (x y : E) :
    flatForm H (diagonal H c z x) y = flatForm H x (diagonal H c z y) := by
  rw [← sum_components H hz x, ← sum_components H hz y]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  have h₁ := component_mem H hz p x
  have h₂ := component_mem H hz q y
  rw [diagonal_action H hz h₁, diagonal_action H hz h₂, map_smulₛₗ, LinearMap.smul_apply,
    starRingEnd_apply, hc, map_smul]
  by_cases h : p = q
  · rw [h]
  rw [piece_orthogonal H hz h₁ h₂ h, smul_zero, smul_zero]

/-- The Hodge metric is the flat form with the sign operator in the second argument. -/
def metricForm (z : ℂ) : E →ₛₗ[starRingEnd ℂ] E →ₗ[ℂ] ℂ where
  toFun x := (flatForm H x).comp (parity H z).toLinearMap
  map_add' := by intros; ext1; simp
  map_smul' := by intros; ext1; simp [map_smulₛₗ]

/-- The Hodge metric is Hermitian in the upper half-plane. -/
theorem metricForm_star (hz : 0 < z.im) (x y : E) :
    star (metricForm H z x y) = metricForm H z y x := by
  change star (flatForm H x (parity H z y)) = flatForm H y (parity H z x)
  rw [flatForm_star]
  exact diagonal_symmetric H hz (c := fun p => (-1 : ℂ) ^ p)
    (fun _ => by simp) _ _

/-- On the upper half-plane the squared Hodge length is the sum of squared lengths
of the individual components. -/
theorem metricForm_components (hz : 0 < z.im) (x : E) :
    metricForm H z x x =
      ∑ p ∈ grades H, metricForm H z (component H p z x) (component H p z x) := by
  calc
    _ = metricForm H z (∑ p ∈ grades H, component H p z x)
        (∑ p ∈ grades H, component H p z x) := by rw [sum_components H hz]
    _ = _ := by
      simp only [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_eq_single_of_mem p hp fun q _ hq => ?_
      change flatForm H (component H q z x) (parity H z (component H p z x)) = 0
      unfold parity
      rw [diagonal_action H hz (component_mem H hz p x), map_smul,
        piece_orthogonal H hz (component_mem H hz q x) (component_mem H hz p x) hq, smul_zero]

/-- The real part of the Hodge metric on any nonzero vector is strictly positive
in the upper half-plane. -/
theorem metricForm_pos (hz : 0 < z.im) (hx : x ≠ 0) : 0 < (metricForm H z x x).re := by
  have pos (p : ℤ) (hp : component H p z x ≠ 0) :
      0 < (metricForm H z (component H p z x) (component H p z x)).re := by
    have h := component_mem H hz p x
    change 0 < (flatForm H _ (parity H z _)).re
    unfold parity
    rw [diagonal_action H hz h, map_smul, smul_eq_mul]
    exact piece_positive H hz h hp
  rw [metricForm_components H hz, Complex.re_sum]
  apply Finset.sum_pos'
  · intro p _
    by_cases hp : component H p z x = 0
    · simp [hp]
    exact (pos p hp).le
  · have h : ∃ p ∈ grades H, component H p z x ≠ 0 := by
      by_contra! h
      exact hx ((sum_components H hz x).symm.trans (Finset.sum_eq_zero h))
    obtain ⟨p, hp, hne⟩ := h
    exact ⟨p, hp, pos p hne⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
