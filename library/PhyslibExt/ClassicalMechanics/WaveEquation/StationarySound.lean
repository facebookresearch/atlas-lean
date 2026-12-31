/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Sonic change of type for stationary sound

## i. Overview

Freeze the flow velocity `v` and the positive sound speed `c` at one point of a smooth flow.
The stationary acoustic equation `((v · ∇)² - c² Δ) u = 0` has principal form
`Q(ξ) = c² ‖ξ‖² - ⟪v, ξ⟫²` in the sign convention of Ivrii's displayed (1.3.23).
Derivatives of the velocity contribute only to lower order terms.

## ii. Key results

- `stationary_sound_type` splits the form along the flow and transverse to it. The
  longitudinal coefficient changes sign at the sound speed.

## iii. Table of contents

- A. Pointwise classification

## iv. References

- [V. Ivrii, *Partial Differential Equations* (§1.3.3, (1.3.20)–(1.3.23), pp. 13–14)][ivrii2021pde]
-/

namespace PhyslibExt.ClassicalMechanics.WaveEquation

open Module
open scoped InnerProductSpace

/-! ## A. Pointwise classification -/

/-- At a fixed point in dimension `n ≥ 2`, let `v` be the flow velocity and `c > 0` the
sound speed. For the stationary acoustic principal form `Q(ξ) = c² ‖ξ‖² - ⟪v, ξ⟫²`,
subsonic flow (`‖v‖ < c`) gives a positive definite form, hence ellipticity. This includes
zero flow, where the form is `c² ‖ξ‖²`.

At sonic speed the form is nonnegative and its zeros are exactly the flow line `L = ℝ ∙ v`.
In supersonic flow the form is negative definite on `L` and positive definite on its
`(n - 1)`-dimensional orthogonal complement, hence hyperbolic. The orthogonal splitting
has coefficients `c² - ‖v‖²` along the flow and `c²` across it.

Source: [V. Ivrii, *Partial Differential Equations* (§1.3.3, p. 14, (1.3.22)–(1.3.23) and
the three cases)][ivrii2021pde]. The eigenvalue sentence immediately after (1.3.23) in
the PDF gives the signs for `-Q`. We follow the displayed form and the list of cases. -/
public theorem stationary_sound_type {n : ℕ} (hn : 2 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c) :
    let Q := fun ξ : EuclideanSpace ℝ (Fin n) => c ^ 2 * ‖ξ‖ ^ 2 - ⟪v, ξ⟫_ℝ ^ 2
    let L := ℝ ∙ v
    (‖v‖ < c → ∀ ξ, ξ ≠ 0 → 0 < Q ξ) ∧
    (‖v‖ = c → finrank ℝ L = 1 ∧ (∀ ξ, 0 ≤ Q ξ) ∧ (∀ ξ, Q ξ = 0 ↔ ξ ∈ L)) ∧
    (c < ‖v‖ → IsCompl L Lᗮ ∧ finrank ℝ L = 1 ∧
      finrank ℝ Lᗮ = n - 1 ∧ 0 < finrank ℝ Lᗮ ∧
      (∀ x ∈ L, x ≠ 0 → Q x < 0) ∧ (∀ y ∈ Lᗮ, y ≠ 0 → 0 < Q y)) ∧
    (∀ x ∈ L, ∀ y ∈ Lᗮ, Q (x + y) = (c ^ 2 - ‖v‖ ^ 2) * ‖x‖ ^ 2 + c ^ 2 * ‖y‖ ^ 2) := by
  intro Q L
  have splitQ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ L)
      (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Lᗮ) :
      Q (x + y) = (c ^ 2 - ‖v‖ ^ 2) * ‖x‖ ^ 2 + c ^ 2 * ‖y‖ ^ 2 := by
    have hvy : ⟪v, y⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    dsimp only [Q]
    rw [norm_add_sq_real, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hvy, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have onLine (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ L) :
      Q x = (c ^ 2 - ‖v‖ ^ 2) * ‖x‖ ^ 2 := by
    simpa using splitQ x hx 0 (Submodule.zero_mem _)
  have hc2 := sq_pos_of_pos hc
  refine ⟨?_, ?_, ?_, splitQ⟩
  · intro hv ξ hξ
    have h := (abs_real_inner_le_norm v ξ).trans_lt
      (mul_lt_mul_of_pos_right hv (norm_pos_iff.mpr hξ))
    have h' := (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg hc.le (norm_nonneg ξ))).2 h
    rw [sq_abs, mul_pow] at h'
    exact sub_pos.mpr h'
  · intro hv
    have hv0 : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_eq hc hv.symm)
    refine ⟨finrank_span_singleton hv0, ?_, ?_⟩
    · intro ξ
      obtain ⟨x, hx, y, hy, rfl⟩ := L.exists_add_mem_mem_orthogonal ξ
      rw [splitQ x hx y hy, hv, sub_self, zero_mul, zero_add]
      exact mul_nonneg hc2.le (sq_nonneg _)
    · intro ξ
      constructor
      · obtain ⟨x, hx, y, hy, rfl⟩ := L.exists_add_mem_mem_orthogonal ξ
        intro h
        rw [splitQ x hx y hy, hv, sub_self, zero_mul, zero_add] at h
        have hy0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hc2.ne'))
        rwa [hy0, add_zero]
      · intro hξ
        rw [onLine ξ hξ, hv, sub_self, zero_mul]
  · intro hv
    have hL : finrank ℝ L = 1 := finrank_span_singleton (norm_pos_iff.mp (hc.trans hv))
    have hW : finrank ℝ Lᗮ = n - 1 := by
      apply Submodule.finrank_add_finrank_orthogonal'
      rw [hL, finrank_euclideanSpace_fin]
      omega
    refine ⟨L.isCompl_orthogonal, hL, hW, ?_, ?_, ?_⟩
    · rw [hW]
      exact Nat.sub_pos_of_lt hn
    · intro x hx hne
      rw [onLine x hx]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr ((sq_lt_sq₀ hc.le (norm_nonneg _)).2 hv))
        (sq_pos_of_pos (norm_pos_iff.mpr hne))
    · intro y hy hne
      have h : Q y = c ^ 2 * ‖y‖ ^ 2 := by
        simpa using splitQ 0 (Submodule.zero_mem _) y hy
      rw [h]
      exact mul_pos hc2 (sq_pos_of_pos (norm_pos_iff.mpr hne))

end PhyslibExt.ClassicalMechanics.WaveEquation
