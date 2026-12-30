/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.ObliqueProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Tests for the norms of oblique projections

* In the plane, the projection `Q (x, y) = (x + y, 0)` onto the first axis along the line
  `x + y = 0` has kernel `W^⊥` for `W` the line spanned by `(1, 1)`. The least `c` with
  `‖u‖ ≤ c ‖Π_W u‖` on the first axis is `√2`, so `‖Q‖ = √2`, and then `‖1 - Q‖ = √2`.
* For a projection onto a subspace other than `{0}` and the whole space, the first and second
  statements give `‖x - Q x‖ ≤ ‖Q‖ ‖x - Π x‖`.
-/

open MathlibExt.Analysis.InnerProductSpace.ObliqueProjection

namespace MathlibExtTest.Analysis.InnerProductSpace.ObliqueProjectionTests

/-! ### A projection of the plane -/

/-- The linear map `(x, y) ↦ (x + y, 0)`. -/
noncomputable def projₗ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 0 + v 1, 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
    ring

/-- The projection `(x, y) ↦ (x + y, 0)`. -/
noncomputable def proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap projₗ

theorem proj_apply (v : EuclideanSpace ℝ (Fin 2)) : proj v = !₂[v 0 + v 1, 0] := rfl

theorem isIdempotentElem_proj : IsIdempotentElem proj := by
  refine ContinuousLinearMap.ext fun v => ?_
  change proj (proj v) = proj v
  ext i
  fin_cases i <;> simp [proj_apply]

/-- The first axis. -/
noncomputable abbrev axis : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ !₂[1, 0]

/-- The line spanned by `(1, 1)`. -/
noncomputable abbrev diag : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ !₂[1, 1]

theorem range_proj :
    LinearMap.range (proj : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = axis := by
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, axis,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w 0 + w 1, ?_⟩
    ext i
    fin_cases i <;> simp [proj_apply]
  · rintro ⟨a, rfl⟩
    refine ⟨a • !₂[1, 0], ?_⟩
    ext i
    fin_cases i <;> simp [proj_apply]

theorem ker_proj :
    LinearMap.ker (proj : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = diagᗮ := by
  ext v
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Submodule.mem_orthogonal_singleton_iff_inner_right, proj_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  constructor
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp at this
    simp
    linarith
  · intro h
    ext i
    fin_cases i <;> simp at h ⊢
    linarith

theorem norm_diag : ‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ = √2 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_two]

theorem norm_axis (a : ℝ) : ‖a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  rw [norm_smul, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

theorem starProjection_diag (a : ℝ) :
    diag.starProjection (a • !₂[1, 0]) = (a / 2) • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) := by
  rw [Submodule.starProjection_singleton, norm_diag]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_two]

theorem norm_starProjection_diag (a : ℝ) :
    ‖diag.starProjection (a • !₂[1, 0])‖ = |a| / √2 := by
  rw [starProjection_diag, norm_smul, norm_diag, Real.norm_eq_abs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h0 : (0 : ℝ) < √2 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

-- The third statement computes `‖Q‖ = √2`.
theorem norm_proj : ‖proj‖ = √2 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  refine ((isLeast_norm_one_sub axis isIdempotentElem_proj range_proj).2.2 diag ker_proj).unique
    ⟨⟨Real.sqrt_nonneg 2, fun u hu => ?_⟩, fun c ⟨hc, h⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [norm_axis, norm_starProjection_diag, mul_div_cancel₀ _ h2.ne']
  · have := h (1 • !₂[1, 0]) (Submodule.smul_mem _ 1 (Submodule.mem_span_singleton_self _))
    rw [norm_axis, norm_starProjection_diag, abs_one] at this
    rw [mul_one_div, le_div_iff₀ h2, one_mul] at this
    exact this

-- The second statement then gives `‖1 - Q‖ = √2`.
example : ‖1 - proj‖ = √2 := by
  have h := (isLeast_norm_one_sub axis isIdempotentElem_proj range_proj).2.1
  rw [← h ?_ ?_, norm_proj]
  · rw [Ne, Submodule.span_singleton_eq_bot]
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
    simp at this
  · intro htop
    have hmem : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈ axis := htop ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ha
    simp at this

/-! ### The form `‖x - Q x‖ ≤ ‖Q‖ ‖x - Π x‖` -/

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] {Q : E →L[ℝ] E} (hQ : IsIdempotentElem Q)
    (hU : LinearMap.range (Q : E →ₗ[ℝ] E) = U) (h0 : U ≠ ⊥) (h1 : U ≠ ⊤) (x : E) :
    ‖x - Q x‖ ≤ ‖Q‖ * ‖x - U.starProjection x‖ := by
  obtain ⟨h, h', -⟩ := isLeast_norm_one_sub U hQ hU
  rw [h' h0 h1]
  exact h.1.2 x

end MathlibExtTest.Analysis.InnerProductSpace.ObliqueProjectionTests
