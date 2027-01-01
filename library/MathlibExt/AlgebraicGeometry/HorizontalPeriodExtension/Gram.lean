/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Frame
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.ProjectionEnergy
import Mathlib.Tactic.Linarith

/-!
# Gram determinants for filtration frames

The flat Hermitian form may be indefinite. In an orthonormal frame for the
positive metric on a level, the matrix for the flat form represents the
sign involution, so its determinant has norm one.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x y : EuclideanSpace ℂ (Fin r)}

variable {k : ℕ} {s : Fin k → EuclideanSpace ℂ (Fin r)}

/-- The flat Gram matrix, with the vector in the linear argument indexing the row. -/
def gram (s : Fin k → E) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => flatForm H (s j) (s i)

/-- Change of frame for the flat Gram matrix, also valid for singular row combinations. -/
theorem gram_combine (A : Matrix (Fin k) (Fin k) ℂ) (s : Fin k → E) :
    gram H (combine A s) = A * gram H s * star A := by
  ext i j
  simp only [gram, Matrix.of_apply, combine, map_sum, LinearMap.sum_apply,
    map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, starRingEnd_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.star_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The norm of the flat Gram determinant scales by the squared norm of the
determinant of the coefficient matrix. -/
theorem gram_scale (A : Matrix (Fin k) (Fin k) ℂ) (s : Fin k → E) :
    ‖(gram H (combine A s)).det‖ = ‖A.det‖ ^ 2 * ‖(gram H s).det‖ := by
  rw [gram_combine, Matrix.det_mul, Matrix.det_mul,
    show (star A).det = star A.det from Matrix.det_conjTranspose _, norm_mul, norm_mul,
    norm_star]
  ring

/-- The sign operator is an involution at every positive height. -/
theorem parity_involution (hz : 0 < z.im) (x : E) : parity H z (parity H z x) = x := by
  have h : parity H z * parity H z = 1 := by
    apply ext_pieces H hz
    intro i v hv
    change parity H z (parity H z v) = v
    unfold parity
    rw [diagonal_action H hz hv, map_smul, diagonal_action H hz hv, smul_smul, ← mul_zpow]
    simp
  exact congrArg (fun A : E →L[ℂ] E => A x) h

/-- The sign operator preserves each filtration level on the upper half-plane. -/
theorem parity_mem (hz : 0 < z.im) (hx : x ∈ level H p z) : parity H z x ∈ level H p z := by
  have h : project H p z * parity H z = parity H z * project H p z := by
    rw [project_diagonal H hz]
    apply ext_pieces H hz
    intro i v hv
    unfold parity
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diagonal_action H hz hv,
      diagonal_action H hz hv, map_smul, map_smul, diagonal_action H hz hv,
      diagonal_action H hz hv, smul_comm]
  have he := congrArg (fun A : E →L[ℂ] E => A x) h
  rw [mul_apply_eq_comp, mul_apply_eq_comp, project_fix H hz hx] at he
  rw [← he]
  exact project_mem H hz _ _

/-- A filtration level of dimension `k` at positive height has a frame indexed by
`Fin k` with Hodge-orthonormal vectors. -/
theorem level_orthonormal (hz : 0 < z.im) (hk : Module.finrank ℂ (level H p z) = k) :
    ∃ u : Fin k → E, IsFrame (level H p z) u ∧
      IsDual u (fun i => (metricForm H z (u i)).toContinuousLinearMap) := by
  subst k
  let L := level H p z
  obtain ⟨b, hb⟩ := metric_basis ((metricForm H z).domRestrict₁₂ L L)
    (fun x y => metricForm_star H hz x y)
    (fun x hx => metricForm_pos H hz (show x.val ≠ 0 by simpa using hx))
  refine ⟨L.subtype ∘ b, ⟨b.linearIndependent.map' L.subtype L.ker_subtype, ?_⟩, ?_⟩
  · rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  intro i j
  exact (hb (b j) i).symm.trans (b.repr_self_apply j i)

/-- In a Hodge-orthonormal frame of a filtration level at positive height
the norm of the flat Gram determinant is one. -/
theorem gram_unit (hz : 0 < z.im) (hs : IsFrame (level H p z) s)
    (hl : IsDual s (fun i => (metricForm H z (s i)).toContinuousLinearMap)) :
    ‖(gram H s).det‖ = 1 := by
  let u := fun i => parity H z (s i)
  let l := fun i => (metricForm H z (s i)).toContinuousLinearMap
  have eq : gram H s = samples u l := by
    ext i j
    change flatForm H (s j) (s i) = flatForm H (s j) (parity H z (parity H z (s i)))
    rw [parity_involution H hz]
  have he : combine (gram H s) s = u := by
    rw [eq]
    exact hs.recover hl fun i => parity_mem H hz (hs.mem i)
  have hu : combine (gram H s) u = s := by
    rw [show combine (gram H s) u = _ from (map_combine (gram H s) s (parity H z)).symm, he]
    exact funext fun i => parity_involution H hz (s i)
  have h := samples_combine (gram H s) u l
  rw [hu, isDual_iff_samples.mp hl, ← eq] at h
  have hd := congrArg (fun A => ‖Matrix.det A‖) h
  rw [Matrix.det_one, norm_one, Matrix.det_mul, norm_mul] at hd
  nlinarith [norm_nonneg (gram H s).det]

/-- Every frame of a filtration level on the upper half-plane has nonzero
flat Gram determinant. -/
theorem gram_ne (hz : 0 < z.im) (hs : IsFrame (level H p z) s) :
    (gram H s).det ≠ 0 := by
  obtain ⟨u, hu, hl⟩ := level_orthonormal H hz (hs.finrank.trans (Fintype.card_fin k))
  obtain ⟨A, -, rfl⟩ := hs.transition hu
  have he := gram_unit H hz hu hl
  rw [gram_scale] at he
  intro h
  simp [h] at he

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
