/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Curvature
import Mathlib.Tactic.Linarith

/-!
# Energy of a single filtration level

On the upper half-plane, the product of the two projection derivatives selects a pair
of consecutive grades. The real part of its trace contributes a single nonpositive
summand to minus the horizontal energy.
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

/-- Expression for the filtration projection by a step function of the grading
on the upper half-plane. -/
theorem project_diagonal (hz : 0 < z.im) (p : ℤ) :
    project H p z = diagonal H (fun i => if p ≤ i then 1 else 0) z := by
  apply ext_pieces H hz
  intro i x hx
  rw [diagonal_action H hz hx]
  split
  · rename_i hi
    rw [project_fix H hz (level_anti H hz hi hx.1), one_smul]
  · rw [project_kill H hz (opposite_mono H hz (show i + 1 ≤ p by omega) hx.2), zero_smul]

/-- The holomorphic derivative of the filtration projection acts by lowering
its own grade, and vanishes on all other grades, at positive height. -/
theorem project_lower (hz : 0 < z.im) (p : ℤ) :
    dz (project H p) z = dz (grading H) z * component H p z := by
  have he : Filter.EventuallyEq (nhds z) (project H p)
      (diagonal H (fun i => if p ≤ i then 1 else 0)) := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds hz)] with t ht using project_diagonal H ht p
  rw [wirtinger_congr _ he]
  apply ext_pieces H hz
  intro i v hv
  rw [differentiated_action H hz hv _ (component_derivatives H hz hv).1, mul_apply_eq_comp]
  by_cases h : p = i
  · subst i
    have hfix : component H p z v = v := by
      change project H p z v - project H (p + 1) z v = v
      rw [project_fix H hz hv.1, project_kill H hz hv.2, sub_zero]
    rw [hfix, (grading_derivatives H hz hv).1, ite_eq_left le_rfl, ite_eq_right (by omega),
      sub_zero, one_smul]
  have hs : (if p ≤ i then (1 : ℂ) else 0) = if p ≤ i - 1 then 1 else 0 := by
    split <;> split <;> first | rfl | omega
  rw [component_other H hz hv h, map_zero, hs, sub_self, zero_smul]

/-- On the piece immediately below a filtration level in the upper half-plane,
its antiholomorphic projection derivative agrees with the raising operator. -/
theorem project_raise (hz : 0 < z.im) (hx : x ∈ piece H (p - 1) z) :
    db (project H p) z x = db (grading H) z x := by
  rw [(grading_derivatives H hz hx).2]
  unfold component
  rw [sub_add_cancel]
  have d (i : ℤ) := (project_smooth H hz i).differentiableAt (by decide)
  rw [wirtinger_sub _ (d _) (d _), sub_apply, (project_on_level H hz hx.1).1, zero_sub, neg_neg]

/-- The product of the two projection derivatives at a point in the upper
half-plane is the raising-lowering product restricted to one grade. -/
theorem project_mixed (hz : 0 < z.im) (p : ℤ) :
    db (project H p) z * dz (project H p) z =
      db (grading H) z * dz (grading H) z * component H p z := by
  rw [project_lower H hz, mul_assoc (db (grading H) z)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp]
  exact project_raise H hz (grading_shift H hz (component_mem H hz p v)).1

private theorem component_self (hz : 0 < z.im) (p : ℤ) (x y : E) :
    metricForm H z (component H p z x) y = metricForm H z x (component H p z y) := by
  have c : component H p z = diagonal H (fun i => if i = p then 1 else 0) z := by
    apply ext_pieces H hz
    intro i v hv
    rw [diagonal_action H hz hv]
    split
    · rename_i h
      subst i
      change project H p z v - project H (p + 1) z v = _
      rw [project_fix H hz hv.1, project_kill H hz hv.2, sub_zero, one_smul]
    · exact (component_other H hz hv (Ne.symm ‹i ≠ p›)).trans (zero_smul _ _).symm
  have comm : component H p z * parity H z = parity H z * component H p z := by
    apply ext_pieces H hz
    intro i v hv
    rw [c]
    unfold parity
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diagonal_action H hz hv, diagonal_action H hz hv,
      map_smul, map_smul, diagonal_action H hz hv, diagonal_action H hz hv, smul_comm]
  change flatForm H (component H p z x) (parity H z y) =
    flatForm H x ((parity H z * component H p z) y)
  rw [← comm, c, diagonal_symmetric H hz (fun i => by split <;> simp), mul_apply_eq_comp]

private theorem restricted_trace (hz : 0 < z.im) (A : E →L[ℂ] E) (ha : A * A = A)
    (hs : ∀ x y : E, metricForm H z (A x) y = metricForm H z x (A y)) :
    (opTrace (db (grading H) z * dz (grading H) z * A)).re ≤ 0 := by
  obtain ⟨b, hb⟩ := metric_basis _ (metricForm_star H hz) (fun _ hx => metricForm_pos H hz hx)
  have adj (u v : E) : metricForm H z ((dz (grading H) z * A) u) v =
      metricForm H z u ((-(A * db (grading H) z)) v) := by
    rw [mul_apply_eq_comp, (metric_derivatives H hz _ _).1, hs, neg_apply, mul_apply_eq_comp,
      map_neg]
  have hh := trace_square (matrixIn b (dz (grading H) z * A))
  rw [matrixIn_star (metricForm_star H hz) hb adj, ← map_mul (matrixIn b),
    ← opTrace_matrix, neg_mul, map_neg, mul_assoc A, ← mul_assoc (db (grading H) z)] at hh
  have cyc (X Y : E →L[ℂ] E) : opTrace (X * Y) = opTrace (Y * X) :=
    LinearMap.trace_mul_comm ℂ X.toLinearMap Y.toLinearMap
  rw [cyc A, mul_assoc _ A, ha] at hh
  have h := congrArg Complex.re hh
  rw [Complex.neg_re, Complex.ofReal_re] at h
  exact neg_nonneg.mp (h.symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The trace of the product of projection derivatives at positive height
has real part between minus the total horizontal energy and zero. -/
theorem project_energy (hz : 0 < z.im) (p : ℤ) :
    (opTrace (db (project H p) z * dz (project H p) z)).re ∈
      Set.Icc (-(density H z).re) 0 := by
  have ha : component H p z * component H p z = component H p z := by
    apply ContinuousLinearMap.ext
    intro v
    have h := component_mem H hz p v
    rw [mul_apply_eq_comp]
    change project H p z (component H p z v) - project H (p + 1) z (component H p z v) = _
    rw [project_fix H hz h.1, project_kill H hz h.2, sub_zero]
  rw [project_mixed H hz p]
  refine ⟨?_, restricted_trace H hz _ ha (component_self H hz p)⟩
  have h := restricted_trace H hz (1 - component H p z)
    (by rw [sub_mul, one_mul, mul_sub, mul_one, ha, sub_self, sub_zero])
    (by
      intro u v
      change metricForm H z (u - component H p z u) v = metricForm H z u (v - component H p z v)
      rw [map_sub, LinearMap.sub_apply, map_sub, component_self H hz])
  rw [mul_sub, mul_one, map_sub, Complex.sub_re] at h
  rw [density, horizontalEnergy, Complex.neg_re, neg_neg]
  exact sub_nonpos.mp h

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
