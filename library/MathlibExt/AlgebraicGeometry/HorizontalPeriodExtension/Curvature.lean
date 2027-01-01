/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Adjoints
public import Mathlib.LinearAlgebra.Trace

/-!
# Curvature bound for a polarized period variation

An orthonormal basis for the Hodge metric at a point of the upper half-plane realizes
the adjoint identities as conjugate-transpose identities. The trace of the squared
grading is constant there because each filtration level has constant rank.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

local notation "dz" => wirtinger (-Complex.I)
local notation "db" => wirtinger Complex.I

/-- Every positive Hermitian form on a finite-dimensional complex vector space admits
a basis with coordinates given by pairing against its elements, by `stdOrthonormalBasis`. -/
theorem metric_basis {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (h : F →ₛₗ[starRingEnd ℂ] F →ₗ[ℂ] ℂ) (hs : ∀ x y, star (h x y) = h y x)
    (hp : ∀ x, x ≠ 0 → 0 < (h x x).re) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F, ∀ x i, b.repr x i = h (b i) x := by
  let c : InnerProductSpace.Core ℂ F :=
    { inner := fun x y => h x y
      conj_inner_symm := fun x y => hs y x
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        exact (hp x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp [map_smulₛₗ]
      definite := fun x he => by
        by_contra hx
        have hg := hp x hx
        simp [he] at hg }
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := F)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ F)
  let b := stdOrthonormalBasis ℂ F
  exact ⟨b.toBasis, fun x i => (b.coe_toBasis_repr_apply x i).trans (b.repr_apply_apply x i)⟩

section Operators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The ordinary trace as a continuous complex-linear functional on endomorphisms
of a finite-dimensional normed complex space. -/
def opTrace : (F →L[ℂ] F) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ F).comp LinearMap.toContinuousLinearMap.symm.toLinearMap)

/-- Matrix representation of continuous endomorphisms in a finite basis. -/
def matrixIn {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ F) :
    (F →L[ℂ] F) →ₐ[ℂ] Matrix ι ι ℂ :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
    (AlgHom.ofLinearMap LinearMap.toContinuousLinearMap.symm.toLinearMap rfl (fun _ _ => rfl))

/-- The coordinate formula for the operator trace from `LinearMap.trace_eq_matrix_trace`. -/
theorem opTrace_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ F)
    (A : F →L[ℂ] F) : opTrace A = (matrixIn b A).trace :=
  LinearMap.trace_eq_matrix_trace ℂ b A.toLinearMap

/-- In a basis with coordinates given by a Hermitian form, adjoint operators have
conjugate-transpose matrices. -/
theorem matrixIn_star {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Module.Basis ι ℂ F}
    {h : F →ₛₗ[starRingEnd ℂ] F →ₗ[ℂ] ℂ} (hs : ∀ x y, star (h x y) = h y x)
    (hb : ∀ x i, b.repr x i = h (b i) x) {A B : F →L[ℂ] F}
    (ha : ∀ x y, h (A x) y = h x (B y)) : star (matrixIn b A) = matrixIn b B := by
  ext i j
  rw [Matrix.star_apply]
  change star (LinearMap.toMatrix b b A.toLinearMap j i) = LinearMap.toMatrix b b B.toLinearMap i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change star (b.repr (A (b i)) j) = b.repr (B (b j)) i
  rw [hb, hb, hs, ha]

end Operators

variable {V : ModuleCat.{0} ℚ} {C : RationalComplexification V}
  {r : ℕ} {e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)} {w : ℤ}
  (H : PolarizedPeriodVariation C e w)

local notation "E" => EuclideanSpace ℂ (Fin r)

variable {z : ℂ} {p q : ℤ} {x y : EuclideanSpace ℂ (Fin r)}

/-- The trace of the opposed projection at a point of the upper half-plane is its
level's rank, by `LinearMap.IsProj.trace`. -/
theorem trace_project (hz : 0 < z.im) (p : ℤ) :
    opTrace (project H p z) = (Module.finrank ℂ (level H p z) : ℂ) := by
  have h : LinearMap.IsProj (level H p z) (project H p z).toLinearMap :=
    ⟨project_mem H hz p, fun _ h => project_fix H hz h⟩
  exact h.trace

/-- The trace of the square of the grading is constant on the upper half-plane. -/
theorem trace_grading {t : ℂ} (hz : 0 < z.im) (ht : 0 < t.im) :
    opTrace (grading H z * grading H z) = opTrace (grading H t * grading H t) := by
  have sq (v : ℂ) (hv : 0 < v.im) :
      grading H v * grading H v = diagonal H (fun i => (i : ℂ) ^ 2) v := by
    apply ext_pieces H hv
    intro i u hu
    unfold grading
    rw [mul_apply_eq_comp, diagonal_action H hv hu, map_smul, diagonal_action H hv hu,
      diagonal_action H hv hu, smul_smul, sq]
  rw [sq z hz, sq t ht, diagonal, diagonal, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, component, component, map_sub, map_sub,
    trace_project H hz, trace_project H hz, trace_project H ht, trace_project H ht,
    level_rank H hz ht, level_rank H hz ht]

/-- The trace expression for the horizontal energy. It takes complex values and is real on
the upper half-plane. -/
def density : ℂ → ℂ :=
  horizontalEnergy opTrace (dz (grading H)) (db (grading H))

/-- One plus the real part of the trace of the squared grading at `i`. -/
def gradingConstant : ℝ := 1 + (opTrace (grading H Complex.I * grading H Complex.I)).re

/-- The grading constant is positive, including for rank zero. -/
theorem gradingConstant_pos : 0 < gradingConstant H := by
  have hi : 0 < Complex.I.im := by simp
  obtain ⟨b, hb⟩ := metric_basis _ (metricForm_star H hi) (fun _ hx => metricForm_pos H hi hx)
  have hw := matrixIn_star (metricForm_star H hi) hb (metric_grading H hi)
  have hh := trace_square (matrixIn b (grading H Complex.I))
  rw [hw] at hh
  rw [gradingConstant, opTrace_matrix b, map_mul, hh, Complex.ofReal_re]
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The density is real C² at every point of the upper half-plane. -/
theorem density_smooth (hz : 0 < z.im) : ContDiffAt ℝ 2 (density H) z := by
  have h := grading_horizontal H hz
  exact (((opTrace (F := E)).restrictScalars ℝ).contDiff.contDiffAt.comp z
    (h.raise.mul h.lower)).neg

/-- At each point in the upper half-plane the horizontal energy of the variation is
real, nonnegative, and satisfies the curvature inequality with a common positive
constant. This is the denominator-free form, valid also at zero energy. -/
theorem density_curvature (hz : 0 < z.im) :
    (density H z).im = 0 ∧ 0 ≤ (density H z).re ∧
    (density H z).re ^ 3 ≤ gradingConstant H *
      ((density H z).re * (db (dz (density H)) z).re - ‖dz (density H) z‖ ^ 2) := by
  obtain ⟨b, hb⟩ := metric_basis _ (metricForm_star H hz) (fun _ hx => metricForm_pos H hz hx)
  have adj {A B : E →L[ℂ] E} (h : ∀ x y, metricForm H z (A x) y = -metricForm H z x (B y)) :
      matrixIn b B = -star (matrixIn b A) := by
    have he : ∀ x y, metricForm H z (A x) y = metricForm H z x ((-B) y) :=
      fun x y => by rw [h, neg_apply, map_neg]
    rw [matrixIn_star (metricForm_star H hz) hb he, map_neg, neg_neg]
  rw [gradingConstant, trace_grading H (by simp) hz]
  refine horizontal_curvature (W := grading H) ?_ (matrixIn b) (opTrace_matrix b)
    (matrixIn_star (metricForm_star H hz) hb (metric_grading H hz))
    (adj fun x y => (metric_derivatives H hz x y).1)
    (adj fun x y => (metric_derivatives H hz x y).2)
  filter_upwards [Complex.continuous_im.continuousAt.eventually
    (lt_mem_nhds hz)] with t ht using grading_horizontal H ht

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
