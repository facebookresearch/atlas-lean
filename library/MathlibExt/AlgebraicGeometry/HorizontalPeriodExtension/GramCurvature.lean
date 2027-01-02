/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Gram
public import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Jacobi
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Curvature of the determinant of a filtration level

We differentiate the Gram determinant by rows. Projection of each differentiated
frame vector gives the coefficients of the corresponding row derivative. A
holomorphic choice of coordinate functionals to first order at the center
leaves only the projection derivative in the mixed derivative.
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
local notation "lap" => Laplacian.laplacian

variable {k : ℕ} {s : Fin k → ℂ → EuclideanSpace ℂ (Fin r)}
  {l : Fin k → EuclideanSpace ℂ (Fin r) →L[ℂ] ℂ}

/-- The flat pairing of two curves analytic at a point is real C² there. -/
theorem flatForm_smooth {f g : ℂ → E} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    ContDiffAt ℝ 2 (fun t => flatForm H (f t) (g t)) z := by
  have df : ContDiffAt ℝ 2 (fun t => flatFamily H (f t)) z :=
    (flatFamily H).toContinuousLinearMap.contDiff.contDiffAt.comp z
      (hf.contDiffAt.restrict_scalars ℝ)
  exact (((ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ).contDiff.contDiffAt.comp
    z df).clm_apply (hg.contDiffAt.restrict_scalars ℝ))

/-- For two complex differentiable curves at a point the holomorphic derivative
of their flat pairing differentiates only the second curve. -/
theorem flatForm_wirtinger {f g : ℂ → E} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) :
    dz (fun t => flatForm H (f t) (g t)) z = flatForm H (f z) (deriv g z) := by
  have df : DifferentiableAt ℝ (fun t => flatFamily H (f t)) z :=
    (flatFamily H).toContinuousLinearMap.differentiableAt.comp z (hf.restrictScalars ℝ)
  have hd : DifferentiableAt ℂ (fun t => flatForm H (g z) (f t)) z :=
    (flatForm H (g z)).toContinuousLinearMap.differentiableAt.comp z hf
  have he : (fun t => flatFamily H (f t) (g z)) =
      (fun t => star (flatForm H (g z) (f t))) := funext fun t => (flatForm_star H _ _).symm
  change dz (fun t => flatFamily H (f t) (g t)) z = _
  rw [wirtinger_apply _ df (hg.restrictScalars ℝ), (wirtinger_of_complex hg).1,
    ← wirtinger_eval _ df, he, wirtinger_star (hd.restrictScalars ℝ)]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, (wirtinger_of_complex hd).2,
    map_zero, zero_add]
  rfl

private theorem gram_smooth (ds : ∀ i, AnalyticAt ℂ (s i) z) :
    ContDiffAt ℝ 2 (fun t i j => flatForm H (s j t) (s i t)) z :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => flatForm_smooth H (ds j) (ds i)

/-- At a point where all the frame candidates are analytic, the flat Gram
determinant is real C². No nondegeneracy is required. -/
theorem gram_det_smooth (ds : ∀ i, AnalyticAt ℂ (s i) z) :
    ContDiffAt ℝ 2 (fun t => (gram H (fun i => s i t)).det) z :=
  ((rowDet (ι := Fin k)).contDiff.contDiffAt.restrict_scalars ℝ).comp z (gram_smooth H ds)

/-- At positive height take a family analytic at that point and forming a frame there,
together with dual functionals. The logarithmic Wirtinger derivative of its flat Gram
determinant is the trace of the derivatives projected to the level and expressed in these
coordinates. -/
theorem gram_log_deriv (hz : 0 < z.im) (ds : ∀ i, AnalyticAt ℂ (s i) z)
    (hs : IsFrame (level H p z) (fun i => s i z)) (hl : IsDual (fun i => s i z) l) :
    (gram H (fun i => s i z)).det⁻¹ * dz (fun t => (gram H (fun i => s i t)).det) z =
      ∑ i, l i (project H p z (deriv (s i) z)) := by
  let f := fun t i j => flatForm H (s j t) (s i t)
  let A := Matrix.of fun i j => l j (project H p z (deriv (s i) z))
  have df : DifferentiableAt ℝ f z := (gram_smooth H ds).differentiableAt (by decide)
  have h (i : Fin k) : dz f z i = ∑ j, A i j • f z j := by
    funext m
    have di := differentiableAt_pi.mp df i
    rw [wirtinger_index _ df, wirtinger_index _ di, Finset.sum_apply]
    change dz (fun t => flatForm H (s m t) (s i t)) z =
      ∑ j, A i j • flatForm H (s m z) (s j z)
    rw [flatForm_wirtinger H (ds m).differentiableAt (ds i).differentiableAt]
    have he := flatForm_orthogonal H hz (residual_mem H hz p (deriv (s i) z)) (hs.mem m)
    rw [map_sub, LinearMap.sub_apply] at he
    rw [← flatForm_star, sub_eq_zero.mp he,
      flatForm_star H, ← hs.expand hl (project_mem H hz p (deriv (s i) z)), map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  change (gram H (fun i => s i z)).det⁻¹ * dz (fun t => rowDet (f t)) z = _
  rw [wirtinger_det _ df A h, mul_comm A.trace, ← mul_assoc,
    show rowDet (f z) = (gram H (fun i => s i z)).det from rfl, inv_mul_cancel₀ (gram_ne H hz hs),
    one_mul]
  rfl

private theorem projection_trace (hz : 0 < z.im) (ds : ∀ i, AnalyticAt ℂ (s i) z)
    (hs : ∀ᶠ t in nhds z, IsFrame (level H p t) (fun i => s i t))
    (hl : IsDual (fun i => s i z) l) :
    opTrace (db (project H p) z * dz (project H p) z) =
      ∑ i, l i (db (project H p) z (deriv (s i) z)) := by
  let P := project H p
  let A := db P z * dz P z
  let v i := db P z (deriv (s i) z)
  have dP := (project_smooth H hz p).differentiableAt (by decide)
  have act (i : Fin k) : A (s i z) = v i := by
    have e : Filter.EventuallyEq (nhds z) (fun t => project H p t (s i t)) (s i) := by
      filter_upwards [hs, Complex.continuous_im.continuousAt.eventually
        (lt_mem_nhds hz)] with t ht ht' using project_fix H ht' (ht.mem i)
    have h := wirtinger_congr (-Complex.I) e
    have di := (ds i).differentiableAt
    rw [wirtinger_apply _ dP (di.restrictScalars ℝ), (wirtinger_of_complex di).1] at h
    change db (project H p) z (dz (project H p) z (s i z)) = _
    rw [eq_sub_of_add_eq h, map_sub,
      (project_on_level H hz (project_mem H hz p _)).1, sub_zero]
  have aux (i : Fin k) : P z (v i) = v i := by
    have h := (project_on_opposite H hz (residual_mem H hz p (deriv (s i) z))).2
    rw [map_sub, (project_on_level H hz (project_mem H hz _ _)).1, sub_zero] at h
    exact project_fix H hz h.1
  let Q (i) := ((l i).comp (P z)).smulRight (v i)
  have hA : A = ∑ i, Q i := by
    apply ContinuousLinearMap.ext
    intro u
    have hu := (project_on_opposite H hz (residual_mem H hz p u)).1
    rw [map_sub, sub_eq_zero] at hu
    have he : A u = A (P z u) := congrArg (fun y : E => db P z y) hu
    rw [he, ← hs.self_of_nhds.expand hl (project_mem H hz p u), map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, act]; rfl
  change opTrace A = _
  rw [hA, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (LinearMap.trace_smulRight ((l i).comp (P z)).toLinearMap (v i)).trans
    (congrArg (l i) (aux i))

/-- At positive height, the log norm of the flat Gram determinant of a local
holomorphic filtration frame has Laplacian four times the real part of the trace
of the projection derivative product. -/
theorem gram_laplacian (hz : 0 < z.im) (ds : ∀ i, AnalyticAt ℂ (s i) z)
    (hs : ∀ᶠ t in nhds z, IsFrame (level H p t) (fun i => s i t)) :
    lap (fun t => Real.log ‖(gram H (fun i => s i t)).det‖) z =
      4 * (opTrace (db (project H p) z * dz (project H p) z)).re := by
  obtain ⟨m, dm, hm⟩ := moving_dual (fun i => (ds i).differentiableAt)
    hs.self_of_nhds.independent
  let f := fun t => (gram H (fun i => s i t)).det
  let P := project H p
  let g (i : Fin k) (t : ℂ) := m i t (P t (deriv (s i) t))
  have he : Filter.EventuallyEq (nhds z) (fun t => (f t)⁻¹ * dz f t)
      (fun t => ∑ i, g i t) := by
    have hds : ∀ᶠ t in nhds z, ∀ i, AnalyticAt ℂ (s i) t :=
      Filter.eventually_all.mpr fun i => (ds i).eventually_analyticAt
    filter_upwards [hs, hds, hm, Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds hz)] with t ht hdt hmt ht' using gram_log_deriv H ht' hdt ht hmt
  have dP : DifferentiableAt ℝ P z := (project_smooth H hz p).differentiableAt (by decide)
  have ev {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
      [NormedSpace ℂ G] {A : ℂ → F →L[ℂ] G} {x : ℂ → F}
      (dA : DifferentiableAt ℝ A z) (dx : DifferentiableAt ℝ x z) :
      DifferentiableAt ℝ (fun t => A t (x t)) z :=
    ((ContinuousLinearMap.restrictScalarsL ℂ F G ℝ ℝ).differentiableAt.comp
      z dA).clm_apply dx
  have dd (i) := (ds i).deriv.differentiableAt
  have de (i) := ev dP ((dd i).restrictScalars ℝ)
  have dg (i) : DifferentiableAt ℝ (g i) z := ev ((dm i).restrictScalars ℝ) (de i)
  rw [laplacian_log_norm_ne (gram_det_smooth H ds) (gram_ne H hz hs.self_of_nhds),
    wirtinger_congr _ he, wirtinger_sum _ dg, projection_trace H hz ds hs hm.self_of_nhds]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold g
  rw [wirtinger_apply _ ((dm i).restrictScalars ℝ) (de i), (wirtinger_of_complex (dm i)).2,
    zero_apply, zero_add, wirtinger_apply _ dP ((dd i).restrictScalars ℝ),
    (wirtinger_of_complex (dd i)).2, map_zero, add_zero]

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
