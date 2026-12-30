/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannPrimitive
public import MathlibExt.Analysis.PDE.NeumannSampling

/-!
# Separate spatial and time tests

Products of compactly supported smooth tests give spatial L² pairings
weighted by a time test or its derivative. These identities apply both to
interior spatial tests and to tests meeting the spatial boundary.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

noncomputable section

variable {n : ℕ} {U W : Set (E n)} {T : ℝ} {S : Set ℝ}
  {φ : E n → ℝ} {a : ℝ → ℝ}

local notation "I" => Ioo (0 : ℝ) T

/-- A spatial test times a scalar time test is a space-time test with support
in the product of the two prescribed sets. -/
public theorem product_test (hφ : IsTestFunctionOn W φ) (ha : TimeTest S a) :
    IsSpaceTimeTestFunction (W ×ˢ S) (fun z => φ z.1 * a z.2) := by
  have ht : tsupport (fun z : E n × ℝ => φ z.1 * a z.2) ⊆ tsupport φ ×ˢ tsupport a := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    have h : φ z.1 * a z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h), subset_tsupport _ (right_ne_zero_of_mul h)⟩
  exact ⟨(hφ.1.comp contDiff_fst).mul (ha.1.comp contDiff_snd),
    (hφ.2.1.isCompact.prod ha.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans (prod_mono hφ.2.2 ha.2.2)⟩

private theorem product_deriv (hφ : IsTestFunctionOn W φ) (ha : TimeTest S a)
    (z v : E n × ℝ) :
    fderiv ℝ (fun w : E n × ℝ => φ w.1 * a w.2) z v =
      φ z.1 * (deriv a z.2 * v.2) + a z.2 * fderiv ℝ φ z.1 v.1 := by
  have hp := ((hφ.1.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have ht := ((ha.1.differentiable (by simp)) z.2).hasDerivAt.comp_hasFDerivAt z
    (𝕜 := ℝ) hasFDerivAt_snd
  change fderiv ℝ ((φ ∘ Prod.fst) * (a ∘ Prod.snd)) z v = _
  rw [(hp.mul ht).fderiv]
  rfl

private theorem separate (u w : SpaceTimeL2 U T) (v : ScalarL2 U) {f : E n → ℝ}
    (hv : ⇑v =ᵐ[volume.restrict U] f) (b : ℝ → ℝ)
    (hw : ⇑w =ᵐ[(volume.restrict U).prod (volume.restrict I)] fun z => f z.1 * b z.2) :
    IntegrableOn (fun t => b t * ⟪slice u t, v⟫) I ∧
      ⟪u, w⟫ = ∫ t in I, b t * ⟪slice u t, v⟫ := by
  have he : (fun t => ⟪slice u t, slice w t⟫) =ᵐ[volume.restrict I]
      fun t => b t * ⟪slice u t, v⟫ := by
    filter_upwards [slice_eq hw] with t ht
    have hs : slice w t = b t • v := by
      refine Lp.ext (ht.trans (EventuallyEq.trans ?_ (Lp.coeFn_smul (b t) v).symm))
      filter_upwards [hv] with x hx
      simp [hx, mul_comm]
    rw [hs, real_inner_smul_right]
  exact ⟨(inner_slices u w).1.congr he, (inner_slices u w).2.trans (integral_congr_ae he)⟩

/-- Pairing with a product test integrates the spatial pairing against the time test. -/
public theorem product_pair (u : SpaceTimeL2 U T) (hφ : IsTestFunctionOn W φ)
    (ha : TimeTest S a) :
    IntegrableOn (fun t => a t * ⟪slice u t, test U hφ⟫) I ∧
      ⟪u, joint U T (product_test hφ ha)⟫ = ∫ t in I, a t * ⟪slice u t, test U hφ⟫ :=
  separate u _ _ (test_ae U hφ) a (joint_ae U T _)

/-- Pairing with the time derivative of a product test uses the derivative of
the scalar time factor. -/
public theorem product_time (u : SpaceTimeL2 U T) (hφ : IsTestFunctionOn W φ)
    (ha : TimeTest S a) :
    IntegrableOn (fun t => deriv a t * ⟪slice u t, test U hφ⟫) I ∧
      ⟪u, jointD U T (product_test hφ ha) (0, 1)⟫ =
        ∫ t in I, deriv a t * ⟪slice u t, test U hφ⟫ := by
  refine separate u _ _ (test_ae U hφ) (deriv a)
    ((jointD_ae U T _ _).trans (.of_forall fun z => ?_))
  simp [product_deriv hφ ha]

/-- Pairing with a spatial partial derivative of a product test differentiates
only the spatial factor. -/
public theorem product_partial (u : SpaceTimeL2 U T) (hφ : IsTestFunctionOn W φ)
    (ha : TimeTest S a) (j : Fin n) :
    IntegrableOn (fun t => a t * ⟪slice u t, testGrad U hφ j⟫) I ∧
      ⟪u, jointD U T (product_test hφ ha) (EuclideanSpace.single j 1, 0)⟫ =
        ∫ t in I, a t * ⟪slice u t, testGrad U hφ j⟫ := by
  refine separate u _ _ (testGrad_ae U hφ j) a
    ((jointD_ae U T _ _).trans (.of_forall fun z => ?_))
  simp [product_deriv hφ ha, partialDeriv, mul_comm]

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann
