/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.HyperbolicWeakSolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Tests for the cylinder convention, the elliptic reduction, and both time derivatives. -/

open MeasureTheory Filter
open MathlibExt.Analysis.PDE MathlibExt.Analysis.PDE.HyperbolicWeakSolution
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} (U : Set (E n))

example (T : ℝ) : Prod.swap ⁻¹' NeumannCylinder.cylinder U T = CylinderSobolev.cylinder T U :=
  Set.preimage_swap_prod U (Set.Ioo 0 T)

-- Testing the original smooth representatives imposes no additional balance condition.
example (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c f u : E n → ℝ)
    (Du : Fin n → E n → ℝ) (L : D U)
    (h : ∀ v : V U, L v + balance U a b c u Du (v.val.1 : E n → ℝ) (fun i => v.val.2 i) =
      ∫ x in U, f x * (v.val.1 : E n → ℝ) x) (φ : E n → ℝ) (hφ : IsTestFunctionOn U φ) :
    L (testVector U φ) + balance U a b c u Du φ (fun i => partialDeriv i φ) =
      ∫ x in U, f x * φ x := by
  obtain ⟨hv, hd⟩ := testVector_spec U hφ
  refine Eq.trans ?_ ((h (testVector U φ)).trans ?_)
  · apply congrArg (_ + ·)
    apply integral_congr_ae
    filter_upwards [hv, ae_all_iff.mpr hd] with x hx hdx
    simp only [hx, hdx]
  · apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]

-- A zero acceleration trajectory gives the elliptic weak equation on almost every slice.
example (T : ℝ) (a : ℝ → Fin n → Fin n → E n → ℝ)
    (b : ℝ → Fin n → E n → ℝ) (c : ℝ → E n → ℝ) (f : ℝ → H U) (g : V U) (h : H U)
    (u : ℝ → V U) (v : ℝ → H U) (hp : (problem U T a b c f g h u v 0).val) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      IsWeakSolutionOn U (a t) (b t) (c t) (f t) (inc U (u t)) := by
  filter_upwards [(problem U T a b c f g h u v 0).property hp] with t ht
  exact ht rfl

-- The zero spatial solution satisfies the full test-space balance.
example (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c : E n → ℝ) :
    At U a b c 0 0 0 := by
  have hd (i : Fin n) : MemLp (0 : E n → ℝ) 2 (volume.restrict U) ∧
      IsWeakPartialDerivOn U i 0 0 := by
    refine ⟨MemLp.zero, fun φ _ => ?_⟩
    simp
  have hz : MemH10On U 0 := by
    refine ⟨MemLp.zero, 0, hd, 0, ?_, ?_, ?_⟩
    · exact fun _ => ⟨contDiff_zero_fun, HasCompactSupport.zero, by simp⟩
    · simp
    · have hzero (i : Fin n) : partialDeriv i (0 : E n → ℝ) = 0 := by
        funext x
        simp [partialDeriv]
      simp [hzero]
  refine ⟨hz, 0, hd, ?_, ?_⟩ <;> simp [balance]

-- A nonzero acceleration detects a missing minus sign in the time tests.
example : timeWeak 1 (fun t => t ^ 2) (fun t => 2 * t) ∧
    timeWeak 1 (fun t => 2 * t) (fun _ => (2 : ℝ)) := by
  have weak (x y : ℝ → ℝ) (hx : ∀ t, HasDerivAt x (y t) t) (hy : Continuous y) :
      timeWeak 1 x y := by
    intro ψ hψ _ hs
    have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl 0) (hs h).1
    have h1 : ψ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl 1) (hs h).2
    have he := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := 0) (b := 1)
      (fun t _ => (hψ.differentiable (by simp) t).hasDerivAt) (fun t _ => hx t)
      ((hψ.continuous_deriv (by simp)).intervalIntegrable _ _) (hy.intervalIntegrable _ _)
    rw [h0, h1, zero_smul, zero_smul, sub_zero, zero_sub,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at he
    exact neg_eq_iff_eq_neg.mp he.symm
  constructor
  · apply weak _ _ _ (continuous_const.mul continuous_id')
    intro t
    simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 2
  · apply weak _ _ _ continuous_const
    intro t
    simpa using (hasDerivAt_id' t).const_mul 2
