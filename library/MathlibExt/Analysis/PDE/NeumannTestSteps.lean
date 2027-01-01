/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.NeumannSampling
public import MathlibExt.Analysis.PDE.NeumannEuler
public import MathlibExt.Analysis.PDE.NeumannAverages
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Testing the backward grid equations

Integration of a time derivative against a piecewise constant field gives a telescoping
sum. The trace at time zero vanishes when the test is supported in positive time. The
trace at the terminal time pairs with the prescribed terminal datum. Spatial testing
uses the same sections at the later endpoints of the cells.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

namespace MathlibExt.Analysis.PDE.NeumannCylinder.Neumann.Grid

noncomputable section

variable {n : ℕ} {U : Set (E n)} {T : ℝ} (G : Grid T)
  {S : Set (E n × ℝ)} {ψ : E n × ℝ → ℝ}

local notation "I" => Ioo (0 : ℝ) T

private theorem temporal_integral (h : IsSpaceTimeTestFunction S ψ) (x : E n) (i : ℕ) :
    (∫ t in G.cell i, fderiv ℝ ψ (x, t) (0, 1)) =
      ψ (x, G.time i) - ψ (x, G.time (i + 1)) := by
  have hd (t : ℝ) : HasDerivAt (fun s => ψ (x, s)) (fderiv ℝ ψ (x, t) (0, 1)) t := by
    have ht : HasDerivAt (fun s => (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
    exact ((h.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t ht
  have hc : Continuous (fun t => fderiv ℝ ψ (x, t) (0, 1)) :=
    ((h.1.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  rw [cell, ← intervalIntegral.integral_of_le (G.decreasing (Nat.lt_succ_self i)).le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)

private theorem block_time (h : IsSpaceTimeTestFunction S ψ) {i : ℕ} (hi : i < G.count)
    (v : ScalarL2 U) :
    ⟪G.block i v, jointD U T h (0, 1)⟫ =
      ⟪v, test U (section_test h (G.time i))⟫ -
      ⟪v, test U (section_test h (G.time (i + 1)))⟫ := by
  have he := slice_eq (jointD_ae U T h (0, 1))
  let F (z : E n × ℝ) := v z.1 * fderiv ℝ ψ z (0, 1)
  have hf : Integrable F ((volume.restrict U).prod (volume.restrict (G.cell i))) := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict (G.cell i)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact ((Lp.memLp v).comp_fst _).integrable_mul
      (((h.1.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := (0, 1)))).memLp_of_hasCompactSupport (p := 2)
        ((h.2.1.fderiv ℝ).comp_left
          (g := fun L : E n × ℝ →L[ℝ] ℝ => L (0, 1)) rfl))
  have hi' (t : ℝ) : IntegrableOn (fun x => v x * ψ (x, t)) U :=
    (Lp.memLp v).integrable_mul
      ((section_test h t).1.continuous.memLp_of_hasCompactSupport (p := 2)
        (section_test h t).2.1)
  rw [real_inner_comm, G.inner_block, pairing (a := v) EventuallyEq.rfl (test_ae U _),
    pairing (a := v) EventuallyEq.rfl (test_ae U _), ← integral_sub (hi' _) (hi' _)]
  calc
    _ = ∫ t in G.cell i, (∫ x in U, F (x, t)) ∂volume.restrict I := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae he] with t ht
      rw [real_inner_comm, pairing (a := v) EventuallyEq.rfl ht]
    _ = _ := by
      rw [G.restrict_cell hi, ← integral_prod_symm F hf, integral_prod F hf]
      refine integral_congr_ae (.of_forall fun x => ?_)
      unfold F
      change (∫ t in G.cell i, v x * fderiv ℝ ψ (x, t) (0, 1)) = _
      rw [integral_const_mul, G.temporal_integral h, mul_sub]

/-- Pairing the field of updated values against the time derivative of a smooth
space-time test supported in positive time gives the sum of the increments paired
with the later test values, plus the pairing of the initial grid value at time `T`. -/
public theorem time_identity (h : IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ)
    (y : ℕ → ScalarL2 U) :
    ⟪G.piece (fun i => y (i + 1)), jointD U T h (0, 1)⟫ =
      (∑ i ∈ Finset.range G.count, ⟪y (i + 1) - y i, test U (section_test h (G.time i))⟫) +
      ⟪y 0, test U (section_test h T)⟫ := by
  have hz : test U (section_test h 0) = 0 := by
    apply Lp.ext
    refine (test_ae U _).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
    refine .of_forall fun x => image_eq_zero_of_notMem_tsupport ?_
    exact fun hx => (lt_irrefl (0 : ℝ)) (h.2.2 hx).2
  let W (j : ℕ) := test U (section_test h (G.time j))
  have ht := Finset.sum_range_sub' (fun i => ⟪y i, W i⟫) G.count
  have hz' : W G.count = 0 := by simpa [W, time, G.total] using hz
  rw [hz', inner_zero_right, sub_zero] at ht
  have h₀ : W 0 = test U (section_test h T) := by simp [W, time]
  rw [piece, sum_inner, ← h₀, ← ht, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [G.block_time h (Finset.mem_range.mp hi), inner_sub_left]
  unfold W
  ring

/-- A sequence of weak spatial gradients satisfies the spatial integration by parts
identity on the grid against sampled interior tests. -/
public theorem spatial_identity (h : IsSpaceTimeTestFunction (cylinder U T) ψ)
    (y : ℕ → ScalarL2 U) (g : ℕ → Grad U)
    (hy : ∀ i < G.count, HasGradient (y i) (g i)) (j : Fin n) :
    ⟪G.piece y, G.piece (fun i => testGrad U (section_test h (G.time i)) j)⟫ =
      -⟪G.piece (fun i => g i j), G.piece (fun i => test U (section_test h (G.time i)))⟫ := by
  rw [G.inner_piece, G.inner_piece, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg (G.h * ·) (Finset.sum_congr rfl fun i hi => ?_)
  have he := hy i (Finset.mem_range.mp hi) j _ (section_interior h (G.time i))
  have hx : testGrad U (section_interior h (G.time i)) j =
      testGrad U (section_test h (G.time i)) j :=
    Lp.ext ((testGrad_ae _ _ _).trans (testGrad_ae _ _ _).symm)
  have hv : test U (section_interior h (G.time i)) = test U (section_test h (G.time i)) :=
    Lp.ext ((test_ae _ _).trans (test_ae _ _).symm)
  rwa [hx, hv] at he

/-- For a smooth space-time test supported in positive time, the pairing with its
time derivative equals the pairing of the reconstructed difference quotients with the
sampled test plus the terminal pairing, by `time_identity`. -/
public theorem rate_identity (h : IsSpaceTimeTestFunction (univ ×ˢ Ioi 0) ψ)
    (y : ℕ → ScalarL2 U) :
    ⟪G.piece (fun i => y (i + 1)), jointD U T h (0, 1)⟫ =
      ⟪G.piece (fun i => G.h⁻¹ • (y (i + 1) - y i)),
        G.piece (fun i => test U (section_test h (G.time i)))⟫ +
      ⟪y 0, test U (section_test h T)⟫ := by
  rw [G.time_identity h y, G.inner_piece, Finset.mul_sum]
  simp only [real_inner_smul_left, mul_inv_cancel_left₀ G.pos.ne']

/-- Pairing a reconstructed gradient with the sampled gradient of a space-time test
sums the spatial gradient pairings weighted by the step. -/
public theorem grad_identity (h : IsSpaceTimeTestFunction S ψ) (g : ℕ → Grad U) :
    (∑ j, ⟪G.piece (fun i => g i j),
      G.piece (fun i => testGrad U (section_test h (G.time i)) j)⟫) =
      G.h * ∑ i ∈ Finset.range G.count, ⟪g i, testGrad U (section_test h (G.time i))⟫ := by
  simp only [G.inner_piece, PiLp.inner_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- Neumann steps of size `a h` forced by cell averages give the grid variational
equation for every smooth compactly supported space-time test, using the difference
quotient with denominator `h` and the later endpoint of each cell. -/
public theorem step_identity (h : IsSpaceTimeTestFunction S ψ)
    (a : ℝ) (y : ℕ → ScalarL2 U) (g : ℕ → Grad U) (F : SpaceTimeL2 U T)
    (hs : ∀ i < G.count, IsStep (a * G.h) (y i) (G.average i F) (y (i + 1)) (g i)) :
    ⟪G.piece (fun i => G.h⁻¹ • (y (i + 1) - y i)),
      G.piece (fun i => test U (section_test h (G.time i)))⟫ +
      a * (∑ j, ⟪G.piece (fun i => g i j),
        G.piece (fun i => testGrad U (section_test h (G.time i)) j)⟫) =
      a * ⟪F, G.piece (fun i => test U (section_test h (G.time i)))⟫ := by
  rw [G.inner_piece, G.grad_identity h, G.inner_piece_eq]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [real_inner_smul_left, mul_inv_cancel_left₀ G.pos.ne', inner_sub_left]
  have ht := (hs i (Finset.mem_range.mp hi)).eqn _ _
    (hasGradient_test U (section_test h (G.time i)))
  rw [← mul_assoc, ← mul_assoc, sub_add_eq_add_sub, ht, add_sub_cancel_left]

end

end MathlibExt.Analysis.PDE.NeumannCylinder.Neumann.Grid
