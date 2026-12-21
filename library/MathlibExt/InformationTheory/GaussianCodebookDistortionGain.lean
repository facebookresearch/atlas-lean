/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-! # Gaussian squared-error gain from a finite reconstruction codebook -/

namespace InformationTheory

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

private theorem integrable_selected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ} (e : Ω → Fin M) (he : Measurable e) (v : Fin M → Ω → ℝ)
    (hv : ∀ j, Integrable (v j) μ) :
    Integrable (fun x => v (e x) x) μ := by
  classical
  let T := fun j : Fin M => (e ⁻¹' {j}).indicator (v j)
  have hi (j : Fin M) : Integrable (T j) μ :=
    (hv j).indicator (he (measurableSet_singleton j))
  have hs : Integrable (fun x => ∑ j, T j x) μ :=
    integrable_finsetSum Finset.univ fun j _ => hi j
  apply hs.congr
  filter_upwards [] with x
  calc
    (∑ j, T j x) = T (e x) x := by
      apply Finset.sum_eq_single (e x)
      · intro j _ hj
        simp [T, Ne.symm hj]
      · simp
    _ = v (e x) x := by simp [T]

private theorem fixed_gaussian_gain {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let q := fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2 - ‖x - c‖ ^ 2) / 2
    Integrable q γ ∧ Integrable (fun x => Real.exp (q x)) γ ∧
      (∫ x, Real.exp (q x) ∂γ) = 1 := by
  intro γ q
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ c
  have hLaw : HasLaw (fun x => L x) (gaussianReal 0 (‖c‖ ^ 2).toNNReal) γ := by
    refine ⟨L.continuous.measurable.aemeasurable, ?_⟩
    change (stdGaussian (EuclideanSpace ℝ (Fin n))).map (innerSL ℝ c) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have hv : ((‖c‖ ^ 2).toNNReal : ℝ) = ‖c‖ ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg _)
  have hlin : Integrable (fun x => L x) γ := by
    have hi : Integrable id (gaussianReal 0 (‖c‖ ^ 2).toNNReal) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal (1 : ℝ≥0))
    simpa [Function.comp_def] using hLaw.integrable_comp (f := id) hi
  have hex : Integrable (fun x => Real.exp (L x)) γ := by
    have hi : Integrable (fun y : ℝ => Real.exp (1 * y))
        (gaussianReal 0 (‖c‖ ^ 2).toNNReal) := integrable_exp_mul_gaussianReal 1
    simpa [Function.comp_def] using
      hLaw.integrable_comp (f := fun y : ℝ => Real.exp (1 * y)) hi
  have hmean : (∫ x, Real.exp (L x) ∂γ) = Real.exp (‖c‖ ^ 2 / 2) := by
    have h := mgf_gaussianReal hLaw 1
    change (∫ x, Real.exp (1 * L x) ∂γ) = _ at h
    simpa [hv] using h
  have hq (x : EuclideanSpace ℝ (Fin n)) : q x = L x - ‖c‖ ^ 2 / 2 := by
    change (‖x‖ ^ 2 - ‖x - c‖ ^ 2) / 2 = ⟪c, x⟫ - ‖c‖ ^ 2 / 2
    rw [norm_sub_sq_real, real_inner_comm c x]
    ring
  have hqf : q = fun x => L x - ‖c‖ ^ 2 / 2 := funext hq
  rw [hqf]
  refine ⟨hlin.sub (integrable_const _), ?_, ?_⟩
  · simp_rw [Real.exp_sub]
    exact hex.div_const _
  · simp_rw [Real.exp_sub]
    rw [integral_div, hmean, div_self (Real.exp_ne_zero _)]

private theorem gaussian_energy (n : ℕ) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) γ ∧
      (∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 ∂γ) = n := by
  intro γ
  have hp (i : Fin n) : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) => x i)
      γ (gaussianReal 0 1) := by
    simpa [γ] using measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) (S := (1 : Matrix (Fin n) (Fin n) ℝ))
      (i := i) Matrix.PosSemidef.one
  have hi (i : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) => (x i) ^ 2) γ :=
    ((memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (hp i)).integrable_sq
  have hs : (∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
    simpa using h
  have hcoord (i : Fin n) : (∫ x : EuclideanSpace ℝ (Fin n), (x i) ^ 2 ∂γ) = 1 := by
    rw [← hs, ← (hp i).map_eq, integral_map]
    all_goals fun_prop
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hcoord]

/-- **A finite codebook bounds the squared-error gain for a standard Gaussian source.**
Encode a standard Gaussian vector by a measurable choice among
`M` reconstruction points. Let `G` be half the reduction in total squared error relative to
always reconstructing zero. Then `exp G` has mean at most `M`, expected distortion is at
least `n - 2 log M`, and the probability that `G ≥ u` is at most `M / exp u`. All logarithms
are natural. The encoder need not choose a nearest point.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.16(c), p. 548, asks for an asymptotic converse when
the message count equals the dimension. The finite exponential moment and its expectation
and tail consequences for arbitrary finite codebooks are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem gaussian_codebook_distortion_gain {n M : ℕ}
    (c : Fin M → EuclideanSpace ℝ (Fin n)) (e : EuclideanSpace ℝ (Fin n) → Fin M)
    (he : Measurable e) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let G := fun x : EuclideanSpace ℝ (Fin n) => (‖x‖ ^ 2 - ‖x - c (e x)‖ ^ 2) / 2
    (∫ x, Real.exp (G x) ∂γ) ≤ M ∧
      (n : ℝ) - 2 * Real.log M ≤ ∫ x, ‖x - c (e x)‖ ^ 2 ∂γ ∧
      ∀ u : ℝ, γ.real {x | u ≤ G x} ≤ (M : ℝ) / Real.exp u := by
  classical
  intro γ G
  let q := fun (j : Fin M) (x : EuclideanSpace ℝ (Fin n)) =>
    (‖x‖ ^ 2 - ‖x - c j‖ ^ 2) / 2
  have B (j : Fin M) : Integrable (q j) γ ∧
      Integrable (fun x => Real.exp (q j x)) γ ∧ (∫ x, Real.exp (q j x) ∂γ) = 1 :=
    fixed_gaussian_gain (c j)
  have hg : Integrable G γ := integrable_selected e he q fun j => (B j).1
  have hx : Integrable (fun x => Real.exp (G x)) γ :=
    integrable_selected e he (fun j x => Real.exp (q j x)) fun j => (B j).2.1
  have hsum : Integrable (fun x => ∑ j, Real.exp (q j x)) γ :=
    integrable_finsetSum Finset.univ fun j _ => (B j).2.1
  have hmoment : (∫ x, Real.exp (G x) ∂γ) ≤ M := by
    calc
      _ ≤ ∫ x, ∑ j, Real.exp (q j x) ∂γ := by
        apply integral_mono hx hsum
        intro x
        exact Finset.single_le_sum (f := fun j => Real.exp (q j x))
          (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ (e x))
      _ = ∑ j : Fin M, (1 : ℝ) := by
        rw [integral_finsetSum _ (fun j _ => (B j).2.1)]
        exact Finset.sum_congr rfl fun j _ => (B j).2.2
      _ = M := by simp
  refine ⟨hmoment, ?_, ?_⟩
  · have hj : Real.exp (∫ x, G x ∂γ) ≤ ∫ x, Real.exp (G x) ∂γ :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hg hx
    have hlog := Real.log_le_log (Real.exp_pos _) (hj.trans hmoment)
    rw [Real.log_exp] at hlog
    obtain ⟨hi, hn⟩ := gaussian_energy n
    have hloss : Integrable (fun x => ‖x - c (e x)‖ ^ 2) γ := by
      apply (hi.sub (hg.const_mul 2)).congr
      filter_upwards [] with x
      change ‖x‖ ^ 2 - 2 * G x = ‖x - c (e x)‖ ^ 2
      dsimp only [G]
      ring
    have hval : (∫ x, G x ∂γ) = ((n : ℝ) - ∫ x, ‖x - c (e x)‖ ^ 2 ∂γ) / 2 := by
      dsimp only [G]
      rw [integral_div, integral_sub hi hloss, hn]
    linarith
  · intro u
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x => (Real.exp_pos (G x)).le) hx (Real.exp u)
    have hevent : {x | u ≤ G x} = {x | Real.exp u ≤ Real.exp (G x)} := by
      ext x
      exact Real.exp_le_exp.symm
    rw [hevent, le_div_iff₀ (Real.exp_pos u), mul_comm]
    exact hmk.trans hmoment

end InformationTheory
