/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Elitzur–Vaidman interaction-free measurement

A photon in a balanced Mach–Zehnder interferometer, or in its `N`-stage Zeno version, is a vector
of `ℂ²`, and an absorbing object in one arm is a projective measurement of the path at each pass.
The theorem computes the outcome probabilities, including the detection of the object without
absorption.

## Main results

* `MathlibExt.Physics.elitzur_vaidman_interaction_free_measurement`: the single-stage and Zeno
  probabilities, and the limit `cos (π / (2N)) ^ (2N) → 1`.

## Conventions

The probability of a sequence of outcomes is the squared norm of the vector obtained by applying
the steps and the projections of the observed outcomes, in order, to the initial state.
-/

open Filter Topology Matrix

namespace MathlibExt.Physics

/-- The Zeno survival probability `cos (π / (2N)) ^ (2N)` tends to `1`. -/
private theorem tendsto_cos_pi_div_two_mul_pow :
    Tendsto (fun N : ℕ => Real.cos (Real.pi / (2 * N)) ^ (2 * N)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun N : ℕ => 1 - Real.pi ^ 2 / 4 / (N : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (Real.pi ^ 2 / 4))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    set x := Real.pi / (2 * (N : ℝ)) with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one (by positivity)]
      linarith [Real.pi_le_four]
    have h1 : 0 ≤ 1 - x ^ 2 / 2 := by nlinarith
    have hbern : 1 + ((2 * N : ℕ) : ℝ) * (-(x ^ 2 / 2)) ≤ (1 + -(x ^ 2 / 2)) ^ (2 * N) :=
      one_add_mul_le_pow (by nlinarith) (2 * N)
    have heq : 1 + ((2 * N : ℕ) : ℝ) * (-(x ^ 2 / 2)) = 1 - Real.pi ^ 2 / 4 / N := by
      rw [hx]
      push_cast
      field_simp
      ring
    calc 1 - Real.pi ^ 2 / 4 / N = 1 + ((2 * N : ℕ) : ℝ) * (-(x ^ 2 / 2)) := heq.symm
      _ ≤ (1 + -(x ^ 2 / 2)) ^ (2 * N) := hbern
      _ = (1 - x ^ 2 / 2) ^ (2 * N) := by ring
      _ ≤ Real.cos x ^ (2 * N) := pow_le_pow_left₀ h1 (Real.one_sub_sq_div_two_le_cos) _
  · filter_upwards with N
    rw [pow_mul]
    exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one _)

/-- **Elitzur–Vaidman interaction-free measurement.** A photon state is a vector of `ℂ²`, with
`e₁ = |1⟩` and `e₂ = |2⟩` the two paths, or the two polarizations in the Zeno version, and `P₁`,
`P₂` the projections onto them. An ideal absorbing object in path `2` measures `{P₁, P₂}` at each
pass: outcome `2` is absorption, which ends the run, and outcome `1` lets the photon go on. The
probability of a sequence of outcomes is `prob v = normSq (v 0) + normSq (v 1)` for the vector `v`
obtained by applying the steps and the projections of the observed outcomes, in order, to the
initial state; these are the Born-rule probabilities with renormalization after each outcome.

Single stage: with the lossless `50/50` beam splitter `B = (1/√2) !![1, i; i, 1]` and the photon
entering in `e₁`, passing `B`, the arms and `B` again, `B (B e₁) = i e₂` without the object, so the
detector `D₂` at port `e₂` fires with probability `1` and the detector `D₁` at port `e₁` is dark.
With the object in arm `2`, the photon is absorbed with probability `1/2`, reaches `D₂` with
probability `1/4`, and reaches the dark port `D₁` with probability `1/4`.

Zeno version: for `N ≥ 1`, `θ = π / (2N)` and the step `R θ = !![cos θ, -sin θ; sin θ, cos θ]`
applied once per cycle, `R θ ^ N = R (π/2)` sends `e₁` to `e₂` without the object. With the object
acting after each step, the photon survives all `N` cycles, ending in `e₁`, with probability
`cos θ ^ (2N)`, and it is absorbed in one of the cycles with probability `1 - cos θ ^ (2N)`. As
`N → ∞`, `cos (π / (2N)) ^ (2N) → 1`.

The squared-norm form of the outcome probabilities is introduced here.

Source: the probabilities are derived here; the interferometer model is as defined on the
repository page [Elitzur–Vaidman interaction-free measurement](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Physics/relativity-and-mathematical-physics/quantum-foundations-and-state-reduction/elitzur-vaidman-interaction-free-measurement.md),
which credits A. C. Elitzur and L. Vaidman, *Quantum mechanical interaction-free measurements*,
Foundations of Physics 23 (1993), arXiv:hep-th/9305002v2, pp. 3–7 (not read; unverified), and
R. Penrose, *The Road to Reality* (2004), §22.7 (not read; unverified). -/
public theorem elitzur_vaidman_interaction_free_measurement :
    let e₁ : Fin 2 → ℂ := ![1, 0]
    let e₂ : Fin 2 → ℂ := ![0, 1]
    let P₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let P₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let prob : (Fin 2 → ℂ) → ℝ := fun v => Complex.normSq (v 0) + Complex.normSq (v 1)
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      ((Real.sqrt 2 : ℂ))⁻¹ • !![1, Complex.I; Complex.I, 1]
    let R : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ =>
      !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]
    (B *ᵥ (B *ᵥ e₁) = Complex.I • e₂ ∧
      prob (P₂ *ᵥ (B *ᵥ (B *ᵥ e₁))) = 1 ∧ prob (P₁ *ᵥ (B *ᵥ (B *ᵥ e₁))) = 0) ∧
    (prob (P₂ *ᵥ (B *ᵥ e₁)) = 1 / 2 ∧
      prob (P₂ *ᵥ (B *ᵥ (P₁ *ᵥ (B *ᵥ e₁)))) = 1 / 4 ∧
      prob (P₁ *ᵥ (B *ᵥ (P₁ *ᵥ (B *ᵥ e₁)))) = 1 / 4) ∧
    (∀ N : ℕ, 0 < N →
      let θ := Real.pi / (2 * N)
      R θ ^ N = R (Real.pi / 2) ∧ R (Real.pi / 2) *ᵥ e₁ = e₂ ∧
      (P₁ * R θ) ^ N *ᵥ e₁ = ((Real.cos θ ^ N : ℝ) : ℂ) • e₁ ∧
      prob ((P₁ * R θ) ^ N *ᵥ e₁) = Real.cos θ ^ (2 * N) ∧
      ∑ k ∈ Finset.range N, prob (P₂ *ᵥ (R θ *ᵥ ((P₁ * R θ) ^ k *ᵥ e₁))) =
        1 - Real.cos θ ^ (2 * N)) ∧
    Tendsto (fun N : ℕ => Real.cos (Real.pi / (2 * N)) ^ (2 * N)) atTop (𝓝 1) := by
  intro e₁ e₂ P₁ P₂ prob B R
  -- the scalar of the beam splitter
  have hB : B = ((Real.sqrt 2 : ℂ))⁻¹ • !![1, Complex.I; Complex.I, 1] := rfl
  generalize hc : ((Real.sqrt 2 : ℂ))⁻¹ = c at hB
  have hc2 : c * c = 1 / 2 := by
    rw [← hc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hn : Complex.normSq c = 1 / 2 := by
    rw [← hc, Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsmul : ∀ (a : ℂ) (v : Fin 2 → ℂ), prob (a • v) = Complex.normSq a * prob v := by
    intro a v
    simp only [prob, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
    ring
  -- the single stage
  have hv1 : B *ᵥ e₁ = ![c, c * Complex.I] := by
    rw [hB]
    ext i
    fin_cases i <;> simp [e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv2 : B *ᵥ (B *ᵥ e₁) = ![0, Complex.I] := by
    rw [hv1, hB]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination c ^ 2 * Complex.I_sq
    · linear_combination 2 * Complex.I * hc2
  have hv3 : B *ᵥ (P₁ *ᵥ (B *ᵥ e₁)) = ![1 / 2, Complex.I / 2] := by
    rw [hv1, hB]
    ext i
    fin_cases i <;> simp [P₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination hc2
    · linear_combination Complex.I * hc2
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, tendsto_cos_pi_div_two_mul_pow⟩
  · rw [hv2]
    ext i
    fin_cases i <;> simp [e₂]
  · rw [hv2]
    simp [prob, P₂]
  · rw [hv2]
    simp [prob, P₁]
  · rw [hv1]
    simp [prob, P₂, Complex.normSq_mul, hn]
  · rw [hv3]
    simp [prob, P₂]
    norm_num
  · rw [hv3]
    simp [prob, P₁]
    norm_num
  -- the Zeno version
  intro N hN θ
  have hRmul : ∀ a b : ℝ, R a * R b = R (a + b) := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, Complex.cos_add, Complex.sin_add] <;> ring
  have hR0 : R 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R]
  have hRpow : ∀ (n : ℕ) (a : ℝ), R a ^ n = R (n * a) := by
    intro n a
    induction n with
    | zero => simp [hR0]
    | succ n ih =>
      rw [pow_succ, ih, hRmul]
      push_cast
      ring_nf
  have hstep : (P₁ * R θ) *ᵥ e₁ = ((Real.cos θ : ℝ) : ℂ) • e₁ := by
    ext i
    fin_cases i <;> simp [P₁, R, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  have hpow : ∀ k : ℕ, (P₁ * R θ) ^ k *ᵥ e₁ = ((Real.cos θ ^ k : ℝ) : ℂ) • e₁ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_smul, ih, smul_smul]
      push_cast
      ring_nf
  have hprob_e₁ : prob e₁ = 1 := by simp [prob, e₁]
  have hleak : prob (P₂ *ᵥ (R θ *ᵥ e₁)) = Real.sin θ ^ 2 := by
    have hv : P₂ *ᵥ (R θ *ᵥ e₁) = ![0, (Real.sin θ : ℂ)] := by
      ext i
      fin_cases i <;> simp [P₂, R, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv]
    simp only [prob, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, Complex.normSq_ofReal]
    ring
  refine ⟨?_, ?_, hpow N, ?_, ?_⟩
  · rw [hRpow]
    congr 1
    simp only [θ]
    field_simp
  · ext i
    fin_cases i <;> simp [R, e₁, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hpow, hsmul, hprob_e₁, Complex.normSq_ofReal, mul_one, ← pow_add]
    ring_nf
  · have hterm : ∀ k : ℕ, prob (P₂ *ᵥ (R θ *ᵥ ((P₁ * R θ) ^ k *ᵥ e₁))) =
        Real.cos θ ^ (2 * k) - Real.cos θ ^ (2 * (k + 1)) := by
      intro k
      rw [hpow, Matrix.mulVec_smul, Matrix.mulVec_smul, hsmul, hleak, Complex.normSq_ofReal]
      have := Real.sin_sq_add_cos_sq θ
      have h2 : Real.cos θ ^ (2 * (k + 1)) = Real.cos θ ^ k * Real.cos θ ^ k * Real.cos θ ^ 2 := by
        ring
      have h3 : Real.cos θ ^ (2 * k) = Real.cos θ ^ k * Real.cos θ ^ k := by ring
      rw [h2, h3]
      linear_combination (Real.cos θ ^ k * Real.cos θ ^ k) * this
    simp only [hterm]
    exact (Finset.sum_range_sub' (fun k => Real.cos θ ^ (2 * k)) N).trans (by simp)

end MathlibExt.Physics
