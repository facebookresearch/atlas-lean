/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.ModifiedGradientStability
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Tests for the stability of fitness maxima under modified-gradient dynamics

The maximum `0` of `-‖x‖²` is a uniformly stable equilibrium of the plain gradient system. Every
hypothesis of the asymptotic-stability statement holds for `f(x) = -‖x‖²/2` on `ℝⁿ`, `P(t) = 1`
and `ℓ = 1`. For `f(x) = -x²/2` and `P(t) = 1/(1+t)` on `ℝ¹`, from a starting time `t₀ ≥ 0`,
`x(t) = ((1 + t₀) / (1 + t)) • x₀` is a solution, and it has halved at the time `1 + 2 t₀`, which
grows with `t₀`.
-/

public section

namespace DomainsTest.Biology.PopulationGenetics.Classical.ModifiedGradientStability

open Domains.Biology.PopulationGenetics.Classical.ModifiedGradientStability
open Matrix Metric Set

/-- The maximum `0` of `-‖x‖²` is a uniformly stable equilibrium of `x' = ∇(-‖x‖²)`. -/
example (n : ℕ) :
    IsUniformlyStable (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun x => -‖x‖ ^ 2) univ 0 :=
  isUniformlyStable isOpen_univ (contDiff_norm_sq ℝ).neg.contDiffOn
    (fun _ _ => PosSemidef.one) (mem_univ _)
    ⟨1, one_pos, fun x _ hx => by simpa using pow_pos (norm_pos_iff.2 hx) 2⟩

open MeasureTheory in
/-- Every hypothesis of the asymptotic-stability statement holds for `f(x) = -‖x‖² / 2` on `ℝⁿ`,
the identity matrices `P(t) = 1`, the open set `D = ℝⁿ`, the maximum `0` and the constant lower
bound `ℓ = 1`. -/
example (n : ℕ) :
    IsOpen (univ : Set (EuclideanSpace ℝ (Fin n))) ∧
      ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => -(1 / 2 : ℝ) * ‖x‖ ^ 2) univ ∧
      (∀ i j, ContDiffOn ℝ 1 (fun t : ℝ => (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) t i j)
        (Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ((fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) t).PosSemidef) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ (univ : Set (EuclideanSpace ℝ (Fin n))) ∧
      (∃ r > 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, x ≠ 0 →
        -(1 / 2 : ℝ) * ‖x‖ ^ 2 < -(1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) ∧
      (∃ r > 0, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, x ≠ 0 →
        gradient (fun x : EuclideanSpace ℝ (Fin n) => -(1 / 2 : ℝ) * ‖x‖ ^ 2) x ≠ 0) ∧
      (∃ ℓ : ℝ → ℝ, Continuous ℓ ∧
        (∀ t, 0 ≤ t → ∀ v : Fin n → ℝ,
          ℓ t * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) t *ᵥ v)) ∧
        ∫⁻ t in Ici 0, ENNReal.ofReal (ℓ t) = ⊤) := by
  have hgrad : ∀ y : EuclideanSpace ℝ (Fin n),
      gradient (fun y : EuclideanSpace ℝ (Fin n) => -(1 / 2 : ℝ) * ‖y‖ ^ 2) y = -y := by
    intro y
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    convert HasFDerivAt.const_mul (hasStrictFDerivAt_norm_sq y).hasFDerivAt (-(1 / 2 : ℝ))
      using 1
    ext v
    simp
  refine ⟨isOpen_univ, (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn,
    fun _ _ => contDiff_const.contDiffOn, fun _ _ => PosSemidef.one, mem_univ _,
    ⟨1, one_pos, fun x _ hx => ?_⟩, ⟨1, one_pos, fun x _ hx => ?_⟩,
    ⟨fun _ => 1, continuous_const, fun _ _ v => by simp, by simp⟩⟩
  · have := pow_pos (norm_pos_iff.2 hx) 2
    rw [norm_zero]
    nlinarith
  · rw [hgrad]
    exact neg_ne_zero.2 hx

/-- From `t₀ ≥ 0`, `x(t) = ((1 + t₀) / (1 + t)) • x₀` solves
`x' = (1 + t)⁻¹ ∇(-‖x‖² / 2)`, and it has halved at the time `1 + 2 t₀`. -/
example (x₀ : EuclideanSpace ℝ (Fin 1)) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) :
    IsSolution (fun t => (1 + t)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun x => -(1 / 2 : ℝ) * ‖x‖ ^ 2) univ t₀ (fun t => ((1 + t₀) / (1 + t)) • x₀) ∧
      ((1 + t₀) / (1 + (1 + 2 * t₀))) • x₀ = (1 / 2 : ℝ) • x₀ := by
  refine ⟨fun t ht => ⟨mem_univ _, ?_⟩, ?_⟩
  · have h1 : 0 < 1 + t := by linarith
    have hgrad : ∀ y : EuclideanSpace ℝ (Fin 1),
        gradient (fun y : EuclideanSpace ℝ (Fin 1) => -(1 / 2 : ℝ) * ‖y‖ ^ 2) y = -y := by
      intro y
      apply HasGradientAt.gradient
      rw [hasGradientAt_iff_hasFDerivAt]
      convert HasFDerivAt.const_mul (hasStrictFDerivAt_norm_sq y).hasFDerivAt (-(1 / 2 : ℝ))
        using 1
      ext v
      simp
    rw [field, hgrad]
    have hinv := HasDerivAt.inv ((hasDerivAt_id t).const_add 1) h1.ne'
    have hd : HasDerivAt (fun s : ℝ => (1 + t₀) / (1 + s)) (-(1 + t₀) / (1 + t) ^ 2) t := by
      convert hinv.const_mul (1 + t₀) using 1
      · ext s; simp [div_eq_mul_inv]
      · simp only [id]; field_simp
    convert (hd.smul_const x₀).hasDerivWithinAt using 1
    ext i
    simp only [smul_mulVec, one_mulVec, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul, PiLp.smul_apply]
    field_simp
  · congr 1
    have : (1 : ℝ) + (1 + 2 * t₀) = 2 * (1 + t₀) := by ring
    rw [this]
    field_simp

end DomainsTest.Biology.PopulationGenetics.Classical.ModifiedGradientStability
