/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InteractiveFixedEffects
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.VecNotation
/-! Tests for panel data models with interactive fixed effects. -/

namespace Domains.Economics.InteractiveFixedEffects.Tests

open MeasureTheory ProbabilityTheory Filter Topology Matrix

-- Additive effects are the special case `F_t = (1, ξ_t)'` and `λ_i = (α_i, 1)'`.
example (α ξ : ℝ) : ![α, 1] ⬝ᵥ ![1, ξ] = α + ξ := by
  simp [dotProduct, Fin.sum_univ_two]

-- Stacking over periods: `Y_i = X_i β + F λ_i + ε_i`.
example {p r : ℕ} {Ω : Type*} (β : Fin p → ℝ) (X : ℕ → ℕ → Ω → Fin p → ℝ)
    (F : ℕ → Ω → Fin r → ℝ) (L : ℕ → Ω → Fin r → ℝ) (ε : ℕ → ℕ → Ω → ℝ) (Y : ℕ → ℕ → Ω → ℝ)
    (hY : ∀ i t ω, Y i t ω = X i t ω ⬝ᵥ β + L i ω ⬝ᵥ F t ω + ε i t ω) (T i : ℕ) (ω : Ω) :
    (fun t : Fin T => Y i t ω) = regressorMatrix X T i ω *ᵥ β +
      (Matrix.of fun (t : Fin T) j => F t ω j) *ᵥ L i ω + fun t : Fin T => ε i t ω := by
  funext t
  simp only [hY, Pi.add_apply, mulVec, regressorMatrix, Matrix.of_apply, dotProduct_comm (L i ω)]

-- The sum of squared residuals vanishes at an exact fit.
example {p r N T : ℕ} (X : Fin N → Fin T → Fin p → ℝ) (β : Fin p → ℝ)
    (F : Matrix (Fin T) (Fin r) ℝ) (Λ : Matrix (Fin N) (Fin r) ℝ) :
    sumSquaredResiduals (fun i t => X i t ⬝ᵥ β + F t ⬝ᵥ Λ i) X β F Λ = 0 := by
  simp [sumSquaredResiduals]

-- A constant factor normalizes, and its annihilator subtracts the time mean.
example {T : ℕ} (hT : 0 < T) (Λ : Matrix (Fin 3) (Fin 1) ℝ) :
    IsNormalized (Matrix.of fun (_ : Fin T) (_ : Fin 1) => (1 : ℝ)) Λ ∧
      ∀ v : Fin T → ℝ, annihilator (Matrix.of fun (_ : Fin T) (_ : Fin 1) => (1 : ℝ)) *ᵥ v =
        fun t => v t - (1 / (T : ℝ)) * ∑ s, v s := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  refine ⟨⟨?_, ?_⟩, fun v => ?_⟩
  · ext j k
    fin_cases j; fin_cases k
    simp [Matrix.mul_apply, hT']
  · intro j k h
    fin_cases j; fin_cases k
    exact absurd rfl h
  · funext t
    simp [annihilator, Matrix.mulVec, dotProduct, Matrix.mul_apply, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, Matrix.one_apply]

-- `M_F` annihilates the factors: `M_F F = 0` when `F'F/T = I_r`.
example {T r : ℕ} (F : Matrix (Fin T) (Fin r) ℝ) (hF : (1 / (T : ℝ)) • (Fᵀ * F) = 1) :
    annihilator F * F = 0 := by
  rw [annihilator, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.mul_smul, hF, Matrix.mul_one, sub_self]

-- With vanishing loadings the weights `a_ik` vanish and `D(F)` is the first term.
example {p r N T : ℕ} (X : Fin N → Matrix (Fin T) (Fin p) ℝ) (F : Matrix (Fin T) (Fin r) ℝ) :
    identificationMatrix X 0 F = (1 / ((N : ℝ) * T)) • ∑ i, (X i)ᵀ * annihilator F * X i := by
  simp [identificationMatrix]

-- The assumptions are consistent: with no regressors and no factors, zero errors and the
-- outcomes `Y = 0` satisfy the model and Assumptions A–D for `M = 0`.
example : IsInteractiveEffectsPanel (Measure.dirac ()) 0 (Fin.elim0 : Fin 0 → ℝ)
    (fun _ _ _ => Fin.elim0) (fun _ _ => (Fin.elim0 : Fin 0 → ℝ)) (fun _ _ => Fin.elim0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) := by
  refine ⟨inferInstance, fun _ _ => measurable_const, fun _ => measurable_const,
    fun _ => measurable_const, fun _ _ => measurable_const, fun _ _ _ => by simp,
    ⟨fun _ _ => by simp, 1, one_pos, ?_⟩, ⟨fun _ => by simp, ⟨0, ?_, fun j => Fin.elim0 j⟩,
      fun _ => by simp, ⟨0, ?_, fun j => Fin.elim0 j⟩⟩,
    ⟨fun _ _ => by simp, ⟨0, 0, fun _ _ _ _ => by simp, fun N T => by simp⟩, ⟨0, by simp⟩,
      fun _ _ _ => by simp, fun N T => by simp⟩,
    indepFun_const_left _ _⟩
  · simp only [show ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M.PosSemidef from fun M => by
      rw [Subsingleton.elim M 0]; exact Matrix.PosSemidef.zero]
    simp
  · exact ⟨by simp [Matrix.IsHermitian], fun x hx => absurd (Subsingleton.elim x 0) hx⟩
  · exact ⟨by simp [Matrix.IsHermitian], fun x hx => absurd (Subsingleton.elim x 0) hx⟩

-- With `p > 0` and one factor, time-invariant regressors violate Assumption A:
-- for `X_i = ι_T x_i'` the constant factor `ι_T` has `ι_T'ι_T/T = 1` and `D(ι_T) = 0`.
example {p N T : ℕ} (hT : 0 < T) (x : Fin N → Fin p → ℝ) (Λ : Matrix (Fin N) (Fin 1) ℝ) :
    identificationMatrix (fun i => Matrix.of fun (_ : Fin T) k => x i k) Λ
      (Matrix.of fun (_ : Fin T) (_ : Fin 1) => (1 : ℝ)) = 0 := by
  set ι : Matrix (Fin T) (Fin 1) ℝ := Matrix.of fun _ _ => 1 with hιdef
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hι : (1 / (T : ℝ)) • (ιᵀ * ι) = 1 := by
    ext j k
    fin_cases j; fin_cases k
    simp [hιdef, Matrix.mul_apply, hT']
  have hM : annihilator ι * ι = 0 := by
    rw [annihilator, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.mul_smul, hι, Matrix.mul_one, sub_self]
  have hX : ∀ i, (Matrix.of fun (_ : Fin T) k => x i k) =
      ι * Matrix.of fun (_ : Fin 1) k => x i k := by
    intro i
    ext t k
    simp [hιdef, Matrix.mul_apply]
  have h0 : ∀ i k, (Matrix.of fun (_ : Fin T) k' => x i k')ᵀ * annihilator ι *
      (Matrix.of fun (_ : Fin T) k' => x k k') = 0 := by
    intro i k
    rw [hX k, Matrix.mul_assoc, ← Matrix.mul_assoc (annihilator ι), hM, Matrix.zero_mul,
      Matrix.mul_zero]
  simp only [identificationMatrix, h0, smul_zero, Finset.sum_const_zero, sub_self]

-- The averages `T⁻¹ ∑_{t < T} 1` of a constant factor converge to `1`.
private lemma tendstoInMeasure_average_one :
    TendstoInMeasure (Measure.dirac ())
      (fun (T : ℕ) (_ : Unit) => (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, (1 : ℝ) * 1) atTop
      (fun _ => 1) := by
  intro δ hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
  rw [eq_comm]
  convert measure_empty (μ := Measure.dirac ()) using 2
  ext x
  simp [hT', hδ.ne']

-- A model with one factor is consistent with the assumptions: the constant factor `F_t = 1`,
-- the constant loadings `λ_i = 1`, no regressors and zero errors give the outcomes `Y = 1`,
-- with `Σ_F = Σ_Λ = 1` and `M = 1`.
example : IsInteractiveEffectsPanel (Measure.dirac ()) 1 (Fin.elim0 : Fin 0 → ℝ)
    (fun _ _ _ => Fin.elim0) (fun _ _ => ![1]) (fun _ _ => ![1])
    (fun _ _ _ => 0) (fun _ _ _ => 1) := by
  have hlim : ∀ j k : Fin 1, TendstoInMeasure (Measure.dirac ())
      (fun (T : ℕ) (ω : Unit) => (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (fun (_ : ℕ) (_ : Unit) => ![(1 : ℝ)]) t ω j * (fun (_ : ℕ) (_ : Unit) => ![(1 : ℝ)]) t ω k)
      atTop (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ) j k) := by
    intro j k
    fin_cases j; fin_cases k
    simpa using tendstoInMeasure_average_one
  refine ⟨inferInstance, fun _ _ => measurable_const, fun _ => measurable_const,
    fun _ => measurable_const, fun _ _ => measurable_const, fun _ _ _ => by simp,
    ⟨fun _ _ => by simp, 1, one_pos, ?_⟩,
    ⟨fun _ => by simp, ⟨1, Matrix.PosDef.one, hlim⟩, fun _ => by simp,
      ⟨1, Matrix.PosDef.one, hlim⟩⟩,
    ⟨fun _ _ => by simp, ⟨0, 0, fun _ _ _ _ => by simp, fun N T => by simp⟩, ⟨0, by simp⟩,
      fun _ _ _ => by simp, fun N T => by simp⟩,
    indepFun_const_left _ _⟩
  simp only [show ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M.PosSemidef from fun M => by
    rw [Subsingleton.elim M 0]; exact Matrix.PosSemidef.zero]
  simp

end Domains.Economics.InteractiveFixedEffects.Tests
