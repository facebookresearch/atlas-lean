/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Lattices

/-!
# Exceptions to Littlewood's conjecture: diagonal-invariant measures

Invariance and ergodicity of measures on the space of lattices under the diagonal group, and the
exponents of a diagonal element.
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MetaMathlibExt (distToNearestInt)
open MeasureTheory Filter Topology Set
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy (ksEntropy)
open scoped ENNReal Matrix
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine

/-- `μ` is invariant under the group of positive diagonal matrices of determinant one. -/
def AInv (μ : Measure X) : Prop := ∀ s t : ℝ, MeasurePreserving (fun x : X ↦ aG s t • x) μ μ

/-- `μ` is ergodic for the diagonal group: every measurable set invariant under all `aG s t` is null
or conull. -/
def AErg (μ : Measure X) : Prop := ∀ E : Set X, MeasurableSet E →
  (∀ s t : ℝ, (fun x : X ↦ aG s t • x) ⁻¹' E = E) → μ E = 0 ∨ μ Eᶜ = 0

/-- The exponents of `aG s t`: the logarithms of its diagonal entries. -/
def ex (s t : ℝ) : Fin 3 → ℝ := ![-(s + t), s, t]

/-- Three real numbers of sum zero are the exponents, at three given distinct indices, of a diagonal
element. -/
theorem exists_ex_eq {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {a b c : ℝ}
    (h : a + b + c = 0) : ∃ s t : ℝ, ex s t i = a ∧ ex s t j = b ∧ ex s t k = c := by
  set v : Fin 3 → ℝ := fun l ↦ if l = i then a else if l = j then b else c with hv
  have hc : c = -(a + b) := by linarith
  subst hc
  refine ⟨v 1, v 2, ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hij
    | exact absurd rfl hjk
    | exact absurd rfl hik
    | (refine ⟨?_, ?_, ?_⟩ <;> simp [ex, hv, add_comm])

/-- For distinct `i, j`, every real number is the difference `ex s t i - ex s t j` for some diagonal
element `aG s t`. -/
theorem exists_ex_sub {i j : Fin 3} (hij : i ≠ j) (c : ℝ) : ∃ s t : ℝ, ex s t i - ex s t j = c := by
  obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    revert i j
    decide
  obtain ⟨s, t, h1, h2, -⟩ := exists_ex_eq hij hjk hik (a := c) (b := 0) (c := -c) (by ring)
  exact ⟨s, t, by rw [h1, h2, sub_zero]⟩

/-- The `n`-th power of a diagonal element is the diagonal matrix with entries the exponentials of
`n` times its exponents. -/
theorem coe_aG_pow (s t : ℝ) (n : ℕ) : ((aG s t ^ n : G) : Matrix (Fin 3) (Fin 3) ℝ) =
    Matrix.diagonal fun k ↦ Real.exp (n * ex s t k) := by
  have h : ((aG s t : G) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal fun k ↦ Real.exp (ex s t k) := by
    change aMat s t = _
    rw [aMat]
    congr 1
    ext k
    fin_cases k <;> simp [ex]
  rw [Matrix.SpecialLinearGroup.coe_pow, h, Matrix.diagonal_pow]
  congr 1
  ext k
  rw [Pi.pow_apply, ← Real.exp_nat_mul]

/-- The diagonal element `aG s t` depends continuously on `s` and `t`. -/
theorem continuous_aG : Continuous fun p : ℝ × ℝ ↦ aG p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun k ↦ ?_)) _
  fin_cases k
  · exact Real.continuous_exp.comp ((continuous_fst.add continuous_snd).neg)
  · exact Real.continuous_exp.comp continuous_fst
  · exact Real.continuous_exp.comp continuous_snd

/-- The parameters of diagonal elements add up. -/
theorem aG_mul_aG (s t s' t' : ℝ) : aG s t * aG s' t' = aG (s + s') (t + t') := by
  apply Subtype.ext
  change aMat s t * aMat s' t' = aMat (s + s') (t + t')
  rw [aMat, aMat, aMat, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i
  · change Real.exp (-(s + t)) * Real.exp (-(s' + t')) = Real.exp (-(s + s' + (t + t')))
    rw [← Real.exp_add]
    congr 1
    ring
  · exact (Real.exp_add s s').symm
  · exact (Real.exp_add t t').symm

/-- The diagonal element with parameters zero is the identity. -/
theorem aG_zero_zero : aG 0 0 = 1 := by
  apply Subtype.ext
  change aMat 0 0 = 1
  rw [aMat, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp

/-- `aG (-s) (-t)` is the inverse of `aG s t`. -/
theorem aG_neg_mul (s t : ℝ) : aG (-s) (-t) * aG s t = 1 := by
  rw [aG_mul_aG, neg_add_cancel, neg_add_cancel, aG_zero_zero]

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
