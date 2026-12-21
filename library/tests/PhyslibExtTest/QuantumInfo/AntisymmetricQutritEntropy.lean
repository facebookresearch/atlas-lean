/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.AntisymmetricQutritEntropy

noncomputable section
open Matrix HermitianMat
open scoped Matrix ComplexOrder
open PhyslibExt.QuantumInfo.AntisymmetricQutritEntropy
namespace PhyslibExtTest.QuantumInfo.AntisymmetricQutritEntropy

-- A general single pair: it has a zero eigenvalue and the other two are one half each.
example (ψ : Ket ((Fin 1 → Fin 3) × (Fin 1 → Fin 3))) (h : ψ.vec ∈ antisymmetricSpace 1) :
    let ρ := (MState.pure ψ).traceRight
    (∃ k, ∀ i, (ρ.spectrum i : ℝ) = if i = k then 0 else 1 / 2) ∧
      (ρ.purity : ℝ) = 1 / 2 ∧ Sᵥₙ ρ = Real.log 2 := single_pair ψ h

-- Two explicit skew basis pairs attain both bounds.
example : let z := Ket.piProd (fun _ : Fin 2 ↦ Ket.basis (0 : Fin 3))
    let ρ := (MState.pure (encode z)).traceRight
    (encode z).vec ∈ antisymmetricSpace 2 ∧ (ρ.purity : ℝ) = 1 / 4 ∧ Sᵥₙ ρ = 2 * Real.log 2 := by
  obtain ⟨mem, _, pur, ent⟩ := product_attains (fun _ : Fin 2 ↦ Ket.basis (0 : Fin 3))
  exact ⟨mem, by norm_num at pur ⊢; exact pur, by simpa using ent⟩

/-- A logical pair correlated between sites, supported on $00$ and $11$. -/
private def correlated : Ket (Fin 3 × Fin 3) :=
  ⟨fun (i, j) ↦ if i = j ∧ i ≠ 2 then ((Real.sqrt 2)⁻¹ : ℝ) else 0, by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, inv_pow, ← Complex.ofReal_inv,
      Complex.sq_norm, Complex.normSq_ofReal, Real.sq_sqrt]
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩

private lemma logical_purity : ((MState.pure correlated).traceRight.purity : ℝ) = 1 / 2 := by
  let ρ := (MState.pure correlated).traceRight
  have entries : ρ.m = Matrix.diagonal ![(1 / 2 : ℂ), 1 / 2, 0] := by
    ext i j; change (∑ k, correlated.vec (i, k) * star (correlated.vec (j, k))) = _
    have sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    fin_cases i <;> fin_cases j <;> norm_num [correlated, Matrix.diagonal_apply, Fin.sum_univ_three,
      RCLike.star_def, ← Complex.ofReal_inv] <;> exact sq
  change inner ℝ ρ.M ρ.M = _; rw [inner_eq_re_trace, MState.mat_M, entries]
  norm_num [Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

-- This input is not a product across the two logical sites. Its encoded marginal purity
-- is strictly below the product maximum (3/16, not 1/4).
example : let z := correlated.relabel (piFinTwoEquiv (fun _ ↦ Fin 3))
    correlated.IsEntangled ∧ (encode z).vec ∈ antisymmetricSpace 2 ∧
      ((MState.pure (encode z)).traceRight.purity : ℝ) = 3 / 16 ∧ (3 / 16 : ℝ) < 1 / 4 ∧
      2 * Real.log 2 ≤ Sᵥₙ (MState.pure (encode z)).traceRight := by
  let z := correlated.relabel (piFinTwoEquiv (fun _ ↦ Fin 3))
  have mem : (encode z).vec ∈ antisymmetricSpace 2 := (mem_iff_encoded _).2 ⟨_, rfl⟩
  have entropy := (marginal_bounds (encode z) mem).2
  refine ⟨?_, mem, ?_, by norm_num, by simpa using entropy⟩
  · rintro ⟨x, y, h⟩
    have p := logical_purity
    rw [h, MState.pure_prod_pure, MState.traceRight_prod_eq,
      (MState.pure x).pure_iff_purity_one.mp ⟨x, rfl⟩] at p
    norm_num at p
  · rw [two_site_purity, logical_purity]; norm_num

end PhyslibExtTest.QuantumInfo.AntisymmetricQutritEntropy
