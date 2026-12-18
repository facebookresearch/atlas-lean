/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIteration
import Mathlib.Tactic.NormNum

/-!
# Fixed points of odd polar iterations

The quintic with the printed Jordan coefficients does not fix the canonical polar factor of a
nonzero matrix. Continuity therefore rules out convergence to that factor.
-/

namespace Matrix

open Filter Function
open scoped Topology

variable {m n : ℕ}

private abbrev rectangularDiagonal (d : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  of fun i j => if i.val = j.val then d j else 0

-- Use the SVD chosen by `polarFactor`, with its positive entries replaced by ones.
open MathlibExt.LinearAlgebra.Matrix.RealSVDWanted in
private lemma polarFactor_gram_properties (X : Matrix (Fin m) (Fin n) ℝ) :
    X.polarFactor * (X.polarFactorᵀ * X.polarFactor) = X.polarFactor ∧
      (X.polarFactor = 0 → X = 0) := by
  let h := real_singular_value_decomposition m n X
  let U := h.choose
  let V := h.choose_spec.choose
  let σ := h.choose_spec.choose_spec.choose
  let s : Fin n → ℝ := fun j => if 0 < σ j then 1 else 0
  let D : Matrix (Fin m) (Fin n) ℝ := rectangularDiagonal s
  have hspec : (∀ j, 0 ≤ σ j) ∧ (∀ j, m ≤ j.val → σ j = 0) ∧
      U ∈ orthogonalGroup (Fin m) ℝ ∧ V ∈ orthogonalGroup (Fin n) ℝ ∧
      X = U * rectangularDiagonal σ * Vᵀ := h.choose_spec.choose_spec.choose_spec
  obtain ⟨hσ, hzero, hU, hV, hX⟩ := hspec
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hss (j : Fin n) : s j * s j = s j := by
    by_cases hj : 0 < σ j <;> simp [s, hj]
  have hsσ (j : Fin n) : s j * σ j = σ j := by
    by_cases hj : 0 < σ j
    · simp [s, hj]
    · have hz : σ j = 0 := le_antisymm (le_of_not_gt hj) (hσ j)
      simp [hz]
  have hDtD : Dᵀ * D = diagonal s := by
    ext i j
    simp only [D, rectangularDiagonal, Matrix.mul_apply, transpose_apply, of_apply, diagonal_apply]
    by_cases hij : i = j
    · subst j
      by_cases hi : i.val < m
      · rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin m)]
        · simpa using hss i
        · intro k _ hk
          have hki : k.val ≠ i.val := fun he => hk (Fin.ext he)
          simp [hki]
        · simp
      · have hki (k : Fin m) : k.val ≠ i.val := fun he => hi (he ▸ k.isLt)
        simp [hki, s, hzero i (Nat.le_of_not_gt hi)]
    · have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
      rw [ite_eq_right hij]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hki : k.val = i.val
      · simp [hki, hv]
      · simp [hki]
  have hDmul (d : Fin n → ℝ) :
      D * diagonal d = rectangularDiagonal (fun j => s j * d j) := by
    ext i j
    rw [mul_diagonal]
    by_cases hij : i.val = j.val <;> simp [D, rectangularDiagonal, hij]
  have hQ : X.polarFactor = U * D * Vᵀ := rfl
  have hgram : X.polarFactorᵀ * X.polarFactor = V * diagonal s * Vᵀ := by
    rw [hQ, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul]
    rw [← Matrix.mul_assoc Dᵀ D, hDtD]
  have htransport (d : Fin n → ℝ) :
      X.polarFactor * (V * diagonal d * Vᵀ) = U * (D * diagonal d) * Vᵀ := by
    rw [hQ]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul]
  constructor
  · rw [hgram, htransport, hDmul, show (fun j => s j * s j) = s from funext hss]
    exact hQ.symm
  · have hback : X.polarFactor * (V * diagonal σ * Vᵀ) = X := by
      rw [htransport, hDmul, show (fun j => s j * σ j) = σ from funext hsσ]
      exact hX.symm
    intro hz
    rw [hz, Matrix.zero_mul] at hback
    exact hback.symm

private lemma printedJordan_apply (Y : Matrix (Fin m) (Fin n) ℝ) :
    oddPolarPolynomialEval polarPrintedJordanQuintic Y =
      (34445 / 10000 : ℝ) • Y + (-47750 / 10000 : ℝ) • (Y * (Yᵀ * Y)) +
        (20315 / 10000 : ℝ) • (Y * (Yᵀ * Y) ^ 2) := by
  simp only [polarPrintedJordanQuintic, oddPolarPolynomialEval_add, oddPolarPolynomialEval_C,
    oddPolarPolynomialEval_monomial, pow_one]

/-- For the Jordan coefficients printed in *The Polar Express*, arXiv:2505.16932v5, §1.2,
$p(1)=701/1000$. Hence the canonical polar factor of a nonzero real rectangular input is not
fixed by the matrix update and cannot be the limit of its exact iteration. This is a deduction
from the coefficient values and continuity, not a claim about Muon training. -/
public theorem polarPrintedJordanQuintic_iterate_not_tendsto_polarFactor
    (X : Matrix (Fin m) (Fin n) ℝ) (hX : X ≠ 0) :
    ¬ Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarPrintedJordanQuintic)^[k] X) atTop
      (𝓝 X.polarFactor) := by
  let Q := X.polarFactor
  let F := oddPolarPolynomialEval (m := Fin m) (n := Fin n) polarPrintedJordanQuintic
  obtain ⟨hG, hback⟩ := polarFactor_gram_properties X
  change Q * (Qᵀ * Q) = Q at hG
  have hG₂ : Q * (Qᵀ * Q) ^ 2 = Q := by
    rw [pow_two, ← Matrix.mul_assoc, hG, hG]
  have hFQ : F Q = (701 / 1000 : ℝ) • Q := by
    change oddPolarPolynomialEval polarPrintedJordanQuintic Q = _
    rw [printedJordan_apply, hG, hG₂, ← add_smul, ← add_smul]
    congr 1
    norm_num
  have hF : Continuous F := by
    change Continuous (fun Y => oddPolarPolynomialEval polarPrintedJordanQuintic Y)
    simp_rw [printedJordan_apply]
    have hId : Continuous (fun Y : Matrix (Fin m) (Fin n) ℝ => Y) := continuous_id
    have hGram := hId.matrix_transpose.matrix_mul hId
    exact ((hId.const_smul (34445 / 10000 : ℝ)).add
      ((hId.matrix_mul hGram).const_smul (-47750 / 10000 : ℝ))).add
      ((hId.matrix_mul (hGram.pow 2)).const_smul (20315 / 10000 : ℝ))
  intro h
  change Tendsto (fun k : ℕ => F^[k] X) atTop (𝓝 Q) at h
  have hshift : Tendsto (fun k : ℕ => F^[k + 1] X) atTop (𝓝 Q) :=
    h.comp (tendsto_add_atTop_nat 1)
  have hnext : Tendsto (fun k : ℕ => F^[k + 1] X) atTop (𝓝 (F Q)) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using (hF.tendsto Q).comp h
  have hfixed : F Q = Q := tendsto_nhds_unique hnext hshift
  have hz : (701 / 1000 - 1 : ℝ) • Q = 0 := by
    rw [sub_smul, one_smul, ← hFQ, hfixed, sub_self]
  exact hX (hback ((smul_eq_zero.mp hz).resolve_left (by norm_num)))

end Matrix
