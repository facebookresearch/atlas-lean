/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.SuperFidelity

noncomputable section
open Matrix HermitianMat
open scoped ComplexOrder MatrixOrder Matrix
open PhyslibExt.QuantumInfo.SuperFidelity
namespace PhyslibExtTest.QuantumInfo.SuperFidelity

/-- The diagonal density associated to a normalized nonnegative list. -/
private def diagState {n : ℕ} (p : Fin n → ℝ) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :=
  MState.ofClassical (ProbDistribution.mk' p hn hs)

private lemma diag_inner {n : ℕ} (a b : Fin n → ℝ) :
    inner ℝ (diagonal ℂ a) (diagonal ℂ b) = ∑ j, a j * b j := by
  rw [inner_eq_re_trace]; simp [HermitianMat.diagonal, Matrix.trace, Matrix.diagonal_mul_diagonal]

private lemma diag_fidelity {n : ℕ} (p q : Fin n → ℝ) (hp hq tp tq) :
    (diagState p hp tp).fidelity (diagState q hq tq) = ∑ j, Real.sqrt (q j * p j) := by
  change ((diagonal ℂ q).conj (diagonal ℂ p).sqrt.mat).sqrt.trace = _
  simp only [HermitianMat.sqrt, HermitianMat.cfc_diagonal, diagonal_conj_diagonal,
    HermitianMat.trace_diagonal]
  apply Finset.sum_congr rfl; intro j _; simp [Real.sq_sqrt (hp j)]

-- The overlap of the supports is one coordinate. The upper bound is strictly larger.
example : ∃ ρ σ : MState (Fin 3), ρ.fidelity σ ^ 2 = 1 / 4 ∧ superFidelity ρ σ = 3 / 4 := by
  let p : Fin 3 → ℝ := ![1/2, 1/2, 0]; let q : Fin 3 → ℝ := ![0, 1/2, 1/2]
  have hp (j) : 0 ≤ p j := by fin_cases j <;> norm_num [p]
  have hq (j) : 0 ≤ q j := by fin_cases j <;> norm_num [q]
  have tp : ∑ j, p j = 1 := by norm_num [p, Fin.sum_univ_three]
  have tq : ∑ j, q j = 1 := by norm_num [q, Fin.sum_univ_three]
  refine ⟨diagState p hp tp, diagState q hq tq, ?_, ?_⟩
  · rw [diag_fidelity, Fin.sum_univ_three]; norm_num [p, q, Real.sq_sqrt]
  · change inner ℝ (diagonal ℂ p) (diagonal ℂ q) + Real.sqrt
      ((1 - inner ℝ (diagonal ℂ p) (diagonal ℂ p)) *
        (1 - inner ℝ (diagonal ℂ q) (diagonal ℂ q))) = _
    simp_rw [diag_inner, Fin.sum_univ_three]; norm_num [p, q]
    rw [show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2
      (by norm_num)]; norm_num

/-- A mixed qubit with coherences in the computational basis. -/
private def tilted : MState (Fin 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 1/4; 1/4, 1/2]
  let a : Fin 2 → ℂ := fun _ ↦ 1/2
  have eq : M = Matrix.diagonal (fun _ ↦ (1/4 : ℂ)) + vecMulVec a (star a) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, a, Matrix.diagonal_apply, vecMulVec]
  have nn : (0 : ℂ) ≤ 1 / 4 := by rw [Complex.nonneg_iff]; norm_num
  have pos : M.PosSemidef := by
    rw [eq]; exact (Matrix.PosSemidef.diagonal (fun _ ↦ nn)).add
      (Matrix.posSemidef_vecMulVec_self_star _)
  refine ⟨⟨M, pos.1⟩, zero_le_iff.mpr pos, ?_⟩
  change M.trace.re = 1
  norm_num [Matrix.trace, M, Fin.sum_univ_two, Matrix.diag]

-- Noncommuting mixed qubits: ρ is diagonal with unequal entries and σ has a nonzero coherence.
example : ∃ ρ σ : MState (Fin 2), ρ.m * σ.m ≠ σ.m * ρ.m ∧ ρ.fidelity σ ^ 2 = 7/8 := by
  let p : Fin 2 → ℝ := ![3/4, 1/4]
  let ρ := diagState p (by intro j; fin_cases j <;> norm_num [p])
    (by norm_num [p, Fin.sum_univ_two])
  have mat : ρ.m = !![3/4, 0; 0, 1/4] := by ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [ρ, diagState, p, MState.m, MState.ofClassical, HermitianMat.diagonal,
      Matrix.diagonal_apply, ProbDistribution.mk']
  have sm : tilted.m = !![1/2, 1/4; 1/4, 1/2] := rfl
  refine ⟨ρ, tilted, ?_, ?_⟩
  · intro h; have e := congrFun₂ h 0 1
    rw [mat, sm] at e; norm_num [mul_apply, Fin.sum_univ_two] at e
  · rw [fidelity_sq_qubit, superFidelity]
    change inner ℝ ρ.M tilted.M + Real.sqrt ((1 - inner ℝ ρ.M ρ.M) *
      (1 - inner ℝ tilted.M tilted.M)) = _
    simp only [inner_eq_re_trace, MState.mat_M, mat, sm]
    norm_num [Matrix.trace, Matrix.diag, mul_apply, Fin.sum_univ_two, Complex.add_re,
      Complex.mul_re]
    rw [show Real.sqrt 9 = 3 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2
      (by norm_num), show Real.sqrt 64 = 8 from
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)]; norm_num

-- With a pure input of any dimension, the correction vanishes on either side.
example {d : Type*} [Fintype d] [DecidableEq d] (ψ : Ket d) (σ : MState d) :
    σ.fidelity (MState.pure ψ) ^ 2 = superFidelity σ (MState.pure ψ) := by
  obtain ⟨h, g⟩ := fidelity_sq_of_pure σ (MState.pure ψ) (Or.inr ⟨ψ, rfl⟩)
  exact h.trans g.symm

-- For a pure left input the overlap is the Born expectation of the other state.
example {d : Type*} [Fintype d] [DecidableEq d] (ψ : Ket d) (σ : MState d) :
    (MState.pure ψ).fidelity σ ^ 2 = (star ψ.vec ⬝ᵥ (σ.m *ᵥ ψ.vec)).re := by
  rw [(fidelity_sq_of_pure _ σ (Or.inl ⟨ψ, rfl⟩)).1, inner_eq_re_trace, Matrix.trace_mul_comm]
  change (σ.m * vecMulVec ψ.vec (star ψ.vec)).trace.re = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

end PhyslibExtTest.QuantumInfo.SuperFidelity
