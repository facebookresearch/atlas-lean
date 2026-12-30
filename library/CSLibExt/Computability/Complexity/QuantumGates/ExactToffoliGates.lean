/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.ExactGates
import CSLibExt.Computability.Complexity.QuantumGates.GateAction

/-!
# Gaussian-rational gates of the exact Toffoli decomposition

`gaussianRational_exactToffoliGates` treats the one-qubit gates `e^{iπ/4} H`, `V = √X`, `S`, `S*`,
`X` and `Z`, and two-qubit gates built from them. All these matrices and SWAP are unitary with
entries in `ℚ(i)`. SWAP, the two controlled forms of each one-qubit gate `U`, and `U ⊗ I` and
`I ⊗ U`, which leave a spectator qubit unchanged, have well-formed encodings as 2-local gates.
The theorem also states `V² = X`, `V V* = I` and `(e^{iπ/4} H)² = i I`.
-/

public section

namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

open scoped Matrix Kronecker
open Complex (I exp)

private theorem complexOfGRatMatrix_mem_rat {m n : Type*} (M : Matrix m n GRat) (p : m) (q : n) :
    ∃ a b : ℚ, complexOfGRatMatrix M p q = a + b * I :=
  ⟨toRat (M p q).1, toRat (M p q).2, by simp [complexOfGRatMatrix, toComplex, Complex.ext_iff]⟩

private theorem complexOfGRatMatrix_ctrlLow (U : Matrix (Fin 2) (Fin 2) GRat) :
    complexOfGRatMatrix (ctrlLow U) =
      !![1, 0; 0, 0] ⊗ₖ 1 + !![0, 0; 0, 1] ⊗ₖ complexOfGRatMatrix U := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases c <;>
    simp [complexOfGRatMatrix, ctrlLow, apply_ite toComplex, toComplex_gaussRatEnc,
      Matrix.one_apply, Complex.ext_iff]
  split_ifs <;> simp

private theorem complexOfGRatMatrix_ctrlHigh (U : Matrix (Fin 2) (Fin 2) GRat) :
    complexOfGRatMatrix (ctrlHigh U) =
      1 ⊗ₖ !![1, 0; 0, 0] + complexOfGRatMatrix U ⊗ₖ !![0, 0; 0, 1] := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases b <;> fin_cases d <;>
    simp [complexOfGRatMatrix, ctrlHigh, apply_ite toComplex, toComplex_gaussRatEnc,
      Matrix.one_apply, Complex.ext_iff]
  split_ifs <;> simp

private theorem complexOfGRatMatrix_swapMatrix :
    complexOfGRatMatrix swapMatrix = (1 : Matrix (Fin 2 × Fin 2) _ ℂ).submatrix id Prod.swap := by
  ext p q
  simp [complexOfGRatMatrix, swapMatrix, apply_ite toComplex, toComplex_gaussRatEnc,
    Matrix.one_apply, Prod.swap]
  split_ifs <;> simp [Complex.ext_iff]

-- The conclusion for one two-qubit matrix follows from well-formedness of its encoding.
private theorem encoded_of_wellFormed (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) GRat)
    (hM : ∀ {N i j : ℕ}, i < j → j < N → QGateWellFormed N (i, j, entriesOf M)) :
    complexOfGRatMatrix M ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      (∀ p q, ∃ a b : ℚ, complexOfGRatMatrix M p q = a + b * I) ∧
      ∀ N i j : ℕ, i < j → j < N → ∃ e : List (RatEnc × RatEnc), e.length = 16 ∧
        matrixOfEntries e = complexOfGRatMatrix M ∧ QGateWellFormed N (i, j, e) := by
  refine ⟨?_, complexOfGRatMatrix_mem_rat M, fun N i j hij hjN =>
    ⟨entriesOf M, entriesOf_length M, matrixOfEntries_entriesOf M, hM hij hjN⟩⟩
  rw [Matrix.mem_unitaryGroup_iff', ← matrixOfEntries_entriesOf]
  exact (hM (N := 2) zero_lt_one one_lt_two).2.2

private theorem complexOfGRatMatrix_vGate :
    complexOfGRatMatrix vGate = (1 / 2 : ℂ) • !![1 + I, 1 - I; 1 - I, 1 + I] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complexOfGRatMatrix, vGate, toComplex_gaussRatEnc, Complex.ext_iff]

-- The six one-qubit matrices are decoded matrices of `ExactGates`.
private theorem exists_encoded {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ ({exp (Real.pi / 4 * I) • hadamard, (1 / 2 : ℂ) • !![1 + I, 1 - I; 1 - I, 1 + I],
      !![1, 0; 0, I], star !![1, 0; 0, I], !![0, 1; 1, 0], !![1, 0; 0, -1]} : Set _)) :
    ∃ G, complexOfGRatMatrix G = U ∧ star (complexOfGRatMatrix G) * complexOfGRatMatrix G = 1 := by
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨omegaH, omegaH_eq_smul_hadamard, omegaH_unitary⟩
  · exact ⟨vGate, complexOfGRatMatrix_vGate, vGate_unitary⟩
  · exact ⟨sGate, complexOfGRatMatrix_sGate, sGate_unitary⟩
  · refine ⟨sDagGate, complexOfGRatMatrix_sDagGate.trans ?_, sDagGate_unitary⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · exact ⟨xGate, complexOfGRatMatrix_xGate, xGate_unitary⟩
  · exact ⟨zGate, complexOfGRatMatrix_zGate, zGate_unitary⟩

/-- **Gaussian-rational gates of the exact Toffoli decomposition.** Let $U$ be one of the matrices
$$e^{i\pi/4} H = \tfrac{1 + i}{2} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \quad
V = \tfrac12 \begin{pmatrix} 1 + i & 1 - i \\ 1 - i & 1 + i \end{pmatrix}, \quad
S = \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}, \quad S^*, \quad
X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \quad
Z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}.$$

Then $U$ is unitary and its entries lie in $\mathbb{Q}(i)$. Let $M$ be SWAP, $U \otimes I$,
$I \otimes U$, or controlled-$U$ with the first or with the second qubit as control (CNOT is
controlled-$X$). Then $M$ is unitary, its entries lie in $\mathbb{Q}(i)$, and for all qubits
$i < j < N$ there is a list of $16$ encoded Gaussian rationals that encodes $M$ and makes
$(i, j)$ with this list a well-formed encoded 2-local gate on $N$ qubits; the first tensor factor
is qubit $i$ and the second is qubit $j$.

Moreover $V^2 = X$, $V V^* = I$ and $(e^{i\pi/4} H)^2 = i I$.

Source: A. Barenco et al., *Elementary gates for quantum computation*, Phys. Rev. A 52 (1995),
3457; arXiv:quant-ph/9503016, Lemma 6.1 (the gates $V$ with $V^2 = X$). -/
theorem gaussianRational_exactToffoliGates :
    let ωH : Matrix (Fin 2) (Fin 2) ℂ := exp (Real.pi / 4 * I) • hadamard
    let V : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • !![1 + I, 1 - I; 1 - I, 1 + I]
    let S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, I]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let swap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 : Matrix _ _ ℂ).submatrix id Prod.swap
    ωH = ((1 + I) / 2) • !![1, 1; 1, -1] ∧
    (∀ U ∈ ({ωH, V, S, star S, X, Z} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ (∀ p q, ∃ a b : ℚ, U p q = a + b * I) ∧
      ∀ M ∈ ({swap, U ⊗ₖ 1, 1 ⊗ₖ U,
          !![1, 0; 0, 0] ⊗ₖ 1 + !![0, 0; 0, 1] ⊗ₖ U,
          1 ⊗ₖ !![1, 0; 0, 0] + U ⊗ₖ !![0, 0; 0, 1]} :
          Set (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)),
        M ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧ (∀ p q, ∃ a b : ℚ, M p q = a + b * I) ∧
        ∀ N i j : ℕ, i < j → j < N → ∃ e : List (RatEnc × RatEnc), e.length = 16 ∧
          matrixOfEntries e = M ∧ QGateWellFormed N (i, j, e)) ∧
    V * V = X ∧ V * star V = 1 ∧ ωH * ωH = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro ωH V S X Z swap
  have hH : ωH = ((1 + I) / 2) • !![1, 1; 1, -1] := by
    rw [show ωH = _ from omegaH_eq_smul_hadamard.symm, complexOfGRatMatrix_omegaH]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Complex.ext_iff]
  have hV : complexOfGRatMatrix vGate = V := complexOfGRatMatrix_vGate
  refine ⟨hH, fun U hU => ?_, ?_, ?_, ?_⟩
  · obtain ⟨G, rfl, hG⟩ := exists_encoded hU
    refine ⟨Matrix.mem_unitaryGroup_iff'.2 hG, complexOfGRatMatrix_mem_rat G, ?_⟩
    rintro M (rfl | rfl | rfl | rfl | rfl)
    · rw [show swap = _ from complexOfGRatMatrix_swapMatrix.symm]
      exact encoded_of_wellFormed _ qGateWellFormed_swap
    · rw [← Matrix.kronecker, ← complexOfGRatMatrix_onLow]
      exact encoded_of_wellFormed _ (qGateWellFormed_onLow G hG)
    · rw [← Matrix.kronecker, ← complexOfGRatMatrix_onHigh]
      exact encoded_of_wellFormed _ (qGateWellFormed_onHigh G hG)
    · rw [← complexOfGRatMatrix_ctrlLow]
      exact encoded_of_wellFormed _ (qGateWellFormed_ctrlLow G hG)
    · rw [← complexOfGRatMatrix_ctrlHigh]
      exact encoded_of_wellFormed _ (qGateWellFormed_ctrlHigh G hG)
  · rw [← hV, complexOfGRatMatrix_vGate_mul_vGate, complexOfGRatMatrix_xGate]
  · rw [← hV]
    exact mul_eq_one_comm.1 vGate_unitary
  · rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

end Cslib.Complexity.Classes.QuantumGates
