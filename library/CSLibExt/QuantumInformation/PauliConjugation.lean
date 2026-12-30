/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.CliffordGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import MathlibExt.Quantum.PauliExpansion

/-!
# Unitaries determined up to phase by Pauli conjugation

This module proves `unitary_determined_up_to_phase`: unitary `2 ^ n × 2 ^ n`
matrices `U` and `V` with `U * P * Uᴴ = V * P * Vᴴ` for every Pauli operator
`P = X ^ a Z ^ b` satisfy `U = exp (i * θ) • V` for some real angle `θ`. The
proof shows `W = Vᴴ * U` commutes with every Pauli operator, hence with every
matrix by the Pauli expansion, so `W` is a scalar matrix of unit modulus. The
same conclusion is derived for Clifford operators from agreement on the
single-qubit generators `X j` and `Z j`, and the unitaries fixing every Pauli
group element by conjugation are characterized as exactly the scalar phases.

## References

* D. Gottesman, An introduction to quantum error correction and
fault-tolerant quantum computation, Proc. Sympos. Appl. Math. 68 (2010),
arXiv:0904.2557, Section 3.5.
* J. Preskill, Lecture Notes for Physics 229:
Quantum Information and Computation, Chapter 7 (1998), Section 7.2,
equation (7.12).
-/

@[expose] public section

open scoped Matrix
open Cslib.CodingTheory
open Cslib.CodingTheory.CSS Cslib.CodingTheory.Clifford
open scoped BigOperators
open MathlibExt.Quantum.PauliXZ MathlibExt.Quantum.PauliExpansion

namespace MathlibExt.QuantumInformation.PauliConjugationWanted

set_option autoImplicit false

local notation "MQ" n => Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
local notation "UQ" n => Matrix.unitaryGroup (Fin n → ZMod 2) ℂ

/-- Both unitarity equations for a unitary-group element, with `star` unfolded to `ᴴ`. -/
private theorem unitary_mul_conjTranspose (n : ℕ) (U : UQ n) :
    (U : MQ n) * (U : MQ n)ᴴ = 1 ∧ (U : MQ n)ᴴ * (U : MQ n) = 1 := by
  have h1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have h2 := Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [Matrix.star_eq_conjTranspose] at h1 h2
  exact ⟨h1, h2⟩

/-- Conjugation by a matrix with `Uᴴ * U = 1` distributes over matrix products. -/
private theorem conj_mul (n : ℕ) (U P Q : MQ n) (hU : Uᴴ * U = 1) :
    U * (P * Q) * Uᴴ = (U * P * Uᴴ) * (U * Q * Uᴴ) := by
  simp only [mul_assoc]
  rw [← mul_assoc Uᴴ U (Q * Uᴴ), hU, one_mul]

/-- If `U` and `V` conjugate a Pauli operator to the same image, then `Vᴴ * U`
commutes with that Pauli operator. -/
private theorem comm_of_conj_eq (n : ℕ) (U V : UQ n)
    (a b : Fin n → ZMod 2)
    (hP : (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
      (V : MQ n) * pauli a b * (V : MQ n)ᴴ) :
    ((V : MQ n)ᴴ * (U : MQ n)) * pauli a b =
      pauli a b * ((V : MQ n)ᴴ * (U : MQ n)) := by
  have hU := (unitary_mul_conjTranspose n U).2
  have hV := (unitary_mul_conjTranspose n V).2
  have h2 := congrArg (fun M : MQ n => (V : MQ n)ᴴ * M * (U : MQ n)) hP
  simp only [mul_assoc] at h2
  rw [hU, mul_one] at h2
  rw [← mul_assoc (V : MQ n)ᴴ (V : MQ n), hV, one_mul] at h2
  rw [mul_assoc]
  exact h2

/-- A matrix commuting with every `X ^ a Z ^ b` also commutes with every Hermitian
Pauli string, which is a scalar multiple of `X ^ a Z ^ b`. -/
private theorem comm_hermPauli (n : ℕ) (W : MQ n)
    (hW : ∀ a b : Fin n → ZMod 2, W * pauli a b = pauli a b * W)
    (a b : Fin n → ZMod 2) :
    W * hermPauli a b = hermPauli a b * W := by
  have hP := hW a b
  rw [StabilizerCode.pauli_eq_pauliXZ] at hP
  simp only [hermPauli]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hP]

/-- A matrix commuting with every Hermitian Pauli string commutes with every matrix,
by linearity from the Pauli expansion. -/
private theorem comm_all_of_comm_hermPauli (n : ℕ) (W : MQ n)
    (hW : ∀ a b : Fin n → ZMod 2, W * hermPauli a b = hermPauli a b * W)
    (M : MQ n) : W * M = M * W := by
  conv_lhs => rw [← sum_pauliCoeff_smul_hermPauli M]
  conv_rhs => rw [← sum_pauliCoeff_smul_hermPauli M]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hW a b]

/-- A matrix commuting with every matrix is a scalar multiple of the identity. -/
private theorem scalar_of_comm_all (n : ℕ) (W : MQ n)
    (hW : ∀ M : MQ n, W * M = M * W) : ∃ d : ℂ, W = d • 1 := by
  have hcomm : ∀ i j : Fin n → ZMod 2, Commute (Matrix.single i j 1) W :=
    fun i j => (hW (Matrix.single i j 1)).symm
  have hmem := Matrix.mem_range_scalar_iff_commute_single'.mpr hcomm
  obtain ⟨d, hd⟩ := hmem
  refine ⟨d, ?_⟩
  rw [← hd]
  ext i j
  by_cases hij : i = j
  · simp [Matrix.scalar_apply, Matrix.smul_apply, smul_eq_mul, hij]
  · simp [Matrix.scalar_apply, Matrix.smul_apply, smul_eq_mul, hij]

/-- A complex number with `star d * d = 1` is `exp (I * θ)` for a real `θ`, via
`Complex.norm_eq_one_iff`. -/
private theorem phase_of_unit_scalar (d : ℂ) (h : star d * d = 1) :
    ∃ θ : ℝ, d = Complex.exp (Complex.I * (θ : ℂ)) := by
  have hnorm : ‖d‖ * ‖d‖ = 1 := by
    have h2 := congrArg norm h
    simpa [norm_mul, norm_star] using h2
  have hnn : 0 ≤ ‖d‖ := norm_nonneg _
  have h1 : ‖d‖ = 1 := by nlinarith [sq_nonneg (‖d‖ - 1), hnorm, hnn]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp h1
  refine ⟨θ, ?_⟩
  rw [← hθ, mul_comm (θ : ℂ) Complex.I]

/-- The identity Pauli operator: `X ^ 0 Z ^ 0 = 1`. -/
private theorem pauliXZ_zero_zero (n : ℕ) :
    pauliXZ (0 : Fin n → ZMod 2) (0 : Fin n → ZMod 2) = 1 := by
  ext u v
  rw [pauliXZ_apply, add_zero]
  by_cases huv : u = v
  · subst huv
    have hv0 : (0 : ZMod 2).val = 0 := by decide
    simp [zero_dotProduct, hv0]
  · simp [huv]

/-- Let `F` send binary vectors to matrices with `F 0 = 1` and `F (v + w) = F v * F w` for all
`v` and `w`. If conjugation by the unitaries `U` and `V` agrees on `F (Pi.single j 1)` for every
`j`, then it agrees on `F v` for every `v`. -/
private theorem conj_eq_of_single_eq (n : ℕ) (U V : UQ n) (F : (Fin n → ZMod 2) → MQ n)
    (hzero : F 0 = 1) (hadd : ∀ v w, F (v + w) = F v * F w)
    (hF : ∀ j : Fin n, (U : MQ n) * F (Pi.single j 1) * (U : MQ n)ᴴ =
      (V : MQ n) * F (Pi.single j 1) * (V : MQ n)ᴴ) (v : Fin n → ZMod 2) :
    (U : MQ n) * F v * (U : MQ n)ᴴ = (V : MQ n) * F v * (V : MQ n)ᴴ := by
  obtain ⟨hU1, hU2⟩ := unitary_mul_conjTranspose n U
  obtain ⟨hV1, hV2⟩ := unitary_mul_conjTranspose n V
  have h0 : (U : MQ n) * F 0 * (U : MQ n)ᴴ = (V : MQ n) * F 0 * (V : MQ n)ᴴ := by
    rw [hzero, mul_one, mul_one, hU1, hV1]
  rw [← Finset.univ_sum_single v]
  refine Finset.sum_induction _
    (fun w => (U : MQ n) * F w * (U : MQ n)ᴴ = (V : MQ n) * F w * (V : MQ n)ᴴ)
    (fun x y hx hy => ?_) h0 fun j _ => ?_
  · rw [hadd, conj_mul n _ _ _ hU2, conj_mul n _ _ _ hV2, hx, hy]
  · obtain hj | hj := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v j)
    · rwa [hj, Pi.single_zero]
    · rw [hj, hF j]

/-- Agreement on the single-qubit generators `X j`, `Z j` extends to every `X ^ a Z ^ b`:
each factor is a generator or the identity, products inherit agreement, and every Pauli
operator is a product of its single-qubit factors. -/
private theorem conj_eq_of_generator_eq (n : ℕ) (U V : UQ n)
    (hGen : ∀ j : Fin n,
      (U : MQ n) * pauli (Pi.single j 1) 0 * (U : MQ n)ᴴ =
        (V : MQ n) * pauli (Pi.single j 1) 0 * (V : MQ n)ᴴ ∧
      (U : MQ n) * pauli 0 (Pi.single j 1) * (U : MQ n)ᴴ =
        (V : MQ n) * pauli 0 (Pi.single j 1) * (V : MQ n)ᴴ)
    (a b : Fin n → ZMod 2) :
    (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
      (V : MQ n) * pauli a b * (V : MQ n)ᴴ := by
  simp only [StabilizerCode.pauli_eq_pauliXZ] at hGen ⊢
  rw [show pauliXZ a b = pauliXZ a 0 * pauliXZ 0 b by simp [pauliXZ_mul],
    conj_mul n _ _ _ (unitary_mul_conjTranspose n U).2,
    conj_mul n _ _ _ (unitary_mul_conjTranspose n V).2,
    conj_eq_of_single_eq n U V (pauliXZ · 0) (pauliXZ_zero_zero n)
      (fun v w => by simp [pauliXZ_mul]) (fun j => (hGen j).1) a,
    conj_eq_of_single_eq n U V (pauliXZ 0) (pauliXZ_zero_zero n)
      (fun v w => by simp [pauliXZ_mul]) (fun j => (hGen j).2) b]

/-- Two unitaries with the same conjugation action on every Pauli operator differ by a
global phase: `W = Vᴴ * U` commutes with every Pauli operator, hence with every matrix,
so `W` is a unit-modulus scalar. -/
private theorem unitary_eq_of_pauli_conj_eq (n : ℕ) (U V : UQ n)
    (hPauli : ∀ a b : Fin n → ZMod 2,
      (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
        (V : MQ n) * pauli a b * (V : MQ n)ᴴ) :
    ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (V : MQ n) := by
  set W : MQ n := (V : MQ n)ᴴ * (U : MQ n) with hWdef
  have hWcomm : ∀ a b : Fin n → ZMod 2, W * pauli a b = pauli a b * W :=
    fun a b => comm_of_conj_eq n U V a b (hPauli a b)
  have hWherm : ∀ a b : Fin n → ZMod 2, W * hermPauli a b = hermPauli a b * W :=
    fun a b => comm_hermPauli n W hWcomm a b
  have hWall : ∀ M : MQ n, W * M = M * W :=
    fun M => comm_all_of_comm_hermPauli n W hWherm M
  obtain ⟨d, hd⟩ := scalar_of_comm_all n W hWall
  have hU := unitary_mul_conjTranspose n U
  have hV := unitary_mul_conjTranspose n V
  have hWunit : Wᴴ * W = 1 := by
    rw [hWdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [mul_assoc]
    rw [← mul_assoc (V : MQ n) (V : MQ n)ᴴ (U : MQ n), hV.1, one_mul, hU.2]
  have hscalar : star d * d = 1 := by
    have h2 : (d • (1 : MQ n))ᴴ * (d • (1 : MQ n)) = 1 := by
      rw [← hd]
      exact hWunit
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at h2
    have h3 : (star d • (1 : MQ n)) * (d • (1 : MQ n)) = (star d * d) • (1 : MQ n) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul]
    rw [h3] at h2
    have h4 := congrArg (fun M : MQ n => M 0 0) h2
    simpa [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] using h4
  obtain ⟨θ, hθ⟩ := phase_of_unit_scalar d hscalar
  refine ⟨θ, ?_⟩
  have hUW : (U : MQ n) = (V : MQ n) * W := by
    rw [hWdef, ← mul_assoc, hV.1, one_mul]
  rw [hUW, hd, hθ, Algebra.mul_smul_comm, mul_one]

set_option linter.unusedVariables false in
/-- A unitary is determined up to global phase by its conjugation action on
all Pauli operators `X^a Z^b`. For Clifford operators, the images of the
single-qubit generators `X_j` and `Z_j` suffice. The unitaries fixing every
Pauli group element by conjugation are exactly the scalar phases.

Conjugated images are equal as matrices, and the global phase is
`exp (i θ)` for an arbitrary real angle. The computational basis is indexed
by binary strings, including the unique empty string when `n = 0`.

Sources: D. Gottesman, An introduction to quantum error correction and
fault-tolerant quantum computation, Proc. Sympos. Appl. Math. 68 (2010),
arXiv:0904.2557, Section 3.5; J. Preskill, Lecture Notes for Physics 229:
Quantum Information and Computation, Chapter 7 (1998), Section 7.2,
equation (7.12). -/
public theorem unitary_determined_up_to_phase (n : ℕ) :
    (∀ (U V : UQ n)
      (hPauli : ∀ a b : Fin n → ZMod 2,
        (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
          (V : MQ n) * pauli a b * (V : MQ n)ᴴ),
      ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (V : MQ n)) ∧
    (∀ (U V : UQ n) (hU : U ∈ cliffordGroup n) (hV : V ∈ cliffordGroup n)
      (hGenerators : ∀ j : Fin n,
        (U : MQ n) * pauli (Pi.single j 1) 0 * (U : MQ n)ᴴ =
          (V : MQ n) * pauli (Pi.single j 1) 0 * (V : MQ n)ᴴ ∧
        (U : MQ n) * pauli 0 (Pi.single j 1) * (U : MQ n)ᴴ =
          (V : MQ n) * pauli 0 (Pi.single j 1) * (V : MQ n)ᴴ),
      ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (V : MQ n)) ∧
    (∀ U : UQ n,
      (∀ P : PauliGroup n, (U : MQ n) * P.toMatrix * (U : MQ n)ᴴ = P.toMatrix) ↔
        ∃ θ : ℝ, (U : MQ n) = Complex.exp (Complex.I * (θ : ℂ)) • (1 : MQ n))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V hPauli
    exact unitary_eq_of_pauli_conj_eq n U V hPauli
  · intro U V _hU _hV hGenerators
    have hPauli : ∀ a b : Fin n → ZMod 2,
        (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
          (V : MQ n) * pauli a b * (V : MQ n)ᴴ :=
      fun a b => conj_eq_of_generator_eq n U V hGenerators a b
    exact unitary_eq_of_pauli_conj_eq n U V hPauli
  · intro U
    constructor
    · intro hfix
      have hPM : ∀ a b : Fin n → ZMod 2,
          pauli a b = (⟨0, a, b⟩ : PauliGroup n).toMatrix := by
        intro a b
        have hdef : (⟨0, a, b⟩ : PauliGroup n).toMatrix
            = Complex.I ^ (0 : ZMod 4).val • pauli a b := rfl
        rw [hdef]
        have hv0 : (0 : ZMod 4).val = 0 := by decide
        rw [hv0, pow_zero, one_smul]
      have hPauli : ∀ a b : Fin n → ZMod 2,
          (U : MQ n) * pauli a b * (U : MQ n)ᴴ =
            ((1 : UQ n) : MQ n) * pauli a b * (((1 : UQ n) : MQ n))ᴴ := by
        intro a b
        have hP := hfix ⟨0, a, b⟩
        rw [hPM a b, hP, ← hPM a b, Submonoid.coe_one, Matrix.conjTranspose_one, one_mul,
          mul_one]
      obtain ⟨θ, hθ⟩ := unitary_eq_of_pauli_conj_eq n U 1 hPauli
      rw [Submonoid.coe_one] at hθ
      exact ⟨θ, hθ⟩
    · rintro ⟨θ, hθ⟩ P
      have hcomm : (U : MQ n) * P.toMatrix = P.toMatrix * (U : MQ n) := by
        rw [hθ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
      rw [hcomm, mul_assoc, (unitary_mul_conjTranspose n U).1, mul_one]

end MathlibExt.QuantumInformation.PauliConjugationWanted
