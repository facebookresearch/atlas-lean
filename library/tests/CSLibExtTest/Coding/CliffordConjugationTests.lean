/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.CliffordConjugation
public import CSLibExt.Algorithms.Quantum.BernsteinVazirani

/-!
# Tests: conjugation of Pauli operators by `H`, `S` and CNOT

One- and two-qubit Pauli elements pin the coordinate maps against Gottesman's equations
(5.6)-(5.11), de Wolf's Figures 20.1 and 20.2 and his Exercise 3. Kets and tensor products
list qubit 0 first. Matrix entries computed from the definitions pin the gates: the
normalization and sign of `H` (against the one-qubit `Cslib.BernsteinVazirani.hadamard`),
`S = diag(1, i)`, the qubit each gate acts on, and the control and target of CNOT. The
Bell-state circuit and de Wolf's example pin the tableau update, and counterexamples show that
`c ≠ t` and both hypotheses of `StabilizerTableau.stateSpace_map` are needed.
-/

@[expose] public section

open scoped Matrix

namespace CslibTest.CodingTheory.CliffordConjugationTests

open Cslib.CodingTheory Cslib.CodingTheory.PauliGroup

/-- The one-qubit bit flip `X`. -/
abbrev pX : PauliGroup 1 := ⟨0, 1, 0⟩

/-- The one-qubit phase flip `Z`. -/
abbrev pZ : PauliGroup 1 := ⟨0, 0, 1⟩

/-- The one-qubit `Y = i X Z`. -/
abbrev pY : PauliGroup 1 := ⟨1, 1, 1⟩

/-! ### Coordinate maps on one qubit (Gottesman (5.6)-(5.10); de Wolf Figure 20.1, Exercise 3) -/

/-- `H X H* = Z`. -/
theorem clifford_conjHadamard_x : pX.conjHadamard 0 = pZ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `H Z H* = X`. -/
theorem clifford_conjHadamard_z : pZ.conjHadamard 0 = pX := by
  apply PauliGroup.ext <;> decide +kernel

/-- `H Y H* = -Y`: the phase `2 x_j z_j`. -/
theorem clifford_conjHadamard_y : pY.conjHadamard 0 = ⟨3, 1, 1⟩ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `S X S* = Y`: the phase `x_j` and the new phase flip. -/
theorem clifford_conjPhase_x : pX.conjPhase 0 = pY := by
  apply PauliGroup.ext <;> decide +kernel

/-- `S Z S* = Z`. -/
theorem clifford_conjPhase_z : pZ.conjPhase 0 = pZ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `S Y S* = -X`. -/
theorem clifford_conjPhase_y : pY.conjPhase 0 = ⟨2, 1, 0⟩ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `X ⊗ I ↦ X ⊗ X`: bit flips spread from control to target. -/
theorem clifford_conjCnot_xi :
    (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2).conjCnot 0 1 = ⟨0, 1, 0⟩ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `I ⊗ X ↦ I ⊗ X`. -/
theorem clifford_conjCnot_ix :
    (⟨0, Pi.single 1 1, 0⟩ : PauliGroup 2).conjCnot 0 1 = ⟨0, Pi.single 1 1, 0⟩ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `Z ⊗ I ↦ Z ⊗ I`. -/
theorem clifford_conjCnot_zi :
    (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2).conjCnot 0 1 = ⟨0, 0, Pi.single 0 1⟩ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `I ⊗ Z ↦ Z ⊗ Z`: phase flips spread from target to control. -/
theorem clifford_conjCnot_iz :
    (⟨0, 0, Pi.single 1 1⟩ : PauliGroup 2).conjCnot 0 1 = ⟨0, 0, 1⟩ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `Y ⊗ Y ↦ -(X ⊗ Z)`: with fourth-root phases CNOT changes no phase. -/
theorem clifford_conjCnot_yy :
    (⟨2, 1, 1⟩ : PauliGroup 2).conjCnot 0 1 = ⟨2, Pi.single 0 1, Pi.single 1 1⟩ := by
  apply PauliGroup.ext <;> decide +kernel

private theorem zmod_two_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide +kernel

/-- On one qubit, `hadamardAt 0` is the Hadamard transform `Cslib.BernsteinVazirani.hadamard 1`:
the normalization `1/√2` and the entries `(-1)^(u v)` agree. -/
theorem clifford_hadamardAt_eq_hadamard_one :
    Clifford.hadamardAt (0 : Fin 1) = Cslib.BernsteinVazirani.hadamard 1 := by
  ext s x
  simp only [Clifford.hadamardAt, Cslib.BernsteinVazirani.hadamard,
    Matrix.of_apply]
  have h0 : ∀ v : Fin 1 → ZMod 2, Function.update v 0 (0 : ZMod 2) = 0 := by
    intro v
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [hi, Function.update_self, Pi.zero_apply]
  have hT : (Function.update s 0 0 = Function.update x 0 (0 : ZMod 2)) = True :=
    eq_true (by rw [h0 s, h0 x])
  simp only [hT, ite_true]
  have hscale : Cslib.BernsteinVazirani.hadamardScale 1 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    simp only [Cslib.BernsteinVazirani.hadamardScale, pow_one]
  have hbit : Cslib.BernsteinVazirani.bitDot s x = s 0 * x 0 := by
    simp only [Cslib.BernsteinVazirani.bitDot, Fin.sum_univ_one]
  have hsign : ∀ b : ZMod 2,
      CSS.sign b = Cslib.BernsteinVazirani.signOfBit b := by
    intro b
    rcases zmod_two_cases b with rfl | rfl
    · simp only [CSS.sign, Cslib.BernsteinVazirani.signOfBit, ZMod.val_zero,
        pow_zero, ite_true]
    · have h1ne : (1 : ZMod 2) ≠ 0 := by decide +kernel
      have hval1 : (1 : ZMod 2).val = 1 := by decide +kernel
      simp only [CSS.sign, Cslib.BernsteinVazirani.signOfBit, hval1, pow_one,
        ite_eq_right h1ne]
  rw [hscale, hbit, hsign]

/-- `⟨1|H|1⟩ = -1/√2`. -/
theorem clifford_hadamardAt_one_one :
    Clifford.hadamardAt (0 : Fin 1) 1 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp only [Clifford.hadamardAt, Matrix.of_apply, ite_true, Pi.one_apply, mul_one,
    CSS.sign_one]
  ring

/-- `H_0` on two qubits does not mix basis states that differ on qubit `1`. -/
theorem clifford_hadamardAt_off_qubit :
    Clifford.hadamardAt (0 : Fin 2) 0 (Pi.single 1 1) = 0 := by
  have hF : (Function.update (0 : Fin 2 → ZMod 2) 0 (0 : ZMod 2) =
      Function.update (Pi.single 1 1) 0 0) = False := eq_false (by decide +kernel)
  simp only [Clifford.hadamardAt, Matrix.of_apply, hF, ite_false]

/-- `S = diag(1, i)`: `⟨1|S|1⟩ = i`. -/
theorem clifford_phaseAt_one_one : Clifford.phaseAt (0 : Fin 1) 1 1 = Complex.I := by
  have hval : (1 : ZMod 2).val = 1 := by decide +kernel
  simp only [Clifford.phaseAt, Matrix.diagonal_apply, ite_true, Pi.one_apply, hval,
    pow_one]

/-- `S_1` reads qubit `1`: on `|10⟩` it acts as `1`. -/
theorem clifford_phaseAt_qubit :
    Clifford.phaseAt (1 : Fin 2) (Pi.single 0 1) (Pi.single 0 1) = 1 := by
  have hs : ((Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 1 = 0 := by
    decide +kernel
  simp only [Clifford.phaseAt, Matrix.diagonal_apply, ite_true, hs, ZMod.val_zero,
    pow_zero]

/-- `CNOT_{0,1} |10⟩ = |11⟩`: qubit `0` controls, qubit `1` is the target. -/
theorem clifford_cnotAt_mulVec_control :
    Clifford.cnotAt (0 : Fin 2) 1 *ᵥ Pi.single (Pi.single 0 1) 1 = Pi.single 1 1 := by
  have hupd : Function.update ((Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2))
      (1 : Fin 2) (((Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 1 +
        ((Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 0) =
      (1 : Fin 2 → ZMod 2) := by
    decide +kernel
  rw [Matrix.mulVec_single_one]
  ext u
  simp only [Matrix.col_apply, Clifford.cnotAt, Matrix.of_apply, hupd]
  simp only [Pi.single_apply]

/-- `CNOT_{0,1} |01⟩ = |01⟩`: the target alone does not flip. -/
theorem clifford_cnotAt_mulVec_target :
    Clifford.cnotAt (0 : Fin 2) 1 *ᵥ Pi.single (Pi.single 1 1) 1 =
      Pi.single (Pi.single 1 1) 1 := by
  have hupd : Function.update ((Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2))
      (1 : Fin 2) (((Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 1 +
        ((Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 0) =
      Pi.single 1 1 := by
    decide +kernel
  rw [Matrix.mulVec_single_one]
  ext u
  simp only [Matrix.col_apply, Clifford.cnotAt, Matrix.of_apply, hupd]
  simp only [Pi.single_apply]

private theorem cnotAt_self_apply_one :
    ∀ v : Fin 1 → ZMod 2, Clifford.cnotAt (0 : Fin 1) 0 1 v = 0 := by
  have hadd : ∀ b : ZMod 2, b + b = 0 := by decide +kernel
  have hupd : ∀ v : Fin 1 → ZMod 2,
      Function.update v 0 (v 0 + v 0) = (0 : Fin 1 → ZMod 2) := by
    intro v
    rw [hadd (v 0)]
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simp only [hi, Function.update_self, Pi.zero_apply]
  intro v
  have hF : ((1 : Fin 1 → ZMod 2) = 0) = False := eq_false one_ne_zero
  simp only [Clifford.cnotAt, Matrix.of_apply, hupd v, hF, ite_false]

/-- **`c ≠ t` is needed for unitarity.** `cnotAt 0 0` on one qubit sends `|0⟩` and `|1⟩` to the
same vector, so it is not unitary. -/
theorem clifford_cnotAt_self_not_mem_unitaryGroup :
    Clifford.cnotAt (0 : Fin 1) 0 ∉ Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ := by
  intro hmem
  rw [Matrix.mem_unitaryGroup_iff] at hmem
  have h0 : (Clifford.cnotAt (0 : Fin 1) 0 * star (Clifford.cnotAt (0 : Fin 1) 0))
      (1 : Fin 1 → ZMod 2) 1 = 0 := by
    simp only [Matrix.mul_apply, cnotAt_self_apply_one, zero_mul, Finset.sum_const_zero]
  have h1 : (1 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) 1 1 = 1 := by simp
  rw [hmem] at h0
  rw [h1] at h0
  exact one_ne_zero h0

/-- **`c ≠ t` is needed for the CNOT rule.** For `c = t = 0` the coordinate map sends `Z` to `I`,
but `C Z C*` has a zero entry where `I` has `1`. -/
theorem clifford_toMatrix_conjCnot_self_ne :
    (pZ.conjCnot 0 0).toMatrix ≠
      Clifford.cnotAt 0 0 * pZ.toMatrix * (Clifford.cnotAt 0 0)ᴴ := by
  intro hcon
  have hconj : pZ.conjCnot (0 : Fin 1) 0 = (1 : PauliGroup 1) := by
    apply PauliGroup.ext <;> decide +kernel
  have hLHS : (pZ.conjCnot 0 0).toMatrix (1 : Fin 1 → ZMod 2) 1 = 1 := by
    rw [hconj, PauliGroup.toMatrix_one]
    simp
  have hRHS : (Clifford.cnotAt (0 : Fin 1) 0 * pZ.toMatrix *
      (Clifford.cnotAt (0 : Fin 1) 0)ᴴ) (1 : Fin 1 → ZMod 2) 1 = 0 := by
    simp only [Matrix.mul_apply, cnotAt_self_apply_one, zero_mul, Finset.sum_const_zero]
  rw [hcon] at hLHS
  rw [hRHS] at hLHS
  exact zero_ne_one hLHS

/-- `H_1` on three qubits is unitary. -/
theorem clifford_hadamardAt_unitary :
    Clifford.hadamardAt (1 : Fin 3) ∈ Matrix.unitaryGroup (Fin 3 → ZMod 2) ℂ := by
  exact Clifford.hadamardAt_mem_unitaryGroup (1 : Fin 3)

/-- `S_2` on three qubits is unitary. -/
theorem clifford_phaseAt_unitary :
    Clifford.phaseAt (2 : Fin 3) ∈ Matrix.unitaryGroup (Fin 3 → ZMod 2) ℂ := by
  exact Clifford.phaseAt_mem_unitaryGroup (2 : Fin 3)

/-- `CNOT_{2,0}` on three qubits is unitary. -/
theorem clifford_cnotAt_unitary :
    Clifford.cnotAt (2 : Fin 3) 0 ∈ Matrix.unitaryGroup (Fin 3 → ZMod 2) ℂ := by
  exact Clifford.cnotAt_mem_unitaryGroup (by decide +kernel : (2 : Fin 3) ≠ 0)

/-- `H Y H* = -Y` as matrices. -/
theorem clifford_toMatrix_conjHadamard_y :
    (⟨3, 1, 1⟩ : PauliGroup 1).toMatrix =
      Clifford.hadamardAt 0 * pY.toMatrix * (Clifford.hadamardAt 0)ᴴ := by
  have h := toMatrix_conjHadamard (0 : Fin 1) pY
  rw [clifford_conjHadamard_y] at h
  exact h

/-- `S X S* = Y` as matrices. -/
theorem clifford_toMatrix_conjPhase_x :
    pY.toMatrix = Clifford.phaseAt 0 * pX.toMatrix * (Clifford.phaseAt 0)ᴴ := by
  have h := toMatrix_conjPhase (0 : Fin 1) pX
  rw [clifford_conjPhase_x] at h
  exact h

/-- `CNOT (X ⊗ I) CNOT* = X ⊗ X` as matrices. -/
theorem clifford_toMatrix_conjCnot_xi :
    (⟨0, 1, 0⟩ : PauliGroup 2).toMatrix =
      Clifford.cnotAt 0 1 * (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2).toMatrix *
        (Clifford.cnotAt 0 1)ᴴ := by
  have h := toMatrix_conjCnot (show (0 : Fin 2) ≠ 1 by decide +kernel)
    (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2)
  rw [clifford_conjCnot_xi] at h
  exact h

/-- The tableau of `|00⟩`, updated by `H_0` and then `CNOT_{0,1}`, has the rows `X ⊗ X` and
`Z ⊗ Z` of the Bell state. -/
theorem clifford_bell_rows :
    (((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).map (conjHadamard 0)).map
        (conjCnot 0 1)).row 0 = ⟨0, 1, 0⟩ ∧
      (((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).map (conjHadamard 0)).map
        (conjCnot 0 1)).row 1 = ⟨0, 0, 1⟩ := by
  constructor
  · apply PauliGroup.ext <;> decide +kernel
  · apply PauliGroup.ext <;> decide +kernel

/-- The state of the updated tableau is the image of `ℂ ∙ |00⟩` under `H_0` and then
`CNOT_{0,1}`. -/
theorem clifford_bell_stateSpace :
    (((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).map (conjHadamard 0)).map
        (conjCnot 0 1)).stateSpace =
      ((ℂ ∙ (Pi.single 0 1 : (Fin 2 → ZMod 2) → ℂ)).map
        (Matrix.toLin' (Clifford.hadamardAt 0))).map (Matrix.toLin' (Clifford.cnotAt 0 1)) := by
  rw [StabilizerTableau.stateSpace_map_conjCnot (show (0 : Fin 2) ≠ 1 by decide +kernel),
    StabilizerTableau.stateSpace_map_conjHadamard,
    StabilizerTableau.stateSpace_ofBitString]

/-- de Wolf's example after Figure 20.2: `H ⊗ I` sends the rows `X ⊗ X`, `Z ⊗ Z` to `Z ⊗ X`,
`X ⊗ Z`. -/
theorem clifford_deWolf_example :
    (PauliGroup.conjHadamard 0 (⟨0, 1, 0⟩ : PauliGroup 2)) = ⟨0, Pi.single 1 1, Pi.single 0 1⟩ ∧
      (PauliGroup.conjHadamard 0 (⟨0, 0, 1⟩ : PauliGroup 2)) =
        ⟨0, Pi.single 0 1, Pi.single 1 1⟩ := by
  constructor
  · apply PauliGroup.ext <;> decide +kernel
  · apply PauliGroup.ext <;> decide +kernel

/-- `H|0⟩` lies in the state of the tableau `Z` updated by `H`. -/
theorem clifford_hadamard_ket_zero_mem :
    Clifford.hadamardAt 0 *ᵥ (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) ∈
      ((StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).map (conjHadamard 0)).stateSpace := by
  rw [StabilizerTableau.stateSpace_map_conjHadamard,
    StabilizerTableau.stateSpace_ofBitString]
  apply Submodule.mem_map.mpr
  exact ⟨_, Submodule.mem_span_singleton_self _, Matrix.toLin'_apply _ _⟩

/-- `stateSpace_map` with explicit arguments: `U = S_0`, `f = conjPhase 0`. -/
theorem clifford_stateSpace_map_phase (T : StabilizerTableau 2) :
    (T.map (conjPhase 0)).stateSpace = T.stateSpace.map (Matrix.toLin' (Clifford.phaseAt 0)) := by
  have hU : Clifford.phaseAt (0 : Fin 2) ∈ Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ :=
    Clifford.phaseAt_mem_unitaryGroup 0
  have hstar : (Clifford.phaseAt (0 : Fin 2))ᴴ * Clifford.phaseAt 0 = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  have hf : ∀ P : PauliGroup 2, Clifford.phaseAt 0 * P.toMatrix =
      (P.conjPhase 0).toMatrix * Clifford.phaseAt 0 := by
    intro P
    have hconj := toMatrix_conjPhase (0 : Fin 2) P
    conv_rhs => rw [hconj]
    rw [mul_assoc, hstar, mul_one]
  exact StabilizerTableau.stateSpace_map hU hf T

/-- `stateSpace_map_conjPhase` with explicit arguments. -/
theorem clifford_stateSpace_map_conjPhase (T : StabilizerTableau 2) :
    (T.map (conjPhase 1)).stateSpace = T.stateSpace.map (Matrix.toLin' (Clifford.phaseAt 1)) := by
  exact StabilizerTableau.stateSpace_map_conjPhase 1 T

private theorem ket_zero_ne_zero : (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 1 → ZMod 2)
  simp only [Pi.single_eq_same, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- **`hU` is needed.** `U = 0` satisfies `U * toMatrix P = toMatrix (f P) * U` for `f = id`, but
the image of `ℂ ∙ |0⟩` under `0` is `⊥`. -/
theorem clifford_stateSpace_map_hU_needed :
    (∀ P : PauliGroup 1,
        (0 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) * P.toMatrix = (id P).toMatrix * 0) ∧
      ((StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).map id).stateSpace ≠
        (StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).stateSpace.map (Matrix.toLin' 0) := by
  constructor
  · intro P
    simp only [id, zero_mul, mul_zero]
  · intro hcon
    have hmap : ((StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).map id).stateSpace =
        (StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).stateSpace := rfl
    rw [hmap, StabilizerTableau.stateSpace_ofBitString] at hcon
    have hmem : (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) ∈
        (ℂ ∙ (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ)) :=
      Submodule.mem_span_singleton_self _
    rw [hcon] at hmem
    obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp hmem
    have hy0 : Matrix.toLin' (0 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) y = 0 := by
      simp only [Matrix.toLin'_apply, Matrix.zero_mulVec]
    rw [hy0] at hy
    exact ket_zero_ne_zero hy.symm

/-- **`hf` is needed.** `U = X` is unitary, but `f = id` does not realize conjugation by `X`: the
state of `Z` is `ℂ ∙ |0⟩`, while its image under `X` is `ℂ ∙ |1⟩`. -/
theorem clifford_stateSpace_map_hf_needed :
    pX.toMatrix ∈ Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ ∧
      ((StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).map id).stateSpace ≠
        (StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).stateSpace.map
          (Matrix.toLin' pX.toMatrix) := by
  constructor
  · exact PauliGroup.toMatrix_mem_unitaryGroup pX
  · intro hcon
    have hmap : ((StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).map id).stateSpace =
        (StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).stateSpace := rfl
    rw [hmap, StabilizerTableau.stateSpace_ofBitString] at hcon
    have hmem : (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) ∈
        (ℂ ∙ (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ)) :=
      Submodule.mem_span_singleton_self _
    rw [hcon] at hmem
    obtain ⟨y, hy, hXy⟩ := Submodule.mem_map.mp hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    have key : ∀ u : Fin 1 → ZMod 2, (u + 1 = 0) ↔ (u = 1) := by
      intro u
      constructor
      · intro h
        have h2 := congrArg (fun w : Fin 1 → ZMod 2 => w + 1) h
        simp only [add_assoc, CSS.add_self_eq_zero, add_zero, zero_add] at h2
        exact h2
      · intro h
        rw [h]
        exact CSS.add_self_eq_zero 1
    have hXket0 : pX.toMatrix *ᵥ (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) =
        Pi.single 1 1 := by
      have htox : pX.toMatrix = CSS.pauli (1 : Fin 1 → ZMod 2) 0 := by
        simp only [PauliGroup.toMatrix, ZMod.val_zero, pow_zero, one_smul]
      rw [htox]
      ext u
      rw [CSS.pauli_mulVec_apply, zero_dotProduct, CSS.sign_zero, one_mul]
      simp only [Pi.single_apply, key u]
    rw [← hc, map_smul, Matrix.toLin'_apply, hXket0] at hXy
    have hs10 : ((Pi.single (0 : Fin 1 → ZMod 2) (1 : ℂ) : (Fin 1 → ZMod 2) → ℂ)) 1 = 0 :=
      Pi.single_eq_of_ne (show (1 : Fin 1 → ZMod 2) ≠ 0 by decide +kernel) _
    have h1 := congrFun hXy (1 : Fin 1 → ZMod 2)
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hs10] at h1
    have h0 := congrFun hXy (0 : Fin 1 → ZMod 2)
    rw [h1] at h0
    simp only [zero_smul, Pi.zero_apply, Pi.single_eq_same] at h0
    exact zero_ne_one h0

/-- **`c ≠ t` is needed for the tableau update.** For `c = t = 0` the row `Z` becomes `I`, whose
state contains `|1⟩`, while the image of `ℂ ∙ |0⟩` under `cnotAt 0 0` does not. -/
theorem clifford_stateSpace_map_conjCnot_self_ne :
    ((StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).map (conjCnot 0 0)).stateSpace ≠
      (StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).stateSpace.map
        (Matrix.toLin' (Clifford.cnotAt 0 0)) := by
  intro hcon
  have hrow : ((StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).map (conjCnot 0 0)).row
      0 = (1 : PauliGroup 1) := by
    apply PauliGroup.ext <;> decide +kernel
  have hmemL : (Pi.single 1 1 : (Fin 1 → ZMod 2) → ℂ) ∈
      ((StabilizerTableau.ofBitString (0 : Fin 1 → ZMod 2)).map (conjCnot 0 0)).stateSpace := by
    rw [StabilizerTableau.mem_stateSpace_iff]
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    rw [hj, hrow, PauliGroup.toMatrix_one, Matrix.one_mulVec]
  rw [hcon, StabilizerTableau.stateSpace_ofBitString] at hmemL
  obtain ⟨y, hy, hCy⟩ := Submodule.mem_map.mp hmemL
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
  have hCket0 : Clifford.cnotAt (0 : Fin 1) 0 *ᵥ (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) =
      Pi.single 0 1 := by
    have hupd0 : Function.update (0 : Fin 1 → ZMod 2) 0
        ((0 : Fin 1 → ZMod 2) 0 + (0 : Fin 1 → ZMod 2) 0) = 0 := by decide +kernel
    rw [Matrix.mulVec_single_one]
    ext u
    simp only [Matrix.col_apply, Clifford.cnotAt, Matrix.of_apply, hupd0, Pi.single_apply]
  rw [← hc, map_smul, Matrix.toLin'_apply, hCket0] at hCy
  have hs01 : ((Pi.single (0 : Fin 1 → ZMod 2) (1 : ℂ) : (Fin 1 → ZMod 2) → ℂ)) 1 = 0 :=
    Pi.single_eq_of_ne (show (1 : Fin 1 → ZMod 2) ≠ 0 by decide +kernel) _
  have h1 := congrFun hCy (1 : Fin 1 → ZMod 2)
  simp only [Pi.smul_apply, hs01, smul_zero] at h1
  rw [Pi.single_eq_same] at h1
  exact zero_ne_one h1

/-- `H_1` on two qubits reads qubit `1` only: `⟨10|H_1|10⟩ = 1/√2`. -/
theorem clifford_hadamardAt_qubit :
    Clifford.hadamardAt (1 : Fin 2) (Pi.single 0 1) (Pi.single 0 1) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have hs : ((Pi.single (0 : Fin 2) (1 : ZMod 2) :
      Fin 2 → ZMod 2)) 1 = 0 := by decide +kernel
  simp only [Clifford.hadamardAt, Matrix.of_apply, ite_true, hs,
    mul_zero, CSS.sign_zero, mul_one]

/-- `H_1` on two qubits does not mix basis states that differ on qubit `0`. -/
theorem clifford_hadamardAt_off_qubit_zero :
    Clifford.hadamardAt (1 : Fin 2) 0 (Pi.single 0 1) = 0 := by
  have hF : (Function.update (0 : Fin 2 → ZMod 2) (1 : Fin 2)
      (0 : ZMod 2) = Function.update (Pi.single (0 : Fin 2)
      (1 : ZMod 2) : Fin 2 → ZMod 2) (1 : Fin 2) 0) = False :=
    eq_false (by decide +kernel)
  simp only [Clifford.hadamardAt, Matrix.of_apply, hF, ite_false]

/-- `H_0` fixes `I ⊗ Y`, and `H_1` sends `I ⊗ X` to `I ⊗ Z`: the phase `2 x_j z_j` and the swap
read qubit `j` only. -/
theorem clifford_conjHadamard_qubit :
    (⟨1, Pi.single 1 1, Pi.single 1 1⟩ : PauliGroup 2).conjHadamard 0 =
        ⟨1, Pi.single 1 1, Pi.single 1 1⟩ ∧
      (⟨0, Pi.single 1 1, 0⟩ : PauliGroup 2).conjHadamard 1 = ⟨0, 0, Pi.single 1 1⟩ := by
  constructor
  · apply PauliGroup.ext <;> decide +kernel
  · apply PauliGroup.ext <;> decide +kernel

/-- `H_1` sends `I ⊗ Y` to `-(I ⊗ Y)`: the phase `2 x_1 z_1` and both updated bits read
qubit `1`. -/
theorem clifford_conjHadamard_qubit_phase :
    (⟨1, Pi.single 1 1, Pi.single 1 1⟩ : PauliGroup 2).conjHadamard 1 =
      ⟨3, Pi.single 1 1, Pi.single 1 1⟩ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `S_0` fixes `I ⊗ X`, and `S_1` sends `I ⊗ X` to `I ⊗ Y`: the phase `x_j` and the update of
`z_j` read qubit `j` only. -/
theorem clifford_conjPhase_qubit :
    (⟨0, Pi.single 1 1, 0⟩ : PauliGroup 2).conjPhase 0 = ⟨0, Pi.single 1 1, 0⟩ ∧
      (⟨0, Pi.single 1 1, 0⟩ : PauliGroup 2).conjPhase 1 =
        ⟨1, Pi.single 1 1, Pi.single 1 1⟩ := by
  constructor
  · apply PauliGroup.ext <;> decide +kernel
  · apply PauliGroup.ext <;> decide +kernel

/-- On two qubits, `⟨10|H_0|10⟩ = -1/√2` and `⟨01|H_1|01⟩ = -1/√2`: the agree-off test and the
sign of `H_j` read qubit `j`, at both positions. -/
theorem clifford_hadamardAt_diag_qubit :
    Clifford.hadamardAt (0 : Fin 2) (Pi.single 0 1) (Pi.single 0 1) =
        -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      Clifford.hadamardAt (1 : Fin 2) (Pi.single 1 1) (Pi.single 1 1) =
        -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have h00 : ((Pi.single (0 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 0 = 1 := by
    decide +kernel
  have h11 : ((Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 1 = 1 := by
    decide +kernel
  constructor
  · simp only [Clifford.hadamardAt, Matrix.of_apply, ite_true, h00, mul_one,
      CSS.sign_one]
    ring
  · simp only [Clifford.hadamardAt, Matrix.of_apply, ite_true, h11, mul_one,
      CSS.sign_one]
    ring

/-- `S_0` on two qubits reads qubit `0`: on `|01⟩` it acts as `1`. -/
theorem clifford_phaseAt_qubit_zero :
    Clifford.phaseAt (0 : Fin 2) (Pi.single 1 1) (Pi.single 1 1) = 1 := by
  have hs : ((Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 0 = 0 := by
    decide +kernel
  simp only [Clifford.phaseAt, Matrix.diagonal_apply, ite_true, hs, ZMod.val_zero,
    pow_zero]

/-- `CNOT_{1,0} |01⟩ = |11⟩`: with qubit `1` as control and qubit `0` as target. -/
theorem clifford_cnotAt_mulVec_control_one :
    Clifford.cnotAt (1 : Fin 2) 0 *ᵥ Pi.single (Pi.single 1 1) 1 = Pi.single 1 1 := by
  have hupd : Function.update ((Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2))
      (0 : Fin 2) (((Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 0 +
        ((Pi.single (1 : Fin 2) (1 : ZMod 2) : Fin 2 → ZMod 2)) 1) =
      (1 : Fin 2 → ZMod 2) := by
    decide +kernel
  rw [Matrix.mulVec_single_one]
  ext u
  simp only [Matrix.col_apply, Clifford.cnotAt, Matrix.of_apply, hupd]
  simp only [Pi.single_apply]

/-- `H_0` sends `Y ⊗ I` to `-(Y ⊗ I)`: on two qubits the phase `2 x_0 z_0` reads qubit `0`. -/
theorem clifford_conjHadamard_qubit_zero_phase :
    (⟨1, Pi.single 0 1, Pi.single 0 1⟩ : PauliGroup 2).conjHadamard 0 =
      ⟨3, Pi.single 0 1, Pi.single 0 1⟩ := by
  apply PauliGroup.ext <;> decide +kernel

/-- `S_0` sends `X ⊗ Z` to `Y ⊗ Z`, and `S_1` sends `Z ⊗ X` to `Z ⊗ Y`: the updated bit is
`z_j + x_j`, written at position `j`. -/
theorem clifford_conjPhase_qubit_update :
    (⟨0, Pi.single 0 1, Pi.single 1 1⟩ : PauliGroup 2).conjPhase 0 =
        ⟨1, Pi.single 0 1, 1⟩ ∧
      (⟨0, Pi.single 1 1, Pi.single 0 1⟩ : PauliGroup 2).conjPhase 1 =
        ⟨1, Pi.single 1 1, 1⟩ := by
  constructor
  · apply PauliGroup.ext <;> decide +kernel
  · apply PauliGroup.ext <;> decide +kernel

/-- `CNOT_{1,0}` sends `Z ⊗ X` to `(X ⊗ X) (Z ⊗ Z)`: with qubit `1` as control, bit flips spread
from qubit `1` to qubit `0` and phase flips from qubit `0` to qubit `1`. -/
theorem clifford_conjCnot_control_one :
    (⟨0, Pi.single 1 1, Pi.single 0 1⟩ : PauliGroup 2).conjCnot 1 0 = ⟨0, 1, 1⟩ := by
  apply PauliGroup.ext <;> decide +kernel

#print axioms Clifford.hadamardAt_mem_unitaryGroup
#print axioms Clifford.phaseAt_mem_unitaryGroup
#print axioms Clifford.cnotAt_mem_unitaryGroup
#print axioms toMatrix_conjHadamard
#print axioms toMatrix_conjPhase
#print axioms toMatrix_conjCnot
#print axioms StabilizerTableau.stateSpace_map
#print axioms StabilizerTableau.stateSpace_map_conjHadamard
#print axioms StabilizerTableau.stateSpace_map_conjPhase
#print axioms StabilizerTableau.stateSpace_map_conjCnot

end CslibTest.CodingTheory.CliffordConjugationTests
