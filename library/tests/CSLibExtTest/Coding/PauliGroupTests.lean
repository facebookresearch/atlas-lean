/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup

/-!
# Tests: the Pauli group, its binary representation, and stabilizer tableaux

One-qubit elements `X = ⟨0, 1, 0⟩`, `Z = ⟨0, 0, 1⟩` and `Y = i X Z = ⟨1, 1, 1⟩` pin the product,
inverse and matrix conventions; one- and two-qubit tableaux pin the semantics (the basis states,
the unnormalized `|+⟩` and the Bell state) and show that each hypothesis of
`StabilizerTableau.finrank_stateSpace` is needed.
-/

@[expose] public section

open scoped Matrix

namespace CslibTest.CodingTheory.PauliGroupTests

open Cslib.CodingTheory Cslib.CodingTheory.CSS Cslib.CodingTheory.PauliGroup

/-- The one-qubit bit flip `X`. -/
abbrev pX : PauliGroup 1 := ⟨0, 1, 0⟩

/-- The one-qubit phase flip `Z`. -/
abbrev pZ : PauliGroup 1 := ⟨0, 0, 1⟩

/-- The one-qubit `Y = i X Z`. -/
abbrev pY : PauliGroup 1 := ⟨1, 1, 1⟩

/-- `X Z` has phase `0`: the product rule adds `2 (z · x') = 0` here. -/
theorem pauliGroup_mul_x_z : pX * pZ = ⟨0, 1, 1⟩ := by
  decide

/-- `Z X = -X Z`: the product rule adds `2 (z · x') = 2` here. -/
theorem pauliGroup_mul_z_x : pZ * pX = ⟨2, 1, 1⟩ := by
  decide

/-- `Y = i X Z` in the group. -/
theorem pauliGroup_y_eq : pY = (⟨1, 0, 0⟩ : PauliGroup 1) * pX * pZ := by
  decide

/-- `Y⁻¹ = Y`: the inverse adds `2 (x · z)` to `-k`. -/
theorem pauliGroup_inv_y : pY⁻¹ = pY := by
  decide

/-- `(i I)⁻¹ = -i I`. -/
theorem pauliGroup_inv_i : (⟨1, 0, 0⟩ : PauliGroup 1)⁻¹ = ⟨3, 0, 0⟩ := by
  decide

/-- The one-qubit Pauli group has `16` elements. -/
theorem pauliGroup_card_one : Fintype.card (PauliGroup 1) = 16 := by
  simp [card_eq_four_pow]

/-- `Y |0⟩ = i |1⟩`: the entry of `toMatrix Y` in row `|1⟩`, column `|0⟩`. -/
theorem pauliGroup_toMatrix_y_one_zero : toMatrix pY (fun _ => 1) (fun _ => 0) = Complex.I := by
  simp only [toMatrix, pauli, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hcond : (fun _ => 1) = (fun _ => 0) + (1 : Fin 1 → ZMod 2) := by decide
  have hdot : (1 : Fin 1 → ZMod 2) ⬝ᵥ (fun _ => 0) = 0 := by decide
  have hval : ZMod.val (1 : ZMod 4) = 1 := by decide
  rw [hval, ite_eq_left hcond, hdot, CSS.sign_zero, pow_one, mul_one]

/-- `Y |1⟩ = -i |0⟩`: the entry of `toMatrix Y` in row `|0⟩`, column `|1⟩`. -/
theorem pauliGroup_toMatrix_y_zero_one : toMatrix pY (fun _ => 0) (fun _ => 1) = -Complex.I := by
  simp only [toMatrix, pauli, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hcond : (fun _ => 0) = (fun _ => 1) + (1 : Fin 1 → ZMod 2) := by decide
  have hdot : (1 : Fin 1 → ZMod 2) ⬝ᵥ (fun _ => 1) = 1 := by decide
  have hval : ZMod.val (1 : ZMod 4) = 1 := by decide
  rw [hval, ite_eq_left hcond, hdot, CSS.sign_one, pow_one]
  ring

/-- `⟨2, 0, 0⟩` is `-I`. -/
theorem pauliGroup_toMatrix_neg_one : toMatrix (⟨2, 0, 0⟩ : PauliGroup 1) = -1 := by
  simp only [toMatrix, pauli]
  have hval : ZMod.val (2 : ZMod 4) = 2 := by decide
  rw [hval, Complex.I_sq]
  have hpauli : (Matrix.of fun u v =>
      if u = v + (0 : Fin 1 → ZMod 2)
      then sign ((0 : Fin 1 → ZMod 2) ⬝ᵥ v) else (0 : ℂ)) =
      (1 : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ) := by
    ext u v
    simp only [Matrix.of_apply, Matrix.one_apply, add_zero,
      zero_dotProduct, CSS.sign_zero]
  rw [hpauli]
  simp

/-- `-I ≠ I`: the phase is part of the element. -/
theorem pauliGroup_toMatrix_ne : toMatrix (⟨2, 0, 0⟩ : PauliGroup 1) ≠ toMatrix 1 := by
  have hne : (⟨2, 0, 0⟩ : PauliGroup 1) ≠ 1 := by decide
  exact toMatrix_injective.ne hne

/-- `X` and `Z` on one qubit have symplectic form `1`. -/
theorem pauliGroup_symplectic_x_z : symplecticForm 1 pX.vec pZ.vec = 1 := by
  simp only [symplecticForm, vec, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, dotProductBilin_apply_apply]
  decide

/-- `Z` and `X` on one qubit have symplectic form `1` too. -/
theorem pauliGroup_symplectic_z_x : symplecticForm 1 pZ.vec pX.vec = 1 := by
  rw [symplecticForm_apply]
  decide

/-- `X` on qubit `0` and `Z` on qubit `1` have symplectic form `0`. -/
theorem pauliGroup_symplectic_x0_z1 :
    symplecticForm 2 (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2).vec
      (⟨0, 0, Pi.single 1 1⟩ : PauliGroup 2).vec = 0 := by
  rw [symplecticForm_apply]
  decide

/-- `X Z = -Z X` as matrices, through `toMatrix_mul_toMatrix`. -/
theorem pauliGroup_anticommute_x_z :
    toMatrix pX * toMatrix pZ = -(toMatrix pZ * toMatrix pX) := by
  rw [toMatrix_mul_toMatrix, pauliGroup_symplectic_x_z, CSS.sign_one,
    neg_one_smul]

/-- `X ⊗ X` and `Z ⊗ Z` commute. -/
theorem pauliGroup_commute_xx_zz :
    Commute (⟨0, 1, 0⟩ : PauliGroup 2) (⟨0, 0, 1⟩ : PauliGroup 2) := by
  rw [commute_iff, symplecticForm_apply]
  decide

/-- `X ⊗ I` and `Z ⊗ I` do not commute. -/
theorem pauliGroup_not_commute_x0_z0 :
    ¬ Commute (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2) (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2) := by
  rw [commute_iff, symplecticForm_apply]
  decide

/-- `Y` is Hermitian. -/
theorem pauliGroup_isHermitian_y : (toMatrix pY).IsHermitian := by
  rw [isHermitian_toMatrix_iff]
  decide

/-- `i I` is not Hermitian. -/
theorem pauliGroup_not_isHermitian_i : ¬ (toMatrix (⟨1, 0, 0⟩ : PauliGroup 1)).IsHermitian := by
  rw [isHermitian_toMatrix_iff]
  decide

/-- `i Z` squares to `-1`. -/
theorem pauliGroup_sq_iz :
    toMatrix (⟨1, 0, 1⟩ : PauliGroup 1) * toMatrix ⟨1, 0, 1⟩ = -1 := by
  have hmul : (⟨1, 0, 1⟩ : PauliGroup 1) * ⟨1, 0, 1⟩ = ⟨2, 0, 0⟩ := by decide
  rw [← toMatrix_mul, hmul]
  exact pauliGroup_toMatrix_neg_one

/-- `Y` squares to `1` or `-1`, through `toMatrix_mul_self`. -/
theorem pauliGroup_mul_self_y :
    toMatrix pY * toMatrix pY = 1 ∨ toMatrix pY * toMatrix pY = -1 := by
  exact toMatrix_mul_self pY

/-- `X` commutes with itself, through `commute_toMatrix_iff`. -/
theorem pauliGroup_commute_toMatrix_x : Commute (toMatrix pX) (toMatrix pX) := by
  rw [commute_toMatrix_iff, symplecticForm_apply]
  decide

/-- `(i I)ᴴ = -i I`, through `conjTranspose_toMatrix`. -/
theorem pauliGroup_conjTranspose_i :
    (toMatrix (⟨1, 0, 0⟩ : PauliGroup 1))ᴴ = toMatrix ⟨3, 0, 0⟩ := by
  rw [conjTranspose_toMatrix, pauliGroup_inv_i]

/-- `toMatrix Y` is unitary. -/
theorem pauliGroup_unitary_y : toMatrix pY ∈ Matrix.unitaryGroup (Fin 1 → ZMod 2) ℂ := by
  exact toMatrix_mem_unitaryGroup pY

/-- Binary vectors add: `(X Z).vec = X.vec + Z.vec = (1, 1)`. -/
theorem pauliGroup_vec_mul_x_z : (pX * pZ).vec = (1, 1) := by
  rw [vec_mul]
  decide

/-- `toMatrix (X Z) = toMatrix X * toMatrix Z`, through `toMatrix_mul`. -/
theorem pauliGroup_toMatrix_mul_x_z : toMatrix (pX * pZ) = toMatrix pX * toMatrix pZ := by
  exact toMatrix_mul pX pZ

/-- The symplectic form of `Z` and `X`, computed from its definition. -/
theorem pauliGroup_symplecticForm_z_x_def : symplecticForm 1 pZ.vec pX.vec = 1 := by
  simp only [symplecticForm, vec, LinearMap.add_apply,
    LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, dotProductBilin_apply_apply]
  decide

/-- The symplectic form on `F₂¹ × F₂¹` is not the zero form. -/
theorem pauliGroup_symplecticForm_ne_zero : symplecticForm 1 ≠ 0 := by
  intro h
  have h1 : symplecticForm 1 pZ.vec pX.vec = 1 := pauliGroup_symplectic_z_x
  rw [h] at h1
  simp only [LinearMap.zero_apply] at h1
  exact absurd h1 (by decide)

/-- **The tableau of `|00⟩` is `Z_0, Z_1`.** -/
theorem stabilizerTableau_zero_rows (j : Fin 2) :
    (StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row j = ⟨0, 0, Pi.single j 1⟩ := by
  exact StabilizerTableau.ofBitString_zero_row j

/-- **The state of `Z_0, Z_1` is `|00⟩`.** -/
theorem stabilizerTableau_ket_zero :
    (StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).stateSpace =
      ℂ ∙ (Pi.single 0 1 : (Fin 2 → ZMod 2) → ℂ) := by
  exact StabilizerTableau.stateSpace_ofBitString 0

/-- **The state of `-Z` is `|1⟩`.** -/
theorem stabilizerTableau_ket_one :
    (StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).stateSpace =
      ℂ ∙ (Pi.single 1 1 : (Fin 1 → ZMod 2) → ℂ) := by
  exact StabilizerTableau.stateSpace_ofBitString 1

private theorem stabDef_sign_zero : CSS.sign (0 : ZMod 2) = 1 := by
  simp only [CSS.sign, ZMod.val_zero, pow_zero]

private theorem stabDef_sign_one : CSS.sign (1 : ZMod 2) = -1 := by
  have h1 : (1 : ZMod 2).val = 1 := by decide
  simp only [CSS.sign, h1, pow_one]

private theorem stabDef_val_one_mod4 : (1 : ZMod 4).val = 1 := by decide

private theorem stabDef_dot_one_zero :
    dotProduct (1 : Fin 1 → ZMod 2) 0 = 0 := by decide

private theorem stabDef_dot_one_one :
    dotProduct (1 : Fin 1 → ZMod 2) 1 = 1 := by decide

private theorem stabDef_ne_01 : (0 : Fin 1 → ZMod 2) ≠ 1 := by decide

private theorem stabDef_ne_10 : (1 : Fin 1 → ZMod 2) ≠ 0 := by decide

private theorem stabDef_add_one_one : (1 : Fin 1 → ZMod 2) + 1 = 0 := by decide

private theorem stabDef_cases : ∀ u : Fin 1 → ZMod 2, u = 0 ∨ u = 1 := by decide

/-- `|0⟩` is not fixed by the row `i Z`, read from the definition of `stateSpace` as the code space
of `StabilizerCode`. -/
theorem stabilizerTableau_iz_not_mem_def :
    (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) ∉
      (StabilizerTableau.mk fun _ => (⟨1, 0, 1⟩ : PauliGroup 1)).stateSpace := by
  simp only [StabilizerTableau.stateSpace, StabilizerCode.codeSpace,
    StabilizerCode.generator, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero]
  intro h
  have h0 := h 0
  have hcongr := congrFun h0 0
  simp only [Matrix.smul_mulVec, Pi.smul_apply, CSS.pauli_mulVec_apply,
    add_zero, stabDef_dot_one_zero, stabDef_sign_zero, Pi.single_eq_same,
    stabDef_val_one_mod4, pow_one, smul_eq_mul, mul_one] at hcongr
  have hre := congrArg Complex.re hcongr
  simp only [Complex.I_re, Complex.one_re] at hre
  exact zero_ne_one hre

/-- `|1⟩` lies in the joint `+1` eigenspace of `ofBitString 1`, whose row is `-Z`. -/
theorem stabilizerTableau_ket_one_mem :
    (Pi.single 1 1 : (Fin 1 → ZMod 2) → ℂ) ∈
      (StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).stateSpace := by
  rw [StabilizerTableau.mem_stateSpace_iff]
  intro j
  have hphase : ∀ k : Fin 1,
      ((StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).row k).phase =
        2 := by decide
  have hx : ∀ k : Fin 1,
      ((StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).row k).x = 0 := by
    decide
  have hz : ∀ k : Fin 1,
      ((StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).row k).z = 1 := by
    decide
  have hrow : (StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).row j =
      (⟨2, 0, 1⟩ : PauliGroup 1) := by
    apply PauliGroup.ext
    · exact hphase j
    · exact hx j
    · exact hz j
  rw [hrow]
  simp only [toMatrix]
  have hval : ZMod.val (2 : ZMod 4) = 2 := by decide
  rw [hval, Complex.I_sq]
  rw [Matrix.smul_mulVec]
  ext u
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [pauli_mulVec_apply]
  simp only [add_zero]
  by_cases hu : u = 1
  · rw [hu]
    have hdot : (1 : Fin 1 → ZMod 2) ⬝ᵥ (1 : Fin 1 → ZMod 2) = 1 := by decide
    rw [hdot, CSS.sign_one, Pi.single_eq_same]
    simp
  · rw [Pi.single_eq_of_ne hu]
    simp only [mul_zero]

/-- `|0⟩` is not in the joint `+1` eigenspace of `ofBitString 1`. -/
theorem stabilizerTableau_ket_zero_not_mem :
    (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) ∉
      (StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).stateSpace := by
  rw [StabilizerTableau.mem_stateSpace_iff]
  intro h
  have hphase : ∀ k : Fin 1,
      ((StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).row k).phase =
        2 := by decide
  have hx : ∀ k : Fin 1,
      ((StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).row k).x = 0 := by
    decide
  have hz : ∀ k : Fin 1,
      ((StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).row k).z = 1 := by
    decide
  have hrow0 : (StabilizerTableau.ofBitString (1 : Fin 1 → ZMod 2)).row 0 =
      (⟨2, 0, 1⟩ : PauliGroup 1) := by
    apply PauliGroup.ext
    · exact hphase 0
    · exact hx 0
    · exact hz 0
  have h0 := h 0
  rw [hrow0] at h0
  have hcongr := congrFun h0 (0 : Fin 1 → ZMod 2)
  simp only [toMatrix] at hcongr
  have hval : ZMod.val (2 : ZMod 4) = 2 := by decide
  rw [hval, Complex.I_sq] at hcongr
  rw [Matrix.smul_mulVec] at hcongr
  simp only [Pi.smul_apply, smul_eq_mul] at hcongr
  rw [pauli_mulVec_apply] at hcongr
  simp only [add_zero] at hcongr
  have hdot : (1 : Fin 1 → ZMod 2) ⬝ᵥ (0 : Fin 1 → ZMod 2) = 0 := by decide
  rw [hdot, CSS.sign_zero] at hcongr
  rw [Pi.single_eq_same] at hcongr
  simp only [mul_one] at hcongr
  exact absurd hcongr (by norm_num)

/-- The row `Y = i X Z` fixes `|0⟩ + i |1⟩`, read from the definition of `stateSpace` as
the code space of `StabilizerCode`: this pins the reading `i ^ k` of the row phase against
`(-i) ^ k`. -/
theorem stabilizerTableau_y_mem_def :
    (Pi.single 0 1 + Pi.single 1 Complex.I : (Fin 1 → ZMod 2) → ℂ) ∈
      (StabilizerTableau.mk fun _ => (⟨1, 1, 1⟩ : PauliGroup 1)).stateSpace := by
  simp only [StabilizerTableau.stateSpace, StabilizerCode.codeSpace,
    StabilizerCode.generator, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero]
  intro j
  funext u
  rcases stabDef_cases u with rfl | rfl
  · simp only [Matrix.smul_mulVec, Pi.smul_apply, CSS.pauli_mulVec_apply,
      zero_add, stabDef_dot_one_one, stabDef_sign_one, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne stabDef_ne_10,
      Pi.single_eq_of_ne stabDef_ne_01, add_zero, stabDef_val_one_mod4, pow_one,
      smul_eq_mul]
    linear_combination -Complex.I_mul_I
  · simp only [Matrix.smul_mulVec, Pi.smul_apply, CSS.pauli_mulVec_apply,
      stabDef_add_one_one, stabDef_dot_one_zero, stabDef_sign_zero, Pi.add_apply,
      Pi.single_eq_same, Pi.single_eq_of_ne stabDef_ne_10,
      Pi.single_eq_of_ne stabDef_ne_01, zero_add, add_zero, stabDef_val_one_mod4,
      pow_one, smul_eq_mul, mul_one]

/-- The tableau `[X]` on one qubit. -/
def tabPlus : StabilizerTableau 1 :=
  ⟨fun _ => pX⟩

/-- The unnormalized `|+⟩`, `|0⟩ + |1⟩`, lies in the joint `+1` eigenspace of `X`. -/
theorem stabilizerTableau_plus_mem : (fun _ => 1 : (Fin 1 → ZMod 2) → ℂ) ∈ tabPlus.stateSpace := by
  rw [StabilizerTableau.mem_stateSpace_iff]
  intro j
  have hrow : tabPlus.row j = (⟨0, 1, 0⟩ : PauliGroup 1) := rfl
  rw [hrow]
  simp only [toMatrix]
  have hval : ZMod.val (0 : ZMod 4) = 0 := by decide
  rw [hval, pow_zero, one_smul]
  ext u
  rw [pauli_mulVec_apply]
  simp only [zero_dotProduct, CSS.sign_zero, mul_one]

/-- `|0⟩` is not in the joint `+1` eigenspace of `X`. -/
theorem stabilizerTableau_plus_not_mem :
    (Pi.single 0 1 : (Fin 1 → ZMod 2) → ℂ) ∉ tabPlus.stateSpace := by
  rw [StabilizerTableau.mem_stateSpace_iff]
  intro h
  have hrow0 : tabPlus.row 0 = (⟨0, 1, 0⟩ : PauliGroup 1) := rfl
  have h0 := h 0
  rw [hrow0] at h0
  have hcongr := congrFun h0 (0 : Fin 1 → ZMod 2)
  simp only [toMatrix] at hcongr
  have hval : ZMod.val (0 : ZMod 4) = 0 := by decide
  rw [hval, pow_zero, one_smul] at hcongr
  rw [pauli_mulVec_apply] at hcongr
  simp only [zero_dotProduct, CSS.sign_zero] at hcongr
  have hadd : (0 : Fin 1 → ZMod 2) + (1 : Fin 1 → ZMod 2) = 1 := zero_add _
  rw [hadd] at hcongr
  have hne : (1 : Fin 1 → ZMod 2) ≠ 0 := by decide
  rw [Pi.single_eq_of_ne hne, Pi.single_eq_same] at hcongr
  simp only [mul_zero] at hcongr
  exact zero_ne_one hcongr

/-- The tableau `[X ⊗ X, Z ⊗ Z]` of the Bell state. -/
def tabBell : StabilizerTableau 2 :=
  ⟨![⟨0, 1, 0⟩, ⟨0, 0, 1⟩]⟩

/-- `u + 1 = 0` exactly when `u = 1`, for two-bit strings. -/
theorem bits_add_one_eq_zero_iff (u : Fin 2 → ZMod 2) : u + 1 = 0 ↔ u = 1 := by
  constructor
  · intro h
    have h1 : (1 : Fin 2 → ZMod 2) + 1 = 0 := CSS.add_self_eq_zero 1
    calc u = u + 0 := (add_zero u).symm
      _ = u + (1 + 1) := by rw [h1]
      _ = (u + 1) + 1 := by rw [add_assoc]
      _ = 0 + 1 := by rw [h]
      _ = 1 := zero_add 1
  · intro h
    rw [h]
    exact CSS.add_self_eq_zero 1

/-- **The Bell state.** The rows of `tabBell` meet the three hypotheses of `finrank_stateSpace`, so
its state space is a line, and `|00⟩ + |11⟩` lies in it. -/
theorem stabilizerTableau_bell :
    Module.finrank ℂ tabBell.stateSpace = 1 ∧
      (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ) ∈ tabBell.stateSpace := by
  have hsq : ∀ j, tabBell.row j * tabBell.row j = 1 := by
    intro j
    fin_cases j
    · change (⟨0, 1, 0⟩ : PauliGroup 2) * ⟨0, 1, 0⟩ = 1
      apply PauliGroup.ext
      · decide
      · decide
      · decide
    · change (⟨0, 0, 1⟩ : PauliGroup 2) * ⟨0, 0, 1⟩ = 1
      apply PauliGroup.ext
      · decide
      · decide
      · decide
  have hcomm : ∀ j k, PauliGroup.symplecticForm 2 (tabBell.row j).vec
      (tabBell.row k).vec = 0 := by
    intro j k
    fin_cases j <;> fin_cases k
    · rw [symplecticForm_apply]
      decide
    · rw [symplecticForm_apply]
      decide
    · rw [symplecticForm_apply]
      decide
    · rw [symplecticForm_apply]
      decide
  have hind : LinearIndependent (ZMod 2) fun j => (tabBell.row j).vec := by
    rw [linearIndependent_fin2]
    constructor
    · have h1 : (tabBell.row 1).vec = (0, (1 : Fin 2 → ZMod 2)) := rfl
      rw [h1]
      decide
    · have h0 : (tabBell.row 0).vec = ((1 : Fin 2 → ZMod 2), 0) := rfl
      have h1 : (tabBell.row 1).vec = (0, (1 : Fin 2 → ZMod 2)) := rfl
      rw [h0, h1]
      decide
  have hfin : Module.finrank ℂ tabBell.stateSpace = 1 :=
    StabilizerTableau.finrank_stateSpace _ hsq hcomm hind
  have hmem : (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ) ∈
      tabBell.stateSpace := by
    rw [StabilizerTableau.mem_stateSpace_iff]
    intro j
    fin_cases j
    · change toMatrix (⟨0, 1, 0⟩ : PauliGroup 2) *ᵥ
        (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ) =
        (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ)
      simp only [toMatrix]
      have hval : ZMod.val (0 : ZMod 4) = 0 := by decide
      rw [hval, pow_zero, one_smul]
      ext u
      rw [pauli_mulVec_apply, zero_dotProduct, CSS.sign_zero, mul_comm,
        mul_one]
      have h01 : ∀ v : Fin 2 → ZMod 2, v + 1 = 1 ↔ v = 0 := by
        intro v
        constructor
        · intro h
          have h1 : (1 : Fin 2 → ZMod 2) + 1 = 0 := CSS.add_self_eq_zero 1
          calc v = v + 0 := (add_zero v).symm
            _ = v + (1 + 1) := by rw [h1]
            _ = (v + 1) + 1 := by rw [add_assoc]
            _ = 1 + 1 := by rw [h]
            _ = 0 := h1
        · intro h
          rw [h, zero_add]
      have h00 : (0 : Fin 2 → ZMod 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2 → ZMod 2) ≠ 0 := by decide
      by_cases hu0 : u = 0
      · have hu1 : u + 1 = 1 := (h01 u).mpr hu0
        rw [hu1, hu0]
        rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same,
          Pi.single_eq_of_ne h00, Pi.single_eq_of_ne h10, add_zero, zero_add]
      · by_cases hu1 : u = 1
        · have hu0' : u + 1 = 0 := (bits_add_one_eq_zero_iff u).mpr hu1
          rw [hu0', hu1]
          rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same,
            Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h00, add_zero, zero_add]
        · have hu0' : u + 1 ≠ 0 :=
            fun h => hu1 ((bits_add_one_eq_zero_iff u).mp h)
          have hu1' : u + 1 ≠ 1 := fun h => hu0 ((h01 u).mp h)
          have hv : (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ) u
              = 0 := by
            rw [Pi.add_apply, Pi.single_eq_of_ne hu0, Pi.single_eq_of_ne hu1,
              add_zero]
          have hv1 : (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ)
              (u + 1) = 0 := by
            rw [Pi.add_apply, Pi.single_eq_of_ne hu0', Pi.single_eq_of_ne hu1',
              add_zero]
          rw [hv1, hv]
    · change toMatrix (⟨0, 0, 1⟩ : PauliGroup 2) *ᵥ
        (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ) =
        (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ)
      simp only [toMatrix]
      have hval : ZMod.val (0 : ZMod 4) = 0 := by decide
      rw [hval, pow_zero, one_smul]
      ext u
      rw [pauli_mulVec_apply]
      simp only [add_zero]
      have hdot1 : (1 : Fin 2 → ZMod 2) ⬝ᵥ (1 : Fin 2 → ZMod 2) = 0 := by
        decide
      by_cases hu0 : u = 0
      · rw [hu0, dotProduct_zero, CSS.sign_zero, mul_comm, mul_one]
      · by_cases hu1 : u = 1
        · rw [hu1, hdot1, CSS.sign_zero, mul_comm, mul_one]
        · have hv : (Pi.single 0 1 + Pi.single 1 1 : (Fin 2 → ZMod 2) → ℂ) u
              = 0 := by
            rw [Pi.add_apply, Pi.single_eq_of_ne hu0, Pi.single_eq_of_ne hu1,
              add_zero]
          rw [hv, mul_zero]
  exact ⟨hfin, hmem⟩

/-- **`hsq` is needed.** The row `i Z` commutes with itself and has an independent binary vector,
but squares to `-1`; its joint `+1` eigenspace is `0`. -/
theorem stabilizerTableau_hsq_needed :
    (StabilizerTableau.mk fun _ => (⟨1, 0, 1⟩ : PauliGroup 1)).stateSpace = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [StabilizerTableau.mem_stateSpace_iff] at hv
  have h0 := hv 0
  have hsq : toMatrix (⟨1, 0, 1⟩ : PauliGroup 1) *
      toMatrix (⟨1, 0, 1⟩ : PauliGroup 1) = -1 := pauliGroup_sq_iz
  have h1 : toMatrix (⟨1, 0, 1⟩ : PauliGroup 1) *ᵥ
      (toMatrix (⟨1, 0, 1⟩ : PauliGroup 1) *ᵥ v) = v := by
    rw [h0, h0]
  have h2 : toMatrix (⟨1, 0, 1⟩ : PauliGroup 1) *ᵥ
      (toMatrix (⟨1, 0, 1⟩ : PauliGroup 1) *ᵥ v) = -v := by
    rw [Matrix.mulVec_mulVec, hsq, Matrix.neg_mulVec, Matrix.one_mulVec]
  have h3 : v = -v := h1.symm.trans h2
  ext u
  have hu := congrFun h3 u
  simp only [Pi.neg_apply] at hu
  have hsum : v u + v u = 0 := by
    nth_rewrite 1 [hu]
    exact neg_add_cancel _
  have h2mul : (2 : ℂ) * v u = 0 := by rw [two_mul]; exact hsum
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp h2mul).resolve_left h2ne

/-- **`hcomm` is needed.** The rows `X ⊗ I` and `Z ⊗ I` square to `1` and are independent, but
anticommute; their joint `+1` eigenspace is `0`. -/
theorem stabilizerTableau_hcomm_needed :
    (StabilizerTableau.mk
      ![(⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2), ⟨0, 0, Pi.single 0 1⟩]).stateSpace = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [StabilizerTableau.mem_stateSpace_iff] at hv
  have hv0 : toMatrix (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2) *ᵥ v = v := hv 0
  have hv1 : toMatrix (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2) *ᵥ v = v := hv 1
  have hsym : symplecticForm 2
      (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2).vec
      (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2).vec = 1 := by
    rw [symplecticForm_apply]
    decide
  have hanticomm : toMatrix (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2) *
      toMatrix (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2) =
      -(toMatrix (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2) *
        toMatrix (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2)) := by
    rw [toMatrix_mul_toMatrix, hsym, CSS.sign_one, neg_one_smul]
  have hpq : (toMatrix (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2) *
      toMatrix (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2)) *ᵥ v = v := by
    rw [← Matrix.mulVec_mulVec, hv1, hv0]
  have hqp : (toMatrix (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2) *
      toMatrix (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2)) *ᵥ v = v := by
    rw [← Matrix.mulVec_mulVec, hv0, hv1]
  have hneg : (toMatrix (⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2) *
      toMatrix (⟨0, 0, Pi.single 0 1⟩ : PauliGroup 2)) *ᵥ v = -v := by
    rw [hanticomm, Matrix.neg_mulVec, hqp]
  have h3 : v = -v := hpq.symm.trans hneg
  ext u
  have hu := congrFun h3 u
  simp only [Pi.neg_apply] at hu
  have hsum : v u + v u = 0 := by
    nth_rewrite 1 [hu]
    exact neg_add_cancel _
  have h2mul : (2 : ℂ) * v u = 0 := by rw [two_mul]; exact hsum
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp h2mul).resolve_left h2ne

/-- **`hind` is needed.** The identity row squares to `1` and commutes, but its binary vector is
`0`; its joint `+1` eigenspace is everything, of dimension `2`. -/
theorem stabilizerTableau_hind_needed :
    Module.finrank ℂ (StabilizerTableau.mk fun _ => (1 : PauliGroup 1)).stateSpace = 2 := by
  have htop : (StabilizerTableau.mk fun _ => (1 : PauliGroup 1)).stateSpace
      = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [StabilizerTableau.mem_stateSpace_iff]
    intro j
    have hrow : (StabilizerTableau.mk fun _ => (1 : PauliGroup 1)).row j =
        1 := rfl
    rw [hrow, toMatrix_one, Matrix.one_mulVec]
  rw [htop, LinearEquiv.finrank_eq Submodule.topEquiv, Module.finrank_pi]
  decide

/-- The `iZ` row of `stabilizerTableau_hsq_needed` meets `hcomm` and `hind`. -/
theorem stabilizerTableau_iz_hcomm_hind :
    (∀ j k, symplecticForm 1
        ((StabilizerTableau.mk fun _ => (⟨1, 0, 1⟩ : PauliGroup 1)).row j).vec
        ((StabilizerTableau.mk fun _ => (⟨1, 0, 1⟩ : PauliGroup 1)).row k).vec = 0) ∧
      LinearIndependent (ZMod 2)
        fun j => ((StabilizerTableau.mk fun _ => (⟨1, 0, 1⟩ : PauliGroup 1)).row j).vec := by
  constructor
  · intro j k
    change symplecticForm 1 (⟨1, 0, 1⟩ : PauliGroup 1).vec
      (⟨1, 0, 1⟩ : PauliGroup 1).vec = 0
    rw [symplecticForm_apply]
    decide
  · rw [Fintype.linearIndependent_iff]
    decide

/-- The rows of `stabilizerTableau_hcomm_needed` meet `hsq` and `hind`. -/
theorem stabilizerTableau_xz_hsq_hind :
    (∀ j, (StabilizerTableau.mk
          ![(⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2), ⟨0, 0, Pi.single 0 1⟩]).row j *
        (StabilizerTableau.mk
          ![(⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2), ⟨0, 0, Pi.single 0 1⟩]).row j = 1) ∧
      LinearIndependent (ZMod 2) fun j => ((StabilizerTableau.mk
          ![(⟨0, Pi.single 0 1, 0⟩ : PauliGroup 2), ⟨0, 0, Pi.single 0 1⟩]).row j).vec := by
  constructor
  · rw [Fin.forall_fin_two]
    constructor
    · simp only [Matrix.cons_val_zero]
      refine PauliGroup.ext ?_ ?_ ?_
      · decide
      · funext i
        fin_cases i <;> decide
      · funext i
        fin_cases i <;> decide
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine PauliGroup.ext ?_ ?_ ?_
      · decide
      · funext i
        fin_cases i <;> decide
      · funext i
        fin_cases i <;> decide
  · rw [Fintype.linearIndependent_iff]
    decide

/-- The identity row of `stabilizerTableau_hind_needed` meets `hsq` and `hcomm`. -/
theorem stabilizerTableau_one_hsq_hcomm :
    (∀ j, (StabilizerTableau.mk fun _ => (1 : PauliGroup 1)).row j *
        (StabilizerTableau.mk fun _ => (1 : PauliGroup 1)).row j = 1) ∧
      (∀ j k, symplecticForm 1
        ((StabilizerTableau.mk fun _ => (1 : PauliGroup 1)).row j).vec
        ((StabilizerTableau.mk fun _ => (1 : PauliGroup 1)).row k).vec = 0) := by
  constructor
  · decide
  · intro j k
    change symplecticForm 1 (1 : PauliGroup 1).vec (1 : PauliGroup 1).vec = 0
    rw [symplecticForm_apply]
    decide

/-- **Nonvacuity.** `ofBitString 0` on two qubits meets the three hypotheses of
`finrank_stateSpace`. -/
theorem stabilizerTableau_ket_zero_hyps :
    (∀ j, (StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row j *
        (StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row j = 1) ∧
      (∀ j k, symplecticForm 2 ((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row j).vec
        ((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row k).vec = 0) ∧
      LinearIndependent (ZMod 2)
        fun j => ((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row j).vec := by
  refine ⟨?_, ?_, ?_⟩
  · have hphase : ∀ j : Fin 2,
        ((⟨0, 0, Pi.single j 1⟩ : PauliGroup 2) *
          ⟨0, 0, Pi.single j 1⟩).phase = 0 := by decide
    have hx : ∀ j : Fin 2,
        ((⟨0, 0, Pi.single j 1⟩ : PauliGroup 2) *
          ⟨0, 0, Pi.single j 1⟩).x = 0 := by decide
    have hz : ∀ j : Fin 2,
        ((⟨0, 0, Pi.single j 1⟩ : PauliGroup 2) *
          ⟨0, 0, Pi.single j 1⟩).z = 0 := by decide
    intro j
    rw [StabilizerTableau.ofBitString_zero_row]
    apply PauliGroup.ext
    · exact hphase j
    · exact hx j
    · exact hz j
  · intro j k
    rw [StabilizerTableau.ofBitString_zero_row,
      StabilizerTableau.ofBitString_zero_row, symplecticForm_apply]
    simp only [vec, zero_dotProduct, add_zero]
  · rw [linearIndependent_fin2]
    constructor
    · have h1 : ((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row 1).vec
          = (0, Pi.single 1 (1 : ZMod 2)) := by
        rw [StabilizerTableau.ofBitString_zero_row]
        rfl
      rw [h1]
      decide
    · have h0 : ((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row 0).vec
          = (0, Pi.single 0 (1 : ZMod 2)) := by
        rw [StabilizerTableau.ofBitString_zero_row]
        rfl
      have h1 : ((StabilizerTableau.ofBitString (0 : Fin 2 → ZMod 2)).row 1).vec
          = (0, Pi.single 1 (1 : ZMod 2)) := by
        rw [StabilizerTableau.ofBitString_zero_row]
        rfl
      rw [h0, h1]
      decide

#print axioms card_eq_four_pow
#print axioms toMatrix_one
#print axioms toMatrix_mul
#print axioms toMatrix_injective
#print axioms conjTranspose_toMatrix
#print axioms toMatrix_mem_unitaryGroup
#print axioms toMatrix_mul_self
#print axioms isHermitian_toMatrix_iff
#print axioms vec_mul
#print axioms symplecticForm_apply
#print axioms isAlt_symplecticForm
#print axioms nondegenerate_symplecticForm
#print axioms toMatrix_mul_toMatrix
#print axioms commute_toMatrix_iff
#print axioms commute_iff
#print axioms StabilizerTableau.mem_stateSpace_iff
#print axioms StabilizerTableau.finrank_stateSpace
#print axioms StabilizerTableau.stateSpace_ofBitString
#print axioms StabilizerTableau.ofBitString_zero_row

end CslibTest.CodingTheory.PauliGroupTests
