/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.CircuitMatrix
public import CSLibExt.Computability.Complexity.QuantumGates.PathSum
public import CSLibExt.Computability.Complexity.QuantumGates.QFTCircuit
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.NumberTheory.Real.Irrational

/-!
# Gaussian-rational gates and the quantum Fourier transform

An Atlas gate has Gaussian-rational entries, so every entry of the matrix of a list of Atlas
gates lies in the field `ℚ(i)` (`circuitMatrix_apply_mem_adjoin_I`). A gate list on `n + a`
qubits implements an `n`-qubit matrix `U` up to the global phase `z` with `a` clean ancillas
(`ImplementsWithAncillas`) when every gate is well-formed, `‖z‖ = 1`, and it maps
`φ ⊗ |0^a⟩` to `z (U φ) ⊗ |0^a⟩` for every `φ`, the ancillas on the high-order qubits as in
`bqpInitState`. Its data-register block with clean ancillas (`circuitAncillaBlock`) is then
`z • U`, so the ratio of any two entries of `U`, read as `0` for a zero denominator, lies in
`ℚ(i)` (`div_mem_adjoin_I_of_atlasImplementable`). The phase `e^{2πi/2^k}` lies in `ℚ(i)`
exactly when `k ≤ 2` (`exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff`). Hence:

* for distinct qubits `c, t < n`, the controlled `R_k = diag(1, e^{2πi/2^k})` is
  implementable exactly, up to a global phase with clean ancillas, if and only if `k ≤ 2`
  (`atlasImplementable_controlledR_iff`); for `k = 1, 2` one exact gate has that matrix
  (`gateMatrix_controlledGate_zGate`, `gateMatrix_controlledGate_sGate`), and for qubits
  `c, t < n` and `k ≥ 3` no gate list implements it (`not_atlasImplementable_controlledR`);
* the `2^n`-point quantum Fourier transform is not implementable for `n ≥ 3`
  (`not_atlasImplementable_qftMatrix`);
* the Hadamard gate is exact up to the global phase `e^{iπ/4}`: the exact gate `omegaH`,
  `((1 + i)/2) [[1, 1], [1, -1]]`, with a spectator qubit is `e^{iπ/4}` times the Hadamard
  gate on its qubit (`gateMatrix_embeddedGate_omegaH`), also with one clean ancilla as the
  spectator (`implementsWithAncillas_embeddedGate_omegaH`).

In block form the negative statements hold for every gate list, well-formed or not, and every
nonzero scalar (`circuitAncillaBlock_ne_smul_controlledR`,
`circuitAncillaBlock_ne_smul_qftMatrix`), so no Atlas circuit is an exact block encoding of
these matrices with any nonzero normalization.

## Sources

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 4.5 (the gates
  `R_s = diag(1, e^{2πi/2^s})`, with `R_1 = Z` and `R_2 = diag(1, i)`).
* M. Amy, A. N. Glaudell, N. J. Ross, *Number-theoretic characterizations of some restricted
  Clifford+T circuits*, Quantum 4 (2020), 252, arXiv:1908.06076v3, Section 2 (a circuit over
  gates with entries in a ring has entries in that ring), Section 4 (exact representation with
  clean ancillas) and Section 1, Theorem, item (iv) (the gates `ωH` and `S`, `ω = e^{iπ/4}`).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

open scoped Matrix BigOperators
open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open MathlibExt.Quantum.BlockEncoding

/-! ## Implementations with clean ancillas -/

/-- **Exact implementation with clean ancillas, up to a global phase.** The gate list `gs` on
`n + a` qubits implements the `n`-qubit matrix `U` up to the global phase `z` with `a` clean
ancillas when every gate is well-formed, `‖z‖ = 1`, and for every vector `φ` on the `n`
low-order (data) qubits, applying `gs` to `φ ⊗ |0^a⟩` gives `z (U φ) ⊗ |0^a⟩`: the ancillas,
the `a` high-order qubits, start and end in `|0⟩`. -/
def ImplementsWithAncillas (n a : ℕ) (gs : List QGate) (z : ℂ)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  (∀ g ∈ gs, QGateWellFormed (n + a) g) ∧ ‖z‖ = 1 ∧
    ∀ φ : Fin (2 ^ n) → ℂ,
      applyCircuit (n + a) gs (tensorProd φ (zeroState a)) =
        tensorProd (z • (U *ᵥ φ)) (zeroState a)

/-- **Atlas-implementable matrix.** An `n`-qubit matrix is Atlas-implementable when some list of
well-formed Atlas gates implements it exactly up to a global phase with some number of clean
ancillas (`ImplementsWithAncillas`). -/
def AtlasImplementable (n : ℕ) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∃ a : ℕ, ∃ gs : List QGate, ∃ z : ℂ, ImplementsWithAncillas n a gs z U

/-- **Data-register block with clean ancillas.** The block `(⟨0^a| ⊗ I) C (|0^a⟩ ⊗ I)` (the
ancilla factor first, as in `ancillaBlock`) of the matrix `C` of the gate list `gs` on
`n + a` qubits, the ancillas on the `a` high-order qubits (`qubitAncillaEquiv`): its `(y, x)`
entry is the entry of `C` between the basis states `x` and `y` of the data register with every
ancilla `0`. -/
noncomputable def circuitAncillaBlock (n a : ℕ) (gs : List QGate) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ancillaBlock (0 : Fin (2 ^ a))
    ((circuitMatrix (n + a) gs).submatrix (qubitAncillaEquiv n a) (qubitAncillaEquiv n a))

/-! ## Private: the Gaussian rationals and roots of unity -/

/-- The Gaussian rationals `{a + b i : a, b ∈ ℚ}` as an intermediate field of `ℂ` over `ℚ`. -/
private def gaussRatField : IntermediateField ℚ ℂ where
  carrier := {z | ∃ a b : ℚ, z = ⟨(a : ℝ), (b : ℝ)⟩}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a * c - b * d, a * d + b * c, ?_⟩
    apply Complex.ext
    · simp only [Complex.mul_re]
      push_cast
      ring
    · simp only [Complex.mul_im]
      push_cast
      ring
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a + c, b + d, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re]
      push_cast
      ring
    · simp only [Complex.add_im]
      push_cast
      ring
  algebraMap_mem' := by
    intro q
    refine ⟨q, 0, ?_⟩
    simp only [Rat.cast_zero]
    rfl
  inv_mem' := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := hx
    refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
    apply Complex.ext
    · simp only [Complex.inv_re, Complex.normSq_apply]
      push_cast
      congr 1
      ring
    · simp only [Complex.inv_im, Complex.normSq_apply]
      push_cast
      congr 1
      ring

private theorem mem_gaussRatField {z : ℂ} :
    z ∈ gaussRatField ↔ ∃ a b : ℚ, z = ⟨(a : ℝ), (b : ℝ)⟩ := by
  exact Iff.rfl

private theorem adjoin_I_le_gaussRatField :
    IntermediateField.adjoin ℚ {Complex.I} ≤ gaussRatField := by
  exact IntermediateField.adjoin_simple_le_iff.mpr
    (mem_gaussRatField.mpr ⟨0, 1, by apply Complex.ext <;> simp⟩)

private theorem circuitMatrix_apply_eq_ampSum (N : ℕ) (gs : List QGate) (s t : Fin (2 ^ N)) :
    circuitMatrix N gs s t = ampSum N gs s t := by
  have hfold : ∀ (M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) (gs : List QGate),
      List.foldl (fun M g => gateMatrix N g * M) M gs = circuitMatrix N gs * M := by
    intro M gs
    induction gs generalizing M with
    | nil => simp [circuitMatrix]
    | cons g gs ih =>
        rw [List.foldl_cons, ih]
        have hc : circuitMatrix N (g :: gs) = circuitMatrix N gs * gateMatrix N g := by
          unfold circuitMatrix
          rw [List.foldl_cons, ih, ih, mul_one, mul_one]
        rw [hc, ← mul_assoc]
  have hcons : ∀ (g : QGate) (gs : List QGate),
      circuitMatrix N (g :: gs) = circuitMatrix N gs * gateMatrix N g := by
    intro g gs
    unfold circuitMatrix
    rw [List.foldl_cons, hfold, hfold, mul_one, mul_one]
  induction gs generalizing s t with
  | nil =>
      simp [circuitMatrix, ampSum, Matrix.one_apply]
  | cons g gs ih =>
      rw [hcons, Matrix.mul_apply]
      simp only [ampSum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih]

private theorem exp_pi_div_four_mul_I :
    Complex.exp (Real.pi / 4 * Complex.I) = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  have harg : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    norm_cast
  rw [harg]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]

private theorem exp_pi_div_four_mul_I_not_mem :
    Complex.exp (Real.pi / 4 * Complex.I) ∉ gaussRatField := by
  intro hmem
  rw [exp_pi_div_four_mul_I, mem_gaussRatField] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have hre : Real.sqrt 2 / 2 = (a : ℝ) := congrArg Complex.re hab
  have h2 : Real.sqrt 2 = ((2 * a : ℚ) : ℝ) := by
    push_cast
    linarith
  have hirr := irrational_sqrt_two
  rw [h2] at hirr
  exact Rat.not_irrational _ hirr

private theorem exp_two_pi_mul_I_div_two_pow_add_three_pow (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ (m + 3)) ^ 2 ^ m =
      Complex.exp (Real.pi / 4 * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_add]
  have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp
  ring

private theorem exp_two_pi_mul_I_div_two_pow_zero :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ (0 : ℕ)) = 1 := by
  simp only [pow_zero, div_one]
  exact Complex.exp_two_pi_mul_I

private theorem exp_two_pi_mul_I_div_two_pow_one :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ (1 : ℕ)) = -1 := by
  have harg : (2 * Real.pi * Complex.I / 2 ^ (1 : ℕ) : ℂ) = Real.pi * Complex.I := by
    simp only [pow_one]
    ring
  rw [harg]
  exact Complex.exp_pi_mul_I

private theorem exp_two_pi_mul_I_div_two_pow_two :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ (2 : ℕ)) = Complex.I := by
  have h42 : (2 ^ (2 : ℕ) : ℂ) = 4 := by norm_num
  have harg : (2 * Real.pi * Complex.I / 2 ^ (2 : ℕ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    rw [h42]
    ring
  rw [harg]
  exact Complex.exp_pi_div_two_mul_I

/-! ## Gaussian-rational entries and roots of unity -/

/-- **Atlas circuit matrices have Gaussian-rational entries.** Every entry of the matrix of a list
of Atlas gates, well-formed or not, lies in `ℚ(i)`: the entries of a gate are Gaussian rationals
(`gateMatrix_entry_gaussian`), and so are those of a path sum (`ampSum_mul_prod_gaussian`). -/
theorem circuitMatrix_apply_mem_adjoin_I (N : ℕ) (gs : List QGate) (s t : Fin (2 ^ N)) :
    circuitMatrix N gs s t ∈ IntermediateField.adjoin ℚ {Complex.I} := by
  rw [circuitMatrix_apply_eq_ampSum]
  obtain ⟨z, hz⟩ := ampSum_mul_prod_gaussian N gs s t
  have hmem : ∀ a ∈ gs.map gateDenom, 0 < a := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨g, -, rfl⟩ := ha
    exact gateDenom_pos g
  have hDpos : 0 < (gs.map gateDenom).prod := List.prod_pos hmem
  have hDne : (((gs.map gateDenom).prod : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hDpos
  have hentry : ampSum N gs s t = (z : ℂ) / (((gs.map gateDenom).prod : ℕ) : ℂ) := by
    rw [eq_div_iff hDne]
    exact hz
  rw [hentry]
  have hdecomp : (z : ℂ) = ((z.re : ℤ) : ℂ) + ((z.im : ℤ) : ℂ) * Complex.I :=
    GaussianInt.toComplex_def z
  rw [hdecomp]
  exact div_mem (add_mem (intCast_mem _ _)
    (mul_mem (intCast_mem _ _) (IntermediateField.mem_adjoin_simple_self ℚ _)))
    (natCast_mem _ _)

/-- **The phase `e^{2πi/2^k}` is a Gaussian rational exactly when `k ≤ 2`.** For `k = 0, 1, 2` it
is `1`, `-1` or `i`; for `k ≥ 3` its `2^{k-3}`-th power is `e^{iπ/4} = (1 + i)/√2`, which is not
in `ℚ(i)` because `√2` is irrational. -/
theorem exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ k) ∈ IntermediateField.adjoin ℚ {Complex.I} ↔
      k ≤ 2 := by
  constructor
  · intro hmem
    by_contra hcon
    have hlt : 2 < k := not_le.mp hcon
    have h3 : 3 ≤ k := hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h3
    have hadd : 3 + m = m + 3 := Nat.add_comm 3 m
    rw [hadd] at hmem
    have hpow := pow_mem hmem (2 ^ m)
    rw [exp_two_pi_mul_I_div_two_pow_add_three_pow] at hpow
    exact exp_pi_div_four_mul_I_not_mem (adjoin_I_le_gaussRatField hpow)
  · intro hle
    have h0 : 0 ≤ k := Nat.zero_le k
    interval_cases k
    · rw [exp_two_pi_mul_I_div_two_pow_zero]
      exact one_mem _
    · rw [exp_two_pi_mul_I_div_two_pow_one]
      exact neg_mem (one_mem _)
    · rw [exp_two_pi_mul_I_div_two_pow_two]
      exact IntermediateField.mem_adjoin_simple_self ℚ _

/-! ## Private: clean-ancilla blocks -/

private theorem circuitAncillaBlock_apply (n a : ℕ) (gs : List QGate) (y x : Fin (2 ^ n)) :
    circuitAncillaBlock n a gs y x =
      circuitMatrix (n + a) gs (qubitSplit n a (y, 0)) (qubitSplit n a (x, 0)) := by
  rfl

private theorem tensorProd_single_zeroState {n a : ℕ} (x : Fin (2 ^ n)) :
    tensorProd (Pi.single x (1 : ℂ)) (zeroState a) = Pi.single (qubitSplit n a (x, 0)) 1 := by
  funext s
  obtain ⟨⟨p, q⟩, rfl⟩ := (qubitSplit n a).surjective s
  rw [tensorProd_qubitSplit]
  by_cases h : (p, q) = (x, 0)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [zeroState, Pi.single_eq_same, Fin.val_zero, ite_true, mul_one]
  · have hne : qubitSplit n a (p, q) ≠ qubitSplit n a (x, 0) :=
      fun he => h ((qubitSplit n a).injective he)
    rw [Pi.single_eq_of_ne hne]
    by_cases hp : p = x
    · have hq : q ≠ 0 := fun hq => h (by rw [hp, hq])
      rw [hp, Pi.single_eq_same]
      have hqv : q.val ≠ 0 := fun hv => hq (Fin.ext hv)
      simp only [zeroState, hqv, ite_false, mul_zero]
    · rw [Pi.single_eq_of_ne hp]
      exact zero_mul _

/-! ## The inexpressibility lemma -/

/-- **The data-register block of an implementation.** If `gs` implements `U` up to the global
phase `z` with `a` clean ancillas, its data-register block with clean ancillas is `z • U`. -/
theorem circuitAncillaBlock_eq_smul_of_implementsWithAncillas {n a : ℕ} {gs : List QGate}
    {z : ℂ} {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : ImplementsWithAncillas n a gs z U) :
    circuitAncillaBlock n a gs = z • U := by
  obtain ⟨hwf, _, himp⟩ := h
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [circuitAncillaBlock_apply]
  have hφ := himp (Pi.single x (1 : ℂ))
  rw [applyCircuit_eq_circuitMatrix_mulVec hwf, tensorProd_single_zeroState,
    Matrix.mulVec_single_one] at hφ
  have hcongr := congrFun hφ (qubitSplit n a (y, 0))
  simp only [Matrix.col_apply, tensorProd_qubitSplit] at hcongr
  simp only [zeroState, Fin.val_zero, ite_true, mul_one] at hcongr
  simp only [Pi.smul_apply, smul_eq_mul] at hcongr
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcongr
  exact hcongr

/-- **Inexpressibility lemma, block form.** If the data-register block with clean ancillas of a
list of Atlas gates is a nonzero multiple `w • U` of an `n`-qubit matrix `U`, then the ratio of
any two entries of `U` lies in `ℚ(i)` (for a zero denominator the ratio is `0`). -/
theorem div_mem_adjoin_I_of_circuitAncillaBlock_eq_smul {n a : ℕ} {gs : List QGate} {w : ℂ}
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : circuitAncillaBlock n a gs = w • U)
    (hw : w ≠ 0) (x y x' y' : Fin (2 ^ n)) :
    U y' x' / U y x ∈ IntermediateField.adjoin ℚ {Complex.I} := by
  have m1 : w * U y' x' ∈ IntermediateField.adjoin ℚ {Complex.I} := by
    have hmem := circuitMatrix_apply_mem_adjoin_I (n + a) gs
      (qubitSplit n a (y', 0)) (qubitSplit n a (x', 0))
    have e : circuitMatrix (n + a) gs (qubitSplit n a (y', 0))
        (qubitSplit n a (x', 0)) = w * U y' x' := by
      rw [← circuitAncillaBlock_apply, h, Matrix.smul_apply, smul_eq_mul]
    rwa [e] at hmem
  have m2 : w * U y x ∈ IntermediateField.adjoin ℚ {Complex.I} := by
    have hmem := circuitMatrix_apply_mem_adjoin_I (n + a) gs
      (qubitSplit n a (y, 0)) (qubitSplit n a (x, 0))
    have e : circuitMatrix (n + a) gs (qubitSplit n a (y, 0))
        (qubitSplit n a (x, 0)) = w * U y x := by
      rw [← circuitAncillaBlock_apply, h, Matrix.smul_apply, smul_eq_mul]
    rwa [e] at hmem
  have hdiv := (IntermediateField.adjoin ℚ {Complex.I}).div_mem m1 m2
  rwa [mul_div_mul_left _ _ hw] at hdiv

/-- **Inexpressibility lemma.** If `U` is Atlas-implementable, the ratio of any two entries of
`U` lies in `ℚ(i)` (for a zero denominator the ratio is `0`). -/
theorem div_mem_adjoin_I_of_atlasImplementable {n : ℕ}
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : AtlasImplementable n U)
    (x y x' y' : Fin (2 ^ n)) :
    U y' x' / U y x ∈ IntermediateField.adjoin ℚ {Complex.I} := by
  obtain ⟨a, gs, z, hwf, hnorm, himp⟩ := h
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm
  have hz : ImplementsWithAncillas n a gs z U := ⟨hwf, hnorm, himp⟩
  have hblock := circuitAncillaBlock_eq_smul_of_implementsWithAncillas hz
  exact div_mem_adjoin_I_of_circuitAncillaBlock_eq_smul hblock hz0 x y x' y'

/-! ## Private: entry ratios of the targets -/

private theorem controlledR_ratio {n c t : ℕ} (hc : c < n) (ht : t < n) (k : ℕ) :
    ∃ x y x' y' : Fin (2 ^ n), controlledR n c t k y' x' / controlledR n c t k y x =
      Complex.exp (2 * Real.pi * Complex.I / 2 ^ k) := by
  set s₁ := setQBit n c 1 (setQBit n t 1 0) with hs₁
  set s₀ := setQBit n c 0 (setQBit n t 0 0) with hs₀
  have hc1 : qBit c s₁.val = 1 := by
    rw [hs₁]
    exact qBit_setQBit_self hc 1 _
  have ht1 : qBit t s₁.val = 1 := by
    by_cases hct : t = c
    · rw [hct]
      exact hc1
    · rw [hs₁, qBit_setQBit_of_ne hct]
      exact qBit_setQBit_self ht 1 _
  have hc0 : qBit c s₀.val = 0 := by
    rw [hs₀]
    exact qBit_setQBit_self hc 0 _
  have e1 : controlledR n c t k s₁ s₁ =
      Complex.exp (2 * Real.pi * Complex.I / 2 ^ k) := by
    simp only [controlledR, controlledPhase, Matrix.diagonal_apply_eq]
    have hcond : qBit c s₁.val = 1 ∧ qBit t s₁.val = 1 := ⟨hc1, ht1⟩
    split_ifs with h
    · rfl
    · exact absurd hcond h
  have e0 : controlledR n c t k s₀ s₀ = 1 := by
    simp only [controlledR, controlledPhase, Matrix.diagonal_apply_eq]
    have hnc : ¬ (qBit c s₀.val = 1 ∧ qBit t s₀.val = 1) := by
      rintro ⟨h1, -⟩
      rw [hc0] at h1
      exact (by decide : (0 : Fin 2) ≠ 1) h1
    split_ifs with h
    · exact absurd h hnc
    · rfl
  refine ⟨s₀, s₀, s₁, s₁, ?_⟩
  rw [e1, e0, div_one]

private theorem qftMatrix_two_pow_ratio {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y x' y' : Fin (2 ^ n), qftMatrix (2 ^ n) y' x' / qftMatrix (2 ^ n) y x =
      Complex.exp (2 * Real.pi * Complex.I / 2 ^ n) := by
  have h2 : (2 : ℕ) ≤ 2 ^ n := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2n : 1 < 2 ^ n := by omega
  have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hsqrt0 : Real.sqrt ((2 ^ n : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsqrt : (((Real.sqrt ((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact_mod_cast hsqrt0
  have h1c : ((⟨1, h2n⟩ : Fin (2 ^ n)) : ℂ) = 1 := by simp only [Nat.cast_one]
  have h0c : ((⟨0, by positivity⟩ : Fin (2 ^ n)) : ℂ) = 0 := by simp only [Nat.cast_zero]
  refine ⟨⟨0, by positivity⟩, ⟨0, by positivity⟩, ⟨1, h2n⟩, ⟨1, h2n⟩, ?_⟩
  rw [qftMatrix_apply, qftMatrix_apply, h1c, h0c]
  simp only [mul_one, mul_zero, zero_div, Complex.exp_zero]
  rw [mul_div_cancel_left₀ _ hsqrt]
  congr 1
  push_cast
  ring

/-! ## Controlled `R_k` for `k ≥ 3` and the QFT for `n ≥ 3` are not Atlas-implementable -/

/-- **No Atlas block encoding of the controlled `R_k`, `k ≥ 3`.** For qubits `c, t < n` and
`k ≥ 3`, the data-register block with clean ancillas of a list of Atlas gates, well-formed or
not, is never a nonzero multiple of `controlledR n c t k`: the entries of `controlledR n c t k`
at a basis state whose qubits `c` and `t` read `1` and at the basis state `0` have ratio
`e^{2πi/2^k}`, which is not in `ℚ(i)`. For `c = t` the matrix is the phase gate `R_k` on
qubit `c`. -/
theorem circuitAncillaBlock_ne_smul_controlledR {n c t k : ℕ} (hc : c < n) (ht : t < n)
    (hk : 3 ≤ k) (a : ℕ) (gs : List QGate) {w : ℂ} (hw : w ≠ 0) :
    circuitAncillaBlock n a gs ≠ w • controlledR n c t k := by
  intro hcon
  obtain ⟨x, y, x', y', hratio⟩ := controlledR_ratio hc ht k
  have hmem := div_mem_adjoin_I_of_circuitAncillaBlock_eq_smul hcon hw x y x' y'
  rw [hratio, exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff] at hmem
  omega

/-- **The controlled `R_k`, `k ≥ 3`, is not Atlas-implementable.** For qubits `c, t < n` and
`k ≥ 3`, no list of well-formed Atlas gates implements `controlledR n c t k` exactly, even up to a
global phase with clean ancillas.

Source: R. de Wolf, arXiv:1907.09415v6, Section 4.5 (the gates `R_s`); M. Amy, A. N. Glaudell,
N. J. Ross, Quantum 4 (2020), 252, Sections 2 and 4. -/
theorem not_atlasImplementable_controlledR {n c t k : ℕ} (hc : c < n) (ht : t < n)
    (hk : 3 ≤ k) : ¬ AtlasImplementable n (controlledR n c t k) := by
  intro h
  obtain ⟨x, y, x', y', hratio⟩ := controlledR_ratio hc ht k
  have hmem := div_mem_adjoin_I_of_atlasImplementable h x y x' y'
  rw [hratio, exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff] at hmem
  omega

/-- **No Atlas block encoding of the QFT, `n ≥ 3`.** For `n ≥ 3`, the data-register block with
clean ancillas of a list of Atlas gates, well-formed or not, is never a nonzero multiple of the
`2^n`-point quantum Fourier transform matrix: its entries at `(1, 1)` and `(0, 0)` have ratio
`e^{2πi/2^n}`, which is not in `ℚ(i)`. -/
theorem circuitAncillaBlock_ne_smul_qftMatrix {n : ℕ} (hn : 3 ≤ n) (a : ℕ) (gs : List QGate)
    {w : ℂ} (hw : w ≠ 0) : circuitAncillaBlock n a gs ≠ w • qftMatrix (2 ^ n) := by
  intro hcon
  obtain ⟨x, y, x', y', hratio⟩ := qftMatrix_two_pow_ratio (by omega : 1 ≤ n)
  have hmem := div_mem_adjoin_I_of_circuitAncillaBlock_eq_smul hcon hw x y x' y'
  rw [hratio, exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff] at hmem
  omega

/-- **The QFT on `n ≥ 3` qubits is not Atlas-implementable.** For `n ≥ 3`, no list of
well-formed Atlas gates implements the `2^n`-point quantum Fourier transform matrix exactly, even
up to a global phase with clean ancillas. -/
theorem not_atlasImplementable_qftMatrix {n : ℕ} (hn : 3 ≤ n) :
    ¬ AtlasImplementable n (qftMatrix (2 ^ n)) := by
  intro h
  obtain ⟨x, y, x', y', hratio⟩ := qftMatrix_two_pow_ratio (by omega : 1 ≤ n)
  have hmem := div_mem_adjoin_I_of_atlasImplementable h x y x' y'
  rw [hratio, exp_two_pi_mul_I_div_two_pow_mem_adjoin_I_iff] at hmem
  omega

/-! ## Private: exact controlled phases -/

private theorem controlledR_zero (n c t : ℕ) : controlledR n c t 0 = 1 := by
  unfold controlledR
  rw [exp_two_pi_mul_I_div_two_pow_zero]
  unfold controlledPhase
  rw [← Matrix.diagonal_one]
  congr 1
  funext s
  by_cases hs : qBit c s.val = 1 ∧ qBit t s.val = 1
  · exact ite_eq_left hs
  · exact ite_eq_right hs

private theorem gateMatrix_controlledGate_diag {N c t : ℕ} {D : Matrix (Fin 2) (Fin 2) GRat}
    {w : ℂ} (hD : complexOfGRatMatrix D = !![1, 0; 0, w])
    (hDu : star (complexOfGRatMatrix D) * complexOfGRatMatrix D = 1)
    (hct : c ≠ t) (hc : c < N) (ht : t < N) :
    gateMatrix N (controlledGate D c t) = controlledPhase N c t w := by
  have hg : QGateWellFormed N (controlledGate D c t) :=
    controlledGate_wellFormed D hDu hct hc ht
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← applyGate_eq_gateMatrix_mulVec hg]
  funext s
  rw [applyGate_controlledGate hg]
  unfold controlledPhase
  simp only [Matrix.mulVec_diagonal]
  rw [hD, Fin.sum_univ_two]
  by_cases hc1 : qBit c s.val = 1
  · rw [ite_eq_left hc1]
    have hbt : qBit t s.val = 0 ∨ qBit t s.val = 1 := by
      have hex : ∃ i : Fin 2, qBit t s.val = i := ⟨_, rfl⟩
      rw [Fin.exists_fin_two] at hex
      exact hex
    rcases hbt with hbt | hbt
    · rw [hbt]
      have hne : ¬ (qBit c s.val = 1 ∧ (0 : Fin 2) = 1) := by
        rintro ⟨_, h02⟩
        exact absurd h02 (by decide)
      rw [ite_eq_right hne]
      have hset : setQBit N t 0 s = s := by
        have hq := setQBit_qBit N t s
        rw [hbt] at hq
        exact hq
      rw [hset]
      have e00 : (!![1, 0; 0, w] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := rfl
      have e01 : (!![1, 0; 0, w] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl
      rw [e00, e01, one_mul, zero_mul, add_zero]
    · rw [hbt]
      have hcond : qBit c s.val = 1 ∧ (1 : Fin 2) = 1 := ⟨hc1, rfl⟩
      rw [ite_eq_left hcond]
      have hset : setQBit N t 1 s = s := by
        have hq := setQBit_qBit N t s
        rw [hbt] at hq
        exact hq
      rw [hset]
      have e10 : (!![1, 0; 0, w] : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl
      have e11 : (!![1, 0; 0, w] : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = w := rfl
      rw [e10, e11, zero_mul, zero_add]
  · rw [ite_eq_right hc1]
    have hne : ¬ (qBit c s.val = 1 ∧ qBit t s.val = 1) := fun h => hc1 h.1
    rw [ite_eq_right hne, one_mul]

private theorem implementsWithAncillas_nil (n : ℕ) : ImplementsWithAncillas n 0 [] 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · intro φ
    simp only [applyCircuit, List.foldl_nil,
      tensorProd_zeroState_zero, Matrix.one_mulVec, one_smul]

private theorem implementsWithAncillas_singleton {n : ℕ} {g : QGate}
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hg : QGateWellFormed n g)
    (h : gateMatrix n g = U) : ImplementsWithAncillas n 0 [g] 1 U := by
  refine ⟨?_, ?_, ?_⟩
  · intro g' hg'
    simp only [List.mem_singleton] at hg'
    subst hg'
    exact hg
  · simp
  · intro φ
    simp only [applyCircuit, List.foldl_cons, List.foldl_nil]
    have hg0 : QGateWellFormed (n + 0) g := hg
    rw [applyGate_eq_gateMatrix_mulVec hg0]
    have h0 : gateMatrix (n + 0) g = U := h
    rw [h0, tensorProd_zeroState_zero, one_smul, tensorProd_zeroState_zero]

/-! ## Exact gates: the controlled `R_1` and `R_2` -/

/-- **The controlled `R_2` is exact.** For distinct qubits `c, t < N`, the exact Atlas
controlled-`S` gate `controlledGate sGate c t` has matrix `controlledR N c t 2`, since
`e^{2πi/4} = i`. -/
theorem gateMatrix_controlledGate_sGate {N c t : ℕ} (hct : c ≠ t) (hc : c < N) (ht : t < N) :
    gateMatrix N (controlledGate sGate c t) = controlledR N c t 2 := by
  unfold controlledR
  rw [exp_two_pi_mul_I_div_two_pow_two]
  exact gateMatrix_controlledGate_diag complexOfGRatMatrix_sGate sGate_unitary hct hc ht

/-- **The controlled `R_1` is exact.** For distinct qubits `c, t < N`, the exact Atlas
controlled-`Z` gate `controlledGate zGate c t` has matrix `controlledR N c t 1`, since
`e^{2πi/2} = -1`. -/
theorem gateMatrix_controlledGate_zGate {N c t : ℕ} (hct : c ≠ t) (hc : c < N) (ht : t < N) :
    gateMatrix N (controlledGate zGate c t) = controlledR N c t 1 := by
  unfold controlledR
  rw [exp_two_pi_mul_I_div_two_pow_one]
  exact gateMatrix_controlledGate_diag complexOfGRatMatrix_zGate zGate_unitary hct hc ht

/-- **The controlled `R_k` is Atlas-implementable exactly when `k ≤ 2`.** For distinct qubits
`c, t < n`, `controlledR n c t k` is Atlas-implementable if and only if `k ≤ 2`. The reverse
direction uses the empty gate list at `k = 0` and, through `gateMatrix_controlledGate_zGate`
and `gateMatrix_controlledGate_sGate`, single controlled-`Z` and controlled-`S` gates at
`k = 1` and `k = 2`; the forward direction is `not_atlasImplementable_controlledR`.

Source: R. de Wolf, arXiv:1907.09415v6, Section 4.5 (`R_1 = Z`, `R_2 = diag(1, i)`). -/
theorem atlasImplementable_controlledR_iff {n c t k : ℕ} (hct : c ≠ t) (hc : c < n)
    (ht : t < n) : AtlasImplementable n (controlledR n c t k) ↔ k ≤ 2 := by
  constructor
  · intro h
    by_contra hle
    have hk3 : 3 ≤ k := by omega
    exact (not_atlasImplementable_controlledR hc ht hk3) h
  · intro hle
    have hk0 : 0 ≤ k := Nat.zero_le k
    interval_cases k
    · rw [controlledR_zero]
      exact ⟨0, [], 1, implementsWithAncillas_nil n⟩
    · exact ⟨0, [controlledGate zGate c t], 1,
        implementsWithAncillas_singleton
          (controlledGate_wellFormed zGate zGate_unitary hct hc ht)
          (gateMatrix_controlledGate_zGate hct hc ht)⟩
    · exact ⟨0, [controlledGate sGate c t], 1,
        implementsWithAncillas_singleton
          (controlledGate_wellFormed sGate sGate_unitary hct hc ht)
          (gateMatrix_controlledGate_sGate hct hc ht)⟩

/-! ## Exact gates: the phase-shifted Hadamard gate -/

/-- **The Hadamard gate is exact up to the global phase `e^{iπ/4}`.** For distinct qubits
`p, q < N`, the exact Atlas gate `embeddedGate omegaH p q`, which applies
`((1 + i)/2) [[1, 1], [1, -1]]` to qubit `p` with `q` as spectator, has matrix
`e^{iπ/4} • singleQubitGate N p hadamard`.

Source: M. Amy, A. N. Glaudell, N. J. Ross, Quantum 4 (2020), 252, Section 1, Theorem,
item (iv) (the gate `ωH`, `ω = e^{iπ/4}`). -/
theorem gateMatrix_embeddedGate_omegaH {N p q : ℕ} (hpq : p ≠ q) (hp : p < N) (hq : q < N) :
    gateMatrix N (embeddedGate omegaH p q) =
      Complex.exp (Real.pi / 4 * Complex.I) • singleQubitGate N p hadamard := by
  have hg : QGateWellFormed N (embeddedGate omegaH p q) :=
    embeddedGate_wellFormed omegaH omegaH_unitary hpq hp hq
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← applyGate_eq_gateMatrix_mulVec hg]
  funext s
  rw [applyGate_embeddedGate hg, omegaH_eq_smul_hadamard]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.smul_mulVec, Pi.smul_apply]
  have hmv : ((singleQubitGate N p hadamard) *ᵥ Pi.single j (1 : ℂ)) s
      = singleQubitGate N p hadamard s j := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hmv]
  have hsq : singleQubitGate N p hadamard s j
      = (if (∀ k : Fin N, k.val ≠ p → qBit k.val s.val = qBit k.val j.val)
        then hadamard (qBit p s.val) (qBit p j.val) else 0) := rfl
  rw [hsq]
  by_cases hagree : ∀ k : Fin N, k.val ≠ p → qBit k.val s.val = qBit k.val j.val
  · rw [ite_eq_left hagree, smul_eq_mul]
    have hcond : ∀ b : Fin 2, (setQBit N p b s = j) ↔ (b = qBit p j.val) := by
      intro b
      constructor
      · intro heq
        have hsame : qBit p (setQBit N p b s).val = b := qBit_setQBit_self hp b s
        rw [heq] at hsame
        exact hsame.symm
      · intro hb
        apply fin_eq_of_qBit_eq
        intro k hk
        by_cases hkp : k = p
        · subst k
          have hsame : qBit p (setQBit N p b s).val = b := qBit_setQBit_self hp b s
          rw [hsame, hb]
        · have hdist : qBit k (setQBit N p b s).val = qBit k s.val := qBit_setQBit_of_ne hkp b s
          rw [hdist]
          exact hagree ⟨k, hk⟩ hkp
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, hcond, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  · rw [ite_eq_right hagree]
    have hne : ∀ b : Fin 2, setQBit N p b s ≠ j := by
      intro b heq
      apply hagree
      intro k hkp
      have hdist : qBit k.val (setQBit N p b s).val = qBit k.val s.val :=
        qBit_setQBit_of_ne hkp b s
      rw [← hdist, heq]
    have hz : ∀ b : Fin 2,
        Pi.single (M := fun _ : Fin (2 ^ N) => ℂ) j 1 (setQBit N p b s) = 0 :=
      fun b => Pi.single_eq_of_ne (hne b) 1
    rw [Fin.sum_univ_two, hz 0, hz 1, mul_zero, mul_zero, add_zero, smul_zero]

/-! ## Private: single-qubit gates on the data register -/

private theorem qBit_arith_low {n k Y Q : ℕ} (hk : k < n) :
    (Y + 2 ^ n * Q) / 2 ^ k % 2 = Y / 2 ^ k % 2 := by
  have hpow : 2 ^ n = 2 ^ k * (2 * 2 ^ (n - k - 1)) := by
    have hn : n = k + 1 + (n - k - 1) := by omega
    conv_lhs => rw [hn, pow_add, pow_add, pow_one]
    ring
  have hrewrite : 2 ^ n * Q = 2 ^ k * (2 * 2 ^ (n - k - 1) * Q) := by
    rw [hpow]
    ring
  have hdiv : (Y + 2 ^ n * Q) / 2 ^ k = Y / 2 ^ k + 2 * 2 ^ (n - k - 1) * Q := by
    rw [hrewrite]
    exact Nat.add_mul_div_left _ _ (by positivity)
  rw [hdiv]
  have hfactor : 2 * 2 ^ (n - k - 1) * Q = 2 * (2 ^ (n - k - 1) * Q) := by ring
  rw [hfactor]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem qBit_arith_high {n k Y Q : ℕ} (hk : n ≤ k) (hY : Y < 2 ^ n) :
    (Y + 2 ^ n * Q) / 2 ^ k % 2 = Q / 2 ^ (k - n) % 2 := by
  have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hdiv : (Y + 2 ^ n * Q) / 2 ^ k = Q / 2 ^ (k - n) := by
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have h1 : (Y + 2 ^ n * Q) / 2 ^ n = Y / 2 ^ n + Q :=
      Nat.add_mul_div_left _ _ (by positivity)
    rw [h1, Nat.div_eq_of_lt hY, zero_add]
  rw [hdiv]

-- Public for `DraperAdder`, which reads the qubits of a register split by `qubitSplit`.
theorem qBit_qubitSplit (n a : ℕ) (y : Fin (2 ^ n)) (q : Fin (2 ^ a)) (k : ℕ) :
    qBit k (qubitSplit n a (y, q)).val = if k < n then qBit k y.val else qBit (k - n) q.val := by
  have hval : (qubitSplit n a (y, q)).val = y.val + 2 ^ n * q.val :=
    qubitSplit_apply_val n a y q
  by_cases hk : k < n
  · rw [ite_eq_left hk, hval]
    apply Fin.ext
    simp only [qBit]
    exact qBit_arith_low hk
  · rw [ite_eq_right hk, hval]
    apply Fin.ext
    simp only [qBit]
    exact qBit_arith_high (le_of_not_gt hk) y.isLt

private theorem singleQubitGate_qubitSplit {n a p : ℕ} (hp : p < n)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (y y' : Fin (2 ^ n)) (q q' : Fin (2 ^ a)) :
    singleQubitGate (n + a) p U (qubitSplit n a (y, q)) (qubitSplit n a (y', q')) =
      if q = q' then singleQubitGate n p U y y' else 0 := by
  simp only [singleQubitGate, Matrix.of_apply]
  by_cases hq : q = q'
  · rw [ite_eq_left hq]
    subst hq
    have hpq : qBit p (qubitSplit n a (y, q)).val = qBit p y.val := by
      rw [qBit_qubitSplit, ite_eq_left hp]
    have hpq' : qBit p (qubitSplit n a (y', q)).val = qBit p y'.val := by
      rw [qBit_qubitSplit, ite_eq_left hp]
    rw [hpq, hpq']
    have hiff : (∀ k : Fin (n + a), k.val ≠ p →
        qBit k.val (qubitSplit n a (y, q)).val =
        qBit k.val (qubitSplit n a (y', q)).val) ↔
        (∀ k : Fin n, k.val ≠ p → qBit k.val y.val = qBit k.val y'.val) := by
      constructor
      · intro hbig k hk
        have hlt : k.val < n + a := by omega
        have h := hbig ⟨k.val, hlt⟩ hk
        rw [qBit_qubitSplit, qBit_qubitSplit, ite_eq_left k.isLt,
          ite_eq_left k.isLt] at h
        exact h
      · intro hsmall k' hk'
        by_cases hkn : k'.val < n
        · rw [qBit_qubitSplit, qBit_qubitSplit, ite_eq_left hkn, ite_eq_left hkn]
          exact hsmall ⟨k'.val, hkn⟩ hk'
        · rw [qBit_qubitSplit, qBit_qubitSplit, ite_eq_right hkn, ite_eq_right hkn]
    by_cases hsmall : ∀ k : Fin n, k.val ≠ p → qBit k.val y.val = qBit k.val y'.val
    · have hbig : ∀ k : Fin (n + a), k.val ≠ p →
          qBit k.val (qubitSplit n a (y, q)).val =
          qBit k.val (qubitSplit n a (y', q)).val := hiff.mpr hsmall
      rw [ite_eq_left hbig, ite_eq_left hsmall]
    · have hbig : ¬ ∀ k : Fin (n + a), k.val ≠ p →
          qBit k.val (qubitSplit n a (y, q)).val =
          qBit k.val (qubitSplit n a (y', q)).val := fun h => hsmall (hiff.mp h)
      rw [ite_eq_right hbig, ite_eq_right hsmall]
  · rw [ite_eq_right hq]
    have hnot : ¬ ∀ k : Fin (n + a), k.val ≠ p →
        qBit k.val (qubitSplit n a (y, q)).val =
        qBit k.val (qubitSplit n a (y', q')).val := by
      intro hbig
      apply hq
      apply fin_eq_of_qBit_eq
      intro j hj
      have hlt : n + j < n + a := by omega
      have hne : n + j ≠ p := by omega
      have h := hbig ⟨n + j, hlt⟩ hne
      rw [qBit_qubitSplit, qBit_qubitSplit] at h
      have hnn : ¬ n + j < n := by omega
      rw [ite_eq_right hnn, ite_eq_right hnn] at h
      have hsub : n + j - n = j := by omega
      rw [hsub] at h
      exact h
    rw [ite_eq_right hnot]

private theorem singleQubitGate_mulVec_tensorProd {n a p : ℕ} (hp : p < n)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin (2 ^ n) → ℂ) (χ : Fin (2 ^ a) → ℂ) :
    singleQubitGate (n + a) p U *ᵥ tensorProd φ χ =
      tensorProd (singleQubitGate n p U *ᵥ φ) χ := by
  apply funext
  intro i
  obtain ⟨⟨y, q⟩, rfl⟩ := (qubitSplit n a).surjective i
  rw [tensorProd_qubitSplit]
  have hLHS : (singleQubitGate (n + a) p U *ᵥ tensorProd φ χ) (qubitSplit n a (y, q)) =
      ∑ j, singleQubitGate (n + a) p U (qubitSplit n a (y, q)) j * tensorProd φ χ j := by
    simp [Matrix.mulVec, dotProduct]
  rw [hLHS]
  rw [← (qubitSplit n a).sum_comp (fun j => singleQubitGate (n + a) p U (qubitSplit n a (y, q)) j *
    tensorProd φ χ j)]
  rw [Fintype.sum_prod_type]
  simp only [singleQubitGate_qubitSplit hp, tensorProd_qubitSplit, ite_mul, zero_mul]
  simp only [Fintype.sum_ite_eq]
  have hRHS : ((singleQubitGate n p U *ᵥ φ) y) * χ q =
      (∑ y', singleQubitGate n p U y y' * φ y') * χ q := by
    have h : (singleQubitGate n p U *ᵥ φ) y = ∑ y', singleQubitGate n p U y y' * φ y' := by
      simp [Matrix.mulVec, dotProduct]
    rw [h]
  rw [hRHS, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y' _
  ring

private theorem tensorProd_smul_left {n a : ℕ} (z : ℂ) (φ : Fin (2 ^ n) → ℂ)
    (χ : Fin (2 ^ a) → ℂ) : tensorProd (z • φ) χ = z • tensorProd φ χ := by
  apply funext
  intro i
  obtain ⟨⟨y, q⟩, rfl⟩ := (qubitSplit n a).surjective i
  simp only [tensorProd_qubitSplit, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## The Hadamard gate with a clean spectator -/

/-- **The Hadamard gate with one clean ancilla as spectator.** For a qubit `p < n`, the exact
gate `embeddedGate omegaH p n` on `n + 1` qubits, with the clean ancilla `n` as spectator,
implements `singleQubitGate n p hadamard` up to the global phase `e^{iπ/4}`; for `n = 1` this
is the one-qubit Hadamard gate. -/
theorem implementsWithAncillas_embeddedGate_omegaH {n p : ℕ} (hp : p < n) :
    ImplementsWithAncillas n 1 [embeddedGate omegaH p n] (Complex.exp (Real.pi / 4 * Complex.I))
      (singleQubitGate n p hadamard) := by
  unfold ImplementsWithAncillas
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact embeddedGate_wellFormed omegaH omegaH_unitary (by omega) (by omega) (by omega)
  · have hexp : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I _
  · intro φ
    simp only [applyCircuit, List.foldl_cons, List.foldl_nil]
    have hwf : QGateWellFormed (n + 1) (embeddedGate omegaH p n) :=
      embeddedGate_wellFormed omegaH omegaH_unitary (by omega) (by omega) (by omega)
    rw [applyGate_eq_gateMatrix_mulVec hwf]
    have hgate : gateMatrix (n + 1) (embeddedGate omegaH p n) =
        Complex.exp (Real.pi / 4 * Complex.I) • singleQubitGate (n + 1) p hadamard :=
      gateMatrix_embeddedGate_omegaH (by omega) (by omega) (by omega)
    rw [hgate, Matrix.smul_mulVec, singleQubitGate_mulVec_tensorProd hp]
    rw [← tensorProd_smul_left]

/-- **The Hadamard gate is Atlas-implementable.** For a qubit `p < n`, this is the existential
form of `implementsWithAncillas_embeddedGate_omegaH`, which uses one clean ancilla and the
global phase `e^{iπ/4}`. -/
theorem atlasImplementable_singleQubitGate_hadamard {n p : ℕ} (hp : p < n) :
    AtlasImplementable n (singleQubitGate n p hadamard) := by
  exact ⟨1, [embeddedGate omegaH p n], _, implementsWithAncillas_embeddedGate_omegaH hp⟩

end Cslib.Complexity.Classes.QuantumGates
