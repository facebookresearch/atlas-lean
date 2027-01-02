/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Pure.Qubit
public import QuantumInfo.States.Pure.Braket
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Quantum fingerprints from binary codewords

## i. Overview

A quantum fingerprint records a binary codeword in a superposition of its indexed bits. A referee
compares independently prepared fingerprints without knowing either bit string. The single-copy
test applies a Hadamard on an ancilla initialized to zero, swaps the two work registers when the
ancilla is one, and applies a second Hadamard. It accepts when measuring the ancilla gives zero.
The probability of that outcome is the squared norm of the ancilla-zero projection of the final
three-register ket. The interference term is the squared absolute inner product, not its real part.

For length $m>0$ and Hamming distance $d$, the fingerprint overlap is $(m-d)/m$. All $t$ tests
accept with probability $((1+(1-d/m)^2)/2)^t$. This is one on equal inputs. A code of relative
minimum distance $\Delta>0$ gives exponentially small false acceptance on distinct inputs. The
code is supplied; no construction of an error-correcting code, classical lower bound, or
optimality among joint measurements is asserted.

## ii. Key results

* `QuantumFingerprint.swap_test` computes the output amplitudes and the probability of zero.
* `QuantumFingerprint.independent_tests` computes the probability of the all-zero event on the
  tensor product of the output registers.
* `QuantumFingerprint.fingerprint_overlap` computes the overlap and bounds the message dimension.
* `QuantumFingerprint.equality_test` gives perfect completeness, the exact acceptance probability,
  and the relative-distance bound for any supplied code.

## iii. Table of contents

* A. The three-register swap circuit and measurement
* B. Repetition on independent inputs
* C. Codeword fingerprints and the equality test

## iv. References

H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*, Phys. Rev. Lett. 87
(2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1](https://arxiv.org/pdf/quant-ph/0102001v1). Section 2, (1) and the
controlled-swap calculation, p. 3; Figure 1 and independent repetition, p. 4; the independent-test
error bound at the end of p. 5. Their $\delta$ is an upper bound on the fraction of agreeing bits;
the lower bound on relative distance used below is $\Delta=1-\delta$.
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex Braket
open scoped Matrix Kronecker Qubit

namespace QuantumFingerprint

/-! ## A. The three-register swap circuit and measurement -/

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Basis labels for the control and the two work registers. -/
private abbrev K (d : Type*) :=
  Qubit × (d × d)

/-- Unitary permutation exchanging the two work registers. -/
private def S (d : Type*) [Fintype d] [DecidableEq d] : Matrix.unitaryGroup (d × d) ℂ :=
  let e : Equiv.Perm (d × d) := Equiv.prodComm d d
  ⟨e.permMatrix ℂ, by
    constructor <;> simp [Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]⟩

/-- Hadamard on the first register, identity on the rest. -/
private def H2 (d : Type*) [Fintype d] [DecidableEq d] :=
  Qubit.H ⊗ᵤ (1 : Matrix.unitaryGroup (d × d) ℂ)

/-- Product of the three gates in right-to-left order. -/
private def circ (d : Type*) [Fintype d] [DecidableEq d] :=
  H2 d * Qubit.controllize (S d) * H2 d

/-- **Three-register swap-test circuit.** Apply a Hadamard to the control, swap the two
work registers conditional on control one, and apply another Hadamard to the control.
Both work registers have the same finite computational basis.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, §2, p. 3](https://arxiv.org/pdf/quant-ph/0102001v1#page=3),
and Figure 1, p. 4. -/
def swapTestCircuit (d : Type*) [Fintype d] [DecidableEq d] :
    Matrix.unitaryGroup (Qubit × (d × d)) ℂ :=
  let e : Equiv.Perm (d × d) := Equiv.prodComm d d
  let W : Matrix.unitaryGroup (d × d) ℂ := ⟨e.permMatrix ℂ, by exact (S d).property⟩
  let H := Qubit.H ⊗ᵤ (1 : Matrix.unitaryGroup (d × d) ℂ)
  H * Qubit.controllize W * H

/-- Amplitudes after the two Hadamards and controlled swap. -/
private def out (φ ψ : Ket d) :=
  (circ d).val *ᵥ ((Ket.basis (0 : Qubit)).prod (φ.prod ψ)).vec

/-- Orthogonal projector selecting control zero. -/
private def P (d : Type*) [DecidableEq d] : Matrix (K d) (K d) ℂ :=
  diagonal (fun x ↦ if x.1 = 0 then 1 else 0)

/-- Squared norm of the accepted part of the circuit output. -/
private def born (φ ψ : Ket d) : ℝ :=
  ∑ z, Complex.normSq ((P d *ᵥ out φ ψ) z)

private lemma Hstep (f : K d → ℂ) (a : Qubit) (x : d × d) :
    ((H2 d).val *ᵥ f) (a, x) =
      Qubit.H.val a 0 * f (0, x) + Qubit.H.val a 1 * f (1, x) := by
  simp [H2, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.one_apply, ite_mul, mul_ite]

private lemma Cstep (f : K d → ℂ) (x : d × d) :
    ((Qubit.controllize (S d)).val *ᵥ f) (0, x) = f (0, x) ∧
      ((Qubit.controllize (S d)).val *ᵥ f) (1, x) = f (1, x.swap) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type (α₁ := Qubit), Fin.sum_univ_two,
    Qubit.controllize_apply_zero_zero, Qubit.controllize_apply_zero_one,
    Qubit.controllize_apply_one_zero, Qubit.controllize_apply_one_one,
    zero_mul, sum_const_zero, zero_add, add_zero]
  exact ⟨congrFun (Matrix.one_mulVec (fun y ↦ f (0, y))) x,
    congrFun (Matrix.permMatrix_mulVec (σ := Equiv.prodComm d d) (v := fun y ↦ f (1, y))) x⟩

private lemma final (φ ψ : Ket d) (a : Qubit) (x : d × d) :
    out φ ψ (a, x) = (φ x.1 * ψ x.2 + (if a = 0 then 1 else -1) * φ x.2 * ψ x.1) / 2 := by
  unfold out circ
  change (((H2 d).val * (Qubit.controllize (S d)).val * (H2 d).val) *ᵥ _) (a, x) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Hstep, (Cstep _ _).1,
    (Cstep _ _).2, Hstep, Hstep]
  fin_cases a <;>
          norm_num [Qubit.H, Ket.basis, Ket.prod, Ket.apply, Matrix.smul_apply,
            Complex.real_smul] <;>
        ring_nf <;>
      norm_num [← Complex.ofReal_pow, Real.sq_sqrt] <;>
    ring

private lemma projector (f : K d → ℂ) (a : Qubit) (x : d × d) :
    (P d *ᵥ f) (a, x) = if a = 0 then f (a, x) else 0 := by
  rw [P, Matrix.mulVec_diagonal]; split_ifs <;> simp_all

private lemma bornrow (φ ψ : Ket d) :
    born φ ψ = ∑ x : d × d, Complex.normSq (out φ ψ (0, x)) := by
  rw [born, Fintype.sum_prod_type, Fin.sum_univ_two]; simp [projector]

omit [DecidableEq d] in
private lemma cross (φ ψ : Ket d) :
    (∑ x : d × d, φ x.1 * ψ x.2 * star (φ x.2 * ψ x.1)) =
      (Complex.normSq (Braket.dot (φ : Bra d) ψ) : ℂ) := by
  rw [Fintype.sum_prod_type, Complex.normSq_eq_conj_mul_self, ← Braket.dot_swap_conj,
    Braket.dot, Braket.dot, Fintype.sum_mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [Bra.eq_conj, Complex.star_def, map_mul]
  ac_rfl

private lemma accept (φ ψ : Ket d) :
    born φ ψ = (1 + Complex.normSq (Braket.dot (φ : Bra d) ψ)) / 2 := by
  have hp : (∑ x : d × d, Complex.normSq (φ x.1 * ψ x.2)) = 1 := (φ.prod ψ).normalized
  have hq : (∑ x : d × d, Complex.normSq (φ x.2 * ψ x.1)) = 1 :=
    ((φ.prod ψ).relabel (Equiv.prodComm d d)).normalized
  rw [bornrow]
  simp only [final, ite_true, one_mul, Complex.normSq_div, Complex.normSq_add,
    Complex.normSq_ofNat, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Complex.re_sum, ← Complex.star_def, hp, hq, cross, Complex.ofReal_re]
  ring

private lemma outnorm (φ ψ : Ket d) : (∑ z : K d, ‖out φ ψ z‖ ^ 2) = 1 := by
  let u := (Ket.basis (0 : Qubit)).prod (φ.prod ψ)
  apply Complex.ofReal_injective
  simp only [Complex.sq_norm, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_one]
  change star ((circ d).val *ᵥ u.vec) ⬝ᵥ ((circ d).val *ᵥ u.vec) = 1
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    show (circ d).valᴴ * (circ d).val = 1 from (circ d).property.1, Matrix.one_mulVec]
  exact Braket.dot_self_eq_one u

omit [Fintype d] in
private lemma projH : (P d).IsHermitian := by
  rw [Matrix.IsHermitian, P, Matrix.diagonal_conjTranspose]; congr 1; funext x
  split_ifs <;> simp_all

private lemma projI : P d * P d = P d := by
  rw [P, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; change (if x.1 = 0 then (1 : ℂ) else 0) * _ = _
  split_ifs <;> simp_all

/-- **Normalized swap-test output.** Initialize the control to $|0\rangle$, prepare the two
work registers independently in $|\phi\rangle$ and $|\psi\rangle$, and apply the three gates
of the swap-test circuit. The control is measured only after this state is prepared.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, §2, p. 3](https://arxiv.org/pdf/quant-ph/0102001v1#page=3),
and Figure 1, p. 4. -/
def swapTestOutput {d : Type*} [Fintype d] [DecidableEq d] (φ ψ : Ket d) :
    Ket (Qubit × (d × d)) where
  vec := (swapTestCircuit d).val *ᵥ ((Ket.basis (0 : Qubit)).prod (φ.prod ψ)).vec
  normalized' := by exact outnorm φ ψ

/-- **Single-test acceptance probability.** Project the normalized three-register output
onto the subspace where the control bit is zero, and take its squared norm. This accepts
equality without measuring either individual fingerprint in its computational basis.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, §2, p. 3](https://arxiv.org/pdf/quant-ph/0102001v1#page=3),
and Figure 1, p. 4. -/
def acceptance {d : Type*} [Fintype d] [DecidableEq d] (φ ψ : Ket d) : ℝ :=
  let P₀ : Matrix (Qubit × (d × d)) (Qubit × (d × d)) ℂ :=
    Matrix.diagonal (fun z ↦ if z.1 = 0 then 1 else 0)
  ∑ z, Complex.normSq ((P₀ *ᵥ (swapTestOutput φ ψ).vec) z)

/-- **Swap-test amplitudes and acceptance.** On pure inputs $|\phi\rangle,|\psi\rangle$ the
ancilla-zero output row is $(\phi\otimes\psi+\psi\otimes\phi)/2$ and the ancilla-one row is
$(\phi\otimes\psi-\psi\otimes\phi)/2$. Projection onto ancilla zero is Hermitian and
idempotent. The Born probability of this outcome is $(1+|\langle\phi|\psi\rangle|^2)/2$.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, §2, p. 3](https://arxiv.org/pdf/quant-ph/0102001v1#page=3),
and Figure 1, p. 4. -/
theorem swap_test {d : Type*} [Fintype d] [DecidableEq d] (φ ψ : Ket d) :
    let P₀ : Matrix (Qubit × (d × d)) (Qubit × (d × d)) ℂ :=
      Matrix.diagonal (fun z ↦ if z.1 = 0 then 1 else 0)
    P₀.IsHermitian ∧ P₀ * P₀ = P₀ ∧
    (∀ a (x : d × d), swapTestOutput φ ψ (a, x) =
      (φ x.1 * ψ x.2 + (if a = 0 then 1 else -1) * φ x.2 * ψ x.1) / 2) ∧
    acceptance φ ψ = (1 + Complex.normSq (Braket.dot (φ : Bra d) ψ)) / 2 :=
  ⟨projH, projI, final φ ψ, accept φ ψ⟩

/-! ## B. Repetition on independent inputs -/

/-- Sum of the joint computational probabilities with every control zero. -/
private def allZero (t : ℕ) (φ ψ : Ket d) : ℝ :=
  ∑ z : Fin t → d × d, Complex.normSq (∏ j : Fin t, out φ ψ (0, z j))

private lemma independent (t : ℕ) (φ ψ : Ket d) : allZero t φ ψ = (born φ ψ) ^ t := by
  unfold allZero; simp_rw [map_prod]
  rw [←
    Fintype.prod_sum (fun (_ : Fin t) (x : d × d) ↦ Complex.normSq (out φ ψ (0, x))),
    bornrow]
  simp

/-- **Probability that every control is zero.** Prepare $t$ independent swap-test outputs in
a tensor product and sum the Born probabilities of the computational strings whose $t$ control
bits are all zero. The other two registers in every copy are unrestricted.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, Fig. 1, p. 4](https://arxiv.org/pdf/quant-ph/0102001v1#page=4),
and §4, p. 5. -/
def parallelAcceptance {d : Type*} [Fintype d] [DecidableEq d] (t : ℕ) (φ ψ : Ket d) : ℝ :=
  let joint := Ket.piProd (fun _ : Fin t ↦ swapTestOutput φ ψ)
  ∑ z : Fin t → d × d, Complex.normSq (joint (fun j ↦ (0, z j)))

/-- **Independent swap tests.** For $t$ separately prepared copies of the pure input pair,
the probability that all $t$ ancillas are measured as zero equals the $t$th power of the
single-test acceptance probability, including the empty experiment at $t=0$.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, Fig. 1, p. 4](https://arxiv.org/pdf/quant-ph/0102001v1#page=4),
and §4, p. 5. -/
theorem independent_tests {d : Type*} [Fintype d] [DecidableEq d] (t : ℕ) (φ ψ : Ket d) :
    parallelAcceptance t φ ψ = (acceptance φ ψ)^t ∧
    parallelAcceptance t φ ψ = ((1 + Complex.normSq (Braket.dot (φ : Bra d) ψ)) / 2)^t :=
  ⟨independent t φ ψ, (independent t φ ψ).trans (congrArg (fun z : ℝ ↦ z^t) (accept φ ψ))⟩

/-! ## C. Codeword fingerprints and the equality test -/

/-- Common amplitude of the nonzero entries in a fingerprint. -/
private def ck (m : ℕ) : ℝ :=
  (Real.sqrt m)⁻¹

private lemma ck2 (m : ℕ) : ck m ^ 2 = (m : ℝ)⁻¹ := by simp [ck, inv_pow, Real.sq_sqrt]

/-- Normalized index-and-bit ket for a word. -/
private def fp {m : ℕ} [NeZero m] (x : Fin m → Qubit) : Ket (Fin m × Qubit)
    where
  vec p := if p.2 = x p.1 then ((ck m : ℝ) : ℂ) else 0
  normalized' := by simp [Fintype.sum_prod_type, apply_ite, ck2, ite_pow, NeZero.ne m]

/-- **Quantum fingerprint of a binary word.** For a nonempty codeword $x$ of length $m$,
prepare the normalized superposition $m^{-1/2}\sum_i|i\rangle|x_i\rangle$. Each coordinate
$i$ contributes a single basis label with positive amplitude $1/\sqrt m$. Nonmatching bit
labels have amplitude zero.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, §2, (1), p. 3](https://arxiv.org/pdf/quant-ph/0102001v1#page=3). -/
def fingerprint {m : ℕ} [NeZero m] (x : Fin m → Qubit) : Ket (Fin m × Qubit) where
  vec p := if p.2 = x p.1 then (((Real.sqrt m)⁻¹ : ℝ) : ℂ) else 0
  normalized' := by exact (fp x).normalized'

private lemma agreement {m : ℕ} [NeZero m] (x y : Fin m → Qubit) :
    Braket.dot ((fp x) : Bra _) (fp y) = (1 - (hammingDist x y : ℝ) / m : ℝ) := by
  rw [Braket.dot, Fintype.sum_prod_type]
  trans ∑ i, (1 - if x i ≠ y i then 1 else 0) * (m : ℂ)⁻¹
  · refine sum_congr rfl fun i _ ↦ ?_
    simp only [Bra.eq_conj, Ket.apply, fp, apply_ite (starRingEnd ℂ), map_zero, ite_mul,
      zero_mul, Fintype.sum_ite_eq']
    by_cases h : x i = y i <;> simp [h, ← sq, ← Complex.ofReal_pow, ck2]
  · rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_boole]
    simp [hammingDist, sub_mul, div_eq_mul_inv, NeZero.ne m]

private lemma exactProb {m : ℕ} [NeZero m] (x y : Fin m → Qubit) (t : ℕ) :
    allZero t (fp x) (fp y) = ((1 + (1 - (hammingDist x y : ℝ) / m) ^ 2) / 2) ^ t := by
  rw [independent, accept, agreement, Complex.normSq_ofReal, pow_two]

private lemma bound {m : ℕ} [NeZero m] (x y : Fin m → Qubit) (t : ℕ) (δ : ℝ)
    (hδ : δ * m ≤ hammingDist x y) :
    allZero t (fp x) (fp y) ≤ ((1 + (1 - δ) ^ 2) / 2) ^ t := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hd : (hammingDist x y : ℝ) ≤ m := by
    exact_mod_cast hammingDist_le_card_fintype.trans_eq (Fintype.card_fin m)
  rw [exactProb]
  gcongr
  · exact sub_nonneg.mpr ((div_le_one hm).mpr hd)
  · exact (le_div_iff₀ hm).mpr hδ

/-- **Fingerprint overlap and size.** For length-$m$ binary words $x,y$ with $m>0$, the
inner product of their indexed-bit fingerprints is $1-d/m$, where $d$ is their Hamming
distance. The fingerprint has $2m$ basis labels, so it fits in $1+\lceil\log_2 m\rceil$
qubits, including when $m$ is not a power of two.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, §2, (1), p. 3](https://arxiv.org/pdf/quant-ph/0102001v1#page=3).
The exact agreement count and the rounded dimension bound are derived here. -/
theorem fingerprint_overlap {m : ℕ} [NeZero m] (x y : Fin m → Qubit) :
    Braket.dot ((fingerprint x) : Bra _) (fingerprint y) = (1 - (hammingDist x y : ℝ) / m : ℝ) ∧
      Fintype.card (Fin m × Qubit) = 2 * m ∧ 2 * m ≤ 2^(Nat.clog 2 m + 1) := by
  refine ⟨agreement x y, by simp [Qubit, Nat.mul_comm], ?_⟩
  rw [pow_succ, Nat.mul_comm 2 m]; exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog (by decide) m)

/-- **Equality testing with a binary code.** Let $E$ assign a length-$m$ word to each input,
with $m>0$. All $t$ independent tests accept for equal inputs. For any pair at encoded
Hamming distance $d$, the exact acceptance probability is $((1+(1-d/m)^2)/2)^t$. If distinct
inputs have distance at least $\Delta m$ with $0<\Delta\le1$, the false-acceptance probability
is bounded by $((1+(1-\Delta)^2)/2)^t$, a bound tending to zero as $t$ increases.

Source: H. Buhrman, R. Cleve, J. Watrous and R. de Wolf, *Quantum Fingerprinting*,
Phys. Rev. Lett. 87 (2001), 167902, [DOI](https://doi.org/10.1103/PhysRevLett.87.167902), read in
[arXiv:quant-ph/0102001v1, Fig. 1, p. 4](https://arxiv.org/pdf/quant-ph/0102001v1#page=4),
and §4, p. 5.
The paper bounds agreement; here $\Delta$ is the relative distance. The exact
pair-dependent formula and the zero-test boundary case are proved here. -/
theorem equality_test {α : Type*} {m : ℕ} [NeZero m] (E : α → Fin m → Qubit) (t : ℕ) :
    (∀ x, parallelAcceptance t (fingerprint (E x)) (fingerprint (E x)) = 1) ∧
    (∀ x y, parallelAcceptance t (fingerprint (E x)) (fingerprint (E y)) =
      ((1 + (1 - (hammingDist (E x) (E y) : ℝ) / m)^2) / 2)^t) ∧
    ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 → (∀ x y, x ≠ y → Δ * m ≤ hammingDist (E x) (E y)) →
      (∀ x y, x ≠ y → parallelAcceptance t (fingerprint (E x)) (fingerprint (E y)) ≤
        ((1 + (1 - Δ)^2) / 2)^t) ∧
      Filter.Tendsto (fun u : ℕ ↦ ((1 + (1 - Δ)^2) / 2)^u) Filter.atTop (nhds 0) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ exactProb (E x) (E y) t, ?_⟩
  · change allZero t (fp (E x)) (fp (E x)) = 1; rw [exactProb]; norm_num
  · intro Δ hpos hu hd; refine ⟨fun x y he ↦ bound (E x) (E y) t Δ (hd x y he), ?_⟩
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    nlinarith [mul_pos hpos (show 0 < 2 - Δ by linarith)]

end QuantumFingerprint
