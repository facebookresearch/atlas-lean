/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingBogoliubov
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Tactic.NoncommRing

/-!
# Canonical occupation projectors of the quantum Ising chain

## i. Overview

The Bogoliubov operators act on the original finite-qubit computational basis.
Products of their number and vacancy projections give all canonical occupation
states. Canonical Majorana flips provide the exact trace calculation, including
zero energies, exceptional momenta and arbitrary signed coupling and field.

## ii. Key results

* `number_commute`: the canonical number projections commute.
* `modeFlip_number`: a canonical flip exchanges occupancy and vacancy.
* `occupationProjector_trace`: fixing a mode halves the matrix trace.
* `occupationProjector_full_rank`: each full configuration has a one-dimensional range.
* `occupationProjector_orthogonal`, `occupationProjector_sum`: the configurations give
  mutually orthogonal projections resolving the identity of the qubit space.
* `bogoliubovHamiltonian_occupationProjector`, `bogoliubovHamiltonian_spectral_resolution`:
  the canonical Hamiltonian has the complete rank-one occupation resolution.

Equal occupation energies are retained as distinct configuration projections.
Both boundary choices act on the same original qubit space. Selecting their
physical spin parity configurations and deriving the spin thermal trace are
further results; the unrestricted canonical spectra are not combined here.

## iii. Table of contents

* A. Number projections and canonical Majorana flips.
* B. Selected occupations and joint projection traces.
* C. Orthogonality, rank and resolution of the identity.
* D. The canonical many-body energy resolution.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro,
*The quantum Ising chain for beginners* (§3, (62)–(64), p. 15;
physical parity and thermal traces, (280)–(291), pp. 66–67)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingOccupations

open QuantumIsingJordanWigner QuantumIsingBogoliubov

variable {N : ℕ} [NeZero N]

/-! ## A. Number projections and canonical Majorana flips -/

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. This defines n_k = γ_k†γ_k. -/
noncomputable def number (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  (bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. This defines v_k = I−γ_k†γ_k. -/
noncomputable def vacancy (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  1 - number J h odd k

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. This defines the canonical Majorana flip F_k. -/
noncomputable def modeFlip (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  bogoliubovAnnihilation J h odd k + (bogoliubovAnnihilation J h odd k).conjTranspose

private lemma creation_nilpotent (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovAnnihilation J h odd k).conjTranspose *
      (bogoliubovAnnihilation J h odd k).conjTranspose = 0 := by
  have hc := congrArg Matrix.conjTranspose (bogoliubov_nilpotent J h odd k)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using hc

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For every label k, n_k²=n_k. CAR and Pauli exclusion give this projection identity
for signed or zero J,h and all exceptional momenta. -/
theorem number_idempotent (J h : ℝ) (odd : Bool) (k : ZMod N) :
    number J h odd k * number J h odd k = number J h odd k := by
  let c := bogoliubovAnnihilation J h odd k
  have hc : c * c.conjTranspose = 1 - c.conjTranspose * c :=
    eq_sub_of_add_eq (bogoliubov_car J h odd k)
  calc
    _ = c.conjTranspose * (c * c.conjTranspose) * c := by
      dsimp [number, c]
      noncomm_ring
    _ = c.conjTranspose * (1 - c.conjTranspose * c) * c := by rw [hc]
    _ = c.conjTranspose * c - (c.conjTranspose * c.conjTranspose) * (c * c) := by
      noncomm_ring
    _ = number J h odd k := by
      rw [show c * c = 0 from bogoliubov_nilpotent J h odd k]
      simp [number, c]

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For every label k, n_k†=n_k. This finite-matrix adjoint identity is derived here
in every chart. -/
theorem number_hermitian (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (number J h odd k).conjTranspose = number J h odd k := by
  simp only [number, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For every label k, F_k†=F_k. This finite-matrix adjoint identity is derived here
in every chart. -/
lemma modeFlip_hermitian (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (modeFlip J h odd k).conjTranspose = modeFlip J h odd k := by
  simp only [modeFlip, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For every label k, F_k²=I. CAR and Pauli exclusion give the involution, including
zero energy and self-inverse momenta. -/
theorem modeFlip_involution (J h : ℝ) (odd : Bool) (k : ZMod N) :
    modeFlip J h odd k * modeFlip J h odd k = 1 := by
  let c := bogoliubovAnnihilation J h odd k
  calc
    _ = c * c + c.conjTranspose * c.conjTranspose +
        (c * c.conjTranspose + c.conjTranspose * c) := by
      dsimp [modeFlip, c]
      noncomm_ring
    _ = 1 := by
      rw [show c * c = 0 from bogoliubov_nilpotent J h odd k,
        show c.conjTranspose * c.conjTranspose = 0 from creation_nilpotent J h odd k,
        show c * c.conjTranspose + c.conjTranspose * c = 1 from bogoliubov_car J h odd k]
      simp


private lemma commute_two_of_anticommute {A : Type*} [Ring A] (a b c : A)
    (hab : a * b = -(b * a)) (hac : a * c = -(c * a)) :
    Commute a (b * c) := by
  change a * (b * c) = (b * c) * a
  calc
    _ = (a * b) * c := by noncomm_ring
    _ = -(b * a) * c := by rw [hab]
    _ = -b * (a * c) := by noncomm_ring
    _ = -b * -(c * a) := by rw [hac]
    _ = (b * c) * a := by noncomm_ring

private lemma annihilation_number_commute (J h : ℝ) (odd : Bool) (k l : ZMod N)
    (hkl : k ≠ l) : Commute (bogoliubovAnnihilation J h odd k) (number J h odd l) := by
  apply commute_two_of_anticommute
  · apply eq_neg_iff_add_eq_zero.mpr
    simpa only [hkl, ite_false] using bogoliubov_all_car J h odd k l
  · exact eq_neg_iff_add_eq_zero.mpr (bogoliubov_all_anticommute J h odd k l)

private lemma creation_number_commute (J h : ℝ) (odd : Bool) (k l : ZMod N)
    (hkl : k ≠ l) :
    Commute (bogoliubovAnnihilation J h odd k).conjTranspose (number J h odd l) := by
  apply commute_two_of_anticommute
  · exact eq_neg_iff_add_eq_zero.mpr (bogoliubov_all_creation_car J h odd k l)
  · apply eq_neg_iff_add_eq_zero.mpr
    simpa only [hkl.symm, ite_false, add_comm] using bogoliubov_all_car J h odd l k

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For all labels k,l, n_k n_l=n_l n_k, including k=l. This canonical occupation
identity is derived here in every chart. -/
theorem number_commute (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    Commute (number J h odd k) (number J h odd l) := by
  by_cases hkl : k = l
  · subst l
    exact Commute.refl _
  · exact (creation_number_commute J h odd k l hkl).mul_left
      (annihilation_number_commute J h odd k l hkl)

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For distinct labels k≠l, F_k n_l=n_l F_k: a flip preserves the other occupation.
This finite-matrix identity is derived here. -/
lemma modeFlip_number_commute (J h : ℝ) (odd : Bool) (k l : ZMod N)
    (hkl : k ≠ l) : Commute (modeFlip J h odd k) (number J h odd l) :=
  (annihilation_number_commute J h odd k l hkl).add_left
    (creation_number_commute J h odd k l hkl)

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For every label k, F_k n_k=V_k F_k: the canonical flip exchanges its own occupied
and vacant subspaces. This identity is derived here in every chart. -/
theorem modeFlip_number (J h : ℝ) (odd : Bool) (k : ZMod N) :
    modeFlip J h odd k * number J h odd k =
      vacancy J h odd k * modeFlip J h odd k := by
  let c := bogoliubovAnnihilation J h odd k
  have hc : c * c.conjTranspose = 1 - c.conjTranspose * c :=
    eq_sub_of_add_eq (bogoliubov_car J h odd k)
  have ha := creation_nilpotent J h odd k
  have hn := bogoliubov_nilpotent J h odd k
  change (c + c.conjTranspose) * (c.conjTranspose * c) =
    (1 - c.conjTranspose * c) * (c + c.conjTranspose)
  calc
    _ = (c * c.conjTranspose) * c + (c.conjTranspose * c.conjTranspose) * c := by
      noncomm_ring
    _ = c := by
      rw [hc, show c.conjTranspose * c.conjTranspose = 0 from ha]
      rw [sub_mul, one_mul, Matrix.mul_assoc,
        show c * c = 0 from hn, mul_zero, sub_zero, zero_mul, add_zero]
    _ = _ := by
      symm
      calc
        _ = c + c.conjTranspose - c.conjTranspose * (c * c) -
            (c.conjTranspose * c) * c.conjTranspose := by noncomm_ring
        _ = c + c.conjTranspose - (c.conjTranspose * c) * c.conjTranspose := by
          rw [show c * c = 0 from hn]
          simp
        _ = c + c.conjTranspose - c.conjTranspose * (1 - c.conjTranspose * c) := by
          rw [Matrix.mul_assoc, hc]
        _ = c + (c.conjTranspose * c.conjTranspose) * c := by noncomm_ring
        _ = c := by rw [show c.conjTranspose * c.conjTranspose = 0 from ha]; simp

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For every label k and arbitrary operator matrix X, tr(F_k X F_k)=tr(X), with the
ordinary finite-dimensional complex matrix trace. This involution-conjugation identity is
derived here. -/
lemma trace_modeFlip_conjugation (J h : ℝ) (odd : Bool) (k : ZMod N) (X : Operator N) :
    Matrix.trace (modeFlip J h odd k * X * modeFlip J h odd k) = Matrix.trace X := by
  rw [Matrix.trace_mul_cycle, modeFlip_involution, one_mul]


/-! ## B. Selected occupations and joint projection traces -/

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For a bit b, the selected operator S_k(b) is γ_k†γ_k when b=true and I−γ_k†γ_k when
b=false. -/
noncomputable def selected (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) : Operator N :=
  if b then number J h odd k else vacancy J h odd k

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For every label k
and bit b, S_k(b)²=S_k(b). This projection identity is derived here for both choices. -/
lemma selected_idempotent (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    selected J h odd k b * selected J h odd k b = selected J h odd k b := by
  cases b
  · change (1 - number J h odd k) * (1 - number J h odd k) = 1 - number J h odd k
    calc
      _ = 1 - number J h odd k +
          (number J h odd k * number J h odd k - number J h odd k) := by noncomm_ring
      _ = _ := by rw [number_idempotent]; simp
  · exact number_idempotent J h odd k

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For every label k
and bit b, S_k(b)+S_k(!b)=I, where !b is Boolean complement. This identity is derived here. -/
lemma selected_add_complement (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    selected J h odd k b + selected J h odd k (!b) = 1 := by
  cases b <;> dsimp [selected, vacancy] <;> noncomm_ring

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For all labels
k,l and bits b,d, S_k(b)S_l(d)=S_l(d)S_k(b), including equal labels. This identity is derived
here. -/
lemma selected_commute (J h : ℝ) (odd : Bool) (k l : ZMod N) (b d : Bool) :
    Commute (selected J h odd k b) (selected J h odd l d) := by
  have hc := (number_commute J h odd k l).eq
  change selected J h odd k b * selected J h odd l d =
    selected J h odd l d * selected J h odd k b
  cases b <;> cases d <;> dsimp [selected, vacancy]
  · simp only [mul_sub, sub_mul, one_mul, mul_one]
    rw [hc]
    noncomm_ring
  · simp only [mul_sub, sub_mul, one_mul, mul_one]
    rw [hc]
  · simp only [mul_sub, sub_mul, one_mul, mul_one]
    rw [hc]
  · exact hc

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For every label k
and bit b, F_k S_k(b)=S_k(!b)F_k. This occupancy-exchange identity is derived here. -/
lemma modeFlip_selected (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    modeFlip J h odd k * selected J h odd k b =
      selected J h odd k (!b) * modeFlip J h odd k := by
  cases b
  · change modeFlip J h odd k * (1 - number J h odd k) =
      number J h odd k * modeFlip J h odd k
    calc
      _ = modeFlip J h odd k - modeFlip J h odd k * number J h odd k := by noncomm_ring
      _ = modeFlip J h odd k - vacancy J h odd k * modeFlip J h odd k := by
        rw [modeFlip_number]
      _ = _ := by dsimp [vacancy]; noncomm_ring
  · exact modeFlip_number J h odd k

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For distinct
labels k≠l and any bit b, F_k S_l(b)=S_l(b)F_k. This preservation of another selected occupation
is derived here. -/
lemma modeFlip_selected_commute (J h : ℝ) (odd : Bool) (k l : ZMod N)
    (hkl : k ≠ l) (b : Bool) :
    Commute (modeFlip J h odd k) (selected J h odd l b) := by
  have hc := (modeFlip_number_commute J h odd k l hkl).eq
  cases b
  · change modeFlip J h odd k * (1 - number J h odd l) =
      (1 - number J h odd l) * modeFlip J h odd k
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    rw [hc]
  · exact modeFlip_number_commute J h odd k l hkl

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For a finite subset s of ZMod N and σ : ZMod N → Bool, P_(s,σ) = ∏_{k∈s} (n_k if
σ_k=true, otherwise I−n_k). The selected factors commute, so the product has no ordering choice.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
noncomputable def occupationProjector (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) : Operator N :=
  s.noncommProd (fun k => selected J h odd k (config k))
    (fun k _ l _ _ => selected_commute J h odd k l (config k) (config l))

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For a finite set
s of labels ZMod N and σ : ZMod N → Bool, let P_(s,σ)=∏_{k∈s} S_k(σ_k); the selected factors
commute and the empty product is I. For every σ, P_(∅,σ)=I. This empty-product identity is
derived here. -/
@[simp]
lemma occupationProjector_empty (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    occupationProjector J h odd ∅ config = 1 := by rfl

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For a finite set
s of labels ZMod N and σ : ZMod N → Bool, let P_(s,σ)=∏_{k∈s} S_k(σ_k); the selected factors
commute and the empty product is I. If k∉s, then P_(insert k s,σ)=S_k(σ_k)P_(s,σ). This
finite-product identity is derived here. -/
lemma occupationProjector_insert (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (k : ZMod N) (hk : k ∉ s) (config : ZMod N → Bool) :
    occupationProjector J h odd (insert k s) config =
      selected J h odd k (config k) * occupationProjector J h odd s config := by
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ hk

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For a finite set
s of labels ZMod N and σ : ZMod N → Bool, let P_(s,σ)=∏_{k∈s} S_k(σ_k); the selected factors
commute and the empty product is I. For every label k and bit b, S_k(b)P_(s,σ)=P_(s,σ)S_k(b),
whether k∈s or not. This finite-product identity is derived here. -/
lemma selected_occupationProjector_commute (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (k : ZMod N) (b : Bool) (config : ZMod N → Bool) :
    Commute (selected J h odd k b) (occupationProjector J h odd s config) := by
  exact Finset.noncommProd_commute _ _ _ _
    (fun l _ => selected_commute J h odd k l b (config l))

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For a finite set
s of labels ZMod N and σ : ZMod N → Bool, let P_(s,σ)=∏_{k∈s} S_k(σ_k); the selected factors
commute and the empty product is I. If k∉s, then F_k P_(s,σ)=P_(s,σ)F_k: the flip preserves the
joint projection on other labels. This identity is derived here. -/
lemma modeFlip_occupationProjector_commute (J h : ℝ) (odd : Bool)
    (s : Finset (ZMod N)) (k : ZMod N) (hk : k ∉ s) (config : ZMod N → Bool) :
    Commute (modeFlip J h odd k) (occupationProjector J h odd s config) := by
  exact Finset.noncommProd_commute _ _ _ _
    (fun l hl => modeFlip_selected_commute J h odd k l
      (ne_of_mem_of_not_mem hl hk).symm (config l))

private lemma selected_trace_half (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool)
    (P : Operator N) (hP : Commute (modeFlip J h odd k) P) :
    Matrix.trace (selected J h odd k b * P) = Matrix.trace P / 2 := by
  have he : Matrix.trace (selected J h odd k b * P) =
      Matrix.trace (selected J h odd k (!b) * P) := by
    calc
      _ = Matrix.trace (modeFlip J h odd k *
          (selected J h odd k b * P) * modeFlip J h odd k) :=
        (trace_modeFlip_conjugation J h odd k _).symm
      _ = Matrix.trace (selected J h odd k (!b) * P) := by
        congr 1
        calc
          _ = (modeFlip J h odd k * selected J h odd k b) * P *
              modeFlip J h odd k := by noncomm_ring
          _ = (selected J h odd k (!b) * modeFlip J h odd k) * P *
              modeFlip J h odd k := by rw [modeFlip_selected]
          _ = selected J h odd k (!b) * (modeFlip J h odd k * P) *
              modeFlip J h odd k := by noncomm_ring
          _ = selected J h odd k (!b) * (P * modeFlip J h odd k) *
              modeFlip J h odd k := by rw [hP.eq]
          _ = selected J h odd k (!b) * P *
              (modeFlip J h odd k * modeFlip J h odd k) := by noncomm_ring
          _ = _ := by rw [modeFlip_involution, mul_one]
  have ht : Matrix.trace P = Matrix.trace (selected J h odd k b * P) +
      Matrix.trace (selected J h odd k (!b) * P) := by
    rw [← Matrix.trace_add, ← add_mul, selected_add_complement, one_mul]
  rw [← he] at ht
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
  calc
    _ = Matrix.trace (selected J h odd k b * P) +
        Matrix.trace (selected J h odd k b * P) := by ring
    _ = Matrix.trace P := ht.symm

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For a finite set s of ZMod N and σ : ZMod N → Bool, P_(s,σ) = ∏_{k∈s} (n_k if
σ_k=true, otherwise I−n_k) has tr(P_(s,σ)) = tr(I)/2^|s|.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
theorem occupationProjector_trace (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) :
    Matrix.trace (occupationProjector J h odd s config) =
      Matrix.trace (1 : Operator N) / (2 : ℂ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [occupationProjector_insert J h odd s k hk config,
      selected_trace_half J h odd k (config k) _
        (modeFlip_occupationProjector_commute J h odd s k hk config), ih,
      Finset.card_insert_of_notMem hk, pow_succ, div_div]

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For σ : ZMod N → Bool define P_σ = ∏_k (n_k if σ_k=true, otherwise I−n_k). The
commuting factors are multiplied over all k : ZMod N. The matrix trace satisfies tr(P_σ)=1.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
theorem occupationProjector_full_trace (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    Matrix.trace (occupationProjector J h odd Finset.univ config) = 1 := by
  rw [occupationProjector_trace, Matrix.trace_one]
  simp [QuantumIsingJordanWigner.Basis, Nat.cast_pow]


/-! ## C. Orthogonality, rank and resolution of the identity -/

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For every label k
and bit b, S_k(b)†=S_k(b). This adjoint identity is derived here for both selected occupations. -/
lemma selected_hermitian (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    (selected J h odd k b).conjTranspose = selected J h odd k b := by
  cases b
  · change (1 - number J h odd k).conjTranspose = 1 - number J h odd k
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, number_hermitian]
  · exact number_hermitian J h odd k

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For a finite set
s of labels ZMod N and σ : ZMod N → Bool, let P_(s,σ)=∏_{k∈s} S_k(σ_k); the selected factors
commute and the empty product is I. Then P_(s,σ)²=P_(s,σ), for every finite subset and
configuration. This joint-projection identity is derived here. -/
theorem occupationProjector_idempotent (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) :
    occupationProjector J h odd s config * occupationProjector J h odd s config =
      occupationProjector J h odd s config := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [occupationProjector_insert J h odd s k hk config]
    let F := selected J h odd k (config k)
    let P := occupationProjector J h odd s config
    have hc : Commute F P := selected_occupationProjector_commute J h odd s k (config k) config
    change (F * P) * (F * P) = F * P
    calc
      _ = F * (P * F) * P := by noncomm_ring
      _ = F * (F * P) * P := by rw [hc.eq.symm]
      _ = (F * F) * (P * P) := by noncomm_ring
      _ = F * P := by rw [show F * F = F from selected_idempotent J h odd k (config k),
                         show P * P = P from ih]

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For a finite set
s of labels ZMod N and σ : ZMod N → Bool, let P_(s,σ)=∏_{k∈s} S_k(σ_k); the selected factors
commute and the empty product is I. Then P_(s,σ)†=P_(s,σ), for every finite subset and
configuration. This joint-projection identity is derived here. -/
theorem occupationProjector_hermitian (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (config : ZMod N → Bool) :
    (occupationProjector J h odd s config).conjTranspose =
      occupationProjector J h odd s config := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [occupationProjector_insert J h odd s k hk config, Matrix.conjTranspose_mul,
      selected_hermitian, ih]
    exact (selected_occupationProjector_commute J h odd s k (config k) config).eq.symm

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For σ : ZMod N → Bool define P_σ = ∏_k (n_k if σ_k=true, otherwise I−n_k). The
commuting factors are multiplied over all k : ZMod N. P_σ ≠ 0 for every configuration σ.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
theorem occupationProjector_full_ne_zero (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    occupationProjector J h odd Finset.univ config ≠ 0 := by
  intro hz
  have ht := occupationProjector_full_trace J h odd config
  rw [hz, Matrix.trace_zero] at ht
  exact zero_ne_one ht


/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For every label k
and bit b, n_k S_k(b)=S_k(b) when b=true and 0 when b=false. This exact bit-eigenvalue identity
is derived here. -/
lemma number_selected (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    number J h odd k * selected J h odd k b =
      if b then selected J h odd k b else 0 := by
  cases b
  · change number J h odd k * (1 - number J h odd k) = 0
    rw [mul_sub, mul_one, number_idempotent, sub_self]
  · exact number_idempotent J h odd k

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For a finite set
s of labels ZMod N and σ : ZMod N → Bool, let P_(s,σ)=∏_{k∈s} S_k(σ_k); the selected factors
commute and the empty product is I. If k∈s, then S_k(σ_k)P_(s.erase k,σ)=P_(s,σ). This
factor-extraction identity is derived here. -/
lemma selected_mul_occupationProjector_erase (J h : ℝ) (odd : Bool)
    (s : Finset (ZMod N)) (k : ZMod N) (hk : k ∈ s) (config : ZMod N → Bool) :
    selected J h odd k (config k) * occupationProjector J h odd (s.erase k) config =
      occupationProjector J h odd s config := by
  exact Finset.mul_noncommProd_erase s hk (fun j => selected J h odd j (config j))
    (fun i _ j _ _ => selected_commute J h odd i j (config i) (config j))

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For a finite set
s of labels ZMod N and σ : ZMod N → Bool, let P_(s,σ)=∏_{k∈s} S_k(σ_k); the selected factors
commute and the empty product is I. If k∈s, then n_k P_(s,σ)=P_(s,σ) when σ_k=true and 0 when
σ_k=false. This simultaneous occupation-eigenvalue identity is derived here. -/
theorem number_occupationProjector (J h : ℝ) (odd : Bool) (s : Finset (ZMod N))
    (k : ZMod N) (hk : k ∈ s) (config : ZMod N → Bool) :
    number J h odd k * occupationProjector J h odd s config =
      if config k then occupationProjector J h odd s config else 0 := by
  rw [← selected_mul_occupationProjector_erase J h odd s k hk config,
    ← Matrix.mul_assoc, number_selected]
  cases config k <;> simp

/-- For N ≥ 1, real J,h and physical boundary choice q, let t=1 for odd spin parity and exp(iπ/N)
for even spin parity, λ_k=t exp(2πi k/N), p(k)=−k or −k−1 respectively, w_k=2(h−J Re λ_k)+2iJ Im
λ_k, and d_k=N⁻½∑_j t⁻ʲ exp(−2πi j k/N)c_j, with Jordan–Wigner site annihilators c_j. On the
finite complex computational function space of N qubits, put γ_k=cos(arg(w_k)/2)d_k−i
sin(arg(w_k)/2)d_p†, with arg(0)=0 and negative-real arg=π, n_k=γ_k†γ_k, V_k=I−n_k and
F_k=γ_k+γ_k†. For bits b,d, write S_k(b)=n_k when b=true and V_k when b=false. For every label k
and bit b, S_k(b)S_k(!b)=0. This complementary-projection identity is derived here. -/
lemma selected_mul_complement (J h : ℝ) (odd : Bool) (k : ZMod N) (b : Bool) :
    selected J h odd k b * selected J h odd k (!b) = 0 := by
  have hc := selected_add_complement J h odd k b
  have he : selected J h odd k (!b) = 1 - selected J h odd k b :=
    eq_sub_of_add_eq' hc
  rw [he, mul_sub, mul_one, selected_idempotent, sub_self]

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For σ : ZMod N → Bool define P_σ = ∏_k (n_k if σ_k=true, otherwise I−n_k). The
commuting factors are multiplied over all k : ZMod N. For σ ≠ τ, P_σ P_τ = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
theorem occupationProjector_orthogonal (J h : ℝ) (odd : Bool)
    (config other : ZMod N → Bool) (hne : config ≠ other) :
    occupationProjector J h odd Finset.univ config *
      occupationProjector J h odd Finset.univ other = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hb : other k = !(config k) := by cases hc : config k <;> cases ho : other k <;> simp_all
  have he := selected_mul_occupationProjector_erase J h odd Finset.univ k
    (Finset.mem_univ k) config
  have hf := selected_mul_occupationProjector_erase J h odd Finset.univ k
    (Finset.mem_univ k) other
  rw [← he, ← hf]
  let F := selected J h odd k (config k)
  let G := selected J h odd k (other k)
  let P := occupationProjector J h odd (Finset.univ.erase k) config
  let Q := occupationProjector J h odd (Finset.univ.erase k) other
  have hc : Commute G P := selected_occupationProjector_commute J h odd _ k (other k) config
  change (F * P) * (G * Q) = 0
  calc
    _ = F * (P * G) * Q := by noncomm_ring
    _ = F * (G * P) * Q := by rw [hc.eq.symm]
    _ = (F * G) * (P * Q) := by noncomm_ring
    _ = 0 := by
      have hz : F * G = 0 := by dsimp [F, G]; rw [hb, selected_mul_complement]
      rw [hz, zero_mul]


/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For σ : ZMod N → Bool define P_σ = ∏_k (n_k if σ_k=true, otherwise I−n_k). The
commuting factors are multiplied over all k : ZMod N. The complex dimension of the range of P_σ,
viewed as a linear map, is one. No spectral or nonzero-energy hypothesis is assumed.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
theorem occupationProjector_full_rank (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) :
    Module.finrank ℂ (LinearMap.range
      (occupationProjector J h odd Finset.univ config).toLin') = 1 := by
  have he : IsIdempotentElem (occupationProjector J h odd Finset.univ config).toLin' := by
    change Matrix.toLinAlgEquiv' (occupationProjector J h odd Finset.univ config) *
      Matrix.toLinAlgEquiv' (occupationProjector J h odd Finset.univ config) =
      Matrix.toLinAlgEquiv' (occupationProjector J h odd Finset.univ config)
    rw [← map_mul, occupationProjector_idempotent]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ he).trace (R := ℂ)
  rw [Matrix.trace_toLin'_eq, occupationProjector_full_trace] at ht
  exact_mod_cast ht.symm

private lemma full_projector_mul (J h : ℝ) (odd : Bool) (config other : ZMod N → Bool) :
    occupationProjector J h odd Finset.univ config *
      occupationProjector J h odd Finset.univ other =
        if config = other then occupationProjector J h odd Finset.univ config else 0 := by
  by_cases hc : config = other
  · subst other
    simpa only [ite_true] using occupationProjector_idempotent J h odd Finset.univ config
  · simpa only [hc, ite_false] using occupationProjector_orthogonal J h odd config other hc

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For σ : ZMod N → Bool define P_σ = ∏_k (n_k if σ_k=true, otherwise I−n_k). The
commuting factors are multiplied over all k : ZMod N. The sum over all σ : ZMod N → Bool
satisfies ∑_σ P_σ = I.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
theorem occupationProjector_sum (J h : ℝ) (odd : Bool) :
    (∑ config : ZMod N → Bool, occupationProjector J h odd Finset.univ config) = 1 := by
  let S : Operator N := ∑ config : ZMod N → Bool, occupationProjector J h odd Finset.univ config
  have hs : S * S = S := by
    dsimp [S]
    simp only [Finset.sum_mul, Finset.mul_sum, full_projector_mul]
    simp
  have hi : (1 - S) * (1 - S) = 1 - S := by
    calc
      _ = 1 - S + (S * S - S) := by noncomm_ring
      _ = _ := by rw [hs]; simp
  have he : IsIdempotentElem (1 - S).toLin' := by
    change Matrix.toLinAlgEquiv' (1 - S) * Matrix.toLinAlgEquiv' (1 - S) =
      Matrix.toLinAlgEquiv' (1 - S)
    rw [← map_mul, hi]
  have ht : Matrix.trace (1 - S) = 0 := by
    simp [S, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_sum,
      occupationProjector_full_trace, QuantumIsingJordanWigner.Basis, Nat.cast_pow]
  have hz : (1 - S).toLin' = 0 :=
    LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he
      (by rw [Matrix.trace_toLin'_eq]; exact ht)
  have hm : (1 : Operator N) - S = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_zero]
    exact hz
  exact (sub_eq_zero.mp hm).symm

/-! ## D. The canonical many-body energy resolution -/

/-- For N ≥ 1, real J,h, spin parity q and σ : ZMod N → Bool, the many-body energy is E_q(σ) =
∑_{k:σ_k=true} ε_k − ½∑_k ε_k. Here ε_k = 2√((h−J cos κ_k)²+J² sin² κ_k), with κ_k = 2πk/N for
odd spin parity and (2k+1)π/N for even spin parity.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (64), p. 15)][mbeng2024quantumIsing].

The source uses even lengths and J > 0. The energy formula for odd lengths and
arbitrary real J,h is defined here. -/
noncomputable def occupationEnergy (J h : ℝ) (odd : Bool) (config : ZMod N → Bool) : ℝ :=
  (∑ k : ZMod N, if config k then bandEnergy J h odd k else 0) -
    (1 / 2 : ℝ) * ∑ k : ZMod N, bandEnergy J h odd k

/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For σ : ZMod N → Bool define P_σ = ∏_k (n_k if σ_k=true, otherwise I−n_k). The
commuting factors are multiplied over all k : ZMod N. With H_q = ∑_k ε_k γ_k†γ_k − ½(∑_k ε_k)I,
the equality is H_q P_σ = E_q(σ) P_σ. Here ε_k = 2√((h−J cos κ_k)²+J² sin² κ_k), κ_k = 2πk/N for
odd spin parity and (2k+1)π/N for even spin parity, and E_q(σ) = ∑_{k:σ_k=true} ε_k − ½∑_k ε_k.

Spin parity must still be imposed to select the spin Hamiltonian spectrum.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
theorem bogoliubovHamiltonian_occupationProjector (J h : ℝ) (odd : Bool)
    (config : ZMod N → Bool) :
    bogoliubovHamiltonian J h odd * occupationProjector J h odd Finset.univ config =
      (occupationEnergy J h odd config : ℂ) •
        occupationProjector J h odd Finset.univ config := by
  have hn (k : ZMod N) : number J h odd k *
      occupationProjector J h odd Finset.univ config =
        if config k then occupationProjector J h odd Finset.univ config else 0 :=
    number_occupationProjector J h odd Finset.univ k (Finset.mem_univ k) config
  have hi (k : ZMod N) : (bandEnergy J h odd k : ℂ) •
      (number J h odd k * occupationProjector J h odd Finset.univ config) =
        ((if config k then bandEnergy J h odd k else 0 : ℝ) : ℂ) •
          occupationProjector J h odd Finset.univ config := by
    rw [hn]
    cases config k <;> simp
  change ((∑ k : ZMod N, (bandEnergy J h odd k : ℂ) • number J h odd k) -
    (1 / 2 : ℂ) • (∑ k : ZMod N, (bandEnergy J h odd k : ℂ)) • (1 : Operator N)) * _ = _
  simp only [sub_mul, Finset.sum_mul, Matrix.smul_mul, one_mul, hi]
  rw [← Finset.sum_smul]
  simp only [occupationEnergy, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  module


/-- For N ≥ 1, real J,h and spin-parity sector q, let γ_k be the Bogoliubov annihilator of momentum
label k : ZMod N on the N-qubit computational space. Put n_k = γ_k†γ_k, v_k = I−n_k and F_k =
γ_k+γ_k†. For σ : ZMod N → Bool define P_σ = ∏_k (n_k if σ_k=true, otherwise I−n_k). The
commuting factors are multiplied over all k : ZMod N. With H_q = ∑_k ε_k γ_k†γ_k − ½(∑_k ε_k)I,
the complete equality is H_q = ∑_σ E_q(σ) P_σ. Here ε_k = 2√((h−J cos κ_k)²+J² sin² κ_k), κ_k =
2πk/N for odd spin parity and (2k+1)π/N for even spin parity, and E_q(σ) = ∑_{k:σ_k=true} ε_k −
½∑_k ε_k.

Equal energies keep separate configuration projectors. Rank one is proved separately.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. The configuration projectors and these
consequences on the spin space, for every positive length and both sectors, are derived here. -/
theorem bogoliubovHamiltonian_spectral_resolution (J h : ℝ) (odd : Bool) :
    bogoliubovHamiltonian J h odd =
      ∑ config : ZMod N → Bool, (occupationEnergy J h odd config : ℂ) •
        occupationProjector J h odd Finset.univ config := by
  calc
    _ = bogoliubovHamiltonian J h odd *
        (∑ config : ZMod N → Bool, occupationProjector J h odd Finset.univ config) := by
      rw [occupationProjector_sum, mul_one]
    _ = ∑ config : ZMod N → Bool, bogoliubovHamiltonian J h odd *
        occupationProjector J h odd Finset.univ config := Finset.mul_sum _ _ _
    _ = _ := by simp only [bogoliubovHamiltonian_occupationProjector]

end PhyslibExt.CondensedMatter.QuantumIsingOccupations
