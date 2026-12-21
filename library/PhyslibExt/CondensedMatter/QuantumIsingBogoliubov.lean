/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.QuantumIsingFourier
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Tactic.Module

/-!
# Bogoliubov operators of the quantum Ising chain

## i. Overview

The operators act on the original finite-qubit computational basis. Each pair
of opposite Fourier momenta admits a canonical mixing of annihilation and
creation. Half of the argument of its complex band vector supplies normalized
coefficients, including zero energy and the negative-real-axis chart.

## ii. Key results

* `mixing_normalization`: the Bogoliubov coefficients are normalized.
* `energy_cos_coordinate`, `energy_sin_coordinate`: the coefficients recover
  both coordinates of the physical band vector, without nonzero hypotheses.
* `bandEnergy_eq`: the Ising dispersion for arbitrary signed coupling and field.
* `bogoliubov_all_car`, `bogoliubov_all_anticommute`, `bogoliubov_all_creation_car`:
  all canonical CAR on the original finite-qubit space, including self-inverse momenta.
* `paired_occupation_energy`: the opposite-momentum energy in canonical occupations.
* `spin_hamiltonian_bogoliubov`: the complete spin Hamiltonian has the canonical
  occupation form after projection to either physical parity sector, for every `N ≥ 2`.

No nonzero-energy, distinct-momentum or even-length hypothesis is needed for the
canonical operators. The one-site physical self-bond is covered separately by the
Fourier dependency. Physical parity state counts, many-body energy multiplicities
and thermal traces remain further results.

## iii. Table of contents

* A. Physical band energy and normalized mixing coefficients.
* B. Fourier-mode Bogoliubov operators.
* C. Canonical CAR, exceptional momenta and physical dispersion.
* D. Complete Hamiltonian reconstruction and physical parity.

## iv. References

[G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (48)–(64), pp. 14–15)][mbeng2024quantumIsing].
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.CondensedMatter.QuantumIsingBogoliubov

open QuantumIsingJordanWigner QuantumIsingFourier

variable {N : ℕ} [NeZero N]

/-! ## A. Physical band energy and normalized mixing coefficients -/

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. This defines the complex band vector w_k.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (46)–(48), pp. 13–14)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). The band-vector
formula for odd lengths and arbitrary real J,h is defined here, including zero and
negative-real-axis band vectors. -/
noncomputable def bandVector (J h : ℝ) (odd : Bool) (k : ZMod N) : ℂ :=
  (2 * (h - J * (modePhase odd k).re) : ℝ) +
    (2 * J * (modePhase odd k).im : ℝ) * Complex.I

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. The nonnegative band energy is ε_k = |w_k|.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55), p. 15)][mbeng2024quantumIsing].

For J > 0 this norm agrees with (55). The norm formula for arbitrary real J, including zero and
negative J, and the physical momenta for odd lengths are derived here; the source uses even
lengths. -/
noncomputable def bandEnergy (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  ‖bandVector J h odd k‖

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. The real annihilation coefficient is u_k = cos(arg(w_k)/2). Lean uses arg(0)=0 and arg of a
negative real number equal to π.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), p. 15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths,
arbitrary real J,h and the zero/negative-axis charts are extended here. -/
noncomputable def mixingCos (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  Real.cos ((bandVector J h odd k).arg / 2)

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. The real coefficient v_k = sin(arg(w_k)/2) gives the imaginary creation amplitude −i v_k.
Lean uses arg(0)=0 and negative-real arg=π.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), p. 15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths,
arbitrary real J,h and the zero/negative-axis charts are extended here. -/
noncomputable def mixingSin (J h : ℝ) (odd : Bool) (k : ZMod N) : ℝ :=
  Real.sin ((bandVector J h odd k).arg / 2)

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. Then u_k²+v_k²=1, including zero energy and the negative-real-axis chart.
This trigonometric identity is derived here. -/
lemma mixing_normalization (J h : ℝ) (odd : Bool) (k : ZMod N) :
    mixingCos J h odd k ^ 2 + mixingSin J h odd k ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. Then ε_k(u_k²−v_k²)=Re w_k. This polar-coordinate identity is derived here
without a nonzero-energy or nonsingular-chart hypothesis. -/
lemma energy_cos_coordinate (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k *
      (mixingCos J h odd k ^ 2 - mixingSin J h odd k ^ 2) =
        (bandVector J h odd k).re := by
  let w := bandVector J h odd k
  change ‖w‖ * (Real.cos (w.arg / 2) ^ 2 - Real.sin (w.arg / 2) ^ 2) = w.re
  calc
    _ = ‖w‖ * Real.cos w.arg := by
      congr 1
      have ha : w.arg = w.arg / 2 + w.arg / 2 := by ring
      conv_rhs => rw [ha, Real.cos_add]
      ring
    _ = _ := Complex.norm_mul_cos_arg w

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. Then ε_k(2u_k v_k)=Im w_k. This polar-coordinate identity is derived here
without a nonzero-energy or nonsingular-chart hypothesis. -/
lemma energy_sin_coordinate (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k * (2 * mixingCos J h odd k * mixingSin J h odd k) =
      (bandVector J h odd k).im := by
  let w := bandVector J h odd k
  change ‖w‖ * (2 * Real.cos (w.arg / 2) * Real.sin (w.arg / 2)) = w.im
  calc
    _ = ‖w‖ * Real.sin w.arg := by
      congr 1
      have ha : w.arg = w.arg / 2 + w.arg / 2 := by ring
      conv_rhs => rw [ha, Real.sin_add]
      ring
    _ = _ := Complex.norm_mul_sin_arg w

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. The norm energy satisfies ε_k ≥ 0, including degenerate modes and signed or
zero J. This norm consequence is derived here. -/
lemma bandEnergy_nonneg (J h : ℝ) (odd : Bool) (k : ZMod N) :
    0 ≤ bandEnergy J h odd k := norm_nonneg _

/-! ## B. Fourier-mode Bogoliubov operators -/

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. The Bogoliubov annihilator is γ_k = u_k c̃_k − i v_k c̃_p†.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62), p. 15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths,
arbitrary real J,h, zero energy and the negative-real-axis chart are derived here. -/
noncomputable def bogoliubovAnnihilation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    Operator N :=
  (mixingCos J h odd k : ℂ) • fourierAnnihilation (boundaryTwist N odd) k -
    (Complex.I * (mixingSin J h odd k : ℂ)) •
      fourierCreation (boundaryTwist N odd) (partner odd k)

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. The paired annihilator is η_k = u_k c̃_p + i v_k c̃_k†, using
the coefficients at k.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62), p. 15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths,
arbitrary real J,h, zero energy and the negative-real-axis chart are derived here. -/
noncomputable def bogoliubovPartner (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  (mixingCos J h odd k : ℂ) •
    fourierAnnihilation (boundaryTwist N odd) (partner odd k) +
    (Complex.I * (mixingSin J h odd k : ℂ)) • fourierCreation (boundaryTwist N odd) k

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. On the finite complex computational function space of N qubits, write d_k =
N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N)c_j for the Fourier transform of Jordan–Wigner site annihilators, γ_k
= u_k d_k−i v_k d_p†, and η_k = u_k d_p+i v_k d_k†, using coefficients at k. Conjugate transpose
gives γ_k† = u_k d_k†+i v_k d_p. This finite-matrix identity is derived here in every chart. -/
lemma bogoliubov_adjoint (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovAnnihilation J h odd k).conjTranspose =
      (mixingCos J h odd k : ℂ) • fourierCreation (boundaryTwist N odd) k +
        (Complex.I * (mixingSin J h odd k : ℂ)) •
          fourierAnnihilation (boundaryTwist N odd) (partner odd k) := by
  simp only [bogoliubovAnnihilation, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    fourierCreation, Matrix.conjTranspose_conjTranspose]
  module

omit [NeZero N] in
/-- Bilinearity of the anticommutator of two two-term operator combinations. -/
private lemma two_term_anticommutator (A B C D : Operator N) (a b c d : ℂ) :
    (a • A + b • B) * (c • C + d • D) + (c • C + d • D) * (a • A + b • B) =
      (a * c) • (A * C + C * A) + (a * d) • (A * D + D * A) +
        (b * c) • (B * C + C * B) + (b * d) • (B * D + D * B) := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  module

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. γ_k γ_k† + γ_k† γ_k = I.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62)–(64), p. 15)][mbeng2024quantumIsing]. The CAR on the full spin space in every
chart are derived here. -/
theorem bogoliubov_car (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd k * (bogoliubovAnnihilation J h odd k).conjTranspose +
      (bogoliubovAnnihilation J h odd k).conjTranspose *
        bogoliubovAnnihilation J h odd k = 1 := by
  let u : ℂ := mixingCos J h odd k
  let v : ℂ := mixingSin J h odd k
  let q := boundaryTwist N odd
  let p := partner odd k
  have hp : fourierCreation q p * fourierAnnihilation q p +
      fourierAnnihilation q p * fourierCreation q p = (1 : Operator N) := by
    simpa only [ite_true, add_comm] using fourier_annihilation_creation_car q p p
  have hn : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    exact_mod_cast mixing_normalization J h odd k
  have hv : (-(Complex.I * v)) * (Complex.I * v) = v ^ 2 := by
    calc
      _ = -(Complex.I * Complex.I) * (v * v) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [bogoliubov_adjoint, bogoliubovAnnihilation]
  simp only [sub_eq_add_neg, ← neg_smul]
  change (u • fourierAnnihilation q k + (-(Complex.I * v)) • fourierCreation q p) *
      (u • fourierCreation q k + (Complex.I * v) • fourierAnnihilation q p) +
    (u • fourierCreation q k + (Complex.I * v) • fourierAnnihilation q p) *
      (u • fourierAnnihilation q k + (-(Complex.I * v)) • fourierCreation q p) = 1
  rw [two_term_anticommutator, fourier_annihilation_creation_car,
    fourier_annihilation_car, fourier_creation_car, hp, hv]
  simp only [ite_true, smul_zero, add_zero, ← add_smul, ← pow_two, hn, one_smul]

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. On the finite complex computational function space of N qubits, write d_k =
N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N)c_j for the Fourier transform of Jordan–Wigner site annihilators, γ_k
= u_k d_k−i v_k d_p†, and η_k = u_k d_p+i v_k d_k†, using coefficients at k. Conjugate transpose
gives η_k† = u_k d_p†−i v_k d_k. This finite-matrix identity is derived here in every chart. -/
lemma bogoliubov_partner_adjoint (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovPartner J h odd k).conjTranspose =
      (mixingCos J h odd k : ℂ) •
        fourierCreation (boundaryTwist N odd) (partner odd k) -
          (Complex.I * (mixingSin J h odd k : ℂ)) •
            fourierAnnihilation (boundaryTwist N odd) k := by
  simp only [bogoliubovPartner, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    fourierCreation, Matrix.conjTranspose_conjTranspose]
  module

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. η_k η_k† + η_k† η_k = I.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62)–(64), p. 15)][mbeng2024quantumIsing]. The CAR on the full spin space in every
chart are derived here. -/
theorem bogoliubov_partner_car (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovPartner J h odd k * (bogoliubovPartner J h odd k).conjTranspose +
      (bogoliubovPartner J h odd k).conjTranspose * bogoliubovPartner J h odd k = 1 := by
  let u : ℂ := mixingCos J h odd k
  let v : ℂ := mixingSin J h odd k
  let q := boundaryTwist N odd
  let p := partner odd k
  have hk : fourierCreation q k * fourierAnnihilation q k +
      fourierAnnihilation q k * fourierCreation q k = (1 : Operator N) := by
    simpa only [ite_true, add_comm] using fourier_annihilation_creation_car q k k
  have hn : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    exact_mod_cast mixing_normalization J h odd k
  have hv : (Complex.I * v) * (-(Complex.I * v)) = v ^ 2 := by
    calc
      _ = -(Complex.I * Complex.I) * (v * v) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [bogoliubov_partner_adjoint, bogoliubovPartner]
  simp only [sub_eq_add_neg, ← neg_smul]
  change (u • fourierAnnihilation q p + (Complex.I * v) • fourierCreation q k) *
      (u • fourierCreation q p + (-(Complex.I * v)) • fourierAnnihilation q k) +
    (u • fourierCreation q p + (-(Complex.I * v)) • fourierAnnihilation q k) *
      (u • fourierAnnihilation q p + (Complex.I * v) • fourierCreation q k) = 1
  rw [two_term_anticommutator, fourier_annihilation_creation_car,
    fourier_annihilation_car, fourier_creation_car, hk, hv]
  simp only [ite_true, smul_zero, add_zero, ← add_smul, ← pow_two, hn, one_smul]

/-- Creation-annihilation CAR with creation written first. -/
private lemma creation_annihilation_car (q : Circle) (k l : ZMod N) :
    fourierCreation q k * fourierAnnihilation q l +
      fourierAnnihilation q l * fourierCreation q k =
        if k = l then (1 : Operator N) else 0 := by
  simpa only [add_comm, eq_comm] using fourier_annihilation_creation_car q l k

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. If k ≠ p(k), then γ_k η_k† + η_k† γ_k = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62)–(64), p. 15)][mbeng2024quantumIsing]. The CAR on the full spin space in every
chart are derived here. -/
theorem bogoliubov_pair_car (J h : ℝ) (odd : Bool) (k : ZMod N)
    (hk : k ≠ partner odd k) :
    bogoliubovAnnihilation J h odd k * (bogoliubovPartner J h odd k).conjTranspose +
      (bogoliubovPartner J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k = 0 := by
  rw [bogoliubov_partner_adjoint, bogoliubovAnnihilation]
  simp only [sub_eq_add_neg, ← neg_smul]
  rw [two_term_anticommutator]
  simp only [fourier_annihilation_creation_car, fourier_annihilation_car,
    fourier_creation_car, creation_annihilation_car, hk, Ne.symm hk, ite_false,
    smul_zero, add_zero]

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. γ_k η_k + η_k γ_k = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62)–(64), p. 15)][mbeng2024quantumIsing]. The CAR on the full spin space in every
chart are derived here. -/
theorem bogoliubov_pair_anticommute (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd k * bogoliubovPartner J h odd k +
      bogoliubovPartner J h odd k * bogoliubovAnnihilation J h odd k = 0 := by
  rw [bogoliubovAnnihilation, bogoliubovPartner]
  simp only [sub_eq_add_neg, ← neg_smul]
  rw [two_term_anticommutator]
  simp only [fourier_annihilation_creation_car, fourier_annihilation_car,
    fourier_creation_car, creation_annihilation_car, ite_true, smul_zero, zero_add,
    add_zero]
  module

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. The opposite-momentum contribution is H_pair(k) =
Re(w_k)(c̃_k†c̃_k + c̃_p†c̃_p − I) − i Im(w_k)(c̃_k†c̃_p† − c̃_p c̃_k).

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (46)–(48), pp. 13–14)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). The paired
Hamiltonian expression for odd lengths and arbitrary real J,h is defined here,
including zero and negative-real-axis band vectors. -/
noncomputable def pairedHamiltonian (J h : ℝ) (odd : Bool) (k : ZMod N) : Operator N :=
  ((bandVector J h odd k).re : ℂ) •
    (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
      fourierCreation (boundaryTwist N odd) (partner odd k) *
        fourierAnnihilation (boundaryTwist N odd) (partner odd k) - 1) -
    (Complex.I * ((bandVector J h odd k).im : ℂ)) •
      (fourierCreation (boundaryTwist N odd) k *
        fourierCreation (boundaryTwist N odd) (partner odd k) -
        fourierAnnihilation (boundaryTwist N odd) (partner odd k) *
          fourierAnnihilation (boundaryTwist N odd) k)

/-- The Bogoliubov occupations in the original Fourier matrices. -/
private lemma bogoliubov_occupation_expansion (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k +
      (bogoliubovPartner J h odd k).conjTranspose * bogoliubovPartner J h odd k - 1 =
    ((mixingCos J h odd k : ℂ) ^ 2 - (mixingSin J h odd k : ℂ) ^ 2) •
      (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
        fourierCreation (boundaryTwist N odd) (partner odd k) *
          fourierAnnihilation (boundaryTwist N odd) (partner odd k) - 1) -
      (2 * Complex.I * (mixingCos J h odd k : ℂ) * (mixingSin J h odd k : ℂ)) •
        (fourierCreation (boundaryTwist N odd) k *
          fourierCreation (boundaryTwist N odd) (partner odd k) -
          fourierAnnihilation (boundaryTwist N odd) (partner odd k) *
            fourierAnnihilation (boundaryTwist N odd) k) := by
  let u : ℂ := mixingCos J h odd k
  let v : ℂ := mixingSin J h odd k
  let q := boundaryTwist N odd
  let p := partner odd k
  have hn : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    exact_mod_cast mixing_normalization J h odd k
  have hkk : fourierAnnihilation q k * fourierCreation q k =
      (1 : Operator N) - fourierCreation q k * fourierAnnihilation q k := by
    apply eq_sub_of_add_eq
    simpa only [ite_true] using fourier_annihilation_creation_car q k k
  have hpp : fourierAnnihilation q p * fourierCreation q p =
      (1 : Operator N) - fourierCreation q p * fourierAnnihilation q p := by
    apply eq_sub_of_add_eq
    simpa only [ite_true] using fourier_annihilation_creation_car q p p
  have hcc : fourierCreation q p * fourierCreation q k =
      -(fourierCreation q k * fourierCreation q p) :=
    eq_neg_of_add_eq_zero_left (fourier_creation_car q p k)
  have haa : fourierAnnihilation q k * fourierAnnihilation q p =
      -(fourierAnnihilation q p * fourierAnnihilation q k) :=
    eq_neg_of_add_eq_zero_left (fourier_annihilation_car q k p)
  have hv : (Complex.I * v) * (Complex.I * v) = -(v ^ 2) := by
    calc
      _ = (Complex.I * Complex.I) * (v * v) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [bogoliubov_adjoint, bogoliubov_partner_adjoint,
    bogoliubovAnnihilation, bogoliubovPartner]
  simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  change _ = (u ^ 2 - v ^ 2) •
      (fourierCreation q k * fourierAnnihilation q k +
        fourierCreation q p * fourierAnnihilation q p - 1) -
      (2 * Complex.I * u * v) •
        (fourierCreation q k * fourierCreation q p -
          fourierAnnihilation q p * fourierAnnihilation q k)
  calc
    _ = (u ^ 2 - v ^ 2) •
        (fourierCreation q k * fourierAnnihilation q k +
          fourierCreation q p * fourierAnnihilation q p - 1) -
        (2 * Complex.I * u * v) •
          (fourierCreation q k * fourierCreation q p -
            fourierAnnihilation q p * fourierAnnihilation q k) +
        (u ^ 2 + v ^ 2 - 1) • (1 : Operator N) := by
      dsimp only [u, v, q, p] at hv hkk hpp hcc haa ⊢
      simp only [hv, hkk, hpp, hcc, haa]
      module
    _ = _ := by rw [hn, sub_self, zero_smul, add_zero]

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. With ε_k = |w_k|, H_pair(k) = ε_k (γ_k†γ_k + η_k†η_k − I), where H_pair(k) =
Re(w_k)(c̃_k†c̃_k+c̃_p†c̃_p−I) − i Im(w_k)(c̃_k†c̃_p†−c̃_p c̃_k). No nonzero-energy or chart
hypothesis is needed.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing]. Singular and exceptional modes are included
here.

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths, arbitrary real
J and h, zero energy and the negative-real-axis chart are derived here. -/
theorem paired_occupation_energy (J h : ℝ) (odd : Bool) (k : ZMod N) :
    pairedHamiltonian J h odd k = (bandEnergy J h odd k : ℂ) •
      ((bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k +
        (bogoliubovPartner J h odd k).conjTranspose * bogoliubovPartner J h odd k - 1) := by
  rw [pairedHamiltonian, bogoliubov_occupation_expansion]
  simp only [smul_sub, smul_smul]
  have hz : (bandEnergy J h odd k : ℂ) *
      ((mixingCos J h odd k : ℂ) ^ 2 - (mixingSin J h odd k : ℂ) ^ 2) =
        ((bandVector J h odd k).re : ℂ) := by
    exact_mod_cast energy_cos_coordinate J h odd k
  have hy : (bandEnergy J h odd k : ℂ) *
      (2 * Complex.I * (mixingCos J h odd k : ℂ) * (mixingSin J h odd k : ℂ)) =
        Complex.I * ((bandVector J h odd k).im : ℂ) := by
    have he := congrArg (fun x : ℝ => (x : ℂ)) (energy_sin_coordinate J h odd k)
    push_cast at he
    linear_combination Complex.I * he
  rw [hz, hy]

/-! ## C. Canonical CAR, exceptional momenta and physical dispersion -/

/-- For N ≥ 1 and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin parity, λ_k
= t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Then |λ_k|=1. This unit-circle identity is
derived here for both physical boundary twists, including odd lengths. -/
lemma modePhase_norm (odd : Bool) (k : ZMod N) : ‖modePhase odd k‖ = 1 := by
  have hc : ‖ZMod.stdAddChar k‖ = 1 := Circle.norm_coe (ZMod.toCircle k)
  rw [modePhase, norm_mul, Circle.norm_coe, hc, one_mul]

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. Then w_p = conjugate(w_k). The partner identity is derived here for signed
or zero J,h, zero energy and odd lengths. -/
lemma bandVector_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandVector J h odd (partner odd k) = starRingEnd ℂ (bandVector J h odd k) := by
  have hp : modePhase odd (partner odd k) = starRingEnd ℂ (modePhase odd k) := by
    rw [modePhase_partner, Complex.inv_eq_conj (modePhase_norm odd k)]
  apply Complex.ext <;> simp [bandVector, hp]

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. Then ε_p=ε_k, since conjugation preserves the complex norm. This identity
is derived here for every chart and both physical twists. -/
lemma bandEnergy_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd (partner odd k) = bandEnergy J h odd k := by
  simp only [bandEnergy, bandVector_partner, Complex.norm_conj]

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. Then u_p=u_k. This half-argument identity is derived here, including w_k=0
and the negative-real-axis chart. -/
lemma mixingCos_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    mixingCos J h odd (partner odd k) = mixingCos J h odd k := by
  simp only [mixingCos, bandVector_partner, Complex.arg_conj]
  split_ifs with ha
  · rw [ha]
  · simp only [neg_div, Real.cos_neg]

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. Then u_k(v_k+v_p)=0. Away from the negative-real axis v_p=−v_k; on that
axis u_k=0. Thus the product identity is derived here in all charts, including zero energy and
self-inverse momenta. -/
lemma mixing_pair_cancellation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    mixingCos J h odd k *
      (mixingSin J h odd k + mixingSin J h odd (partner odd k)) = 0 := by
  simp only [mixingCos, mixingSin, bandVector_partner, Complex.arg_conj]
  split_ifs with ha
  · simp only [ha, Real.cos_pi_div_two, zero_mul]
  · simp only [neg_div, Real.sin_neg, add_neg_cancel, mul_zero]

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. For every k,l : ZMod N, γ_k γ_l† + γ_l† γ_k = δ_kl I.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62)–(64), p. 15)][mbeng2024quantumIsing]. The CAR on the full spin space in every
chart are derived here. -/
theorem bogoliubov_all_car (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    bogoliubovAnnihilation J h odd k * (bogoliubovAnnihilation J h odd l).conjTranspose +
      (bogoliubovAnnihilation J h odd l).conjTranspose * bogoliubovAnnihilation J h odd k =
        if k = l then (1 : Operator N) else 0 := by
  by_cases hk : k = l
  · subst l
    simpa only [ite_true] using bogoliubov_car J h odd k
  · have hp : partner odd k ≠ partner odd l := by
      intro he
      have hv := congrArg (partner odd) he
      simp only [partner_partner] at hv
      exact hk hv
    rw [bogoliubov_adjoint, bogoliubovAnnihilation]
    simp only [sub_eq_add_neg, ← neg_smul]
    rw [two_term_anticommutator]
    simp only [fourier_annihilation_creation_car, fourier_annihilation_car,
      fourier_creation_car, creation_annihilation_car, hk, hp, ite_false,
      smul_zero, add_zero]

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. For every k,l : ZMod N, γ_k γ_l + γ_l γ_k = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62)–(64), p. 15)][mbeng2024quantumIsing]. The CAR on the full spin space in every
chart are derived here. -/
theorem bogoliubov_all_anticommute (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    bogoliubovAnnihilation J h odd k * bogoliubovAnnihilation J h odd l +
      bogoliubovAnnihilation J h odd l * bogoliubovAnnihilation J h odd k = 0 := by
  by_cases hk : k = partner odd l
  · have hl : l = partner odd k := by
      simpa only [partner_partner] using congrArg (partner odd) hk.symm
    subst l
    have hx : (mixingCos J h odd k : ℂ) *
        ((mixingSin J h odd k : ℂ) + (mixingSin J h odd (partner odd k) : ℂ)) = 0 := by
      exact_mod_cast mixing_pair_cancellation J h odd k
    rw [bogoliubovAnnihilation, bogoliubovAnnihilation]
    simp only [sub_eq_add_neg, ← neg_smul]
    rw [two_term_anticommutator]
    simp only [partner_partner, mixingCos_partner, fourier_annihilation_creation_car,
      fourier_annihilation_car, fourier_creation_car, creation_annihilation_car,
      ite_true, smul_zero, zero_add, add_zero]
    calc
      _ = -(Complex.I * ((mixingCos J h odd k : ℂ) *
          ((mixingSin J h odd k : ℂ) +
            (mixingSin J h odd (partner odd k) : ℂ)))) • (1 : Operator N) := by module
      _ = 0 := by rw [hx, mul_zero, neg_zero, zero_smul]
  · have hp : partner odd k ≠ l := by
      intro he
      apply hk
      simpa only [partner_partner] using congrArg (partner odd) he
    rw [bogoliubovAnnihilation, bogoliubovAnnihilation]
    simp only [sub_eq_add_neg, ← neg_smul]
    rw [two_term_anticommutator]
    simp only [fourier_annihilation_creation_car, fourier_annihilation_car,
      fourier_creation_car, creation_annihilation_car, hk, hp, ite_false,
      smul_zero, add_zero]

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. For every k,l : ZMod N, γ_k† γ_l† + γ_l† γ_k† = 0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62)–(64), p. 15)][mbeng2024quantumIsing]. The CAR on the full spin space in every
chart are derived here. -/
theorem bogoliubov_all_creation_car (J h : ℝ) (odd : Bool) (k l : ZMod N) :
    (bogoliubovAnnihilation J h odd k).conjTranspose *
        (bogoliubovAnnihilation J h odd l).conjTranspose +
      (bogoliubovAnnihilation J h odd l).conjTranspose *
        (bogoliubovAnnihilation J h odd k).conjTranspose = 0 := by
  have he := congrArg Matrix.conjTranspose (bogoliubov_all_anticommute J h odd k l)
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_zero, add_comm] using he

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. On the finite complex computational function space of N qubits, write d_k =
N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N)c_j for the Fourier transform of Jordan–Wigner site annihilators, γ_k
= u_k d_k−i v_k d_p†, and η_k = u_k d_p+i v_k d_k†, using coefficients at k. Then γ_p=−η_k when
arg(w_k)=π and γ_p=η_k otherwise. This partner-chart phase identity is derived here without
excluding zero energy or self-inverse momenta. -/
lemma bogoliubov_at_partner (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd (partner odd k) =
      if (bandVector J h odd k).arg = Real.pi then -bogoliubovPartner J h odd k
      else bogoliubovPartner J h odd k := by
  simp only [bogoliubovAnnihilation, bogoliubovPartner, mixingCos, mixingSin,
    partner_partner, bandVector_partner, Complex.arg_conj]
  split_ifs with ha
  · simp only [ha, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_one, zero_smul, mul_one, zero_sub, zero_add]
  · simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    module

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. On the finite complex computational function space of N qubits, write d_k =
N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N)c_j for the Fourier transform of Jordan–Wigner site annihilators, γ_k
= u_k d_k−i v_k d_p†, and η_k = u_k d_p+i v_k d_k†, using coefficients at k. Then
η_k†η_k=γ_p†γ_p: the possible partner-chart sign cancels in the occupation. This finite-matrix
identity is derived here for all charts and self-inverse momenta. -/
lemma bogoliubov_partner_occupation (J h : ℝ) (odd : Bool) (k : ZMod N) :
    (bogoliubovPartner J h odd k).conjTranspose * bogoliubovPartner J h odd k =
      (bogoliubovAnnihilation J h odd (partner odd k)).conjTranspose *
        bogoliubovAnnihilation J h odd (partner odd k) := by
  rw [bogoliubov_at_partner]
  split_ifs <;> simp only [Matrix.conjTranspose_neg, neg_mul_neg]

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. Then ε_k²=4((h−J Re λ_k)²+J²(Im λ_k)²). This norm-square polynomial
identity is derived here for arbitrary signed J,h and zero energy. -/
lemma bandEnergy_sq (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k ^ 2 =
      4 * ((h - J * (modePhase odd k).re) ^ 2 + J ^ 2 * (modePhase odd k).im ^ 2) := by
  rw [bandEnergy, Complex.sq_norm, Complex.normSq_apply]
  simp only [bandVector, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    add_zero, Complex.add_im, Complex.mul_im, zero_add, mul_one]
  ring

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. The energy equals ε_k = 2√((h−J Re λ_k)² + J²(Im λ_k)²), including ε_k=0.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (55), p. 15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths, arbitrary real
J and h, zero energy and the negative-real-axis chart are derived here. -/
theorem bandEnergy_eq (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bandEnergy J h odd k =
      2 * Real.sqrt ((h - J * (modePhase odd k).re) ^ 2 + J ^ 2 * (modePhase odd k).im ^ 2) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = Real.sqrt (bandEnergy J h odd k ^ 2) :=
      (Real.sqrt_sq (bandEnergy_nonneg J h odd k)).symm
    _ = _ := by rw [bandEnergy_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. γ_k² = 0, including self-inverse momenta.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (56), (62)–(64), p. 15)][mbeng2024quantumIsing]. The CAR on the full spin space in every
chart are derived here. -/
theorem bogoliubov_nilpotent (J h : ℝ) (odd : Bool) (k : ZMod N) :
    bogoliubovAnnihilation J h odd k * bogoliubovAnnihilation J h odd k = 0 := by
  have hc := bogoliubov_all_anticommute J h odd k k
  have he : (2 : ℂ) •
      (bogoliubovAnnihilation J h odd k * bogoliubovAnnihilation J h odd k) = 0 := by
    simpa only [two_smul] using hc
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

/-- Reindexing a finite sum by the involution of opposite physical momenta. -/
private lemma sum_partner {V : Type*} [AddCommMonoid V] (odd : Bool) (f : ZMod N → V) :
    ∑ k : ZMod N, f (partner odd k) = ∑ k : ZMod N, f k := by
  let e : ZMod N ≃ ZMod N :=
    ⟨partner odd, partner odd, partner_partner odd, partner_partner odd⟩
  exact Equiv.sum_comp e f

/-- For N ≥ 2 and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin parity, λ_k
= t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Then ∑_k λ_k=0, with the sum over every k
: ZMod N. This character-orthogonality identity is derived here; it excludes the one-site case
and imposes no even-length assumption. -/
lemma sum_modePhase (hN : 2 ≤ N) (odd : Bool) :
    ∑ k : ZMod N, modePhase odd k = 0 := by
  have : Fact (1 < N) := ⟨by omega⟩
  have hc : ∑ k : ZMod N, ZMod.stdAddChar k = 0 := by
    simpa only [sub_zero, mul_one, zero_ne_one, ite_false] using
      character_orthogonality (0 : ZMod N) (1 : ZMod N)
  simp only [modePhase, ← Finset.mul_sum, hc, mul_zero]

/-- For N ≥ 2 and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin parity, λ_k
= t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Then ∑_k Re λ_k=0, with the sum over every
k : ZMod N. This real part of character orthogonality is derived here, fixing the energy shift
for both physical twists and odd lengths. -/
lemma sum_modePhase_re (hN : 2 ≤ N) (odd : Bool) :
    ∑ k : ZMod N, (modePhase odd k).re = 0 := by
  simpa only [Complex.re_sum, Complex.zero_re] using
    congrArg Complex.re (sum_modePhase hN odd)

/-! ## D. Complete Hamiltonian reconstruction and physical parity -/

/-- Opposite momenta have conjugate phases. -/
private lemma modePhase_partner_conj (odd : Bool) (k : ZMod N) :
    modePhase odd (partner odd k) = starRingEnd ℂ (modePhase odd k) := by
  rw [modePhase_partner, Complex.inv_eq_conj (modePhase_norm odd k)]

/-- The momentum bond resolved into its real and imaginary translation amplitudes. -/
private lemma momentumBond_cartesian (odd : Bool) (k : ZMod N) :
    momentumBond odd k =
      ((modePhase odd k).re : ℂ) •
        (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
          fourierCreation (boundaryTwist N odd) k *
            fourierCreation (boundaryTwist N odd) (partner odd k)) +
      (Complex.I * ((modePhase odd k).im : ℂ)) •
        (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
          fourierCreation (boundaryTwist N odd) k *
            fourierCreation (boundaryTwist N odd) (partner odd k)) := by
  have hp : modePhase odd k =
      ((modePhase odd k).re : ℂ) + Complex.I * ((modePhase odd k).im : ℂ) := by
    apply Complex.ext <;> simp
  unfold momentumBond
  conv_lhs => rw [hp, add_smul]

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. On the finite complex computational function space of N qubits, write d_k =
N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N)c_j for the Fourier transform of Jordan–Wigner site annihilators, γ_k
= u_k d_k−i v_k d_p†, and η_k = u_k d_p+i v_k d_k†, using coefficients at k. Write
B_k=λ_k(d_k†d_k+d_k†d_p†) and H_pair(k)=Re w_k(d_k†d_k+d_p†d_p−I)−i Im w_k(d_k†d_p†−d_p d_k).
Then H_pair(k)=2h(d_k†d_k+d_p†d_p−I)−J(B_k+B_p+(B_k+B_p)†) +2J Re λ_k I. This full-matrix
identity is derived here without distinct-momentum or nonzero-energy hypotheses. -/
lemma paired_hamiltonian_bonds (J h : ℝ) (odd : Bool) (k : ZMod N) :
    pairedHamiltonian J h odd k =
      (2 * (h : ℂ)) •
        (fourierCreation (boundaryTwist N odd) k * fourierAnnihilation (boundaryTwist N odd) k +
          fourierCreation (boundaryTwist N odd) (partner odd k) *
            fourierAnnihilation (boundaryTwist N odd) (partner odd k) - 1) -
      (J : ℂ) • (momentumBond odd k + momentumBond odd (partner odd k) +
        (momentumBond odd k + momentumBond odd (partner odd k)).conjTranspose) +
      (2 * (J : ℂ) * ((modePhase odd k).re : ℂ)) • (1 : Operator N) := by
  let q := boundaryTwist N odd
  have hA (j : ZMod N) : (fourierAnnihilation q j).conjTranspose = fourierCreation q j := rfl
  have hC (j : ZMod N) : (fourierCreation q j).conjTranspose = fourierAnnihilation q j := by
    simp only [fourierCreation, Matrix.conjTranspose_conjTranspose]
  have hcc : fourierCreation q (partner odd k) * fourierCreation q k =
      -(fourierCreation q k * fourierCreation q (partner odd k)) :=
    eq_neg_of_add_eq_zero_left (fourier_creation_car q (partner odd k) k)
  dsimp only [q] at hA hC hcc
  rw [pairedHamiltonian]
  simp only [momentumBond_cartesian, modePhase_partner_conj, Complex.conj_re,
    Complex.conj_im, partner_partner, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, Complex.star_def,
    map_mul, Complex.conj_ofReal, Complex.conj_I, hA, hC, hcc]
  simp only [bandVector, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    add_zero, Complex.add_im, Complex.mul_im, zero_add, mul_one]
  push_cast
  module

/-- The constant shifts vanish when summed over the physical momenta of a nontrivial chain. -/
private lemma sum_pair_shift (hN : 2 ≤ N) (J : ℝ) (odd : Bool) :
    ∑ k : ZMod N, (2 * (J : ℂ) * ((modePhase odd k).re : ℂ)) • (1 : Operator N) = 0 := by
  have hr : ∑ k : ZMod N, ((modePhase odd k).re : ℂ) = 0 := by
    exact_mod_cast sum_modePhase_re hN odd
  rw [← Finset.sum_smul, ← Finset.mul_sum, hr, mul_zero, zero_smul]

/-- For N=n+1 ≥ 2, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even
spin parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re
λ_k)+2iJ Im λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0
and negative-real arg=π. On the finite complex computational function space of N qubits, write
d_k = N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N)c_j for the Fourier transform of Jordan–Wigner site
annihilators, γ_k = u_k d_k−i v_k d_p†, and η_k = u_k d_p+i v_k d_k†, using coefficients at k.
Write B_k=λ_k(d_k†d_k+d_k†d_p†), H_pair(k)=Re w_k(d_k†d_k+d_p†d_p−I)−i Im w_k(d_k†d_p†−d_p d_k),
and H_mom=2h∑_k d_k†d_k−hN I−J(∑_k B_k+(∑_k B_k)†). Then ∑_k H_pair(k)=2H_mom, summing all
labels and retaining exceptional modes. This reconstruction is derived here on the full matrix
space; it requires N≥2 to cancel the translation-phase shift and includes odd lengths and signed
J,h. -/
lemma sum_paired_hamiltonian (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    ∑ k : ZMod (n + 1), pairedHamiltonian J h odd k =
      (2 : ℂ) • momentumHamiltonian n J h odd := by
  have hO := sum_partner odd (fun k : ZMod (n + 1) =>
    fourierCreation (boundaryTwist (n + 1) odd) k *
      fourierAnnihilation (boundaryTwist (n + 1) odd) k)
  have hB := sum_partner odd (fun k : ZMod (n + 1) => momentumBond odd k)
  have hI : (∑ _ : ZMod (n + 1), (1 : Operator (n + 1))) =
      ((n + 1 : ℕ) : ℂ) • (1 : Operator (n + 1)) := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]
  have hshift := sum_pair_shift (N := n + 1) (by omega) J odd
  simp only [paired_hamiltonian_bonds, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Matrix.conjTranspose_add, ← Matrix.conjTranspose_sum]
  rw [hO, hB, hI, hshift]
  simp only [momentumHamiltonian]
  module

/-- For N ≥ 1, real J,h and k : ZMod N in spin-parity sector q, write λ_k = t_q exp(2πi k/N), with
t_q = 1 for odd spin parity and exp(iπ/N) for even spin parity, and w_k = 2(h−J Re λ_k) + 2iJ Im
λ_k. Put u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), and p(k) = −k for odd spin parity, −k−1
for even spin parity. The Fourier fermions are c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j k/N) c_j, with
Jordan–Wigner site fermions c_j. Define γ_k = u_k c̃_k − i v_k c̃_p† and η_k = u_k c̃_p + i v_k
c̃_k†. The canonical Hamiltonian is H_q = ∑_k ε_k γ_k†γ_k − ½(∑_k ε_k) I, with ε_k = |w_k|. It
acts on the full N-qubit space; spin-parity projection is a separate result.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (62)–(64), p. 15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths, arbitrary real
J and h, zero energy and the negative-real-axis chart are derived here. -/
noncomputable def bogoliubovHamiltonian (J h : ℝ) (odd : Bool) : Operator N :=
  (∑ k : ZMod N, (bandEnergy J h odd k : ℂ) •
    ((bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k)) -
    (1 / 2 : ℂ) • (∑ k : ZMod N, (bandEnergy J h odd k : ℂ)) • (1 : Operator N)

/-- For N ≥ 1, real J,h and k : ZMod N, let t = 1 for odd spin parity and exp(iπ/N) for even spin
parity, λ_k = t exp(2πi k/N), and p(k) = −k or −k−1 respectively. Put w_k = 2(h−J Re λ_k)+2iJ Im
λ_k, ε_k = |w_k|, u_k = cos(arg(w_k)/2), and v_k = sin(arg(w_k)/2), with arg(0)=0 and
negative-real arg=π. On the finite complex computational function space of N qubits, write d_k =
N⁻½ ∑_j t⁻ʲ exp(−2πi j k/N)c_j for the Fourier transform of Jordan–Wigner site annihilators, γ_k
= u_k d_k−i v_k d_p†, and η_k = u_k d_p+i v_k d_k†, using coefficients at k. Write H_pair(k)=Re
w_k(d_k†d_k+d_p†d_p−I)−i Im w_k(d_k†d_p†−d_p d_k) and H_B=∑_k ε_k γ_k†γ_k−½(∑_k ε_k)I. Then ∑_k
H_pair(k)=2H_B: the partner involution counts each canonical label twice, including self-inverse
labels. This full-matrix identity is derived here without a distinct-momentum or nonzero-energy
hypothesis; physical spin-parity projection is separate. -/
lemma sum_paired_occupation (J h : ℝ) (odd : Bool) :
    ∑ k : ZMod N, pairedHamiltonian J h odd k =
      (2 : ℂ) • bogoliubovHamiltonian J h odd := by
  have hp := sum_partner odd (fun k : ZMod N => (bandEnergy J h odd k : ℂ) •
    ((bogoliubovAnnihilation J h odd k).conjTranspose * bogoliubovAnnihilation J h odd k))
  simp only [bandEnergy_partner] at hp
  rw [bogoliubovHamiltonian]
  simp only [paired_occupation_energy, bogoliubov_partner_occupation,
    smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hp, ← Finset.sum_smul]
  module

/-- For N = n+1 ≥ 2, real J,h and spin parity q, H_q = ∑_k ε_k γ_k†γ_k − ½(∑_k ε_k) I, with ε_k =
2√((h−J Re λ_k)² + J²(Im λ_k)²), λ_k = t_q exp(2πi k/N), t_q = 1 or exp(iπ/N) for odd or even
spin parity, γ_k = u_k c̃_k − i v_k c̃_p†, u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), w_k =
2(h−J Re λ_k)+2iJ Im λ_k and p = −k or −k−1 respectively. Here c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j
k/N) c_j for Jordan–Wigner site fermions c_j. This equals the Fourier Hamiltonian 2h ∑_k
c̃_k†c̃_k − h N I − J(∑_k B_k+(∑_k B_k)†), where B_k = λ_k(c̃_k†c̃_k+c̃_k†c̃_p†).

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§3, (41), (62)–(64), pp. 13–15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths, arbitrary real
J and h, zero energy and the negative-real-axis chart are derived here. -/
theorem momentum_hamiltonian_bogoliubov (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    momentumHamiltonian n J h odd = bogoliubovHamiltonian (N := n + 1) J h odd := by
  have he := sum_paired_hamiltonian n hn J h odd
  rw [sum_paired_occupation] at he
  have hh := congrArg (fun A : Operator (n + 1) => (1 / 2 : ℂ) • A) he.symm
  have htwo : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  simpa only [smul_smul, htwo, one_smul] using hh

/-- For N = n+1 ≥ 2, real J,h and spin parity q, H_q = ∑_k ε_k γ_k†γ_k − ½(∑_k ε_k) I, with ε_k =
2√((h−J Re λ_k)² + J²(Im λ_k)²), λ_k = t_q exp(2πi k/N), t_q = 1 or exp(iπ/N) for odd or even
spin parity, γ_k = u_k c̃_k − i v_k c̃_p†, u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), w_k =
2(h−J Re λ_k)+2iJ Im λ_k and p = −k or −k−1 respectively. Here c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j
k/N) c_j for Jordan–Wigner site fermions c_j. The scalar-boundary Hamiltonian H_sector = i h ∑_j
a_j b_j + i J ∑_{j=0}^{N−2} b_j a_(j+1) ± i J b_(N−1) a_0 equals H_q, with + for odd spin parity
and − for even spin parity. Here a_j = (∏_{l<j} Z_l)X_j and b_j = (∏_{l<j} Z_l)Y_j.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (28), p. 10; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths,
arbitrary real J,h, zero energy and the negative-real-axis chart are derived here. -/
theorem sector_hamiltonian_bogoliubov (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    sectorHamiltonian n J h odd = bogoliubovHamiltonian (N := n + 1) J h odd := by
  rw [sector_hamiltonian_fourier n hn J h odd]
  exact momentum_hamiltonian_bogoliubov n hn J h odd

/-- For N = n+1 ≥ 2, real J,h and spin parity q, H_q = ∑_k ε_k γ_k†γ_k − ½(∑_k ε_k) I, with ε_k =
2√((h−J Re λ_k)² + J²(Im λ_k)²), λ_k = t_q exp(2πi k/N), t_q = 1 or exp(iπ/N) for odd or even
spin parity, γ_k = u_k c̃_k − i v_k c̃_p†, u_k = cos(arg(w_k)/2), v_k = sin(arg(w_k)/2), w_k =
2(h−J Re λ_k)+2iJ Im λ_k and p = −k or −k−1 respectively. Here c̃_k = N⁻½ ∑_j t_q⁻ʲ exp(−2πi j
k/N) c_j for Jordan–Wigner site fermions c_j. Then H_spin P_q = H_q P_q, where H_spin =
−J(∑_{j=0}^{N−2} X_j X_(j+1)+X_(N−1) X_0)−h∑_j Z_j, P_q = (I−P)/2 for odd spin parity and
(I+P)/2 for even spin parity, and P=∏_j Z_j. Odd lengths and self-inverse momenta are included.

Source: [G. B. Mbeng, A. Russomanno and G. E. Santoro, *The quantum Ising chain for beginners*
(§2, (31)–(33), p. 11; §3, (62)–(64), p. 15)][mbeng2024quantumIsing].

The source uses even lengths, J > 0 and the nonsingular chart (56). Odd lengths, arbitrary real
J and h, zero energy and the negative-real-axis chart are derived here. -/
theorem spin_hamiltonian_bogoliubov (n : ℕ) (hn : 1 ≤ n) (J h : ℝ) (odd : Bool) :
    spinHamiltonian n J h * parityProjector (n + 1) odd =
      bogoliubovHamiltonian (N := n + 1) J h odd * parityProjector (n + 1) odd := by
  rw [spin_hamiltonian_fourier n hn J h odd, momentum_hamiltonian_bogoliubov n hn J h odd]

end PhyslibExt.CondensedMatter.QuantumIsingBogoliubov
