/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Angular-momentum matrices in the standard basis

For a half-integer $j = n/2$, the matrices of $J_z$, $J_+$, $J_-$, $J_x$ and $J_y$ in the
standard basis $(e_m)_{m=-j}^{j}$ of the irreducible representation of dimension $2j + 1$, the
one-parameter subgroups $\exp(-\mathrm i t\sigma_a/2)$ of $SU(2)$, and the total $J_z$, $J_+$,
$J_-$ on a tensor product of two such representations.

## Conventions

* The index $i \in \{0, \dots, n\}$ stands for the magnetic quantum number $m_i = i - j$, so
  index $0$ is $m = -j$.
* Condon–Shortley phases: $J_z e_m = m e_m$ and
  $J_\pm e_m = \sqrt{(j \mp m)(j \pm m + 1)}\, e_{m \pm 1}$.
* On $\mathbb C^2$ index $0$ is spin up, and $\sigma_x, \sigma_y, \sigma_z$ are the Pauli
  matrices.

## References

* R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley, 2021–22,
  https://bohr.physics.berkeley.edu/classes/221/notes/: Notes 12, *Rotations in Quantum Mechanics,
  and Rotations of Spin-1/2 Systems*, §7, Eq. (27), and §13, Eq. (52); Notes 13, *Representations of
  the Angular Momentum Operators and Rotations*, §4, Eqs. (38) and (42), and §5, Eqs. (47)–(49);
  Notes 18, *Coupling of Ket Spaces and the Addition of Angular Momenta*, §11, Eq. (48), crediting
  E. U. Condon and G. H. Shortley, *The Theory of Atomic Spectra*, Cambridge University Press, 1935,
  for the phase convention of Clebsch–Gordan coefficients.
* DLMF §34.1, Eq. (34.1.1), and §34.2, Eq. (34.2.2), NIST Digital Library of Mathematical Functions,
  release 1.2.8 of 2026-09-15, https://dlmf.nist.gov/34.1, https://dlmf.nist.gov/34.2.
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.MolecularDynamics

/-- The magnetic quantum number $m_i = i - n/2$ of the index $i \in \{0, \dots, n\}$, for
angular momentum $j = n/2$.

Source: DLMF §34.2, Eq. (34.2.2), the range $m = -j, -j + 1, \dots, j$ (NIST Digital Library of
Mathematical Functions, release 1.2.8 of 2026-09-15), https://dlmf.nist.gov/34.2. -/
def magneticNumber (twoJ : ℕ) (i : Fin (twoJ + 1)) : ℝ :=
  (i : ℝ) - (twoJ : ℝ) / 2

/-- The real diagonal matrix of $J_z$ in the standard basis: $J_z e_m = m e_m$.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 13, *Representations of the Angular Momentum Operators and Rotations*, §5,
Eq. (47), with $\hbar = 1$; https://bohr.physics.berkeley.edu/classes/221/notes/repsamos.pdf. -/
def angMomZReal (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℝ :=
  Matrix.diagonal (magneticNumber twoJ)

/-- The matrix of the raising operator in the standard basis:
$J_+ e_m = \sqrt{(j - m)(j + m + 1)}\, e_{m+1}$.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 13, *Representations of the Angular Momentum Operators and Rotations*, §4,
Eq. (42), with the phase convention stated after it, and §5, Eq. (48a), with $\hbar = 1$;
https://bohr.physics.berkeley.edu/classes/221/notes/repsamos.pdf. -/
def raisingMatrix (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℝ :=
  fun μ m => if (μ : ℕ) = (m : ℕ) + 1 then
    Real.sqrt (((twoJ : ℝ) / 2 - magneticNumber twoJ m) *
      ((twoJ : ℝ) / 2 + magneticNumber twoJ m + 1)) else 0

/-- The matrix of the lowering operator in the standard basis:
$J_- e_m = \sqrt{(j + m)(j - m + 1)}\, e_{m-1}$.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 13, *Representations of the Angular Momentum Operators and Rotations*, §4,
Eq. (38), and §5, Eq. (48b), with $\hbar = 1$;
https://bohr.physics.berkeley.edu/classes/221/notes/repsamos.pdf. -/
def loweringMatrix (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℝ :=
  fun μ m => if (μ : ℕ) + 1 = (m : ℕ) then
    Real.sqrt (((twoJ : ℝ) / 2 + magneticNumber twoJ m) *
      ((twoJ : ℝ) / 2 - magneticNumber twoJ m + 1)) else 0

/-- The complex matrix of $J_x = (J_+ + J_-)/2$ in the standard basis.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 13, *Representations of the Angular Momentum Operators and Rotations*, §5,
Eq. (49), the first formula, with $\hbar = 1$;
https://bohr.physics.berkeley.edu/classes/221/notes/repsamos.pdf. -/
def angMomXMatrix (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  fun μ m => ((raisingMatrix twoJ μ m + loweringMatrix twoJ μ m : ℝ) : ℂ) / 2

/-- The complex matrix of $J_y = (J_+ - J_-)/(2\mathrm i)$ in the standard basis.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 13, *Representations of the Angular Momentum Operators and Rotations*, §5,
Eq. (49), the second formula, with $\hbar = 1$;
https://bohr.physics.berkeley.edu/classes/221/notes/repsamos.pdf. -/
def angMomYMatrix (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  fun μ m => ((raisingMatrix twoJ μ m - loweringMatrix twoJ μ m : ℝ) : ℂ) / (2 * Complex.I)

/-- The complex matrix of $J_z$ in the standard basis.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 13, *Representations of the Angular Momentum Operators and Rotations*, §5,
Eq. (47), with $\hbar = 1$; https://bohr.physics.berkeley.edu/classes/221/notes/repsamos.pdf. -/
def angMomZMatrix (twoJ : ℕ) : Matrix (Fin (twoJ + 1)) (Fin (twoJ + 1)) ℂ :=
  fun μ m => (angMomZReal twoJ μ m : ℂ)

/-- The rotation $\exp(-\mathrm i t\sigma_x/2) = \cos(t/2) I - \mathrm i \sin(t/2)\sigma_x$ of
$SU(2)$.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 12, *Rotations in Quantum Mechanics, and Rotations of Spin-1/2 Systems*, §13,
Eq. (52), the matrix of $U(\hat x, \theta)$ at $\theta = t$, and §7, Eq. (27);
https://bohr.physics.berkeley.edu/classes/221/notes/spinrot.pdf. -/
def su2RotX (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (t / 2) : ℂ), -Complex.I * (Real.sin (t / 2) : ℂ);
    -Complex.I * (Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)]

/-- The rotation $\exp(-\mathrm i t\sigma_y/2) = \cos(t/2) I - \mathrm i \sin(t/2)\sigma_y$ of
$SU(2)$.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 12, *Rotations in Quantum Mechanics, and Rotations of Spin-1/2 Systems*, §13,
Eq. (52), the matrix of $U(\hat y, \theta)$ at $\theta = t$, and §7, Eq. (27);
https://bohr.physics.berkeley.edu/classes/221/notes/spinrot.pdf. -/
def su2RotY (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (t / 2) : ℂ), -(Real.sin (t / 2) : ℂ);
    (Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)]

/-- The rotation $\exp(-\mathrm i t\sigma_z/2) = \operatorname{diag}(e^{-\mathrm i t/2},
e^{\mathrm i t/2})$ of $SU(2)$.

Source: R. G. Littlejohn, *Physics 221A lecture notes*, University of California, Berkeley,
2021–22, Notes 12, *Rotations in Quantum Mechanics, and Rotations of Spin-1/2 Systems*, §13,
Eq. (52), the matrix of $U(\hat z, \theta)$ at $\theta = t$, and §7, Eq. (27);
https://bohr.physics.berkeley.edu/classes/221/notes/spinrot.pdf. -/
def su2RotZ (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * (t : ℂ) / 2), 0; 0, Complex.exp (Complex.I * (t : ℂ) / 2)]

/-- For angular momenta $j = n/2$ and $k = n'/2$ and one of the families of matrices $X$ above
(the real matrices of $J_z$, $J_+$ or $J_-$), the total operator $X \otimes 1 + 1 \otimes X$ on
$V^j \otimes V^k$, applied to an array of coefficients $w_{m q}$ in the basis
$e_m \otimes e_q$.

Source: DLMF §34.1, Eq. (34.1.1), the Clebsch–Gordan coefficients that couple $V^j \otimes V^k$
(NIST Digital Library of Mathematical Functions, release 1.2.8 of 2026-09-15),
https://dlmf.nist.gov/34.1. -/
def coupledAngMomApply (twoJ twoK : ℕ) (X : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (w : Fin (twoJ + 1) × Fin (twoK + 1) → ℝ) : Fin (twoJ + 1) × Fin (twoK + 1) → ℝ :=
  fun ip => ∑ i, X twoJ ip.1 i * w (i, ip.2) + ∑ p, X twoK ip.2 p * w (ip.1, p)

end Domains.Chemistry.MolecularDynamics
