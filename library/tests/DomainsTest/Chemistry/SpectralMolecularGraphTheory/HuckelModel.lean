/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.SpectralMolecularGraphTheory.HuckelModel

/-!
# The Hückel model of conjugated molecules: tests

Concrete values of the Hückel model data: the parity sign, the sign function and the occupation
numbers at $1$, $0$ and $-1$; the spectral calculus and the charge–bond-order matrix of the
identity decomposition of a diagonal matrix; the Hückel matrix with atom-dependent Coulomb
integrals of the zero matrix; and the bond signs, signed adjacency entries and orbital energies of
small Hückel and Möbius rings.
-/

@[expose] public section

namespace DomainsTest.Chemistry.SpectralMolecularGraphTheory.HuckelModel

open Domains.Chemistry.SpectralMolecularGraphTheory Matrix

/-- The parity sign is $1$ inside the set and $-1$ outside it. -/
private theorem partSign_values :
    partSign ({0} : Set (Fin 2)) 0 = 1 ∧ partSign ({0} : Set (Fin 2)) 1 = -1 := by
  simp [partSign]

/-- The sign function at $1$, $0$ and $-1$. -/
private theorem realSign_values : realSign 1 = 1 ∧ realSign 0 = 0 ∧ realSign (-1) = -1 := by
  norm_num [realSign]

/-- The occupation numbers of a bonding, a nonbonding and an antibonding orbital. -/
private theorem huckelOccupation_values :
    huckelOccupation 1 = 2 ∧ huckelOccupation 0 = 1 ∧ huckelOccupation (-1) = 0 := by
  norm_num [huckelOccupation]

/-- The identity matrix and the diagonal entries form an orthonormal eigendecomposition of a
diagonal matrix. -/
private theorem diagonal_isOrthonormalEigendecomposition (μ : Fin 3 → ℝ) :
    IsOrthonormalEigendecomposition (Matrix.diagonal μ) 1 μ :=
  ⟨one_mem _, by simp⟩

/-- On the identity decomposition, the spectral calculus applies the function to the diagonal. -/
private theorem spectralCalculus_one (μ : Fin 3 → ℝ) (f : ℝ → ℝ) :
    spectralCalculus 1 μ f = Matrix.diagonal (fun i => f (μ i)) := by
  simp [spectralCalculus]

/-- On the identity decomposition, the charge–bond-order matrix is the diagonal matrix of the
occupation numbers; for the eigenvalues $1$, $0$, $-1$ these are $2$, $1$, $0$. -/
private theorem chargeBondOrderMatrix_one :
    chargeBondOrderMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) ![1, 0, -1] =
      Matrix.diagonal ![2, 1, 0] := by
  rw [chargeBondOrderMatrix, spectralCalculus_one]
  congr 1
  funext i
  fin_cases i <;> norm_num [huckelOccupation]

/-- With the zero matrix, only the Coulomb integrals remain on the diagonal. -/
private theorem coulombVariedHuckelMatrix_zero (β : ℝ) (α : Fin 3 → ℝ) :
    coulombVariedHuckelMatrix (0 : Matrix (Fin 3) (Fin 3) ℝ) β α = Matrix.diagonal α := by
  simp [coulombVariedHuckelMatrix]

/-- The Hückel ring has every bond sign $1$; the Möbius ring on three atoms has sign $-1$ on the
bond from atom $2$ to atom $0$ and $1$ elsewhere. -/
private theorem ringSign_values :
    huckelRingSign 3 2 = 1 ∧ mobiusRingSign 3 2 = -1 ∧ mobiusRingSign 3 0 = 1 ∧
      mobiusRingSign 3 1 = 1 := by
  simp [huckelRingSign, mobiusRingSign]

/-- Entries of the signed adjacency matrix of the three-membered Möbius ring: the bonds
$0$–$1$ and $1$–$2$ carry $1$, the bond $2$–$0$ carries $-1$ in both directions, and the
diagonal is $0$. -/
private theorem signedRingAdj_mobius_three :
    signedRingAdj 3 (mobiusRingSign 3) 0 1 = 1 ∧ signedRingAdj 3 (mobiusRingSign 3) 1 2 = 1 ∧
      signedRingAdj 3 (mobiusRingSign 3) 2 0 = -1 ∧
      signedRingAdj 3 (mobiusRingSign 3) 0 2 = -1 ∧
      signedRingAdj 3 (mobiusRingSign 3) 0 0 = 0 := by
  simp [signedRingAdj, mobiusRingSign]

/-- The lowest Hückel ring energy is $\alpha + 2\beta$, and the lowest Möbius energy of the
one-atom ring is $\alpha - 2\beta$. -/
private theorem ringEnergy_values (α β : ℝ) :
    huckelRingEnergy α β 6 0 = α + 2 * β ∧ mobiusRingEnergy α β 1 0 = α - 2 * β := by
  constructor
  · simp [huckelRingEnergy]
  · simp [mobiusRingEnergy]
    ring

end DomainsTest.Chemistry.SpectralMolecularGraphTheory.HuckelModel
