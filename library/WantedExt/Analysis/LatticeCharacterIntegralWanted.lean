/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.CondensedMatter.Crystallography.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integral of a lattice character over a reciprocal cell

For an invertible real basis matrix, the exponential character of each lattice
vector integrates over the reciprocal cell to the cell volume at the zero
vector and to zero elsewhere, and the two reciprocal cell volumes multiply to
$(2\pi)^n$.

Source: V. Ivrii, *Partial Differential Equations*, University of Toronto
APM346, Appendix 4.B.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace WantedExt.Analysis.LatticeCharacterIntegralWanted

/-- **Lattice cell.** For a real $n \times n$ matrix $E$, the lattice cell is the image $E(0,1)^n$
of the open unit cube under left multiplication by $E$. With $E$ invertible this is the fundamental
parallelepiped of the lattice $E\mathbb{Z}^n$.

Source: V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, Appendix 4.B (the
cell $Q$ in the proof of Theorem 4.B.1). -/
private noncomputable def latticeCell (n : ℕ) (E : Matrix (Fin n) (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  (fun x => E *ᵥ x) '' Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) 1

/-- **Reciprocal cell.** For an invertible real $n \times n$ matrix $E$, the reciprocal cell is the
image $(2\pi E^{-T})(0,1)^n$ of the open unit cube under left multiplication by $2\pi E^{-T}$, where
$E^{-T}$ is the inverse transpose of $E$. The definition is stated for arbitrary $E$ using Lean's
totalized matrix inverse, which equals the zero matrix when $\det E = 0$; the reciprocal-basis
meaning above is for invertible $E$.

Source: V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, Appendix 4.B (the
cell $Q^*$ in the proof of Theorem 4.B.1). -/
private noncomputable def reciprocalCell (n : ℕ) (E : Matrix (Fin n) (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  (fun x => (((2 : ℝ) * Real.pi) • (E⁻¹)ᵀ) *ᵥ x) ''
    Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) 1

/-- **Integral of a lattice character over a reciprocal cell.** Let $E$ be an invertible real $n
\times n$ matrix with $n \ge 1$ and let $\Gamma = E\mathbb{Z}^n$ be the lattice it spans. Write $Q =
E(0,1)^n$ and $Q^* = (2\pi E^{-T})(0,1)^n$ for the cells associated with these reciprocal bases, and
write $|Q|$ and $|Q^*|$ for their Lebesgue volumes. Then $|Q|\cdot|Q^*| = (2\pi)^n$, and for every
lattice vector $\ell \in \Gamma$ the exponential character $e^{-ik\cdot\ell}$ integrates over the
reciprocal cell to $|Q^*|$ when $\ell = 0$ and to $0$ otherwise.

Source: V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021, Appendix 4.B, Definition 4.B.3 and (4.B.9) (page 171), and the character integral and reciprocal volume in the proof of Theorem 4.B.1 (page 173, https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=183). -/
theorem_wanted lattice_character_integral (n : ℕ) (hn : 1 ≤ n)
    (E : Matrix (Fin n) (Fin n) ℝ) (hE : IsUnit E.det) :
    volume (latticeCell n E) * volume (reciprocalCell n E)
      = ENNReal.ofReal ((2 * Real.pi) ^ n) ∧
    ∀ ℓ ∈ Crystallography.Symmetry.basisLattice n E,
      (∫ k in reciprocalCell n E,
        Complex.exp (↑(-(k ⬝ᵥ ℓ)) * Complex.I) ∂volume)
        = if ℓ = 0 then ↑((volume (reciprocalCell n E)).toReal) else 0

end WantedExt.Analysis.LatticeCharacterIntegralWanted
