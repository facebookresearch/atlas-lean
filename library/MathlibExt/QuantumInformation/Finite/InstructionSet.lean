/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Instruction sets for the special unitary group

For `d ≥ 2`, an instruction set is a finite, inverse-closed set of gates in `SU(d)`
whose ordered products approximate every element of `SU(d)` in the Euclidean operator norm.

## References

* Christopher M. Dawson and Michael A. Nielsen, *The Solovay-Kitaev algorithm*,
  Quantum Information and Computation 6 (2006), 81–95, Section 2, Definition 1 and
  the subsequent definition of approximation in operator norm, https://doi.org/10.26421/qic6.1-6.
-/

open scoped Matrix.Norms.L2Operator

namespace MathlibExt.QuantumInformation.Finite

variable {d : ℕ}

/-- **Instruction set for $SU(d)$.** A finite set `G` of determinant-one unitary matrices
is an instruction set if `d ≥ 2`, it contains the inverse (conjugate transpose) of every
one of its gates, and for every `U ∈ SU(d)` and `ε > 0` there is a list of gates from `G`
whose product in list order is at Euclidean operator-norm distance strictly less than `ε`
from `U`, without a global phase adjustment. The empty list has product `1`.
This is Dawson and Nielsen, *The Solovay-Kitaev algorithm*, Section 2, Definition 1 and
its operator-norm convention, with the dimension restricted to `d ≥ 2`. -/
public def IsInstructionSet (G : Finset (Matrix.specialUnitaryGroup (Fin d) ℂ)) : Prop :=
  2 ≤ d ∧ (∀ g ∈ G, g⁻¹ ∈ G) ∧
    ∀ (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (ε : ℝ), 0 < ε →
      ∃ w : List (Matrix.specialUnitaryGroup (Fin d) ℂ),
        (∀ g ∈ w, g ∈ G) ∧ ‖(U : Matrix (Fin d) (Fin d) ℂ) - ↑w.prod‖ < ε

namespace IsInstructionSet

variable {G : Finset (Matrix.specialUnitaryGroup (Fin d) ℂ)}

/-- **Minimum dimension.** If `G` is an instruction set for `SU(d)`, then `2 ≤ d`. -/
public theorem two_le (hG : IsInstructionSet G) : 2 ≤ d := hG.1

/-- **Inverse gate membership.** If `G` is an instruction set for `SU(d)` and `g ∈ G`,
then `g⁻¹ ∈ G`. -/
public theorem inv_mem (hG : IsInstructionSet G) {g : Matrix.specialUnitaryGroup (Fin d) ℂ}
    (hg : g ∈ G) : g⁻¹ ∈ G := hG.2.1 g hg

/-- **Approximating word.** For an instruction set `G` for `SU(d)`, a target `U ∈ SU(d)` and
`ε > 0`, there is a list of gates from `G` whose product in list order is at Euclidean
operator-norm distance strictly less than `ε` from `U`. -/
public theorem exists_word (hG : IsInstructionSet G) (U : Matrix.specialUnitaryGroup (Fin d) ℂ)
    {ε : ℝ} (hε : 0 < ε) : ∃ w : List (Matrix.specialUnitaryGroup (Fin d) ℂ),
    (∀ g ∈ w, g ∈ G) ∧ ‖(U : Matrix (Fin d) (Fin d) ℂ) - ↑w.prod‖ < ε :=
  hG.2.2 U ε hε

end IsInstructionSet

end MathlibExt.QuantumInformation.Finite
