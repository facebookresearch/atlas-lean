/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Periodic diagonal matrix product density operators

For positive physical dimension $d$ and bond dimension $D$, one family of $d$ arbitrary
complex $D \times D$ matrices defines an unnormalized diagonal operator at each positive
chain length $L$. The trace of the ordered matrix product closes the chain periodically.
At a fixed length, positive semidefiniteness is equivalent to each word's trace being real
and nonnegative.

## References

G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García,
*Fundamental limitations in the purifications of tensor networks*,
Journal of Mathematical Physics 57(7), 071902 (2016), https://doi.org/10.1063/1.4954983,
Eq. (1) in § I (arXiv:1512.05709v2). The operator is defined before imposing positivity,
as in the setup of Problem 2, but its matrix entries need not be integers.
-/

@[expose] public section

open scoped ComplexOrder

namespace MathlibExt.QuantumInformation.Finite

variable {d D L : ℕ}

/-- **Periodic diagonal matrix product density operator.** Given $d$ arbitrary complex
$D \times D$ matrices `A` and a system size $L$, with $d,D,L \ge 1$, take the operator
on $(\mathbb{C}^d)^{\otimes L}$ in the standard product basis, indexed by words
`w : Fin L → Fin d`. Its diagonal entry at `w` is the trace of the product of the
matrices `A (w j)` in increasing site order $j = 0,\ldots,L-1$; every off-diagonal
entry is zero. The same family `A` is used at every site. No commutativity, positivity,
or normalization is required.

Source: De las Cuevas et al., *Fundamental limitations in the purifications of tensor
networks*, J. Math. Phys. 57(7), 071902 (2016), § I, Eq. (1) in arXiv:1512.05709v2. -/
noncomputable def periodicDiagonalMPDO [NeZero d] [NeZero D] [NeZero L]
    (A : Fin d → Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  Matrix.diagonal fun w ↦ Matrix.trace (List.ofFn fun j ↦ A (w j)).prod

variable [NeZero d] [NeZero D] [NeZero L]

/-- **Entries of a periodic diagonal matrix product density operator.** For positive
$d,D,L$ and arbitrary complex $D \times D$ matrices `A` indexed by `Fin d`, the entry at
words `u, v` is the trace of the site-ordered product for `u` if `u = v`, and zero otherwise. -/
theorem periodicDiagonalMPDO_apply (A : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (u v : Fin L → Fin d) :
    periodicDiagonalMPDO A u v =
      if u = v then Matrix.trace (List.ofFn fun j ↦ A (u j)).prod else 0 :=
  Matrix.diagonal_apply _ _ _

/-- **Positivity of a periodic diagonal matrix product density operator.** For positive
$d,D,L$ and arbitrary complex $D \times D$ matrices `A` indexed by `Fin d`, the operator
at length $L$ is positive semidefinite exactly when every word's site-ordered product has
trace with nonnegative real part and zero imaginary part. -/
theorem periodicDiagonalMPDO_posSemidef_iff (A : Fin d → Matrix (Fin D) (Fin D) ℂ) :
    (periodicDiagonalMPDO (L := L) A).PosSemidef ↔ ∀ w : Fin L → Fin d,
      let t := Matrix.trace (List.ofFn fun j ↦ A (w j)).prod
      0 ≤ t.re ∧ t.im = 0 := by
  simp only [periodicDiagonalMPDO, Matrix.posSemidef_diagonal_iff, Complex.nonneg_iff,
    eq_comm (a := (0 : ℝ))]

end MathlibExt.QuantumInformation.Finite

namespace MathlibExt.QuantumInformation.PeriodicDiagonalMPDOWanted

open MathlibExt.QuantumInformation.Finite

/-- **Periodic diagonal matrix product density operators.** For positive physical and bond
dimensions `d` and `D`, an arbitrary family `A` of complex square matrices defines, at every
positive length `L`, an operator on the product basis `Fin L → Fin d`. Its diagonal entries
are traces of the products in increasing site order; its off-diagonal entries are zero.
The same `A` is used at every site, and the trace closes the bond indices periodically.
No normalization or positivity of `A` or of the operator is assumed. The operator is
positive semidefinite exactly when every word's trace has nonnegative real part and zero
imaginary part.

The source reserves the name MPDO for families positive at every positive length; here
`periodicDiagonalMPDO` also denotes the unrestricted operator used in Problem 2. Integer
or rational entry restrictions concern decision inputs, not this complex construction.

Source: G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García,
*Fundamental limitations in the purifications of tensor networks*, J. Math. Phys. 57(7),
071902 (2016), https://doi.org/10.1063/1.4954983; arXiv:1512.05709v2, Eq. (1) and Problem 2. -/
theorem periodicDiagonalMPDO_specification
    (d D : ℕ) [NeZero d] [NeZero D] (A : Fin d → Matrix (Fin D) (Fin D) ℂ) :
    ∀ (L : ℕ) [NeZero L],
      (∀ u v : Fin L → Fin d,
        periodicDiagonalMPDO A u v =
          if u = v then Matrix.trace (List.ofFn fun j ↦ A (u j)).prod else 0) ∧
      ((periodicDiagonalMPDO (L := L) A).PosSemidef ↔ ∀ w : Fin L → Fin d,
        let t := Matrix.trace (List.ofFn fun j ↦ A (w j)).prod
        0 ≤ t.re ∧ t.im = 0) :=
  fun _ _ => ⟨periodicDiagonalMPDO_apply A, periodicDiagonalMPDO_posSemidef_iff A⟩

end MathlibExt.QuantumInformation.PeriodicDiagonalMPDOWanted
