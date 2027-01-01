/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Karr's affine-equality abstract domain: stated results

The canonical representation of a nonempty element of Karr's affine-equality domain, an affine
subspace of $\mathbb K^n$, by a full-row-rank augmented matrix in reduced row echelon form, stated
as a wanted result. The domain itself, its Galois insertion, meet and join are in
`CSLibExt.Languages.StaticAnalysis.KarrDomain`.

## References

* [M. Karr, *Affine relationships among variables of a program* (Acta Informatica 6(2), 1976,
  Sections 2–3) (not read; unverified)][karr1976affine]
* [M. Müller-Olm and H. Seidl, *A note on Karr's algorithm* (ICALP 2004, LNCS 3142, Section 2)
  (not read; unverified)][mullerolm2004karr]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.StaticAnalysis

open Matrix

/-- **Canonical form of an element of Karr's domain.** M. Karr (Sections 2–3) and M. Müller-Olm
and H. Seidl (Section 2), the sources cited for Karr's affine-equality domain (not read;
unverified), state that, for a field $\mathbb K$ (primarily $\mathbb Q$), each nonempty affine
subspace of $\mathbb K^n$ of codimension $r$ is represented by its canonical full-row-rank
$r \times (n + 1)$ augmented matrix $[A \mid b]$ in reduced row echelon form, with no pivot in
the last column.

This wanted statement asserts that, for a field $\mathbb K$, $n \in \mathbb N$ and a nonempty
affine subspace $V$ of $\mathbb K^n$ of codimension $r = \dim(\mathbb K^n / D)$, where $D$ is the
direction of $V$, there is exactly one $r \times (n + 1)$ matrix $M = [A \mid b]$ over
$\mathbb K$, with $A \in \mathbb K^{r \times n}$ its first $n$ columns and $b \in \mathbb K^r$ its
last column, such that $M$ is in reduced row echelon form, $M$ has rank $r$, no row of $M$ has its
leading entry in the last column, and $V = \{x \in \mathbb K^n \mid Ax = b\}$.

Source: [M. Karr, *Affine relationships among variables of a program* (Acta Informatica 6(2),
1976, Sections 2–3) (not read; unverified)][karr1976affine]; [M. Müller-Olm and H. Seidl, *A note
on Karr's algorithm* (ICALP 2004, LNCS 3142, Section 2)
(not read; unverified)][mullerolm2004karr]. -/
public theorem_wanted existsUnique_isReducedRowEchelon_augmented {𝕂 : Type*} [Field 𝕂] {n : ℕ}
    (V : AffineSubspace 𝕂 (Fin n → 𝕂)) (hV : (V : Set (Fin n → 𝕂)).Nonempty) :
    ∃! M : Matrix (Fin (Module.finrank 𝕂 ((Fin n → 𝕂) ⧸ V.direction))) (Fin (n + 1)) 𝕂,
      M.IsReducedRowEchelon ∧ M.rank = Module.finrank 𝕂 ((Fin n → 𝕂) ⧸ V.direction) ∧
      (∀ i, ¬M.IsLeadingEntry i (Fin.last n)) ∧
      (V : Set (Fin n → 𝕂)) = {x | M.submatrix id Fin.castSucc *ᵥ x = M.col (Fin.last n)}

end Cslib.StaticAnalysis
