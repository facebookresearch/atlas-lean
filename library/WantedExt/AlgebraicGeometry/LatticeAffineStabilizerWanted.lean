/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A finite set of lattice points with a small affine stabilizer: wanted statement

The group `GL_n(ℤ) ⋉ ℤⁿ` of affine automorphisms of the lattice `ℤⁿ` acts by
`(A, b) · v = A v + b`. For `n ≥ 3` there is a finite set `S ⊆ ℤⁿ` containing `0` whose
stabilizer, the set of pairs `(A, b)` mapping `S` onto itself, consists exactly of the pairs
`(A, 0)` in which the first `n - 1` columns of `A` are the first `n - 1` standard basis vectors
and the bottom entry of the last column is `1` or `-1`. This file states that result as a wanted
statement, with lattice points as functions `Fin n → ℤ` and `A` in Mathlib's `GL (Fin n) ℤ`.

## Main statements

* `exists_finset_affine_stabilizer_eq`: the wanted statement.

## References

* [B. Poonen, *Automorphisms mapping a point into a subvariety*][poonen2009automorphismsArxiv]
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.LatticeAffineStabilizerWanted

open Matrix

/-- **Affine automorphisms of the integer lattice that preserve a suitable finite set (wanted).**
Let `n ≥ 3`. Some finite set `S` of points of `ℤⁿ`, containing the zero vector, has the following
property: an affine automorphism `v ↦ A v + b` of `ℤⁿ`, with `A ∈ GL_n(ℤ)` and `b ∈ ℤⁿ`, maps
`S` onto `S` exactly when `b = 0`, every column of `A` but the last is the standard basis vector
with the same index, and the last diagonal entry of `A` is `1` or `-1`.

Source: [B. Poonen, *Automorphisms mapping a point into a subvariety*
(Lemma 2.1, p. 2)][poonen2009automorphismsArxiv]. -/
theorem_wanted exists_finset_affine_stabilizer_eq (n : ℕ) (hn : 3 ≤ n) :
    ∃ S : Finset (Fin n → ℤ), 0 ∈ S ∧
      ∀ (A : GL (Fin n) ℤ) (b : Fin n → ℤ),
        (fun v => (A : Matrix (Fin n) (Fin n) ℤ) *ᵥ v + b) '' (S : Set (Fin n → ℤ)) = S ↔
          b = 0 ∧
            (∀ i j : Fin n, (j : ℕ) + 1 < n →
              (A : Matrix (Fin n) (Fin n) ℤ) i j = if i = j then 1 else 0) ∧
            ((A : Matrix (Fin n) (Fin n) ℤ) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 1 ∨
              (A : Matrix (Fin n) (Fin n) ℤ) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = -1)

end WantedExt.AlgebraicGeometry.LatticeAffineStabilizerWanted
