/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.NumberTheory.AutomorphicForm.InducedSection

/-!
# Flag stabilizers in linear groups

One statement about a triangular subgroup of general linear groups:

* for the group `B` of invertible upper triangular $2 \times 2$ matrices over a field $k$, the
  subgroup `U` of its elements with both diagonal entries $1$ is normal, `U ≅ (k, +)`,
  `B ⧸ U ≅ kˣ × kˣ`, and `B` is solvable.

The group `B` is `AutomorphicForm.borelSubgroup k`, and `U` is the intersection of the kernels of
its diagonal characters `AutomorphicForm.borelDiagFst` and `AutomorphicForm.borelDiagSnd`.

For a complete flag `F` of a finite-dimensional vector space over $\mathbb{F}_p$, let `U(F)` be the
group of the automorphisms preserving the flag and acting as the identity on its successive
quotients. `MathlibExt.GroupTheory.FlagStabilizers` proves that some basis is adapted to the flag,
and that in it the matrices of these automorphisms are exactly the upper unitriangular ones.
`MathlibExt.GroupTheory.FlagStabilizersSylowEqFlagUnipotent` proves that the groups `U(F)` are
exactly the Sylow $p$-subgroups of $\mathrm{GL}(V)$, and that $U(gF) = g\,U(F)\,g^{-1}$.
-/

@[expose] public section

namespace WantedExt.GroupTheory.FlagStabilizersWanted

open Module

/-- **The unipotent subgroup and quotient of the two-dimensional triangular group.** Let $k$ be a
field and let $B$ be the group of invertible upper triangular $2 \times 2$ matrices over $k$
(`AutomorphicForm.borelSubgroup k`). Let $U$ be the subgroup of the elements of $B$ whose two
diagonal entries are $1$ (the intersection of the kernels of the diagonal characters
`AutomorphicForm.borelDiagFst` and `AutomorphicForm.borelDiagSnd`), that is, the matrices
$\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix}$ with $t \in k$. Then $U$ is normal in $B$, $U$ is
isomorphic to the additive group of $k$, $B / U$ is isomorphic to $k^\times \times k^\times$, and
$B$ is solvable.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 6, Example 6.5, p. 90, states these
facts for the upper triangular subgroup of $\mathrm{GL}_2$ over any field. -/
public theorem_wanted upperTriangularTwo_unipotent (k : Type*) [Field k] :
    ((AutomorphicForm.borelDiagFst (A := k)).ker ⊓
        (AutomorphicForm.borelDiagSnd (A := k)).ker).Normal ∧
      Nonempty (↥((AutomorphicForm.borelDiagFst (A := k)).ker ⊓
        (AutomorphicForm.borelDiagSnd (A := k)).ker) ≃* Multiplicative k) ∧
      Nonempty ((↥(AutomorphicForm.borelSubgroup k) ⧸
        ((AutomorphicForm.borelDiagFst (A := k)).ker ⊓
          (AutomorphicForm.borelDiagSnd (A := k)).ker)) ≃* kˣ × kˣ) ∧
      Group.IsSolvable ↥(AutomorphicForm.borelSubgroup k)

end WantedExt.GroupTheory.FlagStabilizersWanted
