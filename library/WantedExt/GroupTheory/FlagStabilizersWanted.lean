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
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.NumberTheory.AutomorphicForm.InducedSection

/-!
# Flag stabilizers in linear groups

Three statements about triangular subgroups of general linear groups:

* for the group `B` of invertible upper triangular $2 \times 2$ matrices over a field $k$, the
  subgroup `U` of its elements with both diagonal entries $1$ is normal, `U ≅ (k, +)`,
  `B ⧸ U ≅ kˣ × kˣ`, and `B` is solvable;
* for a complete flag of a finite-dimensional vector space over $\mathbb{F}_p$, some basis is
  adapted to the flag, and in it the endomorphisms preserving the flag and acting as the identity
  on its successive quotients are exactly the upper unitriangular matrices;
* these groups `U(F)` of a complete flag `F` are exactly the Sylow $p$-subgroups of
  $\mathrm{GL}(V)$, and $U(gF) = g\,U(F)\,g^{-1}$.

A complete flag of a vector space $W$ of dimension $n$ is written inline as a monotone family
`V : Fin (n + 1) → Submodule (ZMod p) W` with `finrank (V i) = i`. The group `B` is
`AutomorphicForm.borelSubgroup k`, and `U` is the intersection of the kernels of its diagonal
characters `AutomorphicForm.borelDiagFst` and `AutomorphicForm.borelDiagSnd`.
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

/-- **The matrices of flag automorphisms acting trivially on successive quotients.** Let $p$ be a
prime and $W$ a finite-dimensional vector space over $\mathbb{F}_p$ of dimension $n$, and let
$0 = V_0 \subseteq V_1 \subseteq \cdots \subseteq V_n = W$ be a complete flag, with
$\dim V_i = i$. Then there is an ordered basis $e_1, \ldots, e_n$ of $W$ such that
$e_1, \ldots, e_i$ span $V_i$ for every $i$. In this basis, a linear endomorphism $f$ of $W$
maps every $V_i$ into itself and induces the identity on every quotient $V_i / V_{i-1}$ exactly
when its matrix is upper triangular with every diagonal entry equal to $1$.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 5, Example 5.10, p. 81, which
constructs such a basis and identifies the matrices in it. -/
public theorem_wanted adaptedBasis_unitriangular (p : ℕ) [Fact p.Prime] (W : Type*)
    [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W]
    (V : Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) (hV : Monotone V)
    (hdim : ∀ i, finrank (ZMod p) (V i) = i) :
    ∃ b : Basis (Fin (finrank (ZMod p) W)) (ZMod p) W,
      (∀ i : Fin (finrank (ZMod p) W + 1),
        V i = Submodule.span (ZMod p) (b '' {j | j.val < i.val})) ∧
      ∀ f : W →ₗ[ZMod p] W,
        ((∀ i, ∀ v ∈ V i, f v ∈ V i) ∧
          ∀ i : Fin (finrank (ZMod p) W), ∀ v ∈ V i.succ, f v - v ∈ V i.castSucc) ↔
        ((LinearMap.toMatrix b b f).IsUpperTriangular ∧ ∀ i, LinearMap.toMatrix b b f i i = 1)

/-- **Sylow $p$-subgroups of $\mathrm{GL}(V)$ from complete flags.** Let $p$ be a prime and $W$ a
finite-dimensional vector space over $\mathbb{F}_p$ of dimension $n$. For a complete flag
$F = (V_i)_{0 \le i \le n}$ of $W$ (monotone, with $\dim V_i = i$), let $U(F)$ be the set of
$g \in \mathrm{GL}(W)$ that map every $V_i$ into itself and induce the identity on every quotient
$V_i / V_{i-1}$. Then every $U(F)$ is a Sylow $p$-subgroup of $\mathrm{GL}(W)$, every Sylow
$p$-subgroup is $U(F)$ for some complete flag $F$, and for $g \in \mathrm{GL}(W)$, writing $gF$
for the flag of images $g(V_i)$, $U(gF) = g\,U(F)\,g^{-1}$.

Source: J. S. Milne, *Group Theory*, v4.01 (2025), Chapter 5, Example 5.10, p. 81, which shows
that the groups $U(F)$ are Sylow $p$-subgroups, that $U(gF) = g\,U(F)\,g^{-1}$, and that the
Sylow $p$-subgroups are precisely these groups. -/
public theorem_wanted sylow_eq_flagUnipotent (p : ℕ) [Fact p.Prime] (W : Type*)
    [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W] :
    let IsFlag : (Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) → Prop :=
      fun V => Monotone V ∧ ∀ i, finrank (ZMod p) (V i) = i
    let U : (Fin (finrank (ZMod p) W + 1) → Submodule (ZMod p) W) →
        Set (LinearMap.GeneralLinearGroup (ZMod p) W) :=
      fun V => {g | (∀ i, ∀ v ∈ V i, (g : W →ₗ[ZMod p] W) v ∈ V i) ∧
        ∀ i : Fin (finrank (ZMod p) W), ∀ v ∈ V i.succ,
          (g : W →ₗ[ZMod p] W) v - v ∈ V i.castSucc}
    (∀ V, IsFlag V → ∃ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W),
        (P : Set (LinearMap.GeneralLinearGroup (ZMod p) W)) = U V) ∧
      (∀ P : Sylow p (LinearMap.GeneralLinearGroup (ZMod p) W), ∃ V, IsFlag V ∧
        (P : Set (LinearMap.GeneralLinearGroup (ZMod p) W)) = U V) ∧
      ∀ (g : LinearMap.GeneralLinearGroup (ZMod p) W) V, IsFlag V →
        U (fun i => (V i).map (g : W →ₗ[ZMod p] W)) = {x | ∃ h ∈ U V, x = g * h * g⁻¹}

end WantedExt.GroupTheory.FlagStabilizersWanted
