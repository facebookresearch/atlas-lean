/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import MathlibExt.Algebra.Category.Grp.GrothendieckAddGroupConcrete

/-!
# Demazure root derivations on affine monoid algebras

The statement follows the ATLAS page *A Demazure root gives a homogeneous locally nilpotent
derivation*. The two embeddings identify the monoid with its image in the group completion
and the completion with the differences in the ambient lattice. This lets us test whether
an exponent belongs to the monoid itself, without assuming saturation.
-/

public section

open Algebra (GrothendieckAddGroup)
open Algebra.GrothendieckAddGroup

namespace AddMonoidAlgebra

/-- **Derivation associated to a Demazure root.** Let $k$ be an algebraically closed field of
characteristic zero and $S$ a finitely generated additive submonoid of a free abelian group of
finite rank. Write $M=S-S$ and let $S^*$ consist of the additive maps $M\to\mathbb Z$ that are
nonnegative on $S$. Suppose $R$ is a submonoid of $S^*$ such that whenever a sum of two elements
of $S^*$ belongs to $R$, both summands belong to $R$. Let $\rho$ correspond to $1$ under an
additive isomorphism $\mathbb N\simeq R$. Suppose $\alpha\in M$ satisfies $\rho(\alpha)=-1$ and
$m+\alpha\in S$ for all $m\in S$ with $\rho(m)>0$.

In $k[S]$ the basis monomials multiply by $\chi^m\chi^n=\chi^{m+n}$, with $\chi^0=1$.
Send $\chi^m$ to $\rho(m)\chi^{m+\alpha}$ if $\rho(m)>0$, with the integer coefficient cast
into $k$, and to zero if $\rho(m)=0$. This extends to a nonzero $k$-linear derivation $D$:
$D(fg)=fD(g)+gD(f)$. It sends the component of each degree $d\in M$ into that of degree
$d+\alpha$, where $\chi^m$ has degree $m$ and degrees outside $S$ have zero component. Each
element is killed by a positive iterate, and the iterate of order $\rho(m)+1$ kills $\chi^m$.

Source: [Roberto Díaz and Alvaro Liendo, *On the automorphism group of non-necessarily normal
affine toric varieties* (arXiv:2208.11755v2, Definition 3.1, p. 10, and Lemma 3.9 and its
preceding construction, p. 12) (not read; unverified)][diazliendo2024automorphism]. -/
theorem_wanted exists_derivation_of_demazureRoot
    (k : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    {L : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (S : AddSubmonoid L) (hS : S.FG) (R : AddSubmonoid (GrothendieckAddGroup S →+ ℤ))
    (e : ℕ ≃+ R) (α : GrothendieckAddGroup S) :
    let ι : S ↪ GrothendieckAddGroup S :=
      ⟨GrothendieckAddGroup.of, of_injective_iff_isCancelAdd.mpr inferInstance⟩
    let j : GrothendieckAddGroup S ↪ L :=
      ⟨GrothendieckAddGroup.lift S.subtype, by
        apply (injective_iff_map_eq_zero _).mpr
        intro x hx
        obtain ⟨a, b, rfl⟩ := exists_eq_of_sub_of x
        rw [map_sub, GrothendieckAddGroup.lift_of, GrothendieckAddGroup.lift_of,
          sub_eq_zero] at hx
        exact sub_eq_zero.mpr (congrArg ι (Subtype.ext hx))⟩
    let dual := {u : GrothendieckAddGroup S →+ ℤ | ∀ m : S, 0 ≤ u (ι m)}
    let ρ := (e 1).val
    (R : Set _) ⊆ dual →
    (∀ u ∈ dual, ∀ v ∈ dual, u + v ∈ R → u ∈ R ∧ v ∈ R) →
    ρ α = -1 →
    ∀ hshift : ∀ m : S, 0 < ρ (ι m) → (m : L) + j α ∈ S,
      ∃ D : Derivation k (AddMonoidAlgebra k S) (AddMonoidAlgebra k S),
        D ≠ 0 ∧
        (∀ m : S, D (single m 1) = if h : 0 < ρ (ι m) then
          single ⟨(m : L) + j α, hshift m h⟩ (ρ (ι m) : k) else 0) ∧
        (∀ d : GrothendieckAddGroup S, ∀ f ∈ gradeBy k ι d, D f ∈ gradeBy k ι (d + α)) ∧
        (∀ f : AddMonoidAlgebra k S, ∃ n : ℕ, 0 < n ∧ D^[n] f = 0) ∧
        ∀ m : S, D^[(ρ (ι m)).toNat + 1] (single m 1) = 0

end AddMonoidAlgebra
