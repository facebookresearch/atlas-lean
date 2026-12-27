/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.AlgebraCongruence

/-! # Subdirectly irreducible algebras

A finite-type algebra is subdirectly irreducible if its congruences other than equality
have a least element under inclusion. The carrier need not be finite.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w

/-- **Subdirectly irreducible algebras.** An algebra `A` of finite type `L` is subdirectly
irreducible if the set of its congruences distinct from equality has a least element under
relation inclusion.

Source: A. M. Nurakunov and M. M. Stronkowski, *Profiniteness in finitely generated varieties
is undecidable*, J. Symbolic Logic 83 (2018), 1566–1578, §2.1 of arXiv:1712.09056v1,
<https://doi.org/10.1017/jsl.2017.89>. -/
def IsSubdirectlyIrreducible (L : Language.{u, v}) (A : Type w) [L.Structure A]
    [L.IsFiniteTypeAlgebra A] : Prop :=
  ∃ r, IsLeast {s : A → A → Prop | L.IsAlgebraCongruence A s ∧ s ≠ Eq} r

/-- A one-element finite-type algebra is not subdirectly irreducible. Derived here from the
least-congruence definition. -/
theorem not_isSubdirectlyIrreducible_of_subsingleton (L : Language.{u, v}) (A : Type w)
    [L.Structure A] [L.IsFiniteTypeAlgebra A] [Subsingleton A] :
    ¬ L.IsSubdirectlyIrreducible A := by
  rintro ⟨r, ⟨⟨hr, hne⟩, _⟩⟩
  apply hne
  funext x y
  exact propext ⟨fun _ => Subsingleton.elim x y, fun h => h ▸ hr.isEquiv.refl x⟩

end FirstOrder.Language
