/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Isotypic components of the regular module and minimal two-sided ideals

For a finite-dimensional algebra over a field whose finite-dimensional modules are internal
direct sums of simple submodules, the nonzero isotypic components of the regular left module are
the minimal nonzero two-sided ideals, and every two-sided ideal is the sum of an independent set
of them.
-/

universe u

namespace MetaMathlibExt

/-- **Isotypic components and minimal two-sided ideals.** Let $A$ be a finite-dimensional unital
algebra over a field $F$ such that every left $A$-module $M$ of finite dimension over $F$ (with
compatible actions of $F$ and $A$, and $M$ in the universe of $A$) is the internal direct sum of
simple submodules: there are simple submodules $S_i$ of $M$ ($i \in \iota$), independent, whose
sum is $M$. For a simple submodule $S$ of the regular left module ${}_AA$, the isotypic component
of type $S$ is the sum of all submodules of ${}_AA$ isomorphic to $S$; call these the nonzero
isotypic components of ${}_AA$. Then:

* a left ideal $I$ of $A$ is a nonzero isotypic component of ${}_AA$ if and only if it is a
  minimal nonzero two-sided ideal: $I$ is two-sided, $I \ne 0$, and every nonzero two-sided ideal
  $J \subseteq I$ equals $I$;
* every two-sided ideal $I$ of $A$ is the sum of an independent set of nonzero isotypic
  components of ${}_AA$, that is, their internal direct sum.

Source: as stated on the repository page
[Isotypic components and minimal two-sided ideals](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Algebra/modules/finite-dimensional-algebra-modules/semisimple-modules-and-centralizers/isotypic-components-of-the-regular-module.md),
which credits [J. S. Milne, *Group Theory* (version 4.01, Chapter 7, conventions on p. 101 and
Proposition 7.17, p. 108; isotypic components on p. 107)][milne2025gt] (not read; unverified). -/
public theorem isotypicComponents_regularModule {F A : Type u} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A]
    (hA : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
      [FiniteDimensional F M], ∃ (ι : Type u) (S : ι → Submodule A M),
        (∀ i, IsSimpleModule A (S i)) ∧ iSupIndep S ∧ ⨆ i, S i = ⊤) :
    (∀ I : Submodule A A,
      ((∃ S : Submodule A A, IsSimpleModule A S ∧ I = isotypicComponent A A S) ↔
        Ideal.IsTwoSided I ∧ I ≠ ⊥ ∧
          ∀ J : Submodule A A, Ideal.IsTwoSided J → J ≠ ⊥ → J ≤ I → J = I)) ∧
    ∀ I : Submodule A A, Ideal.IsTwoSided I →
      ∃ s : Set (Submodule A A),
        (∀ c ∈ s, ∃ S : Submodule A A, IsSimpleModule A S ∧ c = isotypicComponent A A S) ∧
          sSupIndep s ∧ I = sSup s := by
  -- `A` is a semisimple left module over itself.
  obtain ⟨ι, S, hS, -, htop⟩ := hA A
  have : IsSemisimpleModule A A := .of_sSup_simples_eq_top <|
    top_unique <| htop.symm.le.trans <| iSup_le fun i => le_sSup (hS i)
  -- The endomorphisms of the regular module are the right multiplications, so a left ideal is
  -- fully invariant exactly when it is two-sided.
  have key : ∀ I : Submodule A A, I.IsFullyInvariant ↔ Ideal.IsTwoSided I := by
    intro I
    constructor
    · intro h
      refine ⟨fun b ha => ?_⟩
      simpa using h (AlgEquiv.moduleEndSelf F (MulOpposite.op b)) ha
    · intro h f x hx
      obtain ⟨b, rfl⟩ := (AlgEquiv.moduleEndSelf (R := F) (A := A)).surjective f
      simpa using h.mul_mem_of_left b.unop hx
  -- A two-sided ideal is fully invariant, hence the sum of the isotypic components it contains.
  have decomp : ∀ I : Submodule A A, Ideal.IsTwoSided I →
      ∃ s ⊆ isotypicComponents A A, sSupIndep s ∧ I = sSup s := by
    intro I hI
    obtain ⟨s, hs, rfl⟩ := isFullyInvariant_iff_sSup_isotypicComponents.mp ((key I).mpr hI)
    exact ⟨s, hs, (sSupIndep_isotypicComponents A A).mono hs, rfl⟩
  -- Two isotypic components, one inside the other, are equal.
  have disj : ∀ c ∈ isotypicComponents A A, ∀ d ∈ isotypicComponents A A, d ≤ c → d = c := by
    intro c hc d hd hdc
    by_contra hne
    have hcd : c ∈ isotypicComponents A A \ {d} :=
      ⟨hc, fun h => hne (Set.mem_singleton_iff.mp h).symm⟩
    have h1 : Disjoint d c := (sSupIndep_isotypicComponents A A hd).mono_right (le_sSup hcd)
    exact (bot_lt_isotypicComponents hd).ne' (h1.eq_bot_of_le hdc)
  refine ⟨fun I => ⟨fun hI => ⟨?_, (bot_lt_isotypicComponents hI).ne', fun J hJ hJ0 hJI => ?_⟩,
    fun ⟨hI, hI0, hmin⟩ => ?_⟩, fun I hI => ?_⟩
  · exact (key I).mp (.of_mem_isotypicComponents hI)
  · obtain ⟨s, hs, -, rfl⟩ := decomp J hJ
    obtain ⟨d, hd⟩ : s.Nonempty := by
      by_contra he
      exact hJ0 (by simp [Set.not_nonempty_iff_eq_empty.mp he])
    refine hJI.antisymm ?_
    rw [← disj I hI d (hs hd) ((le_sSup hd).trans hJI)]
    exact le_sSup hd
  · obtain ⟨s, hs, -, rfl⟩ := decomp I hI
    obtain ⟨c, hc⟩ : s.Nonempty := by
      by_contra he
      exact hI0 (by simp [Set.not_nonempty_iff_eq_empty.mp he])
    have hcI : c = sSup s := hmin c ((key c).mp (.of_mem_isotypicComponents (hs hc)))
      (bot_lt_isotypicComponents (hs hc)).ne' (le_sSup hc)
    exact hcI ▸ hs hc
  · obtain ⟨s, hs, hind, rfl⟩ := decomp I hI
    exact ⟨s, fun c hc => hs hc, hind, rfl⟩

end MetaMathlibExt
