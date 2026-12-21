/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/OAI/RepresentationTheory/PartialPermutation/Model.lean`, lines 9–108, and the same
definitions and statement in `lean/ComparatorChallenges/PartialPermutation.lean`, lines 9–111
(`openai/math` at `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`).
The repository's license names no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portions: `blockSubgroup` and `IrreducibleIndex`, kept under those names (the index
here over Mathlib's left regular representation, `regularModule`, in place of `regularRep`);
the finiteness instances `components_finite` and `irreducibleIndex_fintype`, restated as the
`Fintype (IrreducibleIndex n)` instance; `IsUnitary`, `complexFourier`, `mass`, `LeftCosetCap`,
`irreducibleDegree` (with `componentSimple` and `irreducibleSpace`) and
`symmetricDegreeConstant` (with `inverseDegreeSum` and `symmetricInverseDegreeSum`), restated
as the unitarity condition and the fields `fourier`, `mass`, `caps`, `d` and `C` of
`CosetCapSetup` with their specifications; and the block hypotheses of
`ComplementaryCosetsFiniteStatement`, restated as those of `complementaryPermutationCosetCaps`.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import MathlibExt.RepresentationTheory.FourierTransformFiniteGroup

/-!
# Complementary permutation coset caps

Block coset-cap predicates and their mass, Fourier, and irreducible-dimension conventions.
-/

@[expose] public section

open scoped BigOperators

universe w

namespace MathlibExt.Probability.ComplementaryPermutationCosetCapsWanted

/-- Permutations supported on a block: all points of its complement are fixed. -/
def blockSubgroup {X : Type*} (M : Set X) : Subgroup (Equiv.Perm X) :=
  fixingSubgroup (Equiv.Perm X) Mᶜ

/-- The complex group-algebra module of the left regular action of the symmetric group. -/
noncomputable abbrev regularModule (n : ℕ) :=
  (Representation.leftRegular ℂ (Equiv.Perm (Fin n))).asModule

/-- The distinct isotypic components of the complex regular module of the symmetric group. -/
noncomputable abbrev IrreducibleIndex (n : ℕ) :=
  isotypicComponents (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n)

noncomputable instance instFintypeIrreducibleIndex (n : ℕ) : Fintype (IrreducibleIndex n) := by
  letI : IsNoetherian (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n) :=
    isNoetherian_of_tower ℂ inferInstance
  exact Fintype.ofFinite _

open Classical in
/-- Left-coset caps, mass, Fourier operators, simple degrees and the inverse-degree supremum.
Each specification refers to the fields of this same bundle. -/
structure CosetCapSetup.{u, v} {X : Type u} [Fintype X] [DecidableEq X] {b : ℕ}
    (M : Fin b → Set X) where
  /-- The left-coset cap predicate for each block. -/
  caps : Fin b → (Equiv.Perm X → ℝ) → ℝ → Prop
  /-- The total (not averaged) mass of a real weight. -/
  mass : (Equiv.Perm X → ℝ) → ℝ
  /-- The unnormalized Fourier endomorphism at a finite-dimensional unitary representation. -/
  fourier : ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V],
    {ρ : Representation ℂ (Equiv.Perm X) V //
      ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w} →
    (Equiv.Perm X → ℝ) → Module.End ℂ V
  /-- The complex dimension of one simple summand of the indexed isotypic component. -/
  d : ∀ n : ℕ, IrreducibleIndex n → ℕ
  /-- The totalized supremum of inverse-degree sums, evaluated at a positive exponent. -/
  C : {u : ℝ // 0 < u} → ℝ
  /-- A cap bounds the sum on every left coset by the budget divided by the subgroup index. -/
  caps_spec : ∀ i f B, caps i f B ↔ ∀ g : Equiv.Perm X,
    (∑ h : blockSubgroup (M i), f (g * h.val)) ≤
      B / ((blockSubgroup (M i)).index : ℝ)
  /-- Mass sums the weights of all permutations. -/
  mass_spec : ∀ f, mass f = ∑ g, f g
  /-- The Fourier operator sums the representation matrices with the given weights. -/
  fourier_spec : ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V]
      (ρ : {ρ : Representation ℂ (Equiv.Perm X) V //
        ∀ g v w, inner ℂ (ρ g v) (ρ g w) = inner ℂ v w})
      (f : Equiv.Perm X → ℝ),
    fourier V ρ f = ∑ g, (f g : ℂ) • ρ.val g
  /-- Each degree comes from a simple submodule of the indicated isotypic type. -/
  d_spec : ∀ (n : ℕ) (lam : IrreducibleIndex n),
    ∃ T : Submodule (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (regularModule n),
      IsSimpleModule (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) T ∧
      lam.val = isotypicComponent (MonoidAlgebra ℂ (Equiv.Perm (Fin n)))
        (regularModule n) T ∧
      d n lam = Module.finrank ℂ T
  /-- The supremum uses the same degrees, over symmetric groups on at least one letter. -/
  C_spec : ∀ u : {u : ℝ // 0 < u}, C u =
    sSup {a : ℝ | ∃ n : ℕ, 1 ≤ n ∧
      a = ∑ lam : IrreducibleIndex n, (d n lam : ℝ) ^ (-u.val)}

/-- The coset-cap setup of an arbitrary finite family of blocks `M i` of a finite set `X`.
The cap of block `i` is the predicate
`caps i f B ↔ ∀ g, ∑ h ∈ H i, f (g * h) ≤ B / [Sym(X) : H i]`, where `H i` is the subgroup of
permutations fixing every point outside `M i`. The mass of `f` is `∑ g, f g`, and the Fourier
operator at a unitary representation `ρ` is `∑ g, (f g : ℂ) • ρ g`. For each isotypic
component `λ` of the regular module of `S_n`, `d n λ` is the complex dimension of a simple
submodule chosen from the membership of `λ` among the isotypic components, and `C u` is the
real supremum `sSup {∑ λ, d n λ ^ (-u) | n ≥ 1}` of the sums built from these same degrees.

No hypothesis is placed on the blocks: they may be empty, overlap or fail to cover `X`, and
the family may be empty (then there are no caps). The mass, Fourier operator, degrees and `C`
do not depend on the blocks. -/
noncomputable def cosetCapSetup {X : Type*} [Fintype X] [DecidableEq X] {b : ℕ}
    (M : Fin b → Set X) : CosetCapSetup.{_, w} M := by
  classical
  let degree (n : ℕ) (lam : IrreducibleIndex n) := Module.finrank ℂ lam.property.choose
  exact
    { caps := fun i f B => ∀ g : Equiv.Perm X,
        (∑ h : blockSubgroup (M i), f (g * h.val)) ≤ B / ((blockSubgroup (M i)).index : ℝ)
      mass := fun f => ∑ g, f g
      fourier := fun _ _ _ _ ρ f =>
        MathlibExt.RepresentationTheory.FourierTransformFiniteGroup.fourier ρ.val
          (fun g => (f g : ℂ))
      d := degree
      C := fun u => sSup {a : ℝ | ∃ n : ℕ, 1 ≤ n ∧
        a = ∑ lam : IrreducibleIndex n, (degree n lam : ℝ) ^ (-u.val)}
      caps_spec := fun _ _ _ => Iff.rfl
      mass_spec := fun _ => rfl
      fourier_spec := fun _ _ _ _ _ _ => rfl
      d_spec := fun _ lam =>
        ⟨lam.property.choose, lam.property.choose_spec.1, lam.property.choose_spec.2, rfl⟩
      C_spec := fun _ => rfl }

/-- **Complementary permutation coset caps.** Let `X` be finite and partitioned into
`b > 0` nonempty, pairwise disjoint blocks `M i`. Put `G = Sym(X)`, and let `H i` be the
subgroup of permutations fixing every point outside `M i`. The setup bundles five
conventions, each fixed by its formula.

The cap predicates satisfy
`caps i f B ↔ ∀ g, ∑ h ∈ H i, f (g * h) ≤ B / [G : H i]`; no positivity or normalization
is imposed on `f`. The mass of `f` is `∑ g, f g`. At each unitary complex representation
`ρ` on a finite-dimensional inner-product space, the Fourier operator is the unnormalized
`∑ g, (f g : ℂ) • ρ g`.

Irreducibles of `S_n` are indexed by the isotypic components of its left regular
representation. For each such component `λ`, `d_λ` is the complex dimension of a simple
submodule whose isotypic component is `λ`, not the dimension of `λ` itself. For `u > 0`,
`C(u) = sup_{n ≥ 1} ∑ λ, d_λ^(-u)` is the totalized real supremum, with no boundedness
hypothesis.

Sources: [OAI.PartialPermutation model definitions](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/PartialPermutation/Model.lean#L9-L108)
and [the matching challenge statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/PartialPermutation.lean#L9-L111).
-/
-- The four block hypotheses keep the source model's statement; the construction is
-- `cosetCapSetup`, which needs none of them, hence the `_` names.
noncomputable def complementaryPermutationCosetCaps {X : Type*} [Fintype X] [DecidableEq X]
    (b : ℕ) (_hb : 0 < b) (M : Fin b → Set X)
    (_hM : ∀ i, (M i).Nonempty)
    (_hdisjoint : Pairwise (fun i j => Disjoint (M i) (M j)))
    (_hcover : (⋃ i, M i) = Set.univ) :
    CosetCapSetup.{_, w} M :=
  cosetCapSetup M

end MathlibExt.Probability.ComplementaryPermutationCosetCapsWanted
