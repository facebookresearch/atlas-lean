/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.PEquiv
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Permutoids and their developments

Given a set `X`, the partial permutations of `X` are the bijections from a non-empty subset of `X`
onto a subset of `X`. A *permutoid* `(Π; X)` is a collection `Π` of such maps that contains the
identity of `X` and in which each defined composition of two members has at most one extension in
`Π`. This file defines permutoids, their morphisms, quotient maps and quotient permutoids,
isomorphisms, extensions and complete extensions, and developable permutoids and their
developments, after M. R. Bridson and H. Wilton.

## Main definitions

* `Permutoid X`: a permutoid on `X`.
* `Permutoid.IsTrivial`: the permutoid is trivial, its only member being the identity.
* `Permutoid.Hom P P'`: a morphism `(φ, Φ)` from `P` to `P'`.
* `Permutoid.Hom.IsQuotientMap`, `Permutoid.IsQuotient`: quotient maps and quotient permutoids.
* `Permutoid.Hom.IsIso`: isomorphisms.
* `Permutoid.Hom.IsExtension`, `Permutoid.Hom.IsCompleteExtension`: extensions and complete
  extensions.
* `Permutoid.IsDevelopment`, `Permutoid.IsDevelopable`: developments and developable permutoids.

## Main statements

* `Permutoid.IsDevelopment.finite`: a permutoid with a development is finite.

## Implementation notes

A partial permutation of `X` is a partial equivalence `p : X ≃. X` (Mathlib's `PEquiv`) other
than `⊥`, the partial equivalence with empty domain. Its domain is the set of points `x` at which
`p x` is defined, and `y ∈ p x` says that `p` maps `x` to `y`. A partial permutation `q` extends
`p` exactly when `p ≤ q` in Mathlib's order on partial equivalences. The composition `p · q` of
the source, the map `x ↦ p (q x)` on the points `x` of the domain of `q` with `q x` in the domain
of `p`, is `q.trans p`; it is defined when it is not `⊥`. A permutoid is finite when `X` is, which
is Mathlib's `Finite X`.

The predicates are not exposed to importing modules: the lemmas `Permutoid.isTrivial_iff`,
`Permutoid.Hom.isQuotientMap_iff`, `Permutoid.Hom.isIso_iff`, `Permutoid.Hom.isExtension_iff`,
`Permutoid.Hom.isCompleteExtension_iff`, `Permutoid.isQuotient_iff`, `Permutoid.isDevelopment_iff`
and `Permutoid.isDevelopable_iff` unfold them.

## References

* M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and rigid
  pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
  arXiv:1405.4368v2, whose numbering is used: Section 2 (pp. 2–3), with Definition 2.1 (p. 2),
  and Remarks 2.2 (p. 3).
-/

public section

universe u v

/-- **Permutoids.** A *permutoid* `(Π; X)` consists of a set `X` together with partial permutations
of `X`, collected in a set `Π`, each a partial equivalence `p : X ≃. X` with non-empty domain
(`p ≠ ⊥`), such that `Π` contains the identity `1_X` of `X`, and for all `p, q ∈ Π` whose
composition `p · q` (the partial equivalence `q.trans p`) is defined, that is, not `⊥`, at most one
`r ∈ Π` extends `p · q`. Here a partial permutation `r` extends `s` when `s ≤ r`: the domain of `s`
lies in that of `r`, and `r` agrees with `s` on it.

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 2, and Definition 2.1, p. 2). The source's text asks for
`ran(p) ∩ dom(q)` to be non-empty for `p · q` to be defined, while its formula defines `p · q` on
`q⁻¹(ran(q) ∩ dom(p))`; the condition used here, that `q.trans p` is not `⊥`, matches the
formula. -/
structure Permutoid (X : Type u) where
  /-- The members of `Π`, partial permutations of `X`. -/
  carrier : Set (X ≃. X)
  /-- Every member of `Π` has a non-empty domain. -/
  ne_bot : ∀ p ∈ carrier, p ≠ ⊥
  /-- `Π` contains the identity `1_X` of `X`. -/
  refl_mem : PEquiv.refl X ∈ carrier
  /-- For all `p, q ∈ Π` whose composition `p · q` is defined, at most one `r ∈ Π` extends
  `p · q`. -/
  eq_of_trans_le : ∀ p ∈ carrier, ∀ q ∈ carrier, q.trans p ≠ ⊥ →
    ∀ r ∈ carrier, ∀ r' ∈ carrier, q.trans p ≤ r → q.trans p ≤ r' → r = r'

namespace Permutoid

variable {X : Type u} {X' : Type v}

/-- **Trivial permutoids.** A permutoid `(Π; X)` is *trivial* if `Π = {1_X}`.

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Definition 2.1, p. 2). -/
def IsTrivial (P : Permutoid X) : Prop :=
  P.carrier = {PEquiv.refl X}

/-- A permutoid `(Π; X)` is trivial exactly when `Π = {1_X}`. -/
theorem isTrivial_iff (P : Permutoid X) : P.IsTrivial ↔ P.carrier = {PEquiv.refl X} :=
  Iff.rfl

/-- **Morphisms of permutoids.** A *morphism* `(φ, Φ) : (Π; X) → (Π'; X')` of permutoids consists of
a map `φ : Π → Π'` and a map `Φ : X → X'` such that `φ(1_X) = 1_{X'}`; for every `p ∈ Π` and every
`x` in the domain of `p`, the point `Φ(x)` lies in the domain of `φ(p)` and `φ(p)(Φ(x)) = Φ(p(x))`;
and `φ(r)` extends `φ(p) · φ(q)` whenever `p, q, r ∈ Π`, the composition `p · q` is defined and `r`
extends it.

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 2). -/
structure Hom (P : Permutoid X) (P' : Permutoid X') where
  /-- The map `φ : Π → Π'`. -/
  permMap : P.carrier → P'.carrier
  /-- The map `Φ : X → X'` on points. -/
  pointMap : X → X'
  /-- `φ(1_X) = 1_{X'}`. -/
  permMap_refl : permMap ⟨PEquiv.refl X, P.refl_mem⟩ = ⟨PEquiv.refl X', P'.refl_mem⟩
  /-- For every `p ∈ Π`, if `p` maps `x` to `y`, then `φ(p)` maps `Φ(x)` to `Φ(y)`. -/
  pointMap_mem : ∀ (p : P.carrier) (x y : X), y ∈ (p : X ≃. X) x →
    pointMap y ∈ (permMap p : X' ≃. X') (pointMap x)
  /-- `φ(r)` extends `φ(p) · φ(q)` whenever `r ∈ Π` extends the defined composition `p · q`. -/
  trans_le : ∀ p q r : P.carrier, (q : X ≃. X).trans (p : X ≃. X) ≠ ⊥ →
    (q : X ≃. X).trans (p : X ≃. X) ≤ (r : X ≃. X) →
    (permMap q : X' ≃. X').trans (permMap p : X' ≃. X') ≤ (permMap r : X' ≃. X')

namespace Hom

variable {P : Permutoid X} {P' : Permutoid X'}

/-- **Quotient maps.** A morphism `(φ, Φ) : (Π; X) → (Π'; X')` of permutoids is a *quotient map*
when both of its maps `φ` and `Φ` are surjective.

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 3). -/
def IsQuotientMap (f : P.Hom P') : Prop :=
  Function.Surjective f.permMap ∧ Function.Surjective f.pointMap

/-- A morphism `(φ, Φ)` of permutoids is a quotient map exactly when `φ` and `Φ` are both
surjective. -/
theorem isQuotientMap_iff (f : P.Hom P') :
    f.IsQuotientMap ↔ Function.Surjective f.permMap ∧ Function.Surjective f.pointMap :=
  Iff.rfl

/-- **Isomorphisms of permutoids.** A morphism `(φ, Φ) : (Π; X) → (Π'; X')` of permutoids is an
*isomorphism* when its maps `φ` and `Φ` are both bijective and `φ(p) = Φ ∘ p ∘ Φ⁻¹` for every
`p ∈ Π`, that is, for all `x, y ∈ X`, the partial permutation `φ(p)` maps `Φ(x)` to `Φ(y)` exactly
when `p` maps `x` to `y`.

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 3). -/
def IsIso (f : P.Hom P') : Prop :=
  Function.Bijective f.permMap ∧ Function.Bijective f.pointMap ∧
    ∀ (p : P.carrier) (x y : X),
      f.pointMap y ∈ (f.permMap p : X' ≃. X') (f.pointMap x) ↔ y ∈ (p : X ≃. X) x

/-- A morphism `(φ, Φ) : (Π; X) → (Π'; X')` of permutoids is an isomorphism exactly when `φ` and
`Φ` are both bijective and, for every `p ∈ Π` and all `x, y ∈ X`, the partial permutation `φ(p)`
maps `Φ(x)` to `Φ(y)` exactly when `p` maps `x` to `y`. -/
theorem isIso_iff (f : P.Hom P') :
    f.IsIso ↔ Function.Bijective f.permMap ∧ Function.Bijective f.pointMap ∧
      ∀ (p : P.carrier) (x y : X),
        f.pointMap y ∈ (f.permMap p : X' ≃. X') (f.pointMap x) ↔ y ∈ (p : X ≃. X) x :=
  Iff.rfl

/-- **Extensions of permutoids.** A morphism `(φ, Φ) : (Π; X) → (Π'; X')` of permutoids is an
*extension* if its map `Φ` on points is injective. Only `Φ` has to be injective: two distinct
elements of `Π` may have the same image under `φ`.

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 3, and Remarks 2.2(2), p. 3). -/
def IsExtension (f : P.Hom P') : Prop :=
  Function.Injective f.pointMap

/-- A morphism `(φ, Φ)` of permutoids is an extension exactly when `Φ` is injective. -/
theorem isExtension_iff (f : P.Hom P') : f.IsExtension ↔ Function.Injective f.pointMap :=
  Iff.rfl

/-- **Complete extensions.** A morphism `(φ, Φ) : (Π; X) → (Π'; X')` of permutoids is a *complete
extension* if it is an extension and every element of `Π'` is a permutation of `X'`, that is, has
domain and range all of `X'`: it is `σ.toPEquiv` for a permutation `σ` of `X'`.

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 3). -/
def IsCompleteExtension (f : P.Hom P') : Prop :=
  f.IsExtension ∧ ∀ p ∈ P'.carrier, ∃ σ : Equiv.Perm X', p = σ.toPEquiv

/-- A morphism `(φ, Φ) : (Π; X) → (Π'; X')` of permutoids is a complete extension exactly when it
is an extension and every element of `Π'` is `σ.toPEquiv` for a permutation `σ` of `X'`. -/
theorem isCompleteExtension_iff (f : P.Hom P') :
    f.IsCompleteExtension ↔ f.IsExtension ∧ ∀ p ∈ P'.carrier, ∃ σ : Equiv.Perm X', p = σ.toPEquiv :=
  Iff.rfl

end Hom

/-- **Quotient permutoids.** A permutoid `(Π'; X')` is a *quotient permutoid* of a permutoid
`(Π; X)` if some morphism `(Π; X) → (Π'; X')` is a quotient map.

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 3). -/
def IsQuotient (P' : Permutoid X') (P : Permutoid X) : Prop :=
  ∃ f : P.Hom P', f.IsQuotientMap

/-- A permutoid `(Π'; X')` is a quotient permutoid of a permutoid `(Π; X)` exactly when some
morphism `(Π; X) → (Π'; X')` is a quotient map. -/
theorem isQuotient_iff (P' : Permutoid X') (P : Permutoid X) :
    P'.IsQuotient P ↔ ∃ f : P.Hom P', f.IsQuotientMap :=
  Iff.rfl

/-- **Developments.** A permutoid `(Π'; X')` is a *development* of a permutoid `(Π; X)` if `X'` is
finite and some morphism `(Π; X) → (Π'; X')` is a complete extension. The source defines
developments only of finite permutoids. This definition applies to every permutoid, and under it an
infinite permutoid has no development (`Permutoid.IsDevelopment.finite`, derived here).

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 3). -/
def IsDevelopment (P' : Permutoid X') (P : Permutoid X) : Prop :=
  Finite X' ∧ ∃ f : P.Hom P', f.IsCompleteExtension

/-- A permutoid `(Π'; X')` is a development of a permutoid `(Π; X)` exactly when `X'` is finite and
some morphism `(Π; X) → (Π'; X')` is a complete extension. -/
theorem isDevelopment_iff (P' : Permutoid X') (P : Permutoid X) :
    P'.IsDevelopment P ↔ Finite X' ∧ ∃ f : P.Hom P', f.IsCompleteExtension :=
  Iff.rfl

/-- **A permutoid with a development is finite.** If a permutoid `(Π'; X')` is a development of a
permutoid `(Π; X)`, then `X` is finite.

Source: derived here (corollary of Mathlib's `Finite.of_injective`). -/
theorem IsDevelopment.finite {P' : Permutoid X'} {P : Permutoid X} (h : P'.IsDevelopment P) :
    Finite X := by
  obtain ⟨_, f, hf, -⟩ := h
  exact Finite.of_injective f.pointMap hf

/-- **Developable permutoids.** A permutoid `(Π; X)` is *developable* if it has a development
`(Π'; X')`, that is, a complete extension `(Π; X) → (Π'; X')` with `X'` finite; here `X'` ranges
over types in the universe of `X`. The source defines developability only for finite permutoids.
This definition applies to every permutoid, and under it an infinite permutoid is never developable
(`Permutoid.IsDevelopment.finite`, derived here).

Source: M. R. Bridson and H. Wilton, *Undecidability and the developability of permutoids and
rigid pseudogroups*, Forum of Mathematics, Sigma 5 (2017), e10 (not read; unverified); read in
arXiv:1405.4368v2 (Section 2, p. 3). -/
def IsDevelopable (P : Permutoid X) : Prop :=
  ∃ (X' : Type u) (P' : Permutoid X'), P'.IsDevelopment P

/-- A permutoid `(Π; X)` is developable exactly when some permutoid `(Π'; X')`, with `X'` a type in
the universe of `X`, is a development of it. -/
theorem isDevelopable_iff (P : Permutoid X) :
    P.IsDevelopable ↔ ∃ (X' : Type u) (P' : Permutoid X'), P'.IsDevelopment P :=
  Iff.rfl

end Permutoid
