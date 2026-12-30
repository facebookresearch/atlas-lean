/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Henselian

/-!
# The finite part of a quasi-finite scheme over a henselian discrete valuation ring

A separated scheme of finite type with finite geometric fibres over a henselian discrete valuation
ring is, in exactly one way, the disjoint union of an open and closed part that is finite over the
ring and a part whose structure morphism factors through the spectrum of the fraction field.
-/

namespace WantedExt.AlgebraicGeometry.FinitePartOfQuasiFiniteScheme

open _root_.AlgebraicGeometry CategoryTheory Limits

universe u

/-- **Finite-part decomposition over a henselian discrete valuation ring.** Let $R$ be a henselian
discrete valuation ring with residue field $k$ and fraction field $K$, and let $X$ be a separated
$R$-scheme of finite type with finite geometric fibres. Then there is a unique decomposition
$X = \widehat X \sqcup U$ into open and closed subschemes such that $\widehat X$ is finite over $R$
and the structure morphism of $U$ factors through $\operatorname{Spec} K$. In particular,
$\widehat X$ contains the special fibre $X \times_{\operatorname{Spec} R} \operatorname{Spec} k$.
The summand $\widehat X$ is called the finite part of $X$.

Here `f : X ⟶ Spec R` is the structure morphism, and "of finite type" is `LocallyOfFiniteType f`
together with `QuasiCompact f`. Finite geometric fibres means that for every algebraically closed
field `Ω` and every morphism `Spec Ω ⟶ Spec R`, the fibre product of `f` with it has finitely many
points. A decomposition is a pair `D` of opens of `X` that are disjoint and cover `X`, so that each
of them is also closed; `D.1` is $\widehat X$ and `D.2` is $U$. The special fibre is the image in
`X` of the fibre product of `f` with `Spec k ⟶ Spec R`, where `k` is `IsLocalRing.ResidueField R`.

Source: as stated on the repository page `graph/roadmap/AlgebraicGeometry/abelian-varieties/`
`stable-faltings-height/raynaud-isogeny-estimate/finite-part-of-a-quasi-finite-scheme.md`, which
credits [Michel Raynaud, *Hauteurs et isogénies* (§1.2, p. 202)][raynaud1985hauteurs]
(not read; unverified). -/
public theorem_wanted existsUnique_finitePart_decomposition
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f]
    (hf : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (φ : Spec (.of Ω) ⟶ Spec (.of R)),
      Finite ↥(pullback f φ)) :
    (∃! D : X.Opens × X.Opens, D.1 ⊓ D.2 = ⊥ ∧ D.1 ⊔ D.2 = ⊤ ∧ IsFinite (D.1.ι ≫ f) ∧
        ∃ g : D.2.toScheme ⟶ Spec (.of K),
          g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) = D.2.ι ≫ f) ∧
      ∀ D : X.Opens × X.Opens, D.1 ⊓ D.2 = ⊥ → D.1 ⊔ D.2 = ⊤ → IsFinite (D.1.ι ≫ f) →
        (∃ g : D.2.toScheme ⟶ Spec (.of K),
          g ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) = D.2.ι ≫ f) →
        Set.range ⇑(pullback.fst f (Spec.map (CommRingCat.ofHom
          (algebraMap R (IsLocalRing.ResidueField R))))) ⊆ (D.1 : Set X)

end WantedExt.AlgebraicGeometry.FinitePartOfQuasiFiniteScheme
