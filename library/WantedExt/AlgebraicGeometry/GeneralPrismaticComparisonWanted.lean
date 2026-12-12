/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.FormalDeRhamModels
public import MathlibExt.AlgebraicGeometry.GeneralPrismaticComparisonIdealBaseChange

/-!
# General bounded-prism and formal de Rham construction requests

The completed cores fix actual delta rings, locally Cartier ideals,
localization-derived-Hom completeness, nilpotent formal scheme diagrams,
completely flat Tor covers, structural module sheaves and derived sections.
The de Rham target is a literal Milnor fiber of generator-normalized
form hypermodels. Generic derived and ordinary differential constructors
remain explicit source-integration inputs, never replacement carriers.

The comparison below is the underlying derived-module component of
Bhatt--Scholze, arXiv:1905.08229v4, Theorem 1.8(3), requested for quasi-compact and
quasi-separated formal schemes, since it extends scalars through global sections. Its
algebra/unit/cup
enhancement is a separate normalized interface; a module isomorphism is
not labelled a commutative-algebra comparison. The rigidity statement,
Lemma 3.5, is proved in
`MathlibExt.AlgebraicGeometry.GeneralPrismaticComparisonIdealBaseChange`.
Formal hypermodels use the actual ordinary de Rham source and
the injective comparison construction of Stacks, Tag 070A.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.GeneralPrismaticComparison

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.RingTheory.DerivedModuleScalarOperations
open MathlibExt.AlgebraicGeometry.PadicFormalSchemes
open MathlibExt.AlgebraicGeometry.FormalDeRhamModels
open MathlibExt.AlgebraicGeometry.RelativePrismaticCohomology

attribute [local instance] HasDerivedCategory.standard

/-- Normalized de Rham hypermodels of a formal scheme: for a prime $p$, a bounded prism $(A, I)$ and
a $p$-adic formal scheme $X$ over $A/I$, given by its levels $X_n$ over $A/(I + (p)^{n+1})$, a
`System` for $X$: for each level, a de Rham complex of $X_n$ over $A/I$ with a quasi-isomorphism to
a hypermodel that computes derived global sections (it maps to a termwise injective resolution by a
quasi-isomorphism that stays one on global sections), with exact inverse images along the
transitions, and restriction maps between consecutive levels that are fixed on the local generators
$a\,db_1 ∧ ⋯ ∧ db_i$ and compatible, up to homotopy, with the comparison maps of the hypermodels. -/
public def_wanted formalDeRhamModels
    (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
    (X : FormalScheme p P.ring P.ideal) : System p P X

/-- The de Rham comparison of prismatic cohomology, as derived modules (Bhatt–Scholze, Theorem
1.8(3)): let $p$ be a prime, $(A, I)$ a bounded prism and $X$ a $p$-adic formal scheme over $A/I$
whose levels $X_n$ are smooth, quasi-compact and quasi-separated over $A/(I + (p)^{n+1})$. Assume
that derived global sections on its prismatic site and derived base change along $A → A/I$,
$a ↦ φ(a) \bmod I$, exist (`HasDerivedSections`, `HasExtension`), and let `C` be a chosen derived
$p$-completion on $A/I$-modules and `S` a system of de Rham hypermodels of $X$. Then the
$p$-completed derived base change of the prismatic cohomology of $X$ along this map is isomorphic to
the formal de Rham complex of `S`. The base change is applied to global sections, which is why $X$
is assumed quasi-compact and quasi-separated. -/
public theorem_wanted deRhamModuleComparison
    (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
    (X : FormalScheme p P.ring P.ideal)
    [HasDerivedSections p P X] [HasExtension (deRhamScalars p P)]
    (C : Completion P.Residue (Ideal.span {(p : P.Residue)}))
    (S : System p P X)
    (hSmooth : ∀ n : ℕ, Smooth (X.structureMap.app n))
    (hQcqs : ∀ n : ℕ, QuasiCompact (X.structureMap.app n) ∧
      QuasiSeparated (X.structureMap.app n)) :
    Nonempty (deRhamSpecialization p P X C ≅ S.derived)

end WantedExt.AlgebraicGeometry.GeneralPrismaticComparison
