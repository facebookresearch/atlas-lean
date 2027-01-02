/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

set_option autoImplicit false

universe u

namespace WantedExt.Logic.FiniteFieldCurveNoBasePointsWanted

open CategoryTheory _root_.AlgebraicGeometry MathlibExt.AlgebraicGeometry.ProjectiveSpace

/--
**Curves over finite fields with no base-field points but points over all large extensions.**
Let $q = p^r$ with $p$ prime and $r$ a positive integer, and let $\mathbb{F}_q$ be the field
with $q$ elements. There exists a smooth projective geometrically integral curve $C$ over
$\mathbb{F}_q$: a one-dimensional scheme over $\mathbb{F}_q$ admitting a closed immersion into
projective space, whose base change to an algebraic closure is regular and integral. Moreover
$C(\mathbb{F}_q)$ is empty, while $C(k)$ is nonempty for every finite extension $k$ of
$\mathbb{F}_q$ of degree at least $4$, where $C(k)$ is the set of morphisms
$\operatorname{Spec} k \to C$ over $\mathbb{F}_q$.

Source: Philip Dittmann, *Two examples concerning existential undecidability in fields*,
The Journal of Symbolic Logic 90(2):552–563 (2025), doi:10.1017/jsl.2023.87,
arXiv:2211.01775v1, Section 2, Lemma 2.2.
-/
theorem_wanted finiteFieldAdmitsCurveNoBasePoints (q p r : ℕ) (hp : Nat.Prime p)
    (hr : 0 < r) (hqr : q = p ^ r) (Fq : Type u) [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = q) :
    ∃ C : Over (Spec (.of Fq)),
      SmoothOfRelativeDimension 1 C.hom ∧
        IsProjective C ∧
        GeometricallyIntegral C.hom ∧
        IsEmpty (Over.mk (𝟙 (Spec (.of Fq))) ⟶ C) ∧
        ∀ (k : Type u) [Field k] [Algebra Fq k] [FiniteDimensional Fq k],
          4 ≤ Module.finrank Fq k →
            Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Fq k))) ⟶ C)

end WantedExt.Logic.FiniteFieldCurveNoBasePointsWanted
