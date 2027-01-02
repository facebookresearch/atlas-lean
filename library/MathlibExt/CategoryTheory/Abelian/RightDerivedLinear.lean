/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`StacksFrontier/Homology/DerivedLinear.lean`
(AxiomMath/Stacks, https://github.com/AxiomMath/Stacks, revision
c496df0d9beea9deaeabcea8492605f9a0a2313b):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source files carry no per-file copyright notice or author list.
Modified: the completed proofs are moved to `CategoryTheory.DerivedLinear` in a
standalone module; no Stacks package is imported.
-/
module

public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Linear.FunctorCategory
import MathlibExt.CategoryTheory.Abelian.RightDerived.Linear

/-!
# The right derived functors of a linear functor are linear

Let `R` be a commutative ring and let `D` and `E` be `R`-linear abelian categories, `D` with
enough injectives. The right derived functors of an `R`-linear additive functor `G : D ⥤ E` are
again `R`-linear: a scalar acts on `RⁿG(X)` as the image under `RⁿG` of multiplication by that
scalar on `X`.

## Main results

* `CategoryTheory.DerivedLinear.homologyFunctor_linear`: homology is linear.
* `CategoryTheory.DerivedLinear.rightDerived_linear`: right derived functors are linear.
* `CategoryTheory.DerivedLinear.injectiveResolutions_additive`: resolutions are additive.
* `CategoryTheory.DerivedLinear.rightDerived_additive`: right derived functors are additive.

## Implementation notes

`CategoryTheory.Functor.rightDerived` is the composite of the injective-resolution functor into
the homotopy category, the degreewise image under `G`, and the degree-`n` homology of a complex
in the homotopy category, so linearity of each of the three factors gives linearity of the
composite. The middle factor is linear by Mathlib's
`CategoryTheory.Functor.mapHomologicalComplex_linear`; the other two are
`CategoryTheory.injectiveResolutions_linear` and `HomotopyCategory.homologyFunctor_linear`.
The statements below specialise the general instances of
`MathlibExt.CategoryTheory.Abelian.RightDerived.Linear` and the modules it imports.

`Mathlib` has `CategoryTheory.Functor.Linear` for `CategoryTheory.ShortComplex.homologyFunctor`
and for `CategoryTheory.Functor.mapHomologicalComplex`, but not for
`CategoryTheory.HomologicalComplex.homologyFunctor`; that is `homologyFunctor_linear` below.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.DerivedLinear

variable {R : Type*} [CommRing R] {D E : Type*} [Category* D] [Category* E]
  [Abelian D] [Abelian E] [Linear R D] [Linear R E]

/-- **The injective-resolution functor into the homotopy category is additive.**  The descent of
`f + g` along injective resolutions is homotopic to the sum of the descents, because both lift
`f + g`; so the two become equal in the homotopy category. -/
theorem injectiveResolutions_additive [EnoughInjectives D] :
    (injectiveResolutions D).Additive :=
  CategoryTheory.injectiveResolutions_additive D

/-- **The right derived functors of an additive functor are additive.**  Each of the three factors
of `CategoryTheory.Functor.rightDerived` is: the injective-resolution functor by
`injectiveResolutions_additive`, and the other two by Mathlib instances. -/
theorem rightDerived_additive [EnoughInjectives D] (G : D ⥤ E) [G.Additive] (n : ℕ) :
    (G.rightDerived n).Additive :=
  CategoryTheory.rightDerived_additive G n

/-- **The degree-`n` homology of a cochain complex is an `R`-linear functor.**  A scalar acts on
the homology as the image of its action on the complex, because it acts that way on the short
complex in degree `n`. -/
theorem homologyFunctor_linear (n : ℕ) :
    Functor.Linear R (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n) :=
  HomologicalComplex.homologyFunctor_linear R D _ n

/-- The right derived functors of a linear functor are linear. -/
theorem rightDerived_linear [EnoughInjectives D] (G : D ⥤ E) [G.Additive]
    [Functor.Linear R G] (n : ℕ) : Functor.Linear R (G.rightDerived n) :=
  Functor.rightDerived_linear R G n

end CategoryTheory.DerivedLinear

end
