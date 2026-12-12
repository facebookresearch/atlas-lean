/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import MathlibExt.Algebra.Category.Grp.ModQuotientAdjunction
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Homology and quotient coefficients for a zero outgoing differential

The quotient functor `Q_ℓ(A)=A/ℓA` acts termwise on complexes of any shape. If the actual
outgoing differential at `i` is zero, homology is a cokernel and its preservation gives
`H_i(Q_ℓ K) ≅ Q_ℓ(H_i K)`. This includes degree zero of nonnegative chain complexes,
without requiring the degree-zero coefficient object to vanish. Modulus zero is allowed.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u

variable {I : Type*} {c : ComplexShape I}

/-- For `ell : ℕ` and a `c`-shaped complex `K` of abelian groups, if
`K.d i (c.next i) = 0`, this gives a `ZMod ell`-module isomorphism
`H_i(K/ell K) ≅ H_i(K)/ell H_i(K)`. Here `K/ell K` is the termwise native `ModN` quotient.
The modulus may be zero; no zero-object hypothesis on the outgoing target is required. -/
noncomputable def modQuotientHomologyIsoOfOutgoingZero
    (ell : ℕ) (K : HomologicalComplex AddCommGrpCat.{u} c) (i : I)
    (hg : K.d i (c.next i) = 0) :
    (((AddCommGrpCat.modQuotientFunctor ell).mapHomologicalComplex c).obj K).homology i ≅
      AddCommGrpCat.modQuotientObj (K.homology i) ell := by
  let Q := AddCommGrpCat.modQuotientFunctor ell
  let S := K.sc i
  letI : Q.PreservesLeftHomologyOf S := Q.preservesLeftHomology_of_zero_g S hg
  exact S.mapHomologyIso Q

/-- For `ell : ℕ` and a `c`-shaped complex `K` of abelian groups with
`K.X (c.next i)` a zero object, this is the `ZMod ell`-module isomorphism
`H_i(K/ell K) ≅ H_i(K)/ell H_i(K)`. The quotient is termwise `ModN`, and `ell = 0` is allowed. -/
noncomputable def modQuotientHomologyIsoOfNextIsZero
    (ell : ℕ) (K : HomologicalComplex AddCommGrpCat.{u} c) (i : I)
    (hnext : IsZero (K.X (c.next i))) :
    (((AddCommGrpCat.modQuotientFunctor ell).mapHomologicalComplex c).obj K).homology i ≅
      AddCommGrpCat.modQuotientObj (K.homology i) ell :=
  modQuotientHomologyIsoOfOutgoingZero ell K i (hnext.eq_of_tgt _ _)

/-- For `ell : ℕ` and a `c`-shaped complex `K` of abelian groups, if
`¬ c.Rel i (c.next i)`, this is the `ZMod ell`-module isomorphism
`H_i(K/ell K) ≅ H_i(K)/ell H_i(K)`. Here the quotient is termwise `ModN`, including modulus zero;
the shape condition forces the outgoing differential at `i` to vanish. -/
noncomputable def modQuotientHomologyIsoOfNoOutgoing
    (ell : ℕ) (K : HomologicalComplex AddCommGrpCat.{u} c) (i : I)
    (hi : ¬ c.Rel i (c.next i)) :
    (((AddCommGrpCat.modQuotientFunctor ell).mapHomologicalComplex c).obj K).homology i ≅
      AddCommGrpCat.modQuotientObj (K.homology i) ell :=
  modQuotientHomologyIsoOfOutgoingZero ell K i (K.shape _ _ hi)

end HomologicalComplex

namespace ChainComplex

universe u

/-- For every `ell : ℕ` and `K : ChainComplex AddCommGrpCat ℕ`, the termwise native `ModN`
quotient gives a `ZMod ell`-module isomorphism `H₀(K/ell K) ≅ H₀(K)/ell H₀(K)`.
There is no hypothesis on `K`, and both modulus zero and nonzero degree-zero terms are allowed. -/
noncomputable def modQuotientHomologyZeroIso (ell : ℕ)
    (K : ChainComplex AddCommGrpCat.{u} ℕ) :
    (((AddCommGrpCat.modQuotientFunctor ell).mapHomologicalComplex (.down ℕ)).obj K).homology 0 ≅
      AddCommGrpCat.modQuotientObj (K.homology 0) ell :=
  HomologicalComplex.modQuotientHomologyIsoOfNoOutgoing ell K 0 (by decide)

end ChainComplex
