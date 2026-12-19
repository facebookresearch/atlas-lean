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

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import MathlibExt.Algebra.Homology.CochainChainGradedPairingHomology

/-!
# Cycle representatives of mixed homology pairings

For module cochain–chain pairings, pairing the canonical homology classes of two
cycles gives the homology class of their cycle pairing.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace HomologicalComplex.CochainChainGradedPairing

variable (R : Type u) [CommRing R]

/-- Let R be commutative in universe u, with all coefficient modules and complex terms in u. For a
cochain–chain graded pairing P:K⊗L→M with K a nonnegative cochain complex and L,M chain
complexes, p,q∈ℕ, x∈Z^pK and y∈Z_{p+q}L, its homology pairing satisfies P_H([x]⊗[y])=[P_Z(x⊗y)]
in H_qM. The source is H^pK⊗H_{p+q}L, and the brackets are the canonical homology projections. -/
@[simp]
lemma pairHomology_π_apply
    {K : CochainComplex (ModuleCat.{u} R) ℕ}
    {L M : ChainComplex (ModuleCat.{u} R) ℕ}
    (P : CochainChainGradedPairing K L M) (p q : ℕ)
    (x : K.cycles p) (y : L.cycles (p + q)) :
    (P.pairHomology p q).hom
        ((K.homologyπ p).hom x ⊗ₜ[R] (L.homologyπ (p + q)).hom y) =
      (M.homologyπ q).hom ((P.pairCycles p q).hom (x ⊗ₜ[R] y)) := by
  exact ConcreteCategory.congr_hom
    (tensor_homologyπ_comp_pairHomology P p q) (x ⊗ₜ[R] y)

end HomologicalComplex.CochainChainGradedPairing

end
