/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.EulerPoincare
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Euler–Poincaré for finite simplicial sets

The normalized chain module in degree $n$ has a basis indexed by nondegenerate $n$-simplices.
This finite count computes the Euler characteristic, even when the unnormalized chain complex
has nonzero terms in arbitrarily high degrees.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.2,
  Theorem 2.44 and its proof, pp. 146–147; Appendix, “Simplicial CW Structures”, p. 538.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Module HomologicalComplex

universe u

namespace SSet

variable (X : SSet.{u}) (R : Type u) [CommRing R] [IsDomain R]

private def normalizedChainsIsoFinsupp (n : ℕ) :
    ((X.normalizedChainComplex (ModuleCat.of R R)).X n : ModuleCat R) ≅
      ModuleCat.of R (X.nonDegenerate n →₀ R) :=
  (X.isColimitCofanNormalizedChainComplex (ModuleCat.of R R) n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit R R _)

/-- **Nondegenerate simplex counts give the alternating homology rank.** For a finite simplicial
set and an integral domain $R$, the alternating sum of the numbers of nondegenerate simplices
in each degree equals the alternating sum of the ranks of simplicial homology with coefficients
in $R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, Theorem 2.44 and its proof, pp. 146–147 (integral cellular formula),
and Appendix, p. 538 (nondegenerate simplices as cells). The normalized simplicial-chain
formulation over $R$ is derived here. -/
theorem alternating_nonDegenerate_eq_homologyEulerChar [X.Finite] :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (X.nonDegenerate n)) =
      (X.chainComplex (ModuleCat.of R R)).homologyEulerChar := by
  classical
  let K := X.normalizedChainComplex (ModuleCat.of R R)
  have finite (n : ℕ) : Module.Finite R (K.X n) :=
    Module.Finite.equiv (normalizedChainsIsoFinsupp X R n).symm.toLinearEquiv
  have hc (n : ℕ) : finrank R (K.X n) = Nat.card (X.nonDegenerate n) := by
    let _ := Fintype.ofFinite (X.nonDegenerate n)
    rw [(normalizedChainsIsoFinsupp X R n).toLinearEquiv.finrank_eq, Module.finrank_finsupp_self,
      Nat.card_eq_fintype_card]
  obtain ⟨d, _⟩ := X.hasDimensionLT_of_finite
  have e := ChainComplex.eulerChar_eq_homologyEulerChar_of_bounded K d fun i hi =>
    X.isZero_normalizedChainComplex_X_of_hasDimensionLT (ModuleCat.of R R) i d hi.le
  let comparison := X.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)
  have hh (n : ℕ) := (comparison.toHomologyIso n).toLinearEquiv.finrank_eq
  calc
    _ = K.eulerChar := by simp [GradedObject.eulerChar, ComplexShape.χ, hc]
    _ = K.homologyEulerChar := e
    _ = _ := by
      simp only [GradedObject.eulerChar]
      exact finsum_congr fun n => by rw [hh n]

end SSet
