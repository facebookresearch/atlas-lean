/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Moore coefficients of a constant simplicial algebra

Let `k` be a commutative ring, `A` a commutative `k`-algebra, and `N` a shuffle model over `k`.
The Moore coefficient map is a `k`-linear equivalence from degree zero of `N(const A)` to `A`.
Every other cochain term is zero.

## References

For the normalization convention cited by Mathlib, see
[The Stacks project authors, *The Stacks Project*
(Tag 0194)][stacks-project] (not read; unverified).
-/

@[expose]
public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial

universe u

/-- Normalize N(const A) by its actual Moore coefficient projection in every degree. -/
@[nolint defsWithUnderscore]
def classical_ordinary_coefficient_source (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k) : OrdinaryCoefficientSource N A := by
  let M := ordinaryAlgebras.obj A
  let X : SimplicialObject (ModuleCat k) := M ⋙ toModules k
  let ev (i : ℤ) := (HomologicalComplex.eval (ModuleCat k) (.up ℤ) i).mapIso (N.model M).complexIso
  let top := asIso (⊤ : Subobject (X.obj (op ⦋0⦌))).arrow
  refine
    { degreeZero := (ev 0 ≪≫ normalizedDegreeIso M 0 ≪≫ top).toLinearEquiv
      degreeZero_eq := by intro a; rfl
      otherDegrees := ?_ }
  intro i hi
  apply IsZero.of_iso _ (ev i)
  cases i with
  | ofNat n =>
    have hn : 0 < (n : ℤ) := lt_of_le_of_ne (Int.natCast_nonneg n) hi.symm
    exact (normalizedChain M).isZero_extend_X (ComplexShape.embeddingUpIntLE 0) _
      ((ComplexShape.notMem_range_embeddingUpIntLE_iff 0 _).2 hn)
  | negSucc n =>
    apply IsZero.of_iso _ (normalizedDegreeIso M (n + 1))
    let ι := (NormalizedMooreComplex.objX X (n + 1)).arrow
    apply IsZero.of_mono_eq_zero ι
    have h := DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n
      (0 : Fin (n + 1)) (by simp)
    have hface : X.δ (0 : Fin (n + 1)).succ = 𝟙 _ := (toModules k).map_id A
    rw [hface] at h
    exact (Category.comp_id ι).symm.trans h
