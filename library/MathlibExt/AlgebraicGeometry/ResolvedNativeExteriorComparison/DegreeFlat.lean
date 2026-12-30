/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.ConeRealization
import MathlibExt.Topology.Homotopy.BasepointChange
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence
import MathlibExt.Topology.Homotopy.Contractible

/-!
# Flat differentials in each simplicial degree

For a commutative ring `k`, coinducing any map of commutative `k`-algebras at a fixed simplex
gives a weak equivalence on realization. Consequently, for every cofibrant simplicial
commutative `k`-algebra, the Kähler differentials are flat over each algebra term.
-/

public section

namespace MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

open _root_.CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

universe u

variable {k : Type u} [CommRing k]

/-- Coinduction at a fixed simplex carries every map of commutative `k`-algebras
to a weak equivalence of simplicial algebras. -/
theorem coinducedMap_weak (n : SimplexCategory) {B C : CommAlgCat.{u} k} (p : B ⟶ C) :
    AlgebraWeakEquivalence (coinducedMap n p) := by
  let f := SSet.toTop.map ((underlying k).map (coinducedMap n p))
  have := contractible_coinduced n B
  have := contractible_coinduced n C
  apply (isWeakHomotopyEquivalence_iff_bijective f).mpr
  exact ⟨Function.bijective_of_subsingleton' _, fun x d =>
    HomotopyGroup.mapOfEqMonoidHom_bijective_of_homotopyEquiv
      (ContinuousMap.HomotopyEquiv.ofContractible f.hom) d x⟩

/-- For a cofibrant simplicial commutative `k`-algebra, the Kähler differentials in
any simplex degree are flat over the corresponding algebra term. -/
theorem flat_differentials {X : SAlg k} (hX : IsAlgebraCofibrant X) (n : SimplexCategory) :
    Module.Flat (X.obj (op n)) Ω[X.obj (op n)⁄k] :=
  flat_of_coinducedMap_weak n hX fun p _ => coinducedMap_weak n p

end MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison
