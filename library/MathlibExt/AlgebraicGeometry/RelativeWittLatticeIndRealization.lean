/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# The fpqc colimit of relative Witt lattice stages

Let $p$ be prime, $k$ a field, $B$ a commutative $W(k)$-algebra, $\pi \in B$ and $n \in \mathbb N$.
Given scalar extension for rank-$n$ lattices and compatible closed stages representing the
bounded lattice functors, the fpqc sheaf colimit of their points is isomorphic to the full
lattice sheaf. Each colimit insertion corresponds to the prescribed bounded-lattice inclusion.
-/

set_option autoImplicit false
noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittSpaceStages
open MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
  (n : ℕ)

variable (D : ScalarExtension p k B pi n)

/-- The actual space-stage colimit equals the original fpqc lattice sheaf. -/
public def latticeIndRealization (S : IndLatticeStages p k B pi n D) :
    IndRealization S := by
  let reindex := (Functor.whiskeringLeft _ _ (Type 1)).obj
    (opOpEquivalence (PerfectAlgebra p k)).functor
  let h : IsColimit (boundedSheafCocone D) :=
    isColimitOfPreserves (reindex ⋙ presheafToSheaf (fpqcTopology p k) (Type 1))
      (boundedLatticeUnion p k B pi n D)
  let e := Functor.isoWhiskerRight (pointDictionary S).symm (sheafification p k)
  let c : ColimitCocone (spaceSheafDiagram S) :=
    ⟨_, (IsColimit.precomposeHomEquiv e (boundedSheafCocone D)).symm h⟩
  exact ⟨colimit.isoColimitCocone c, fun N ↦ colimit.isoColimitCocone_ι_hom c N⟩

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
