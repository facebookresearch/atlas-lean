/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits

/-!
# Native relative Witt-lattice and ind-space construction requests

`generalLinearPointRealization` asks for the points of the determinant-localized coordinate scheme
on every algebra over an arbitrary commutative ring `B`. It has no Witt or DVR hypotheses.

The other four requests concern lattices over perfect test algebras for a perfect residue field
of characteristic `p` and a complete finite totally ramified Witt DVR. They ask for the proper
ind-perfection stages, their colimit realization, loop coordinates and the fpqc quotient
comparison. All four take the supplied scalar-extension data `D` as input. The colimit request
also takes the stages. Both the loop and quotient requests take the point realization `P` and the
matrix action `A`; the quotient request additionally takes the orbit coordinates `O`.

Source: Zhu, arXiv:1407.8519v3, formula (0.1.2), pp. 2--3,
Sections 0.5 and 1.2.1, pp. 6--9, Theorems 0.1 and 1.4,
and Proposition 1.20, p. 16 (not read; unverified).

These requests do not assert the construction or its proof. Geometric
Satake, equivariant perverse categories, coefficient/dual-group and
general reductive Schubert dictionaries are separate interfaces.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.RelativeWittSpaceStages
open MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations
open MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
  (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B)
  (n : ℕ)

variable (D : ScalarExtension p k B pi n)

/-- Represent all actual bounded lattices by increasing proper ind-perfections. -/
public def_wanted latticeIndSpaceStages (C : CoefficientData p k B pi) :
    IndLatticeStages p k B pi n D

/-- The actual space-stage colimit equals the original fpqc lattice sheaf. -/
public def_wanted latticeIndRealization (S : IndLatticeStages p k B pi n D) :
    IndRealization S

variable (P : PointRealization B n) (A : MatrixAction p k B pi n D)

/-- Normalize the fpqc loop quotient to the original finite-projective lattices. -/
public def_wanted generalLinearLatticeQuotient
    (C : CoefficientData p k B pi)
    (O : OrbitCoordinates p k B pi n P D A) : QuotientComparison p k B pi n P D A O

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
