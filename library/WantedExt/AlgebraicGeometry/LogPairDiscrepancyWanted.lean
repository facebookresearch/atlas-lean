/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.LogPairs
public import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyCanonicalData
public import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyCanonicalFrameIndependence
public import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyDiscrepancyAdjointIndependence
public import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyDiscrepancyModelIndependence

/-!
# General canonical and discrepancy proof contracts

These requests use actual normal finite-type schemes, rational differentials,
codimension-one orders, Cartier cocycles and line bundles. The computed
discrepancy is `1 + canonical order - pulled adjoint order`. Source/model
invariance is proved in
`MathlibExt.AlgebraicGeometry.LogPairDiscrepancyDiscrepancyModelIndependence`;
adjoint-presentation invariance is proved in
`MathlibExt.AlgebraicGeometry.LogPairDiscrepancyDiscrepancyAdjointIndependence`.
A klt or discrepancy value is not supplied as an uninterpreted predicate or
field.

References: Hartshorne, *Algebraic Geometry*, II.6; Kollár--Mori,
*Birational Geometry of Algebraic Varieties*, §2.3. Native function fields,
local orders and stalk scalar maps are covered Mathlib support. General
canonical/Cartier gluing and birational normalization are shared dependencies
for these minimal log-pair interfaces, not claims of a completed MMP theory.
The earlier principalization and affine hypersurface requests remain in
their original scope.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted

open MathlibExt.AlgebraicGeometry.LogPairs

universe u

/-- Every proper birational model of a log pair carries the canonical comparison data: for a field
$k$ of characteristic zero and a log pair $P$ over $k$, every proper birational morphism
$f : W \to X$ from a normal variety $W$ of the same dimension to the variety $X$ of $P$ admits
`BirationalData`: $f$ maps the generic point to the generic point, the induced map of function
fields is a $k$-isomorphism, and $W$ has canonical data whose rational top form is the pullback of
that of $P$. -/
public def_wanted model_calculus (k : Type u) [Field k] [CharZero k]
    (n : ℕ) (P : LogPair k n) : HasModelCalculus P

end WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted
