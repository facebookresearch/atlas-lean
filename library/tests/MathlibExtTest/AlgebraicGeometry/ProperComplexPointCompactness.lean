/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.ProperComplexPointCompactness

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification

variable {X Y : Over (Spec (.of ℂ))} (f : X ⟶ Y) [IsProper f.left]

-- Compactness here is for the analytic topology, not the scheme topology.
example (K : Set (space Y)) (hK : IsCompact K) : IsCompact (spaceMap f ⁻¹' K) :=
  (isProperMap_spaceMap f).isCompact_preimage hK

example (y : space Y) : IsCompact {x : space X | spaceMap f x = y} :=
  (isProperMap_spaceMap f).isCompact_preimage (isCompact_singleton (x := y))
