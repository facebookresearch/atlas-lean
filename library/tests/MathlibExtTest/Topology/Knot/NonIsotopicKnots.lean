/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ConwayKnotEuclideanBridge
import MathlibExt.Topology.Knot.NonIsotopicKnots

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open MathlibExt.Topology.ConwayKnotEuclideanBridge
open MathlibExt.Topology.NonIsotopicKnotsWanted.KnotTheory
open MathlibExt.Topology.Knot.Euclidean (ParametrizedKnot)

example : ∃ K₁ K₂ : Knot, ¬ K₁.Isotopic K₂ := exists_nonisotopic_knots

-- No single Euclidean knot represents every oriented knot type.
example (K : ParametrizedKnot) : ∃ J : ParametrizedKnot, ¬ K.Isotopic J := by
  obtain ⟨A, B, h⟩ := exists_nonisotopic_knots
  by_cases ha : K.Isotopic (toParametrizedKnot A)
  · exact ⟨toParametrizedKnot B, fun hb => h (knot_isotopic_iff.mpr (ha.symm.trans hb))⟩
  · exact ⟨toParametrizedKnot A, ha⟩
