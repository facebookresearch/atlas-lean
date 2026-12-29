/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quadrisecant

open MathlibExt.Topology.ConwayKnotShared.KnotTheory
open MathlibExt.Topology.QuadrisecantWanted.KnotTheory.Quadrisecant

example (K : Knot) (h : ¬ HasQuadrisecant K) : IsUnknotted K := by
  by_contra hn
  exact h (smooth_knot_has_quadrisecant K hn)
