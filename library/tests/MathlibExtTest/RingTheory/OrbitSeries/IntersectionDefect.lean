/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.IntersectionDefect

open MathlibExt.OrbitSeries

-- A subgroup with zero local second coefficients has zero global second coefficient.
example {p : ℕ} [Fact p.Prime] (G : Subgroup (GL (Fin 1) (ZMod p)))
    [Fintype (Plane p 1)]
    (h : ∀ W, PoleJet (hilbert (rowPiece G) - hilbert (splitPiece G W)) 1 0 0) :
    PoleJet (hilbert (rowPiece G) - hilbert (columnPiece G)) 1 0 0 := by
  simpa using sum_hyperplanes (q := fun _ => 0) (poly_data p 0) h
