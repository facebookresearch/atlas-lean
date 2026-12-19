/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TranscriptIndependence

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Convexity

-- An input of Alice with zero original probability stays impossible in every positive-mass leaf.
example {X Y : Type*} [Fintype X] [Fintype Y] (p : Protocol X Y) (μ : StdSimplex ℝ X)
    (ν : StdSimplex ℝ Y) (t : List Bool) (x : X) (y : Y) (hx : μ.weights x = 0) :
    let joint := fun u v => if p.transcript u v = t then μ.weights u * ν.weights v else 0
    let mass := ∑ u, ∑ v, joint u v
    0 < mass → ((∑ v, joint x v) / mass) * ((∑ u, joint u y) / mass) = 0 := by
  intro joint mass hm
  rw [← independent_given_transcript p μ ν t hm x y]
  simp [hx]
