/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.ContinuousMatrices

open ContinuousMatrices

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

example (g : (Module.End ℂ V)ˣ) : (op g).toLinearMap = g.val := rfl

example : continuousRep (1 : G →* (Module.End ℂ V)ˣ) := by
  obtain ⟨_, _, _, test, _⟩ := rules (1 : G →* (Module.End ℂ V)ˣ)
  exact test.mpr (continuous_const (y := op (1 : (Module.End ℂ V)ˣ)))

example (ρ : G →* (Module.End ℂ V)ˣ) (h : continuousRep ρ) (x : V) :
    Continuous (fun g => op (ρ g) x) := by
  obtain ⟨_, _, _, _, orbits⟩ := rules ρ
  exact orbits h x
