/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannCylinder.Heat

/-!
# Unit reaction coefficient at the endpoint of the resolvent estimate
-/

open MeasureTheory Set
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "SpaceTime" => EuclideanSpace ℝ (Fin 3) × ℝ
open MathlibExt.Analysis.PDE.NeumannCylinder

example {Ω : Set Space} {T : ℝ} (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (f : SpaceTime → ℝ) (hf : MemLp f 2 (volume.restrict (cylinder Ω T))) :
    ∃ (u v : SpaceTime → ℝ) (d : Fin 3 → SpaceTime → ℝ),
      HasWeakTimeDerivInitial Ω T u v 0 ∧
      HasNeumannLaplacian Ω T u d (fun z => v z + u z - f z) ∧
      MemLp u 4 (volume.restrict (cylinder Ω T)) := by
  obtain ⟨_, _, h⟩ := heat_exists hΩ hT zero_lt_one
  obtain ⟨u, v, d, ht, hl, _, _, h₄, _⟩ := h 1 le_rfl f hf
  exact ⟨u, v, d, ht, by simpa only [one_mul] using hl, h₄⟩
