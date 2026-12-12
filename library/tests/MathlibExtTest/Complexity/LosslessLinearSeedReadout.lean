/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.LosslessLinearSeedReadout
public meta import MathlibExt.Complexity.LosslessLinearSeedReadout

open SeedSketch
example : Lossless (fun _ : ℚ => true) (0 : ℚ →ₗ[ℚ] ℚ) := ⟨fun _ => true,by simp⟩
example : ¬Lossless (fun x : ℚ => x) (0 : ℚ →ₗ[ℚ] ℚ) := by
  rintro ⟨g,h⟩; have a := h 0; have b := h 1; simp at a b; grind
example : Lossless (fun v : ℚ × ℚ => decide (v.1=0)) (LinearMap.fst ℚ ℚ ℚ) :=
  ⟨fun a => decide (a=0),fun _ => rfl⟩
