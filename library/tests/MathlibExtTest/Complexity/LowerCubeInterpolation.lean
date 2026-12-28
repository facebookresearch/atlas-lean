/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LowerCubeInterpolation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open IncidenceAlgebra

example {n : ℕ} (D : Finset (Finset (Fin n))) (down : ∀ S ∈ D, ∀ U, U ⊆ S → U ∈ D)
    (a b : Finset (Fin n) → ℝ)
    (eq : ∀ T∈D, (∑ S∈D with S⊆T,a S)=(∑ S∈D with S⊆T,b S)) : ∀ S∈D,a S=b S := by
  let g := fun T => ∑ S∈D with S⊆T,b S
  have h := (lower_cube_interpolation D down).2.1
  intro S hs; exact ((h a g).mp eq S hs).trans (((h b g).mp (fun _ _ => rfl) S hs).symm)
