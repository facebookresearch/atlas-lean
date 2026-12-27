/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HammingCubeEuclidean

open HammingCube

example : ‖vertex (fun i : Fin 3 => decide (i < 2)) - vertex (fun _ => false)‖ ^ 2 = 2 := by
  rw [norm_vertex_sub_sq]
  exact_mod_cast (show hammingDist (fun i : Fin 3 => decide (i < 2)) (fun _ => false) = 2 by
    decide)

example (x y : Fin 0 → Bool) : ‖vertex x - vertex y‖ ^ 2 = 0 := by
  simp [norm_vertex_sub_sq, hammingDist]
