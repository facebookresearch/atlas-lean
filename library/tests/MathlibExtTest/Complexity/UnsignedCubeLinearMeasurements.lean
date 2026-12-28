/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnsignedCubeLinearMeasurements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (a b : Fin n → ℝ) (i j k : Fin n) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ai : 0<a i) (bi : 0<b i) (aj : a j≠0) (ak : a k≠0)
    (same : ∀ y : BoolCube n, |∑ l,a l*cubeVal (y l)| = |∑ l,b l*cubeVal (y l)|) : b=a := by
  rcases ((unsigned_cube_linear_measurements a b).2 i j k ij ik jk ai.ne' aj ak).mp same with e|e
  · exact e
  · have v := congrFun e i; change b i= -a i at v; linarith
