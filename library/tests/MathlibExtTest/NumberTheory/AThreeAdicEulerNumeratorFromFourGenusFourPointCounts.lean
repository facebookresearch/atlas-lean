/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AThreeAdicEulerNumeratorFromFourGenusFourPointCounts

import Mathlib

example : (fun i : Fin 4 ↦ (3 : ℤ) ^ (![1, 2, 3, 4] i : ℕ) + 1 -
    (![5, 13, 38, 101] i : ℕ)) = ![-1, -3, -10, -19] :=
  MetaMathlibExt.a_three_adic_euler_numerator_from_four_genus_four_point_counts.2.2.1
