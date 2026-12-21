/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadicSquareApproximationTable

open MetaMathlibExt

example (x : ℤ) : ¬padicNorm 5 (10-(x:ℚ)^2) ≤ (5:ℚ)^(-(3:ℤ)) :=
  (padic_square_approximation_residue_table x).2.1
