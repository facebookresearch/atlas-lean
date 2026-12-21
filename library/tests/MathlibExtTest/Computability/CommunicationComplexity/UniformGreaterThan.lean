/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.UniformGreaterThan

open MathlibExt.Computability.CommunicationComplexity

-- Precision can exceed the input width: the exact-comparison branch still meets the tolerance.
example : ∃ p : Protocol (Fin 8) (Fin 8), p.depth ≤ 13 ∧
    Discrepancy.uniformError p (fun x y => decide (y < x)) ≤ 1 / (2 : ℝ) ^ 12 :=
  exists_uniform_greaterThan_protocol 3 12

-- No positive-width assumption is needed.
example : ∃ p : Protocol (Fin 1) (Fin 1), p.depth ≤ 1 ∧
    Discrepancy.uniformError p (fun x y => decide (y < x)) ≤ 1 / (2 : ℝ) ^ 0 :=
  exists_uniform_greaterThan_protocol 0 0
