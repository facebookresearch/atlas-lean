/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ApproximationInTheWildCyclotomicTower

open MetaMathlibExt NumberField

example {L K : Type*} [Field L] [Field K] [NumberField L] [NumberField K] [Algebra L K]
    {p n : ℕ} [Fact p.Prime]
    [IsCyclotomicExtension {p ^ (n + 1)} ℚ L] [IsCyclotomicExtension {p ^ (n + 2)} ℚ K]
    {a : L} {b : K} (u : IsPrimitiveRoot a (p ^ (n + 1))) (v : IsPrimitiveRoot b (p ^ (n + 2)))
    (h : algebraMap L K a = b ^ p) (x : 𝓞 K) :
    ∃ c : Fin p → 𝓞 L, ∑ i, c i • (v.toInteger - 1) ^ (i : ℕ) = x :=
  (wild_cyclotomic_lower_layer_approximation u v h 1).1 x
