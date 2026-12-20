/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.SmallBias

/-! # Tests of small-bias distributions -/

namespace CSLibExtTest.Computability.Complexity.SmallBias

open Cslib.Complexity.Classes

-- With no positions there is no nonempty set of positions, so every distribution is `0`-biased.
example (D : PMF (Fin 0 → Bool)) : IsEpsBiased D 0 := fun S hS =>
  absurd hS (by simp [Finset.eq_empty_of_isEmpty S])

-- The point mass at the one-bit word `0` has bias `1` on its only position, so it is not
-- `1/2`-biased.
example : ¬ IsEpsBiased (PMF.pure fun _ : Fin 1 => false) (1 / 2) := by
  intro h
  have h₁ := h Finset.univ Finset.univ_nonempty
  rw [PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply] at h₁
  norm_num at h₁

-- The uniform distribution on three-bit words is `0`-biased.
example : IsEpsBiased (Cslib.Probability.PMF.uniformOfFintype (Fin 3 → Bool)) 0 :=
  isEpsBiased_uniformOfFintype 3

-- Against a `0`-biased distribution on two-bit words, the parity test of the first bit has
-- advantage at most `0 / 2`.
example (D : PMF (Fin 2 → Bool)) (hD : IsEpsBiased D 0) :
    Cslib.Crypto.Framework.advantage
        (D.map fun y => decide (Odd (({0} : Finset (Fin 2)).filter (y ·)).card))
        ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)).map
          fun y => decide (Odd (({0} : Finset (Fin 2)).filter (y ·)).card)) ≤ 0 / 2 :=
  advantage_parity_le_of_isEpsBiased hD (Finset.singleton_nonempty 0)

end CSLibExtTest.Computability.Complexity.SmallBias
