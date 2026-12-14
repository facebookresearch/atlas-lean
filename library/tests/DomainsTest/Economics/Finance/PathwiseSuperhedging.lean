/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.PathwiseSuperhedgingDistances
import Domains.Economics.Finance.PathwiseSuperhedgingMeasure

open MeasureTheory PathwiseSuperhedging
open scoped ENNReal NNReal Topology

example : outerPrice (∅ : Set (PricePath 1 1)) = 0 := outerPrice_empty

-- In particular the normalization is not imposed as a property of the price operator.
example : outerPrice (Set.univ : Set (PricePath 1 1)) = 1 := outerPrice_univ

example (H : SimpleStrategy 1 1) (t : Time 1) :
    H.gain t (ContinuousMap.const _ (fun _ => -2)) = 0 :=
  H.gain_const_path t _

-- No crossing on a constant path, even with a strictly positive initial price.
example (n : ℕ) : dyadicTime n (0 : Fin 1) 1 (ContinuousMap.const (Time 1) (fun _ => 3)) = ⊤ := by
  have h : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
  simp only [dyadicTime, WithTop.coe_ne_top, ite_false, hittingAfter_def, ContinuousMap.const_apply,
    sub_self, abs_zero, Set.mem_Ici, h.not_ge, and_false, exists_false]

example (c : ℝ≥0) :
    ContinuousMap.const (Time 1) (fun _ : Fin 1 => (3 : ℝ)) ∈ variationAtMost c := by
  refine ⟨0, zero_le, ?_⟩
  simp [terminalVariation, stoppedProcess]

-- The price of a zero functional gap is zero.
example (x : PricePath 1 1 → ℝ) : functionalDistance x x = 0 := by
  simpa [functionalDistance] using superhedgingExpectation_const (T := 1) (d := 1) 0
