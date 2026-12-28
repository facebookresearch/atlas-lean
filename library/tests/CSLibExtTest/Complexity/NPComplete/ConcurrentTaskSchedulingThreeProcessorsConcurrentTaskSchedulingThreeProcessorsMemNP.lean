/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsConcurrentTaskSchedulingThreeProcessorsMemNP

/-!
# Certificates for concurrent task scheduling
-/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance PrecedenceFeasible)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ i : PrecedenceResourceSchedulingInstance, WellFormed i ∧ PrecedenceFeasible i ↔
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ∧
    ∀ x, bitDecode (α := PrecedenceResourceSchedulingInstance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hr, spec⟩ := concurrentTaskSchedulingThreeProcessors_mem_NP
  refine ⟨p, R, hr, fun i => ?_, fun x hx w hw => ?_⟩
  · simpa [concurrentTaskSchedulingThreeProcessorsDec, bitDecode_bitEncode] using spec (bitEncode i)
  · cases h : R (x, w) with
    | false => rfl
    | true =>
      have ha := (spec x).mpr ⟨w, hw, h⟩
      simp [concurrentTaskSchedulingThreeProcessorsDec, hx] at ha
