/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelPrecedenceConstrainedSchedulingHierarchicParallelMemNP

/-!
# Certificate consequences for hierarchic parallel scheduling
-/

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel

open PrecedenceConstrainedScheduling BitstringEncoding

-- The same polynomial verifier works for every decoded instance and rejects malformed inputs.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime V ∧
    (∀ i : PrecedenceConstrainedSchedulingInstance,
      (WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i) ↔
        ∃ w, List.length w ≤ p.eval (bitEncode i).length ∧ V (bitEncode i, w)) ∧
    ∀ x, bitDecode (α := PrecedenceConstrainedSchedulingInstance) x = none →
      ∀ w, List.length w ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, h⟩ := precedenceConstrainedSchedulingHierarchicParallel_mem_NP
  refine ⟨p, V, hV, fun i => ?_, fun x hx w hw => ?_⟩
  · simpa [precedenceConstrainedSchedulingHierarchicParallelDec] using h (bitEncode i)
  · by_contra! he
    have hh := (h x).mpr ⟨w, hw, by simpa using he⟩
    simp [precedenceConstrainedSchedulingHierarchicParallelDec, hx] at hh

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel
