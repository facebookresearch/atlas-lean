/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Physics.SonicChangeOfType

/-!
# Tests for the sonic change of type for stationary sound

* A fluid at rest is subsonic: the operator `-c² Δ` is uniformly elliptic with constant `c²`.
* Along the flow the principal form is `|v|² (c² - |v|²)`, so the flow direction is null at a
  sonic point, as the third case of the theorem says.
* In the plane, a supersonic flow has one negative direction, whose orthogonal complement is a
  line.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NondivergenceFormElliptic (IsUniformlyElliptic)
open MathlibExt.Physics.SonicChangeOfType
open RealInnerProductSpace

namespace MathlibExtTest.Physics.SonicChangeOfType

-- A fluid at rest is subsonic: `-c² Δ` is uniformly elliptic with constant `c²`.
example {n : ℕ} (c : ℝ) (hc : 0 < c) :
    IsUniformlyElliptic n Set.univ (fun i j _ => if i = j then c ^ 2 else 0) (fun _ _ => 0)
      (fun _ => 0) (c ^ 2) (fun u x => -(c ^ 2 * ∑ i, partialDeriv i (partialDeriv i u) x)) := by
  have h := (sonic_change_of_type (n := n) c hc 0).1 (by rw [norm_zero]; exact hc)
  simpa using h

-- Along the flow, the principal form is `|v|² (c² - |v|²)`.
theorem principalForm_self {n : ℕ} (c : ℝ) (v : E n) :
    principalForm c v v = ‖v‖ ^ 2 * (c ^ 2 - ‖v‖ ^ 2) := by
  rw [principalForm, real_inner_self_eq_norm_sq]
  ring

-- At a sonic point the flow direction is null, by the third case of the theorem and directly.
example {n : ℕ} (c : ℝ) (hc : 0 < c) (v : E n) (hv : ‖v‖ = c) : principalForm c v v = 0 :=
  (((sonic_change_of_type c hc v).2.2 hv).2 v).mpr (Submodule.mem_span_singleton_self v)

example {n : ℕ} (c : ℝ) (v : E n) (hv : ‖v‖ = c) : principalForm c v v = 0 := by
  rw [principalForm_self, hv, sub_self, mul_zero]

-- In the plane, a supersonic flow has one negative direction, whose orthogonal complement is a
-- line.
example (c : ℝ) (hc : 0 < c) (v : E 2) (hv : c < ‖v‖) :
    ∃ e : E 2, ‖e‖ = 1 ∧ principalForm c v e < 0 ∧ Module.finrank ℝ (ℝ ∙ e)ᗮ = 1 := by
  obtain ⟨e, he1, hneg, hdim, -, -⟩ := (sonic_change_of_type c hc v).2.1 hv
  exact ⟨e, he1, hneg, hdim⟩

end MathlibExtTest.Physics.SonicChangeOfType
