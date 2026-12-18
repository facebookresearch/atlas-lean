/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.NormNum

/-!
# Entrainment map of a forced circadian oscillator

Light phase on the 24-hour circle, the rectangular light–dark cycle, and the entrainment map
`x ↦ x + ρ x` of return times `ρ`.
-/

@[expose] public section

namespace Domains.Biology.Physiology.EntrainmentMap

/-- **Phase in hours after light onset.** Hours after light onset, represented in `[0, 24)`. -/
noncomputable def phaseHours (x : AddCircle (24 : ℝ)) : ℝ :=
  letI : Fact (0 < (24 : ℝ)) := ⟨by norm_num⟩
  (AddCircle.equivIco (24 : ℝ) 0 x).val

/-- **Rectangular light–dark cycle.** Ideal `N : (24 - N)` light–dark cycle; zero denotes
darkness and one denotes light. -/
noncomputable def rectangularLight (N t : ℝ) : ℝ :=
  if phaseHours (t : AddCircle (24 : ℝ)) < N then 1 else 0

/-- **Entrainment map.** For return times `ρ x` of the light phases `x`, the entrainment
map sends `x` to `x + ρ x` on the 24-hour phase circle. -/
noncomputable def entrainmentMap (ρ : AddCircle (24 : ℝ) → ℝ) (x : AddCircle (24 : ℝ)) :
    AddCircle (24 : ℝ) :=
  x + (ρ x : AddCircle (24 : ℝ))

end Domains.Biology.Physiology.EntrainmentMap
