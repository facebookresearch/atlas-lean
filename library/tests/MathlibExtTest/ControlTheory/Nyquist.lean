/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Normed.Field.Lemmas
import MathlibExt.ControlTheory.Nyquist

open Filter Polynomial Topology
open scoped Real

namespace ControlTheory.Nyquist

-- An indentation removes its centre and includes the right, not the left, midpoint.
example : (0 : ℂ) ∉ contour {0} 3 1 ∧ (1 : ℂ) ∈ contour {0} 3 1 ∧
    (-1 : ℂ) ∉ contour {0} 3 1 := by
  norm_num [contour]

-- Strictly proper: uniform over all angles, including the endpoints of the large arc.
example : TendstoUniformly (fun R θ => 1 / circleMap 0 R θ) (fun _ => (0 : ℂ)) atTop := by
  apply tendstoUniformly_largeArc (L := fun z => 1 / z)
  simpa [one_div] using (tendsto_inv₀_cobounded (α := ℂ))

-- A double pole gives a full negative turn even though both endpoint values agree.
example : ∃ A : ℝ → ℝ → ℝ, (∀ᶠ r in 𝓝[>] 0, Continuous (A r) ∧ ∀ θ,
    circleMap 0 ‖1 / circleMap 0 r θ ^ 2‖ (A r θ) = 1 / circleMap 0 r θ ^ 2) ∧
    Tendsto (fun r => A r (π / 2) - A r (-(π / 2))) (𝓝[>] 0) (𝓝 (-2 * π)) := by
  have hsum : (X : ℝ[X]) ^ 2 + 1 ≠ 0 := by
    intro h
    simpa using congrArg (eval (0 : ℝ)) h
  have h := arcs_and_enclosure (n := 1) (d := X ^ 2) (by simp) ⟨1, 0, by simp⟩ hsum
  obtain ⟨A, ha, ht⟩ := h.2.1 0 (by simp [IsRoot.def])
  refine ⟨A, ha.mono fun r hr => ⟨hr.1, fun θ => ?_⟩, ?_⟩
  · simpa using (hr.2 θ).2
  · have hm : rootMultiplicity 0 (X ^ 2 : ℂ[X]) = 2 := by
      simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) 2
    simpa [hm] using ht

-- For L = -1/z, the pole at zero is excluded but the zero of 1 + L at one is enclosed.
example : ∀ᶠ t in (atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ),
    (0 : ℂ) ∉ (contour {0} t.1 t.2).inside ∧ (1 : ℂ) ∈ (contour {0} t.1 t.2).inside := by
  have hsum : (X : ℝ[X]) + -1 ≠ 0 := by
    intro h
    simpa using congrArg (eval (0 : ℝ)) h
  have h := arcs_and_enclosure (n := -1) (d := X) (by simp) ⟨-1, 0, by simp⟩ hsum
  filter_upwards [h.2.2] with t ht
  have hP : {p : ℂ | p.re = 0 ∧ p = 0} = {0} := by
    ext z
    simp
    rintro rfl
    rfl
  simpa [hP] using And.intro (ht.2 0 (.inl (by simp [IsRoot.def])))
    (ht.2 1 (.inr (by simp)))

end ControlTheory.Nyquist
