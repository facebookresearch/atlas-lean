/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.LandauTaylorSections
import Mathlib.Tactic.NormNum

namespace LandauTaylorSectionsTest
open Complex Finset Metric

-- The first nontrivial section is bounded by 5/4, including on the unit circle.
example (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball 0 1, ‖f z‖ ≤ 1) : ‖f 0 + deriv f 0 * I‖ ≤ 5 / 4 := by
  have h := (Landau.sharp_taylor_section 1).1 f hf hb I (by simp)
  norm_num [sum_range_succ, Nat.centralBinom, iteratedDeriv_one] at h ⊢
  exact h

-- The degree-two constant 1 + (1/2)^2 + (3/8)^2 = 89/64 is attained at z=1.
example : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ (∀ z ∈ ball 0 1, ‖f z‖ ≤ 1) ∧
    f 0 + deriv f 0 + iteratedDeriv 2 f 0 / 2 = 89 / 64 := by
  obtain ⟨f, hf, hb, eq⟩ := (Landau.sharp_taylor_section 2).2
  refine ⟨f, hf, hb, ?_⟩
  norm_num [sum_range_succ, Nat.centralBinom, iteratedDeriv_one,
    show Nat.choose 4 2 = 6 by decide] at eq ⊢
  exact eq

end LandauTaylorSectionsTest
