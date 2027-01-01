/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HadamardProduct.WeightTrace

namespace MathlibExt.Analysis.Complex.HadamardProduct

-- Degree zero has just one weight, equal to one.
example {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ c : Fin 1 → Fin 1 → ℝ, (∀ i j, 0 ≤ c i j) ∧ c 0 0 = 1 := by
  obtain ⟨c, hc, he⟩ := exists_nonneg_chebyshev_expansion 0 hx hx'
  refine ⟨c, hc, ?_⟩
  have h : (1 : ℂ) = (c 0 0 : ℂ) := by simpa using he 1 one_ne_zero
  exact_mod_cast h.symm

-- At degree one and x = 1 the expansion recovers z + z⁻¹.
example : ∃ c : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ c i j) ∧
    ∀ z : ℂ, z ≠ 0 → z + z⁻¹ =
      (c 0 0 + c 0 1 * z) + (c 1 0 * z⁻¹ + c 1 1 * z * z⁻¹) := by
  obtain ⟨c, hc, he⟩ := exists_nonneg_chebyshev_expansion 1 zero_le_one le_rfl
  refine ⟨c, hc, fun z hz => ?_⟩
  simpa [Fin.sum_univ_two, add_sub_cancel] using he z hz

example {a b : ℝ} (h : a * b = 1) :
    (Polynomial.Chebyshev.S ℝ 2).eval (a + b) = a ^ 2 + b * a + b ^ 2 := by
  simpa [Finset.sum_range_succ] using chebyshev_sum a b h 2

end MathlibExt.Analysis.Complex.HadamardProduct
