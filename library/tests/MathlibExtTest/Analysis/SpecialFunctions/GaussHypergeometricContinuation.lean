/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.GaussHypergeometricContinuation
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Ring

public section

namespace MetaMathlibExt.GeneralizedHypergeometric

-- The series definition itself is holomorphic throughout the open disc.
example (a b c : ℂ) (hc : ∀ k : ℕ, c ≠ -k) :
    DifferentiableOn ℂ (generalizedHypergeometricValue {a, b} {c}) {z | ‖z‖ < 1} := by
  obtain ⟨F, hF, heq⟩ := gaussHypergeometric_slitPlane a b c
    (fun k hk => hc k (Multiset.mem_singleton.mp hk).symm)
  refine (hF.mono ?_).congr (fun z hz => (heq z hz).2)
  intro z hz
  change 1 - z ∈ Complex.slitPlane
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])

-- The second upper parameter may be a negative integer; here the series is linear.
example (a c : ℂ) (hc : LowerParametersAdmissible {c}) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 1 - z ∈ Complex.slitPlane} ∧
      ∀ z : ℂ, ‖z‖ < 1 → F z = 1 - a / c * z := by
  obtain ⟨F, hF, heq⟩ := gaussHypergeometric_slitPlane a (-1) c hc
  refine ⟨F, hF, fun z hz => ?_⟩
  rw [← (heq z hz).1.tsum_eq, generalizedHypergeometric_tsum_eq_finset_sum
    (N := 1) (by simp)]
  simp [Finset.sum_range_succ, generalizedHypergeometricCoefficient, div_eq_mul_inv]
  ring

end MetaMathlibExt.GeneralizedHypergeometric
