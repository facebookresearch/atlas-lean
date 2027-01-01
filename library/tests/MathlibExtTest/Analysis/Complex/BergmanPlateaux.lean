/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.BergmanPlateaux
import MathlibExt.Analysis.Complex.BergmanPlateaux.Amplifier
import MathlibExt.Analysis.Complex.BergmanPlateaux.Propagation
import MathlibExt.Analysis.Complex.BergmanPlateaux.Scales

namespace MathlibExt.Analysis.BergmanCyclicityWanted

open MeasureTheory BergmanPlateaux

-- Unpack the refutation into an actual positive lower bound for all polynomials.
example : ∃ f : ℂ → ℂ, Bergman f ∧ Bergman (fun z => (f z)⁻¹) ∧ (∀ z ∈ Disc, f z ≠ 0) ∧
    ∃ g : ℂ → ℂ, Bergman g ∧ ∃ ε : ENNReal, 0 < ε ∧ ∀ p : Polynomial ℂ,
      ε ≤ eLpNorm (fun z => p.eval z * f z - g z) 2 (volume.restrict Disc) := by
  have h := conjecture_refuted
  unfold conjecture Dense Inv at h
  push Not at h
  exact h

-- The pointwise inverse convention is total, even away from the analytic domain.
example : Inv (fun z => z - 1) 1 = 0 := by simp [Inv]

-- A vanishing polynomial must retain the cut-off, not the untruncated log at zero.
example (z : ℂ) : capped 0 (1 / 2) z < 0 := by
  simp only [capped, Polynomial.eval_zero, norm_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact Real.log_neg (by norm_num) (by norm_num)

-- Reflecting a negative mode preserves the real part and the zero at the center.
example : ∃ A : ℂ → ℂ, Differentiable ℂ A ∧ A 0 = 0 ∧
    ∀ z : ℂ, ‖z‖ = 1 → (A z).re = z.re := by
  have h : Band (fun z => z.re) 1 1 1 := by
    refine ⟨Bool, Finset.univ, fun _ => 1 / 2, fun b => if b then 1 else -1, ?_, ?_, ?_⟩
    · intro i _
      cases i <;> decide
    · norm_num
    · intro z hz
      have he := Complex.add_conj z
      have hi : (starRingEnd ℂ) z = z⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [Complex.conj_mul', hz]; simp)
      rw [hi] at he
      push_cast at he
      simp
      linear_combination -he / 2
  obtain ⟨A, hd, he, hb, _⟩ := h.lift
  exact ⟨A, hd, by simpa using hb 0 (by simp), he⟩

-- The closed shells start at zero, and the first test is strictly inside the disc.
example : shell 0 = 0 ∧ 0 < radius 1 ∧ radius 1 < 1 := by
  obtain ⟨hs, hr, h⟩ := radius_bounds 1
  exact ⟨by norm_num [shell], hs.trans_lt hr, h⟩

end MathlibExt.Analysis.BergmanCyclicityWanted
