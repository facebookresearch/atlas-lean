/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.EntireHaymanAdmissibility

open Filter MetaMathlibExt Set

example : ¬ IsEntireHaymanAdmissible (fun _ : ℂ => 1) := by
  rintro ⟨_, _, _, _, _, ha, _⟩
  have hzero : haymanAuxiliaryA (fun _ : ℂ => 1) = fun _ => 0 := by
    funext r
    simp [haymanAuxiliaryA]
  rw [hzero] at ha
  obtain ⟨r, hr⟩ := ((tendsto_atTop.1 ha) 1).exists
  norm_num at hr

private lemma not_admissible_of_even {G : ℂ → ℂ} (heven : ∀ z : ℂ, G (-z) = G z) :
    ¬ IsEntireHaymanAdmissible G := by
  rintro ⟨hG, R₀, δ, _, hpos, _, hb, _, hdecay⟩
  have hlarge := (eventually_gt_atTop R₀).and
    (((tendsto_atTop.1 hb) 4).and (hdecay 1 zero_lt_one))
  obtain ⟨r, hr, hrB, hbound⟩ := hlarge.exists
  obtain ⟨hrRe, hrIm, hδPos, hδLt⟩ := hpos r hr
  let tail (θ : ℝ) : ℝ :=
    Real.sqrt (haymanAuxiliaryB G r) * ‖G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
      (G (r : ℂ)).re
  have hGc : Continuous G :=
    continuous_iff_continuousAt.mpr fun z => (hG z (mem_univ z)).continuousAt
  have hpath : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hcont : Continuous tail :=
    (continuous_const.mul (hGc.comp hpath).norm).div_const _
  have hclosed : IsClosed {θ : ℝ | tail θ ≤ 1} := isClosed_le hcont continuous_const
  -- The uniform estimate on the open outer arc extends to its endpoint by continuity.
  have hsubset : Ioo (δ r) Real.pi ⊆ {θ : ℝ | tail θ ≤ 1} := by
    intro θ hθ
    have hp : 0 < θ := hδPos.trans hθ.1
    exact hbound θ (by simpa [abs_of_pos hp] using hθ.1.le)
      (by simpa [abs_of_pos hp] using hθ.2)
  have hπ : Real.pi ∈ closure (Ioo (δ r) Real.pi) := by
    rw [closure_Ioo hδLt.ne]
    exact ⟨hδLt.le, le_rfl⟩
  have hEnd : tail Real.pi ≤ 1 := closure_minimal hsubset hclosed hπ
  have hangle : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hz : G (r : ℂ) = ((G (r : ℂ)).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hrIm
  have hnorm : ‖G (r : ℂ)‖ = (G (r : ℂ)).re := by
    calc
      _ = ‖((G (r : ℂ)).re : ℂ)‖ := congrArg norm hz
      _ = _ := by simp [Real.norm_of_nonneg hrRe.le]
  dsimp only [tail] at hEnd
  rw [hangle, mul_neg_one, heven, hnorm, mul_div_cancel_right₀ _ hrRe.ne'] at hEnd
  have hB₀ : 0 ≤ haymanAuxiliaryB G r := by linarith
  have hs := Real.sqrt_nonneg (haymanAuxiliaryB G r)
  nlinarith [Real.sq_sqrt hB₀, mul_le_mul_of_nonneg_left hEnd hs]

-- The second large peak of exp(z²), at the opposite end of the circle, prevents decay.
example : ¬ IsEntireHaymanAdmissible (fun z : ℂ => Complex.exp (z ^ 2)) := by
  apply not_admissible_of_even
  intro z
  simp
