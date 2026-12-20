/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

namespace MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi

open ContinuousLinearMap

-- Only the second trial coordinate is penalized by `a`; the constraint fixes the first.
private noncomputable def energy : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (snd ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ)

private noncomputable def coupling : (ℝ × ℝ) →L[ℝ] ℝ →L[ℝ] ℝ :=
  (fst ℝ ℝ ℝ).smulRight (.id ℝ ℝ)

private noncomputable def load : (ℝ × ℝ) →L[ℝ] ℝ := 3 • fst ℝ ℝ ℝ + 5 • snd ℝ ℝ ℝ

private noncomputable def target : ℝ →L[ℝ] ℝ := 2 • .id ℝ ℝ

private theorem energy_apply (u w : ℝ × ℝ) : energy u w = u.2 * w.2 := rfl

private theorem coupling_apply (u : ℝ × ℝ) (p : ℝ) : coupling u p = u.1 * p := rfl

private theorem solution : IsSolution energy coupling load target ((2 : ℝ), 5) 3 := by
  constructor
  · intro w
    simp [energy_apply, coupling_apply, load, smul_apply, ContinuousLinearMap.fst,
      ContinuousLinearMap.snd]
    ring
  · intro q
    simp [coupling_apply, target]

private noncomputable def unitKernel : LinearMap.ker coupling.toLinearMap := ⟨(0, 1), by
  change coupling (0, 1) = 0
  apply ContinuousLinearMap.ext
  intro q
  simp [coupling_apply]⟩

private theorem energy_lower (v : LinearMap.ker coupling.toLinearMap) :
    1 * ‖v‖ ≤ ‖kernelForm energy coupling v‖ := by
  have hv : coupling (v : ℝ × ℝ) = 0 := v.property
  have h1 : (v : ℝ × ℝ).1 = 0 := by
    have he := DFunLike.congr_fun hv (1 : ℝ)
    rw [coupling_apply, mul_one, zero_apply] at he
    exact he
  have hvn : ‖v‖ = ‖(v : ℝ × ℝ).2‖ := by
    change max ‖(v : ℝ × ℝ).1‖ ‖(v : ℝ × ℝ).2‖ = _
    rw [h1, norm_zero, max_eq_right (norm_nonneg _)]
  have hn : ‖unitKernel‖ = 1 := by
    change max ‖(0 : ℝ)‖ ‖(1 : ℝ)‖ = 1
    norm_num
  have hs := (kernelForm energy coupling v).le_opNorm unitKernel
  simpa [hvn, hn, energy_apply, unitKernel] using hs

private theorem coupling_lower (p : ℝ) : 1 * ‖p‖ ≤ ‖coupling.flip p‖ := by
  have hw : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
    change max ‖(1 : ℝ)‖ ‖(0 : ℝ)‖ = 1
    norm_num
  simpa [hw, flip_apply, coupling_apply] using (coupling.flip p).le_opNorm (1, 0)

example : ∃! z : (ℝ × ℝ) × ℝ, IsSolution energy coupling load target z.1 z.2 := by
  refine ⟨((2, 5), 3), solution, ?_⟩
  rintro ⟨u, p⟩ h
  exact eq_of_isSolution (α := 1) (β := 1) zero_lt_one zero_lt_one
    energy_lower coupling_lower h solution

-- Without a multiplier lower bound, the same nonzero load can admit distinct pressures.
example : ∃ u : ℝ × ℝ, ∃ p q : ℝ, p ≠ q ∧
    IsSolution energy 0 (5 • snd ℝ ℝ ℝ) 0 u p ∧
      IsSolution energy 0 (5 • snd ℝ ℝ ℝ) 0 u q := by
  have h (p : ℝ) : IsSolution energy 0 (5 • snd ℝ ℝ ℝ) 0 ((2 : ℝ), 5) p := by
    constructor
    · intro w
      simp [energy_apply, smul_apply]
    · intro q
      simp
  exact ⟨(2, 5), 3, 4, by norm_num, h 3, h 4⟩

end MathlibExt.Analysis.InnerProductSpace.BabuskaBrezzi
