/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Waves.WaveCrests
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wave crests with a spatially varying dispersion relation

A quadratic phase separates the spatial derivative of the frequency from the one at fixed
wavenumber.

## i. Overview

Take `θ(x,t) = x² - 5xt` on the open half-plane `2x - 5t > 0` and the dispersion relation
`Ω(q,x,t) = 3q - x + 15t` on `q > 0`. The phase gives `k = 2x - 5t` and `ω = 5x`.

## ii. Key results

At `(3,1)`, the group velocity is `3` and the spatial derivative at fixed wavenumber is
`-1`. Transport gives `∂ₜk = -5`, so crest conservation gives `∂ₓω = 5`.

## iii. Table of contents

- A. A nonconstant positive wavenumber

## iv. References

- `PhyslibExt.Waves.WaveCrests`
-/

open PhyslibExt.Waves.WaveCrests

/-! ## A. A nonconstant positive wavenumber -/

example :
    let θ : ℝ × ℝ → ℝ := fun y => y.1 * y.1 - 5 * y.1 * y.2
    let Ω : ℝ × ℝ × ℝ → ℝ := fun z => 3 * z.1 - z.2.1 + 15 * z.2.2
    let p : ℝ × ℝ := (3, 1)
    let r := (wavenumber θ p, p)
    wavenumber θ p = 1 ∧ angularFrequency θ p = 15 ∧
      fderiv ℝ Ω r (1, 0, 0) = 3 ∧ fderiv ℝ Ω r (0, 1, 0) = -1 ∧
      fderiv ℝ (wavenumber θ) p (1, 0) = 2 ∧ fderiv ℝ (wavenumber θ) p (0, 1) = -5 ∧
      fderiv ℝ (angularFrequency θ) p (1, 0) = 5 := by
  intro θ Ω p r
  have dθ (y : ℝ × ℝ) :=
    let dx := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
    let dt := hasFDerivAt_snd (𝕜 := ℝ) (p := y)
    show fderiv ℝ θ y = _ from ((dx.mul dx).sub ((dx.const_mul 5).mul dt)).fderiv
  have hk : wavenumber θ = fun y => 2 * y.1 - 5 * y.2 := by
    funext y
    rw [wavenumber, dθ y]
    simp [smul_eq_mul]
    ring
  have hω : angularFrequency θ = fun y => 5 * y.1 := by
    funext y
    rw [angularFrequency, dθ y]
    simp [smul_eq_mul]
  let D := {y : ℝ × ℝ | 0 < 2 * y.1 - 5 * y.2}
  let U := {z : ℝ × ℝ × ℝ | 0 < z.1}
  have hD : IsOpen D := isOpen_lt continuous_const (by fun_prop)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hθ : ContDiffOn ℝ 2 θ D := by unfold θ; fun_prop
  have hΩ : ContDiffOn ℝ 1 Ω U := by unfold Ω; fun_prop
  have hgraph : ∀ y ∈ D, (wavenumber θ y, y) ∈ U := by
    intro y hy
    simpa [U, hk, D] using hy
  have hdisp : ∀ y ∈ D, angularFrequency θ y = Ω (wavenumber θ y, y) := by
    intro y _
    rw [hω, hk]
    dsimp [Ω]
    ring
  have hp : p ∈ D := by norm_num [D, p]
  have hdΩ : fderiv ℝ Ω r (1, 0, 0) = 3 ∧ fderiv ℝ Ω r (0, 1, 0) = -1 := by
    have dq := hasFDerivAt_fst (𝕜 := ℝ) (p := r)
    have dy := hasFDerivAt_snd (𝕜 := ℝ) (p := r)
    have dΩ := ((dq.const_mul 3).sub dy.fst).add (dy.snd.const_mul 15)
    rw [show fderiv ℝ Ω r = _ from dΩ.fderiv]
    norm_num
  have hkx : fderiv ℝ (wavenumber θ) p (1, 0) = 2 := by
    have dx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
    have dt := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
    have dk := (dx.const_mul 2).sub (dt.const_mul 5)
    rw [hk, show fderiv ℝ (fun y : ℝ × ℝ => 2 * y.1 - 5 * y.2) p = _ from dk.fderiv]
    norm_num
  have ht := wavenumber_transport hD hθ hU hΩ hgraph hdisp hp
  have hc := crest_conservation hD hθ hp
  rw [hdΩ.1, hdΩ.2, hkx] at ht
  exact ⟨by norm_num [hk, p], by norm_num [hω, p], hdΩ.1, hdΩ.2, hkx,
    by linarith only [ht], by linarith only [ht, hc]⟩
