/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.WaveEquation.MomentumFlux
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Tests for `PhyslibExt.ClassicalMechanics.WaveEquation.local_momentum_conservation` and
`PhyslibExt.ClassicalMechanics.WaveEquation.momentum_conservation_of_wave`.

* The plane wave $u(x, t) = x_0 - c t$ is twice continuously differentiable and solves the wave
  equation with speed $c$ on all of space-time: its first partial derivatives are constant.
* For $c > 0$ its momentum density and flux satisfy the local law, by the page's theorem.
* For every real $c$, including negative ones, they satisfy it by the general law. -/

open MathlibExt.Probability.FokkerPlanck PhyslibExt.ClassicalMechanics.WaveEquation

namespace PhyslibExtTest.ClassicalMechanics.WaveEquation.MomentumFlux

-- The plane wave `x₀ - c t` is `C²` and solves the wave equation with speed `c`.
example (c : ℝ) :
    ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y 0 - c * y 3) ∧
      ∀ y : Fin 4 → ℝ, pderiv 3 (pderiv 3 (fun y : Fin 4 → ℝ => y 0 - c * y 3)) y =
        c ^ 2 * ∑ j : Fin 3, pderiv j.castSucc (pderiv j.castSucc
          (fun y : Fin 4 → ℝ => y 0 - c * y 3)) y := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 - c • ContinuousLinearMap.proj 3
  have hL : (fun y : Fin 4 → ℝ => y 0 - c * y 3) = L := by
    funext y
    simp [L]
  have hfirst : ∀ b : Fin 4, pderiv b (fun y : Fin 4 → ℝ => y 0 - c * y 3) =
      fun _ => L (Pi.single b 1) := by
    intro b
    funext z
    rw [pderiv, hL, ContinuousLinearMap.fderiv]
  have hsecond : ∀ (a b : Fin 4) (y : Fin 4 → ℝ),
      pderiv a (pderiv b (fun y : Fin 4 → ℝ => y 0 - c * y 3)) y = 0 := by
    intro a b y
    rw [hfirst, pderiv, fderiv_fun_const, Pi.zero_apply, zero_apply]
  refine ⟨by rw [hL]; exact L.contDiff, fun y => ?_⟩
  simp [hsecond]

-- For `c > 0` the plane wave satisfies the local momentum law, by the page's theorem.
example {c : ℝ} (hc : 0 < c) (i : Fin 3) (y : Fin 4 → ℝ) :
    pderiv 3 (fun z => pderiv 3 (fun y : Fin 4 → ℝ => y 0 - c * y 3) z *
        pderiv i.castSucc (fun y : Fin 4 → ℝ => y 0 - c * y 3) z) y +
      ∑ j : Fin 3, pderiv j.castSucc (fun z =>
        1 / 2 * (c ^ 2 * ∑ k : Fin 3, pderiv k.castSucc (fun y : Fin 4 → ℝ => y 0 - c * y 3) z ^ 2 -
            pderiv 3 (fun y : Fin 4 → ℝ => y 0 - c * y 3) z ^ 2) * (if i = j then 1 else 0) -
          c ^ 2 * (pderiv i.castSucc (fun y : Fin 4 → ℝ => y 0 - c * y 3) z *
            pderiv j.castSucc (fun y : Fin 4 → ℝ => y 0 - c * y 3) z)) y = 0 := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 - c • ContinuousLinearMap.proj 3
  have hL : (fun y : Fin 4 → ℝ => y 0 - c * y 3) = L := by
    funext y
    simp [L]
  have hsecond : ∀ (a b : Fin 4) (y : Fin 4 → ℝ),
      pderiv a (pderiv b (fun y : Fin 4 → ℝ => y 0 - c * y 3)) y = 0 := by
    intro a b y
    have hfirst : pderiv b (fun y : Fin 4 → ℝ => y 0 - c * y 3) = fun _ => L (Pi.single b 1) := by
      funext z
      rw [pderiv, hL, ContinuousLinearMap.fderiv]
    rw [hfirst, pderiv, fderiv_fun_const, Pi.zero_apply, zero_apply]
  have hC : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y 0 - c * y 3) := by
    rw [hL]
    exact L.contDiff
  exact local_momentum_conservation isOpen_univ hC.contDiffOn hc
    (fun y _ => by simp [hsecond]) i (Set.mem_univ y)

-- The general law applies for every real `c`, including negative speeds.
example (c : ℝ) (i : Fin 3) (y : Fin 4 → ℝ) :
    pderiv 3 (fun z => pderiv 3 (fun y : Fin 4 → ℝ => y 0 - c * y 3) z *
        pderiv i.castSucc (fun y : Fin 4 → ℝ => y 0 - c * y 3) z) y +
      ∑ j : Fin 3, pderiv j.castSucc (fun z =>
        1 / 2 * (c ^ 2 * ∑ k : Fin 3, pderiv k.castSucc (fun y : Fin 4 → ℝ => y 0 - c * y 3) z ^ 2 -
            pderiv 3 (fun y : Fin 4 → ℝ => y 0 - c * y 3) z ^ 2) * (if i = j then 1 else 0) -
          c ^ 2 * (pderiv i.castSucc (fun y : Fin 4 → ℝ => y 0 - c * y 3) z *
            pderiv j.castSucc (fun y : Fin 4 → ℝ => y 0 - c * y 3) z)) y = 0 := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 - c • ContinuousLinearMap.proj 3
  have hL : (fun y : Fin 4 → ℝ => y 0 - c * y 3) = L := by
    funext y
    simp [L]
  have hsecond : ∀ (a b : Fin 4) (y : Fin 4 → ℝ),
      pderiv a (pderiv b (fun y : Fin 4 → ℝ => y 0 - c * y 3)) y = 0 := by
    intro a b y
    have hfirst : pderiv b (fun y : Fin 4 → ℝ => y 0 - c * y 3) = fun _ => L (Pi.single b 1) := by
      funext z
      rw [pderiv, hL, ContinuousLinearMap.fderiv]
    rw [hfirst, pderiv, fderiv_fun_const, Pi.zero_apply, zero_apply]
  have hC : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y 0 - c * y 3) := by
    rw [hL]
    exact L.contDiff
  exact momentum_conservation_of_wave isOpen_univ hC.contDiffOn c
    (fun y _ => by simp [hsecond]) i (Set.mem_univ y)

end PhyslibExtTest.ClassicalMechanics.WaveEquation.MomentumFlux
