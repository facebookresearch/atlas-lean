/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.ThreeStateAutomaton.CoarseBump
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the ring input of the spiking strips and the coarse stability of the bump

* The ring input converges for an arc of exactly one turn, $b = a + 2L$, with a positive gain.
* On the ring of circumference $2$, with gain $\kappa = 3$, width $\Delta = \tfrac12$ and threshold
  $h = \int_0^{1/2} W$, the Gaussian kernel $e^{-4r^2}$ has $W(\Delta) > 0$, so the width mode is
  not coarsely stable, while the Mexican hat $2e^{-16r^2} - e^{-4r^2}$ has $W(\Delta) < 0$, so it
  is.
-/

namespace DomainsTest.Biology.Neuroscience.ThreeStateAutomaton.CoarseBump

open Domains.Biology.Neuroscience.ThreeStateAutomaton Filter

-- The corrected hypothesis allows an arc of exactly one turn.
private theorem fullTurn {L κ : ℝ} [Fact (0 < 2 * L)] (hκ : 0 < κ) (a A₁ B₁ A₂ B₂ : ℝ) :
    TendstoUniformly
      (fun m (x : AddCircle (2 * L)) ↦ κ * ∫ y in ((↑) : ℝ → AddCircle (2 * L)) ''
        phaseStrips a (a + 2 * L) m 2, synapticKernel L A₁ B₁ A₂ B₂ (x - y))
      (fun x ↦ κ / 3 * ∫ y in a..a + 2 * L, synapticKernel L A₁ B₁ A₂ B₂ (x - y)) atTop :=
  tendstoUniformly_ringSpikingInput hκ (by linarith [(Fact.out : (0 : ℝ) < 2 * L)]) le_rfl
    A₁ B₁ A₂ B₂

/-- A Gaussian kernel without inhibitory surround on the ring of circumference two. -/
private noncomputable def gauss (r : ℝ) : ℝ := synapticKernel 1 1 1 0 0 r

private theorem gauss_eq {r : ℝ} (hr : |r| ≤ 1) : gauss r = Real.exp (-4 * r ^ 2) := by
  rw [gauss, synapticKernel_fundamental (by norm_num) 1 1 0 0 hr]
  simp

-- Without an inhibitory surround the width mode of the bump is not coarsely stable.
private theorem gaussianNotStable :
    ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (M : ℝ × ℝ →L[ℝ] ℝ × ℝ), Ψ (0, 1 / 2) = (0, 1 / 2) ∧
      HasStrictFDerivAt Ψ M (0, 1 / 2) ∧ M (1, 1) = (1, 1) ∧
      ¬ |(gauss 0 + gauss (1 / 2)) / (gauss 0 - gauss (1 / 2))| < 1 := by
  have h0 : gauss 0 = 1 := by rw [gauss_eq (by norm_num)]; simp
  have h12 : gauss (1 / 2) = Real.exp (-1) := by
    rw [gauss_eq (by rw [abs_of_pos (by norm_num)]; norm_num)]; norm_num
  have hne : gauss (1 / 2) ≠ gauss 0 := by
    rw [h0, h12, Ne, Real.exp_eq_one_iff]; norm_num
  obtain ⟨Ψ, M, hfix, -, hder, -, h11, -, hcrit⟩ :=
    exists_crossingMap_hasStrictFDerivAt (by norm_num : (0 : ℝ) < 1) 1 1 0 0 (κ := 3)
      (h := ∫ y in (0 : ℝ)..1 / 2, gauss y) (Δ := 1 / 2) three_ne_zero rfl hne
  refine ⟨Ψ, M, hfix, hder, h11, fun hlt ↦ ?_⟩
  have hneg : gauss (1 / 2) < 0 :=
    (hcrit (show (0 : ℝ) < gauss 0 by rw [h0]; norm_num)).1 hlt
  rw [h12] at hneg
  exact (Real.exp_pos _).not_gt hneg

/-- A Mexican-hat kernel $2e^{-16r^2} - e^{-4r^2}$ on the ring of circumference two. -/
private noncomputable def hat (r : ℝ) : ℝ := synapticKernel 1 1 4 1 1 r

private theorem hat_eq {r : ℝ} (hr : |r| ≤ 1) :
    hat r = 2 * Real.exp (-16 * r ^ 2) - Real.exp (-4 * r ^ 2) := by
  have hs : Real.sqrt (4 / 1) = 2 := by
    rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hat, synapticKernel_fundamental (by norm_num) 1 4 1 1 hr, hs]
  simp only [div_one, Real.sqrt_one]
  ring_nf

-- With the bump edges in the inhibitory surround the width mode is coarsely stable.
private theorem mexicanHatStable :
    ∃ (Ψ : ℝ × ℝ → ℝ × ℝ) (M : ℝ × ℝ →L[ℝ] ℝ × ℝ), Ψ (0, 1 / 2) = (0, 1 / 2) ∧
      HasStrictFDerivAt Ψ M (0, 1 / 2) ∧
      M (-1, 1) = ((hat 0 + hat (1 / 2)) / (hat 0 - hat (1 / 2))) • (-1, 1) ∧
      |(hat 0 + hat (1 / 2)) / (hat 0 - hat (1 / 2))| < 1 := by
  have h0 : hat 0 = 1 := by rw [hat_eq (by norm_num)]; norm_num
  have h12 : hat (1 / 2) = 2 * Real.exp (-4) - Real.exp (-1) := by
    rw [hat_eq (by rw [abs_of_pos (by norm_num)]; norm_num)]; norm_num
  have hneg : hat (1 / 2) < 0 := by
    have e3 := Real.add_one_lt_exp (three_ne_zero : (3 : ℝ) ≠ 0)
    have hm : Real.exp (-3) * Real.exp 3 = 1 := by rw [← Real.exp_add]; norm_num
    have h4 : Real.exp (-4) = Real.exp (-1) * Real.exp (-3) := by rw [← Real.exp_add]; norm_num
    have p1 := Real.exp_pos (-1)
    have p3 := Real.exp_pos (-3)
    rw [h12, h4]
    nlinarith [mul_pos p1 p3]
  have hne : hat (1 / 2) ≠ hat 0 := by rw [h0]; linarith
  obtain ⟨Ψ, M, hfix, -, hder, -, -, hwidth, hcrit⟩ :=
    exists_crossingMap_hasStrictFDerivAt (by norm_num : (0 : ℝ) < 1) 1 4 1 1 (κ := 3)
      (h := ∫ y in (0 : ℝ)..1 / 2, hat y) (Δ := 1 / 2) three_ne_zero rfl hne
  exact ⟨Ψ, M, hfix, hder, hwidth, (hcrit (show (0 : ℝ) < hat 0 by rw [h0]; norm_num)).2 hneg⟩

end DomainsTest.Biology.Neuroscience.ThreeStateAutomaton.CoarseBump
