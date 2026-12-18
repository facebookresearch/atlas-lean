/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PatternFormation.UniformSPPLinearStabilityUniformSppLinearStability

/-! # Tests for linear stability of a uniform self-propelled particle density

Every conjunct of `uniform_spp_linear_stability` is exercised on the Gaussian kernel
`φ(x) = exp (-x²)` with `ρ₀ = ζ = η = γ = μ = δ = 1` and drift `c₁ = 2`, so that the critical
weight `μη/γ` is `1`.
-/

namespace DomainsTest.Biology.UniformSPPLinearStabilityUniformSppLinearStability

open MeasureTheory Filter
open WantedExt.Biology.StrongTetherObstacleDensityWanted
open WantedExt.Biology.UniformSPPLinearStabilityWanted
open Domains.Biology.PatternFormation.UniformSPPLinearStability
open scoped Topology

/-- A Gaussian interaction kernel on the line. -/
noncomputable def gaussKernel (z : Space 1) : ℝ := Real.exp (-(z 0) ^ 2)

/-- The real Fourier transform of the Gaussian kernel. -/
noncomputable def gaussHat (k : ℝ) : ℝ := (kernelFourier gaussKernel k).re

theorem gaussKernel_integrable :
    Integrable (fun x : ℝ => gaussKernel (EuclideanSpace.single 0 x)) := by
  simpa [gaussKernel] using integrable_exp_neg_mul_sq (b := 1) one_pos

theorem gaussKernel_even (x : Space 1) : gaussKernel (-x) = gaussKernel x := by
  simp [gaussKernel]

/-- The theorem at the Gaussian kernel, unit parameters and drift `2`. -/
local notation "gaussCase" p => uniform_spp_linear_stability p gaussKernel
  gaussKernel_integrable gaussKernel_even 1 1 2 1 1 1 1 one_pos one_pos one_pos one_pos one_pos
  one_pos

-- The transform is the integral against `exp (-ikx)`.
example (k : ℝ) : kernelFourier gaussKernel k =
    ∫ x : ℝ, Complex.exp (-Complex.I * (k * x : ℝ)) *
      (gaussKernel (EuclideanSpace.single 0 x) : ℂ) :=
  (gaussCase false).1 k

-- The transform of the even kernel is real.
example : (kernelFourier gaussKernel 3).im = 0 :=
  (gaussCase false).2.1 3

-- The first variation of the noisy second-order model is the linearized equation.
example (ρ β : ℂ) (x t : ℝ) :
    firstVariation (fun q => sppResidual 1 2 1 gaussKernel
        (obstacleClosure true false 1 1 1 gaussKernel q) q) 1 (planeWave ρ 2 β) x t =
      linearizedResidual 1 1 2 1 gaussKernel (planeWave ρ 2 β)
        (obstacleVariation true false 1 1 1 1 gaussKernel (planeWave ρ 2 β)) x t :=
  (gaussCase false).2.2.1 true false 2 ρ β x t

-- The noisy first-order obstacle variation is the plane wave times `-(1 - e⁻⁴) φ̂(2)`.
example (ρ β : ℂ) (x t : ℝ) :
    obstacleVariation false false 1 1 1 1 gaussKernel (planeWave ρ 2 β) x t =
      ((-(1 - Real.exp (-4)) * gaussHat 2 : ℝ) : ℂ) * planeWave ρ 2 β x t := by
  rw [(gaussCase false).2.2.2.1 false false 2 ρ β x t]
  norm_num [gaussHat]

-- The noiseless second-order obstacle variation carries the memory term `β k² φ̂(k)`.
example (ρ β : ℂ) (x t : ℝ) :
    obstacleVariation true true 1 1 1 1 gaussKernel (planeWave ρ 2 β) x t =
      (((-4 * gaussHat 2 : ℝ) : ℂ) + ((4 * gaussHat 2 : ℝ) : ℂ) * β) * planeWave ρ 2 β x t := by
  rw [(gaussCase false).2.2.2.1 true true 2 ρ β x t]
  norm_num [gaussHat]

-- A nonzero plane wave solves the system exactly at the dispersion relation.
example (β : ℂ) :
    SolvesLinearized true true 1 1 2 1 1 1 1 gaussKernel (planeWave 2 3 β) ↔
      β = modeGrowth 1 1 2 1 1 1 (noiselessWeight gaussHat)
        (memoryMultiplier true 1 1 1 1 gaussHat) 3 :=
  (gaussCase false).2.2.2.2.1 true true 3 2 β two_ne_zero

-- The memory multiplier is `k⁴ φ̂(k)²`, nonnegative, and absent at first order.
example (k : ℝ) : memoryMultiplier true 1 1 1 1 gaussHat k = k ^ 4 * gaussHat k ^ 2 ∧
    0 ≤ memoryMultiplier true 1 1 1 1 gaussHat k ∧
    memoryMultiplier false 1 1 1 1 gaussHat k = 0 := by
  obtain ⟨h1, h2, h3⟩ := (gaussCase false).2.2.2.2.2.1 k
  exact ⟨h1.trans (by simp [gaussHat]), h2, h3⟩

-- At first order the oscillation frequency is `-k c₁ = -2k`.
example (k : ℝ) :
    (modeGrowth 1 1 2 1 1 1 (noiselessWeight gaussHat)
      (memoryMultiplier false 1 1 1 1 gaussHat) k).im = -2 * k := by
  refine ((gaussCase false).2.2.2.2.2.2.1 false true k).2.trans ?_
  simp [memoryMultiplier]
  ring

-- For `k ≠ 0`, the real part has the sign of `(γ/η) W(k) - μ`.
example (k : ℝ) :
    (modeGrowth 1 1 2 1 1 1 (noisyWeight 1 gaussHat)
      (memoryMultiplier true 1 1 1 1 gaussHat) k).re =
      k ^ 2 * (noisyWeight 1 gaussHat k - 1) / (1 + memoryMultiplier true 1 1 1 1 gaussHat k) := by
  refine ((gaussCase false).2.2.2.2.2.2.1 true false k).1.trans ?_
  simp only [div_one, one_mul]
  rfl

-- The zero mode is conserved.
example : modeGrowth 1 1 2 1 1 1 (noisyWeight 1 gaussHat)
    (memoryMultiplier true 1 1 1 1 gaussHat) 0 = 0 :=
  (gaussCase false).2.2.2.2.2.2.2.1 true false

-- The noisy weight attains its maximum on the periodic wave numbers `2πℤ`.
example : ∃ m, IsGreatest (noisyWeight 1 gaussHat '' waveNumbers true) m :=
  (gaussCase true).2.2.2.2.2.2.2.2.1

-- The noisy criterion: stability exactly below the critical weight `1`, with a neutral mode at it.
example (m : ℝ) (hm : IsGreatest (noisyWeight 1 gaussHat '' waveNumbers true) m) :
    LinearlyStable (waveNumbers true) true false 1 1 2 1 1 1 1 gaussKernel ↔ m < 1 := by
  simpa using ((gaussCase true).2.2.2.2.2.2.2.2.2.1 m hm true).1

example (hm : IsGreatest (noisyWeight 1 gaussHat '' waveNumbers false) 1) :
    ∃ k ≠ 0, (modeGrowth 1 1 2 1 1 1 (noisyWeight 1 gaussHat)
      (memoryMultiplier false 1 1 1 1 gaussHat) k).re = 0 := by
  obtain ⟨k, -, hk, -, hre⟩ := ((gaussCase false).2.2.2.2.2.2.2.2.2.1 1 hm false).2 (by norm_num)
  exact ⟨k, hk, hre⟩

-- The memory term does not change the stability criterion.
example : LinearlyStable (waveNumbers true) true false 1 1 2 1 1 1 1 gaussKernel ↔
    LinearlyStable (waveNumbers true) false false 1 1 2 1 1 1 1 gaussKernel :=
  (gaussCase true).2.2.2.2.2.2.2.2.2.2.1 false

-- Noise lowers the weight: `1 - e⁻⁴ ≤ 4`.
example : 1 - Real.exp (-4) ≤ 4 ∧ noisyWeight 1 gaussHat 2 ≤ noiselessWeight gaussHat 2 := by
  obtain ⟨h1, h2⟩ := (gaussCase false).2.2.2.2.2.2.2.2.2.2.2.1 2
  norm_num at h1
  exact ⟨by linarith, h2⟩

-- The zero-noise limit of the weight and of the second-order growth rate.
example (k : ℝ) : Tendsto (fun ε : ℝ => noisyWeight ε gaussHat k) (𝓝[Set.Ioi 0] 0)
    (𝓝 (noiselessWeight gaussHat k)) :=
  ((gaussCase false).2.2.2.2.2.2.2.2.2.2.2.2.1 k).1

example (k : ℝ) : Tendsto (fun ε : ℝ => modeGrowth 1 1 2 1 1 1 (noisyWeight ε gaussHat)
    (memoryMultiplier true 1 1 1 1 gaussHat) k) (𝓝[Set.Ioi 0] 0)
    (𝓝 (modeGrowth 1 1 2 1 1 1 (noiselessWeight gaussHat)
      (memoryMultiplier true 1 1 1 1 gaussHat) k)) :=
  ((gaussCase false).2.2.2.2.2.2.2.2.2.2.2.2.1 k).2 true

-- The noisy maxima converge to a finite noiseless supremum, as does the critical value.
example (M : ℝ) (hM : IsLUB (noiselessWeight gaussHat '' waveNumbers false) M) :
    Tendsto (fun ε : ℝ => sSup (noisyWeight ε gaussHat '' waveNumbers false))
      (𝓝[Set.Ioi 0] 0) (𝓝 M) ∧
    Tendsto (fun ε : ℝ => 1 / 1 * sSup (noisyWeight ε gaussHat '' waveNumbers false))
      (𝓝[Set.Ioi 0] 0) (𝓝 (1 / 1 * M)) :=
  (gaussCase false).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM

-- This checks the conditional conclusion, not an instance of divergence.
example (hM : ¬ BddAbove (noiselessWeight gaussHat '' waveNumbers true)) :
    Tendsto (fun ε : ℝ => sSup (noisyWeight ε gaussHat '' waveNumbers true))
      (𝓝[Set.Ioi 0] 0) atTop :=
  ((gaussCase true).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM).1

-- At first order without noise, `Re α(k) = k² ((k φ̂(k))² - 1)`.
example (k : ℝ) : (modeGrowth 1 1 2 1 1 1 (noiselessWeight gaussHat)
    (memoryMultiplier false 1 1 1 1 gaussHat) k).re = k ^ 2 * ((k * gaussHat k) ^ 2 - 1) := by
  refine ((gaussCase false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).trans ?_
  simp [gaussHat]

-- The noiseless criterion, given an attained maximum, with a neutral mode at the threshold.
example (m : ℝ) (hm : IsGreatest (noiselessWeight gaussHat '' waveNumbers true) m) :
    LinearlyStable (waveNumbers true) false true 1 1 2 1 1 1 1 gaussKernel ↔ m < 1 := by
  simpa using ((gaussCase true).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m hm false).1

example (hm : IsGreatest (noiselessWeight gaussHat '' waveNumbers true) 1) :
    ∃ k ∈ waveNumbers true, k ≠ 0 ∧ SolvesLinearized true true 1 1 2 1 1 1 1 gaussKernel
      (planeWave 1 k (modeGrowth 1 1 2 1 1 1 (noiselessWeight gaussHat)
        (memoryMultiplier true 1 1 1 1 gaussHat) k)) := by
  obtain ⟨k, hk, hk0, hs, -⟩ :=
    ((gaussCase true).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1 hm true).2 (by norm_num)
  exact ⟨k, hk, hk0, hs⟩

-- Stability without noise implies stability with noise at both orders.
example (h : LinearlyStable (waveNumbers false) true true 1 1 2 1 1 1 1 gaussKernel) :
    LinearlyStable (waveNumbers false) true false 1 1 2 1 1 1 1 gaussKernel ∧
      LinearlyStable (waveNumbers false) false false 1 1 2 1 1 1 1 gaussKernel :=
  (gaussCase false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 true h

end DomainsTest.Biology.UniformSPPLinearStabilityUniformSppLinearStability
