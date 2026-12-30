/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.FreezingSuperhorizonModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for freezing of superhorizon modes

The examples specialize `MathlibExt.Physics.freezing_superhorizon_modes` to `H = 2` and
`k = 3`, testing both equation directions, coefficient uniqueness and reconstruction,
Bunch–Davies normalization and uniqueness, and the amplitude, power, and horizon limits.
-/

open Set Filter
open scoped Topology

namespace MathlibExtTest.Physics.FreezingSuperhorizonModes

private noncomputable def mode (A B : ℂ) (τ : ℝ) : ℂ :=
  A * Complex.exp (-Complex.I * (3 : ℂ) * (τ : ℂ)) *
      (1 - Complex.I / ((3 : ℂ) * (τ : ℂ))) +
    B * Complex.exp (Complex.I * (3 : ℂ) * (τ : ℂ)) *
      (1 + Complex.I / ((3 : ℂ) * (τ : ℂ)))

private noncomputable def bd : ℝ → ℂ := mode (1 / (Real.sqrt 6 : ℂ)) 0

private noncomputable def fieldMode (τ : ℝ) : ℂ := bd τ / ((-1 / (2 * τ) : ℝ) : ℂ)

example : ‖fieldMode (-1)‖ ^ 2 = 20 / 27 := by
  have h := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.2.2.1 (-1) (by norm_num)
  dsimp only [fieldMode, bd, mode]
  convert h using 1 <;> norm_num only [Complex.ofReal_ofNat]

example : Tendsto (fun τ => ‖fieldMode τ‖ ^ 2) (𝓝[Iio 0] (0 : ℝ)) (𝓝 (2 / 27)) := by
  have h := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.2.2.2.1
  dsimp only [fieldMode, bd, mode]
  convert h using 1 <;> norm_num only [Complex.ofReal_ofNat]

example : Tendsto (fun τ => 27 * ‖fieldMode τ‖ ^ 2 / (2 * Real.pi ^ 2))
    (𝓝[Iio 0] (0 : ℝ)) (𝓝 (1 / Real.pi ^ 2)) := by
  have h := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.2.2.2.2.1
  have hp : ((2 : ℝ) / (2 * Real.pi)) ^ 2 = 1 / Real.pi ^ 2 := by field_simp
  rw [hp] at h
  dsimp only [fieldMode, bd, mode]
  convert h using 1
  norm_num only [Complex.ofReal_ofNat]

example (τ : ℝ) (hτ : τ < 0) : 0 < (3 : ℝ) / ((-1 / (2 * τ) : ℝ) * 2) ∧
    (3 : ℝ) / ((-1 / (2 * τ) : ℝ) * 2) = -3 * τ := by
  exact (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.2.2.2.2.2.1 τ hτ

example : Tendsto (fun τ : ℝ => 3 / ((-1 / (2 * τ)) * 2))
    (𝓝[Iio 0] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  exact (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.2.2.2.2.2.2

example : bd (-1) * deriv (fun s => star (bd s)) (-1) -
    star (bd (-1)) * deriv bd (-1) = Complex.I := by
  have h := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.2.1.1.2.1 (-1) (by norm_num)
  unfold bd mode
  convert h using 1
  norm_num only [Complex.ofReal_ofNat]

example (u : ℝ → ℂ)
    (hu : ContDiffOn ℝ 2 u (Iio 0) ∧
      ∀ τ ∈ Iio 0, deriv (deriv u) τ + ((9 - 2 / τ ^ 2 : ℝ) : ℂ) * u τ = 0)
    (hm : EqOn u (mode 1 Complex.I) (Iio 0)) (A B : ℂ)
    (hAB : EqOn u (mode A B) (Iio 0)) : A = 1 ∧ B = Complex.I := by
  have hc := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.1 u
  norm_num only [Complex.ofReal_ofNat] at hc
  obtain ⟨p, _, huniq⟩ := hc.mp hu
  exact Prod.mk.inj ((huniq (A, B) hAB).trans (huniq (1, Complex.I) hm).symm)

example (u : ℝ → ℂ) (hm : EqOn u (mode 1 Complex.I) (Iio 0))
    (huniq : ∀ A B : ℂ, EqOn u (mode A B) (Iio 0) → A = 1 ∧ B = Complex.I) :
    deriv (deriv u) (-1) + 7 * u (-1) = 0 := by
  have hc := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.1 u
  norm_num only [Complex.ofReal_ofNat] at hc
  have hu := hc.mpr ⟨(1, Complex.I), hm, fun p hp => Prod.ext (huniq p.1 p.2 hp).1
    (huniq p.1 p.2 hp).2⟩
  convert hu.2 (-1) (by norm_num) using 1
  norm_num

example (A B : ℂ) (hAB : EqOn bd (mode A B) (Iio 0)) :
    A = 1 / (Real.sqrt 6 : ℂ) ∧ B = 0 := by
  have hc := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.2.1.2.2
  norm_num only [Complex.ofReal_ofNat] at hc
  exact hc A B hAB

example (u : ℝ → ℂ)
    (hu : ContDiffOn ℝ 2 u (Iio 0) ∧
      ∀ τ ∈ Iio 0, deriv (deriv u) τ + ((9 - 2 / τ ^ 2 : ℝ) : ℂ) * u τ = 0)
    (hn : ∀ τ ∈ Iio 0, u τ * deriv (fun s => star (u s)) τ -
      star (u τ) * deriv u τ = Complex.I)
    (ha : Tendsto (fun τ => u τ /
      (Complex.exp (-Complex.I * (3 : ℂ) * (τ : ℂ)) / (Real.sqrt 6 : ℂ))) atBot (𝓝 (1 : ℂ))) :
    u (-1) = bd (-1) := by
  have hc := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.2.2.1.2.1
  norm_num only [Complex.ofReal_ofNat] at hc
  exact hc u ⟨hu, hn, ha⟩ (by norm_num)

example (φ : ℝ → ℂ) (hφ : ContDiffOn ℝ 2 φ (Iio 0))
    (hu : ContDiffOn ℝ 2 (fun τ => ((-1 / (2 * τ) : ℝ) : ℂ) * φ τ) (Iio 0) ∧
      ∀ τ ∈ Iio 0, deriv (deriv (fun s => ((-1 / (2 * s) : ℝ) : ℂ) * φ s)) τ +
        ((9 - 2 / τ ^ 2 : ℝ) : ℂ) * (((-1 / (2 * τ) : ℝ) : ℂ) * φ τ) = 0) :
    let ψ := fun t => φ (-Real.exp (-2 * t) / 2)
    deriv (deriv ψ) 0 + 6 * deriv ψ 0 + 9 * ψ 0 = 0 := by
  have hc := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.1 φ hφ
  norm_num only [Complex.ofReal_ofNat] at hc
  have h := hc.mpr hu 0
  convert h using 1
  norm_num

example (φ : ℝ → ℂ) (hφ : ContDiffOn ℝ 2 φ (Iio 0))
    (hc : ∀ t : ℝ,
      deriv (deriv (fun s => φ (-Real.exp (-2 * s) / 2))) t +
        6 * deriv (fun s => φ (-Real.exp (-2 * s) / 2)) t +
          ((9 / Real.exp (2 * t) ^ 2 : ℝ) : ℂ) * φ (-Real.exp (-2 * t) / 2) = 0) :
    deriv (deriv (fun s => ((-1 / (2 * s) : ℝ) : ℂ) * φ s)) (-1) +
      7 * (((1 / 2 : ℝ) : ℂ) * φ (-1)) = 0 := by
  have he := (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).2.1 φ hφ
  norm_num only [Complex.ofReal_ofNat] at he
  have h := (he.mp hc).2 (-1) (by norm_num)
  convert h using 1
  norm_num

example (t : ℝ) : -Real.exp (-2 * t) / 2 < 0 ∧
    -1 / (2 * (-Real.exp (-2 * t) / 2)) = Real.exp (2 * t) := by
  exact (MathlibExt.Physics.freezing_superhorizon_modes 2 3 (by norm_num)
    (by norm_num)).1 t

end MathlibExtTest.Physics.FreezingSuperhorizonModes
