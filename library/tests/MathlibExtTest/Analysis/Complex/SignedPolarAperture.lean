/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.SignedPolarAperture
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set Real Metric Filter SignedPolarAperture
open scoped Topology

local notation "P" => Complex.polarCoord.symm

private def disk (c R : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - c) ^ 2 < R ^ 2}

-- Lebl II 8.5.8(d): surjectivity and infinitely many parameter pairs over every target,
-- including zero. No positivity restriction on the domain is assumed.
example : Function.Surjective P ∧ ∀ z : ℂ, {p : ℝ × ℝ | P p = z}.Infinite := by
  have repr (z : ℂ) (n : ℕ) : P (‖z‖, z.arg + n * (2 * π)) = z := by
    rw [Complex.polarCoord_symm_apply]
    simp only [cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi, Complex.ofReal_cos,
      Complex.ofReal_sin, Complex.norm_mul_cos_add_sin_mul_I]
  refine ⟨fun z => ⟨_, repr z 0⟩, fun z => ?_⟩
  let g (n : ℕ) := (‖z‖, z.arg + n * (2 * π))
  have hi : Function.Injective g := by
    intro m n he; have he' := congrArg Prod.snd he
    change z.arg + (m : ℝ) * (2 * π) = z.arg + (n : ℝ) * (2 * π) at he'
    exact_mod_cast (mul_right_cancel₀ (by positivity : 2 * π ≠ 0) (add_left_cancel he'))
  exact (infinite_range_of_injective hi).mono (by rintro _ ⟨n, rfl⟩; exact repr _ n)

-- At center angle zero, a negative real target needs no angular motion; a perpendicular one
-- needs exactly π/2. Both minima are attained, not just limits of displacements.
example : IsLeast ((fun p : ℝ × ℝ => |p.2|) '' {p | P p = -1}) 0 ∧
    IsLeast ((fun p : ℝ × ℝ => |p.2|) '' {p | P p = Complex.I}) (π / 2) := by
  constructor
  · simpa [Complex.arg_neg_one, AddCircle.coe_period] using
      least_angle 0 (z := (-1 : ℂ)) (by norm_num)
  · simpa [Complex.arg_I, AddCircle.norm_half_period_eq, abs_of_pos pi_pos] using
      least_angle 0 Complex.I_ne_zero

-- The target i is reached on the closed parameter disk, but not its open counterpart.
example : let R := √(1 + (π / 2) ^ 2)
    Complex.I ∉ P '' disk 0 R ∧
      Complex.I ∈ P '' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} := by
  intro R
  have hR : 0 < R := sqrt_pos.mpr (by positivity)
  have he : R ^ 2 = 1 + (π / 2) ^ 2 := sq_sqrt (by positivity)
  obtain ⟨ho, hc⟩ := disk_images 0 hR Complex.I
  constructor
  · intro hi
    have h := (ho.mp hi).resolve_left Complex.I_ne_zero
    simp [Complex.arg_I, Complex.norm_I, AddCircle.norm_half_period_eq, abs_of_pos pi_pos, he] at h
  · simpa only [sub_zero] using hc.mpr (Or.inr (by
      simp [Complex.arg_I, Complex.norm_I, AddCircle.norm_half_period_eq, abs_of_pos pi_pos, he]))

-- Use the open reverse implication for a negative real target, and the closed forward
-- implication to exclude a perpendicular target.
example : (-1 : ℂ) ∈ P '' disk 0 2 ∧
    Complex.I ∉ P '' {p : ℝ × ℝ | p.1 ^ 2 + (p.2 - 0) ^ 2 ≤ (1 : ℝ) ^ 2} := by
  constructor
  · apply (disk_images 0 (by norm_num : (0 : ℝ) < 2) (-1)).1.mpr
    right; norm_num [Complex.arg_neg_one, AddCircle.coe_period]
  · intro h
    have he := ((disk_images 0 zero_lt_one Complex.I).2.mp h).resolve_left Complex.I_ne_zero
    simp [Complex.arg_I, AddCircle.norm_half_period_eq, abs_of_pos pi_pos] at he

-- At the exact aperture threshold the image contains zero but no neighborhood of zero.
-- Thus the signed polar map is not open (Lebl II, Exercise 8.5.8(e)).
example : ¬ IsOpenMap P := by
  intro hop
  let R := π / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : IsOpen (disk 0 R) := by unfold disk; exact isOpen_lt (by fun_prop) continuous_const
  have hz : (0 : ℂ) ∈ P '' disk 0 R := by
    exact ⟨(0, 0), by change 0 ^ 2 + (0 - 0) ^ 2 < R ^ 2; nlinarith, by simp⟩
  obtain ⟨s, hs, hin⟩ := Metric.mem_nhds_iff.mp ((hop _ hU).mem_nhds hz)
  have h := (covers_disk_iff 0 hs hR).mp hin
  dsimp [R] at h; nlinarith [sq_pos_of_pos hs]

-- By the invertible differential in 8.5.8(c), the map is locally open at every nonzero radius.
example (p : ℝ × ℝ) (hr : p.1 ≠ 0) :
    map polarCoord.symm (𝓝 p) = 𝓝 (polarCoord.symm p) := by
  have hC : ContDiff ℝ 1 (polarCoord.symm : (ℝ × ℝ) → ℝ × ℝ) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.1 * cos p.2, p.1 * sin p.2)); fun_prop
  let A := fderivPolarCoordSymm p
  have hA : A.toLinearMap.det ≠ 0 := by
    change (fderivPolarCoordSymm p).det ≠ 0
    rwa [det_fderivPolarCoordSymm]
  have hd := hC.contDiffAt.hasStrictFDerivAt (hasFDerivAt_polarCoord_symm p) one_ne_zero
  exact hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr
    (A.toLinearMap.equivOfDetNeZero hA).surjective)

-- Equality in the radius test suffices for inclusion of the open target disk.
example (c : ℝ) : ball (0 : ℂ) 1 ⊆ P '' disk c (√(1 + (π / 2) ^ 2)) := by
  apply (covers_disk_iff c zero_lt_one (sqrt_pos.mpr (by positivity))).mpr
  rw [sq_sqrt (by positivity)]; norm_num
