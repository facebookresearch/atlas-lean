/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Radius of relative stiffness of a pavement slab

The radius sets the length scale for a thin plate with a local linear support law.

## i. Overview

The model treats a homogeneous isotropic slab in static equilibrium as an infinite thin plate.
The foundation responds locally: a downward deflection `z` produces an upward pressure `k * z`.
The subgrade modulus `k` measures pressure per unit deflection and is independent of the slab's
Young's modulus `E`. The radius is a scalar input, not a solution of the plate equation.

## ii. Key results

- `SlabRadius.length` defines the radius using two real square roots.
- `SlabRadius.rules` characterizes it by a fourth-power equation on positive lengths.

## iii. Table of contents

- A. Slab and foundation data
- B. Radius of relative stiffness

## iv. References

Source: [H. M. Westergaard, *Stresses in Concrete Pavements Computed by Theoretical Analysis*
(ordinary slab theory by Figure 11; p. 25, subgrade assumptions, equation (1) and
Case II)][westergaard1926pavements] (not read; unverified)
-/

@[expose] public noncomputable section

namespace SlabRadius

/-! ## A. Slab and foundation data -/

/-- Scalar parameters for a uniform isotropic slab on a local elastic foundation, with
`E, h, k > 0` and `-1 < ν < 1/2`. -/
structure Data where
  /-- Young's modulus of the slab. -/
  E : ℝ
  /-- Uniform slab thickness. -/
  h : ℝ
  /-- Poisson's ratio of the slab. -/
  ν : ℝ
  /-- Constant upward pressure per unit downward deflection. -/
  k : ℝ
  /-- The slab has positive Young's modulus. -/
  hE : 0 < E
  /-- The slab has positive thickness. -/
  hh : 0 < h
  /-- Lower bound on Poisson's ratio. -/
  lo : -1 < ν
  /-- Upper bound on Poisson's ratio. -/
  hi : ν < 1 / 2
  /-- The foundation has positive subgrade modulus. -/
  hk : 0 < k

/-- Upward pressure at a point with downward deflection `z`, taken as `k * z`. -/
def reaction (d : Data) (z : ℝ) : ℝ := d.k * z

/-! ## B. Radius of relative stiffness -/

/-- The quantity `E * h ^ 3 / (12 * (1 - ν ^ 2) * k)` under the fourth root. -/
def scale (d : Data) : ℝ := d.E * d.h ^ 3 / (12 * (1 - d.ν ^ 2) * d.k)

/-- For a homogeneous isotropic pavement slab modeled as an infinite thin plate in static
equilibrium, with `E, h, k > 0`, `-1 < ν < 1/2` and local reaction `k * z`, the radius of
relative stiffness is `√(√(E * h ^ 3 / (12 * (1 - ν ^ 2) * k)))` using `Real.sqrt`.

Source: [H. M. Westergaard, *Stresses in Concrete Pavements Computed by Theoretical Analysis*
(ordinary slab theory by Figure 11; p. 25, subgrade assumptions, equation (1) and
Case II)][westergaard1926pavements] (not read; unverified) -/
def length (d : Data) : ℝ := √(√(scale d))

/-- For `E, h, k > 0` and `-1 < ν < 1/2`, the reaction is `k * z` at every deflection.
The denominator `12 * (1 - ν ^ 2) * k` is positive. The radius equals the positive double square
root of `E * h ^ 3 / (12 * (1 - ν ^ 2) * k)` and its fourth power equals `scale d`. For `r > 0`,
`r ^ 4 * (12 * (1 - ν ^ 2) * k) = E * h ^ 3` holds exactly when `r` is the radius.
These properties are derived here from `Real.sqrt_pos`, `Real.sq_sqrt`, `eq_div_iff` and
`pow_left_inj₀`. -/
lemma rules (d : Data) :
    (∀ z, reaction d z = d.k * z) ∧
    0 < 12 * (1 - d.ν ^ 2) * d.k ∧
    length d = √(√(d.E * d.h ^ 3 / (12 * (1 - d.ν ^ 2) * d.k))) ∧
    0 < length d ∧ length d ^ 4 = scale d ∧
    ∀ r : ℝ, 0 < r → (r ^ 4 * (12 * (1 - d.ν ^ 2) * d.k) = d.E * d.h ^ 3 ↔ r = length d) := by
  have hν : 0 < 1 - d.ν ^ 2 := sub_pos.mpr <| (sq_lt_one_iff_abs_lt_one _).mpr <|
    abs_lt.mpr ⟨d.lo, d.hi.trans one_half_lt_one⟩
  have hd : 0 < 12 * (1 - d.ν ^ 2) * d.k := mul_pos (mul_pos Nat.ofNat_pos hν) d.hk
  have hs : 0 < scale d := div_pos (mul_pos d.hE (pow_pos d.hh _)) hd
  have hp : 0 < length d := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hs)
  have he : length d ^ 4 = scale d := by
    rw [length, show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hs.le]
  refine ⟨fun _ => rfl, hd, rfl, hp, he, ?_⟩
  intro r hr
  rw [← eq_div_iff hd.ne']
  change r ^ 4 = scale d ↔ _
  rw [← he]
  exact pow_left_inj₀ hr.le hp.le (by decide : 4 ≠ 0)

end SlabRadius
