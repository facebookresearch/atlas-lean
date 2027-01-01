/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Basic
public import Physlib.Relativity.SpeedOfLight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Einstein's special-relativistic kinematics

Longitudinal coordinate time, rod and velocity laws for a standard Lorentz boost.

## i. Overview

The boost is a model assumption, not a derivation from the relativity postulates.
The frame with primed coordinates moves at signed speed `v` along the unprimed
`x` axis. The time coordinate of Physlib's boost matrix is `c * t`.
We use Physlib's Lorentz factor and prove agreement with its boost matrix.
Every physical result assumes a positive speed of light and a subluminal boost.
Coordinates may denote event differences, so their signs are unrestricted.
`boostTime` denotes the moving frame's coordinate time difference. For events
on one clock at rest in that frame, all three primed spatial differences vanish;
then its absolute value is the elapsed proper time. The longitudinal-rest
identities require only zero primed longitudinal difference and also apply to
spacelike separations with nonzero transverse differences.

## ii. Key results

- `boost_coordinates`: agreement with the canonical Lorentz boost
- `inverse_time`, `inverse_position`, `invariant_interval`: inverse and interval
- `time_dilation`, `time_dilation_eq_iff`: longitudinal-rest coordinate time and equality
- `length_contraction`, `simultaneity_iff`: simultaneous rod readings and events
- `velocity_denominator_pos`, `velocity_bound`, `velocity_eq_light_iff`: velocities
- `relativistic_composition_of_velocities`: the velocity laws in one statement

## iii. Table of contents

- A. Coordinate formulas and canonical boost
- B. Inverse boost and invariant interval
- C. Coordinate time, length contraction and simultaneity
- D. Composition of velocities

## iv. References

A. Einstein, *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 322 (1905),
891–921, §§3–5, DOI: 10.1002/andp.19053221004.
English translation: https://www.fourmilab.ch/etexts/einstein/specrel/www/.
The equality cases and signed endpoint formulations make the standard laws explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace EinsteinKinematics

open LorentzGroup
open Matrix

/-! ## A. Coordinate formulas and canonical boost -/

/-- Primed time for an event `(t,x)` under the standard boost. Physical use requires
`|v| < c`. For `|v| ≥ c`, Physlib's `γ` evaluates to `0`, so this totalized formula returns `0`.

Its value is `boostTime c v t x = γ*(t - v*x/c²)`, where `c > 0` and
`γ = LorentzGroup.γ(v/c) = 1/Real.sqrt(1-v²/c²)`. The primed time is coordinate time. -/
def boostTime (c : SpeedOfLight) (v t x : ℝ) : ℝ :=
  γ (v / c) * (t - v * x / (c : ℝ) ^ 2)

/-- Primed longitudinal position under the standard boost. Physical use requires
`|v| < c`. For `|v| ≥ c`, Physlib's `γ` evaluates to `0`, so this totalized formula returns `0`.

Its value is `boostPosition c v t x = γ*(x-v*t)`, where `c > 0` and
`γ = LorentzGroup.γ(v/c) = 1/Real.sqrt(1-v²/c²)`. -/
def boostPosition (c : SpeedOfLight) (v t x : ℝ) : ℝ :=
  γ (v / c) * (x - v * t)

/-- For `|v| < c`, the dimensionless boost parameter satisfies `|v/c| < 1`.

Here `c > 0` is the speed of light. -/
lemma subluminal_ratio (c : SpeedOfLight) (v : ℝ) (hv : |v| < c) : |v / (c : ℝ)| < 1 := by
  rw [abs_div, abs_of_pos c.pos, div_lt_one c.pos]
  exact hv

private lemma gamma_pos (b : ℝ) (hb : |b| < 1) : 0 < γ b := by
  have h : 0 < 1 - b ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one b).2 hb
    linarith
  exact one_div_pos.mpr (Real.sqrt_pos.2 h)

private lemma gamma_sq_mul (b : ℝ) (hb : |b| < 1) : (γ b) ^ 2 * (1 - b ^ 2) = 1 := by
  rw [γ_sq b hb]
  exact one_div_mul_cancel (γ_det_not_zero b hb)

private lemma gamma_one_le (b : ℝ) (hb : |b| < 1) : 1 ≤ γ b := by
  have hp := gamma_pos b hb
  have hs := gamma_sq_mul b hb
  have hnon := sq_nonneg b
  nlinarith [sq_nonneg (γ b)]

private lemma gamma_eq_one (b : ℝ) (hb : |b| < 1) : γ b = 1 ↔ b = 0 := by
  constructor
  · intro h
    have hs := gamma_sq_mul b hb
    rw [h] at hs
    nlinarith [sq_nonneg b]
  · rintro rfl
    exact γ_zero

/-- For a subluminal boost `|v| < c`, the scalar coordinate formulas agree with
Physlib's actual boost acting on `(ct,x)`.

Explicitly, the axis-0 boost matrix sends `(c*t,x)` to
`(c*γ*(t-v*x/c²), γ*(x-v*t))`, where `c > 0` and `γ = 1/√(1-v²/c²)`. -/
lemma boost_coordinates (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    let p : (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim (fun _ => (c : ℝ) * t) (fun _ => x)
    (boost (0 : Fin 1) (v / c) (subluminal_ratio c v hv)).1 *ᵥ p =
      Sum.elim (fun _ => (c : ℝ) * boostTime c v t x)
        (fun _ => boostPosition c v t x) := by
  dsimp only
  funext j
  rcases j with j | j <;> fin_cases j
  all_goals
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, boostTime, boostPosition]
    field_simp
    ring

/-- For a subluminal boost `|v| < c`, the three-dimensional coordinate formulas
agree with Physlib's boost and leave both transverse coordinates unchanged.

Explicitly, the axis-0 boost matrix sends `(c*t,x,y,z)` to
`(c*γ*(t-v*x/c²), γ*(x-v*t), y, z)`, where `c > 0` and `γ = 1/√(1-v²/c²)`. -/
lemma boost_coordinates_three (c : SpeedOfLight) (v t x y z : ℝ) (hv : |v| < c) :
    let p : (Fin 1 ⊕ Fin 3) → ℝ :=
      Sum.elim (fun _ => (c : ℝ) * t) ![x, y, z]
    (boost (0 : Fin 3) (v / c) (subluminal_ratio c v hv)).1 *ᵥ p =
      Sum.elim (fun _ => (c : ℝ) * boostTime c v t x)
        ![boostPosition c v t x, y, z] := by
  dsimp only
  funext j
  rcases j with j | j <;> fin_cases j
  all_goals
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      boost, boostTime, boostPosition]
  all_goals field_simp
  all_goals ring

/-! ## B. Inverse boost and invariant interval -/

/-- The inverse time formula for a subluminal boost `|v| < c`.

Writing `t'=γ*(t-v*x/c²)` and `x'=γ*(x-v*t)`, the equality is
`γ*(t'+v*x'/c²)=t`, where `c > 0` and `γ = 1/√(1-v²/c²)`. -/
theorem inverse_time (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    γ (v / c) * (boostTime c v t x + v * boostPosition c v t x / (c : ℝ) ^ 2) = t := by
  have hg := gamma_sq_mul (v / c) (subluminal_ratio c v hv)
  unfold boostTime boostPosition
  field_simp at hg ⊢
  linear_combination t * hg

/-- The inverse longitudinal position formula for a subluminal boost `|v| < c`.

Writing `t'=γ*(t-v*x/c²)` and `x'=γ*(x-v*t)`, the equality is
`γ*(x'+v*t')=x`, where `c > 0` and `γ = 1/√(1-v²/c²)`. -/
theorem inverse_position (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    γ (v / c) * (boostPosition c v t x + v * boostTime c v t x) = x := by
  have hg := gamma_sq_mul (v / c) (subluminal_ratio c v hv)
  unfold boostTime boostPosition
  field_simp at hg ⊢
  linear_combination x * hg

/-- For a subluminal boost `|v| < c`, reversing the velocity undoes the time transformation.

Precisely, `boostTime c (-v) t' x' = t`, with `t'=γ*(t-v*x/c²)`,
`x'=γ*(x-v*t)`, `c > 0` and `γ = 1/√(1-v²/c²)`. -/
lemma boostTime_inverse (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    boostTime c (-v) (boostTime c v t x) (boostPosition c v t x) = t := by
  simpa only [boostTime, neg_div, γ_neg, neg_mul, sub_neg_eq_add] using
    inverse_time c v t x hv

/-- For a subluminal boost `|v| < c`, reversing the velocity undoes the position transformation.

Precisely, `boostPosition c (-v) t' x' = x`, with `t'=γ*(t-v*x/c²)`,
`x'=γ*(x-v*t)`, `c > 0` and `γ = 1/√(1-v²/c²)`. -/
lemma boostPosition_inverse (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    boostPosition c (-v) (boostTime c v t x) (boostPosition c v t x) = x := by
  simpa only [boostPosition, neg_div, γ_neg, neg_mul, sub_neg_eq_add] using
    inverse_position c v t x hv

/-- For a subluminal boost `|v| < c`, the signed longitudinal Minkowski interval
is invariant, including spacelike differences.

The identity is `c²*t'²-x'² = c²*t²-x²`, with `t'=γ*(t-v*x/c²)`,
`x'=γ*(x-v*t)`, `c > 0` and `γ = 1/√(1-v²/c²)`. The event differences may have either sign. -/
theorem invariant_interval (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c) :
    (c : ℝ) ^ 2 * boostTime c v t x ^ 2 - boostPosition c v t x ^ 2 =
      (c : ℝ) ^ 2 * t ^ 2 - x ^ 2 := by
  have hg := gamma_sq_mul (v / c) (subluminal_ratio c v hv)
  unfold boostTime boostPosition
  field_simp at hg ⊢
  linear_combination ((c : ℝ) ^ 2 * t ^ 2 - x ^ 2) * hg

/-! ## C. Coordinate time, length contraction and simultaneity -/

/-- For a subluminal boost `|v| < c`, events at the same primed longitudinal coordinate
satisfy this coordinate time relation. For events on one clock at rest in the moving
frame, the transverse differences also vanish and this gives the usual time dilation.
The coordinate identity itself allows arbitrary transverse differences.

Precisely, `x'=0` implies `t=γ*t'`, with `x'=γ*(x-v*t)`,
`t'=γ*(t-v*x/c²)`, `c > 0` and `γ = 1/√(1-v²/c²)`. -/
theorem time_dilation (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) : t = γ (v / c) * boostTime c v t x := by
  have h := inverse_time c v t x hv
  simpa [hx] using h.symm

/-- For a subluminal boost `|v| < c` and zero primed longitudinal difference
`boostPosition c v t x = 0`, the absolute coordinate time differences satisfy
`|t| = γ * |boostTime c v t x|`, where `c > 0` and `γ = 1/√(1-v²/c²)`. -/
private lemma abs_time_eq_gamma_mul (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) : |t| = γ (v / c) * |boostTime c v t x| := by
  calc |t| = |γ (v / c) * boostTime c v t x| :=
        congrArg abs (time_dilation c v t x hv hx)
    _ = _ := by rw [abs_mul, abs_of_pos (gamma_pos _ (subluminal_ratio c v hv))]

/-- For a subluminal boost `|v| < c`, the absolute unprimed coordinate time difference
is at least the absolute moving-frame coordinate time difference when the primed
longitudinal difference vanishes.

Here `c > 0` is the speed of light; the compared magnitudes are
`|boostTime c v t x| ≤ |t|`. -/
lemma time_dilation_le (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) : |boostTime c v t x| ≤ |t| := by
  have habs := abs_time_eq_gamma_mul c v t x hv hx
  rw [habs]
  nlinarith [gamma_one_le (v / c) (subluminal_ratio c v hv), abs_nonneg (boostTime c v t x)]

/-- For a subluminal boost `|v| < c` and zero primed longitudinal difference, equality
of the absolute coordinate time differences occurs exactly at zero boost or zero
moving-frame coordinate time difference.

Precisely, under `boostPosition c v t x=0`,
`|t|=|boostTime c v t x|` iff `v=0` or `boostTime c v t x=0`. Here `c > 0`. -/
lemma time_dilation_eq_iff (c : SpeedOfLight) (v t x : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) :
    |t| = |boostTime c v t x| ↔ v = 0 ∨ boostTime c v t x = 0 := by
  have habs := abs_time_eq_gamma_mul c v t x hv hx
  rw [habs]
  rw [show γ (v / c) * |boostTime c v t x| = |boostTime c v t x| ↔
      γ (v / c) = 1 ∨ |boostTime c v t x| = 0 by
    constructor
    · intro h
      have : (γ (v / c) - 1) * |boostTime c v t x| = 0 := by nlinarith
      simpa only [sub_eq_zero, abs_eq_zero] using mul_eq_zero.mp this
    · rintro (h | h) <;> simp [h]]
  rw [gamma_eq_one _ (subluminal_ratio c v hv), div_eq_zero_iff, abs_eq_zero]
  simp

/-- For a subluminal boost `|v| < c`, simultaneous unprimed endpoint readings give
the contracted longitudinal rod length.

The equality is `|x₂-x₁|=|x₂'-x₁'|/γ`, where `xᵢ'=γ*(xᵢ-v*t)`
for both endpoints at the same unprimed time `t`, `c > 0` and `γ = 1/√(1-v²/c²)`. -/
theorem length_contraction (c : SpeedOfLight) (v t x₁ x₂ : ℝ) (hv : |v| < c) :
    |x₂ - x₁| =
      |boostPosition c v t x₂ - boostPosition c v t x₁| / γ (v / c) := by
  have hp := gamma_pos (v / c) (subluminal_ratio c v hv)
  have he : boostPosition c v t x₂ - boostPosition c v t x₁ =
      γ (v / c) * (x₂ - x₁) := by unfold boostPosition; ring
  rw [he, abs_mul, abs_of_pos hp]
  field_simp

/-- An unconditional algebraic rewrite of the primed coordinate time formula at `t=0`.
Its interpretation as a physical boost requires `|v| < c`.

The real equality is `boostTime c v 0 x = -γ*v*x/c²`, where `c > 0` and
`γ = LorentzGroup.γ(v/c) = 1/Real.sqrt(1-v²/c²)`. It holds for every real `v,x`, including
the totalized values outside the physical boost domain. -/
lemma simultaneity_time (c : SpeedOfLight) (v x : ℝ) :
    boostTime c v 0 x = -γ (v / c) * v * x / (c : ℝ) ^ 2 := by
  unfold boostTime
  ring

/-- For a subluminal boost `|v| < c`, simultaneous unprimed events cease to be
simultaneous exactly for nonzero boost and nonzero separation along its axis.

Precisely, `boostTime c v 0 x ≠ 0` iff `v ≠ 0` and `x ≠ 0`.
Here `c > 0`, and `t=0` denotes simultaneous unprimed events. -/
lemma simultaneity_iff (c : SpeedOfLight) (v x : ℝ) (hv : |v| < c) :
    boostTime c v 0 x ≠ 0 ↔ v ≠ 0 ∧ x ≠ 0 := by
  rw [simultaneity_time]
  simp [gamma_pos (v / c) (subluminal_ratio c v hv) |>.ne']

/-- For a subluminal boost `|v| < c`, a fixed primed endpoint has unprimed position
`v*t + X/γ` at time `t`.

The endpoint equation is `boostPosition c v t (v*t+X/γ)=X`, where
`c > 0` and `γ = 1/√(1-v²/c²)`. -/
lemma rest_endpoint_position (c : SpeedOfLight) (v t X : ℝ) (hv : |v| < c) :
    boostPosition c v t (v * t + X / γ (v / c)) = X := by
  have hp := (gamma_pos (v / c) (subluminal_ratio c v hv)).ne'
  unfold boostPosition
  field_simp
  ring

/-- For a subluminal boost `|v| < c`, two rod endpoints measured at one unprimed time
have contracted separation when their primed longitudinal positions are the fixed
rest coordinates `X₁,X₂`.

Specifically, `boostPosition c v t x₁=X₁` and `boostPosition c v t x₂=X₂`
imply `|x₂-x₁|=|X₂-X₁|/γ`, where `c > 0` and `γ = 1/√(1-v²/c²)`. -/
lemma rest_rod_length (c : SpeedOfLight) (v t x₁ x₂ X₁ X₂ : ℝ) (hv : |v| < c)
    (hx₁ : boostPosition c v t x₁ = X₁) (hx₂ : boostPosition c v t x₂ = X₂) :
    |x₂ - x₁| = |X₂ - X₁| / γ (v / c) := by
  simpa only [hx₁, hx₂] using length_contraction c v t x₁ x₂ hv

/-! ## D. Composition of velocities -/

/-- Longitudinal velocity in the moving frame. Physical use requires `|v| < c` and
`|u| ≤ c`, which make the denominator positive. Where `1 - u*v/c² = 0`, Lean's totalized
real division makes this formula return `0`.

The value is `velocity c v u = (u-v)/(1-u*v/c²)`, where `c > 0`. -/
def velocity (c : SpeedOfLight) (v u : ℝ) : ℝ :=
  (u - v) / (1 - u * v / (c : ℝ) ^ 2)

/-- For `|v| < c` and `|u| ≤ c`, the product of the speeds satisfies `u*v < c²`,
where `c > 0`. -/
private lemma mul_lt_sq_speed (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| ≤ c) :
    u * v < (c : ℝ) ^ 2 := by
  have hprod : |u * v| < (c : ℝ) ^ 2 := by
    simpa only [abs_mul, sq] using
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hu hv (abs_nonneg v) c.pos
  exact lt_of_le_of_lt (le_abs_self _) hprod

/-- For `|v| < c` and `|u| ≤ c`, the time-slope denominator is strictly positive,
including at both light-speed endpoints.

The inequality is `0 < 1-u*v/c²`, where `c > 0`; both `u=c` and `u=-c`
are included. -/
lemma velocity_denominator_pos (c : SpeedOfLight) (v u : ℝ)
    (hv : |v| < c) (hu : |u| ≤ c) : 0 < 1 - u * v / (c : ℝ) ^ 2 :=
  sub_pos.mpr ((div_lt_one (sq_pos_of_pos c.pos)).2 (mul_lt_sq_speed c v u hv hu))

/-- For `|v| < c` and `|u| ≤ c`, the speed identity gives the factorization behind
preservation of the light cone.

Writing `u'=(u-v)/(1-u*v/c²)`, the identity is
`1-u'²/c² = (1-u²/c²)*(1-v²/c²)/(1-u*v/c²)²`, where `c > 0`. -/
lemma velocity_identity (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| ≤ c) :
    1 - velocity c v u ^ 2 / (c : ℝ) ^ 2 =
      (1 - u ^ 2 / (c : ℝ) ^ 2) * (1 - v ^ 2 / (c : ℝ) ^ 2) /
        (1 - u * v / (c : ℝ) ^ 2) ^ 2 := by
  unfold velocity
  have hnum : (c : ℝ) ^ 2 - u * v ≠ 0 := (sub_pos.mpr (mul_lt_sq_speed c v u hv hu)).ne'
  field_simp [hnum]
  ring

/-- For `|v| < c` and `|u| ≤ c`, a uniform affine worldline remains uniform with the
stated velocity and intercept.

For `x=x₀+u*t`, the resulting line is
`x'=u'*t'+γ*x₀*(1-v²/c²)/(1-u*v/c²)`, where `u'=(u-v)/(1-u*v/c²)`,
`t'=γ*(t-v*x/c²)`, `x'=γ*(x-v*t)`, `c > 0` and `γ = 1/√(1-v²/c²)`. -/
theorem velocity_worldline (c : SpeedOfLight) (v u x₀ t : ℝ)
    (hv : |v| < c) (hu : |u| ≤ c) :
    boostPosition c v t (x₀ + u * t) =
      velocity c v u * boostTime c v t (x₀ + u * t) +
        γ (v / c) * x₀ * (1 - v ^ 2 / (c : ℝ) ^ 2) /
          (1 - u * v / (c : ℝ) ^ 2) := by
  unfold boostPosition boostTime velocity
  have hnum : (c : ℝ) ^ 2 - u * v ≠ 0 := (sub_pos.mpr (mul_lt_sq_speed c v u hv hu)).ne'
  have hnum' : (c : ℝ) ^ 2 - v * u ≠ 0 := by simpa only [mul_comm] using hnum
  field_simp [hnum, hnum']
  ring

/-- For `|v| < c` and `|u| ≤ c`, the transformed longitudinal velocity has absolute
value at most the speed of light.

Explicitly, `|(u-v)/(1-u*v/c²)| ≤ c`, with `c > 0`; the two light-speed
endpoints are allowed. -/
theorem velocity_bound (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| ≤ c) :
    |velocity c v u| ≤ c := by
  have hc := sq_pos_of_pos c.pos
  have hus : u ^ 2 ≤ (c : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) c.val_nonneg).2 hu
  have ha : 0 ≤ 1 - u ^ 2 / (c : ℝ) ^ 2 :=
    sub_nonneg.mpr ((div_le_one hc).2 hus)
  have hb : 0 ≤ 1 - v ^ 2 / (c : ℝ) ^ 2 := by
    simpa only [sq] using (velocity_denominator_pos c v v hv hv.le).le
  have h : 0 ≤ 1 - velocity c v u ^ 2 / (c : ℝ) ^ 2 := by
    rw [velocity_identity c v u hv hu]
    exact div_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  exact abs_le_of_sq_le_sq ((div_le_one hc).1 (by linarith)) c.val_nonneg

/-- For `|v| < c` and `|u| ≤ c`, the transformed velocity is lightlike exactly when
the input is lightlike.

Explicitly, `|(u-v)/(1-u*v/c²)|=c` iff `|u|=c`, with `c > 0`.
This includes both signed endpoints. -/
lemma velocity_eq_light_iff (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| ≤ c) :
    |velocity c v u| = c ↔ |u| = c := by
  have hc := sq_pos_of_pos c.pos
  have hb : 1 - v ^ 2 / (c : ℝ) ^ 2 ≠ 0 := by
    simpa only [sq] using (velocity_denominator_pos c v v hv hv.le).ne'
  have hd := (velocity_denominator_pos c v u hv hu).ne'
  have hsq : velocity c v u ^ 2 = (c : ℝ) ^ 2 ↔ u ^ 2 = (c : ℝ) ^ 2 := by
    have hzero : 1 - velocity c v u ^ 2 / (c : ℝ) ^ 2 = 0 ↔
        1 - u ^ 2 / (c : ℝ) ^ 2 = 0 := by
      rw [velocity_identity c v u hv hu]
      simp only [div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)]
      simp [hb, hd]
    simpa only [sub_eq_zero, eq_comm (a := (1 : ℝ)), div_eq_one_iff_eq hc.ne'] using hzero
  simpa only [sq_eq_sq_iff_abs_eq_abs, abs_of_pos c.pos] using hsq

/-- For `|v| < c` and `|u| < c`, the transformed velocity remains strictly subluminal.

Explicitly, `|(u-v)/(1-u*v/c²)| < c`, with `c > 0`. -/
lemma velocity_lt_light (c : SpeedOfLight) (v u : ℝ) (hv : |v| < c) (hu : |u| < c) :
    |velocity c v u| < c := by
  refine lt_of_le_of_ne (velocity_bound c v u hv hu.le) ?_
  intro h
  exact hu.ne ((velocity_eq_light_iff c v u hv hu.le).1 h)

/-- The forward light ray keeps its signed speed under every subluminal boost `|v| < c`.

At the forward light-speed endpoint `u=c`, the conclusion is
`velocity c v c = (c-v)/(1-v/c) = c`, with `c > 0`. -/
lemma velocity_light_pos (c : SpeedOfLight) (v : ℝ) (hv : |v| < c) :
    velocity c v (c : ℝ) = c := by
  have hd := (velocity_denominator_pos c v c hv (by simp [abs_of_pos c.pos])).ne'
  unfold velocity
  apply (div_eq_iff hd).2
  field_simp

/-- The backward light ray keeps its signed speed under every subluminal boost `|v| < c`.

At the backward light-speed endpoint `u=-c`, the conclusion is
`velocity c v (-c) = (-c-v)/(1+v/c) = -c`, with `c > 0`. -/
lemma velocity_light_neg (c : SpeedOfLight) (v : ℝ) (hv : |v| < c) :
    velocity c v (-(c : ℝ)) = -(c : ℝ) := by
  have hd := (velocity_denominator_pos c v (-c) hv (by simp [abs_of_pos c.pos])).ne'
  unfold velocity
  apply (div_eq_iff hd).2
  field_simp
  ring

/-- For subluminal boosts `|v| < c`, `|w| < c` and input speed `|u| ≤ c`, successive
changes of frame compose by Einstein's collinear velocity law. The composite frame
moves at `(v+w)/(1+vw/c²)` relative to the original frame.

With `F_s(q)=(q-s)/(1-q*s/c²)` and `V=(v+w)/(1+v*w/c²)`, the equality is
`F_w(F_v(u))=F_V(u)`. Here `c > 0`, and `F_s(q)` denotes `velocity c s q`. -/
theorem velocity_composition (c : SpeedOfLight) (v w u : ℝ)
    (hv : |v| < c) (hw : |w| < c) (hu : |u| ≤ c) :
    velocity c w (velocity c v u) =
      velocity c ((v + w) / (1 + v * w / (c : ℝ) ^ 2)) u := by
  have he : velocity c (-w) v = (v + w) / (1 + v * w / (c : ℝ) ^ 2) := by
    simp only [velocity, mul_neg, neg_div, sub_neg_eq_add]
  rw [← he]
  have hnw : |-w| < (c : ℝ) := by simpa only [abs_neg] using hw
  have hcomp := velocity_lt_light c (-w) v hnw hv
  have hbound := velocity_bound c v u hv hu
  have hd₂ := (velocity_denominator_pos c w (velocity c v u) hw hbound).ne'
  have hd₄ := (velocity_denominator_pos c (velocity c (-w) v) u hcomp hu).ne'
  unfold velocity at hd₂ hd₄ ⊢
  apply (div_eq_iff hd₂).2
  rw [div_mul_eq_mul_div, eq_div_iff hd₄]
  have hnum₁ : (c : ℝ) ^ 2 - u * v ≠ 0 := (sub_pos.mpr (mul_lt_sq_speed c v u hv hu)).ne'
  have hnum₃ : (c : ℝ) ^ 2 + v * w ≠ 0 := by
    simpa only [mul_neg, sub_neg_eq_add] using
      (sub_pos.mpr (mul_lt_sq_speed c (-w) v hnw hv.le)).ne'
  field_simp [hnum₁, hnum₃]
  ring

/-- The velocity law is subtraction of rapidities.

For positive `c` and arbitrary real `a,b`, set `u=c*tanh(a)`, `v=c*tanh(b)`.
Then `(u-v)/(1-u*v/c²)=c*tanh(a-b)`. The parametrized speeds are automatically subluminal;
no additional bounds on `a,b` are assumed. -/
theorem velocity_rapidity (c : SpeedOfLight) (a b : ℝ) :
    velocity c ((c : ℝ) * Real.tanh b) ((c : ℝ) * Real.tanh a) =
      (c : ℝ) * Real.tanh (a - b) := by
  have ha : |(c : ℝ) * Real.tanh a| < c := by
    rw [abs_mul, abs_of_pos c.pos]
    simpa using mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one a) c.pos
  have hb : |(c : ℝ) * Real.tanh b| < c := by
    rw [abs_mul, abs_of_pos c.pos]
    simpa using mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one b) c.pos
  have hd := (velocity_denominator_pos c _ _ hb ha.le).ne'
  unfold velocity
  apply (div_eq_iff hd).2
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_sub, Real.cosh_sub]
  have hab : Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b ≠ 0 := by
    rw [← Real.cosh_sub]
    exact (Real.cosh_pos (a - b)).ne'
  field_simp [hab, (Real.cosh_pos a).ne', (Real.cosh_pos b).ne']

/-- For a subluminal boost `|v| < c`, the `w_ξ = 0` specialization of Einstein's
transverse motion law has `x'=0` and `η=w*t'`, giving longitudinal speed `v` and
transverse speed `w/γ`. Here `y` is the unprimed transverse coordinate and equals the
primed `η` by `boost_coordinates_three`. This statement treats the zero primed
longitudinal velocity case of §5; the general `w_ξ ≠ 0` law is outside its scope.

The coordinate conclusions are `x=v*t` and `y=(w/γ)*t`, with
`t'=γ*(t-v*x/c²)`, `c > 0` and `γ = 1/√(1-v²/c²)`. The hypotheses are
`boostPosition c v t x=0` and `y=w*t'`; no bound on `w` is assumed. -/
theorem transverse_worldline (c : SpeedOfLight) (v w t x y : ℝ) (hv : |v| < c)
    (hx : boostPosition c v t x = 0) (hy : y = w * boostTime c v t x) :
    x = v * t ∧ y = (w / γ (v / c)) * t := by
  have hp := (gamma_pos (v / c) (subluminal_ratio c v hv)).ne'
  constructor
  · unfold boostPosition at hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hp)
  · calc y = w * boostTime c v t x := hy
      _ = (w / γ (v / c)) * (γ (v / c) * boostTime c v t x) := by field_simp
      _ = (w / γ (v / c)) * t := by rw [← time_dilation c v t x hv hx]

private lemma boostTime_rapidity (c : SpeedOfLight) (a t x : ℝ) :
    boostTime c ((c : ℝ) * Real.tanh a) t x =
      Real.cosh a * t - Real.sinh a * x / c := by
  unfold boostTime
  have hβ : (c : ℝ) * Real.tanh a / c = Real.tanh a := by field_simp
  rw [hβ, γ_tanh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne']

private lemma boostPosition_rapidity (c : SpeedOfLight) (a t x : ℝ) :
    boostPosition c ((c : ℝ) * Real.tanh a) t x =
      Real.cosh a * x - (c : ℝ) * Real.sinh a * t := by
  unfold boostPosition
  have hβ : (c : ℝ) * Real.tanh a / c = Real.tanh a := by field_simp
  rw [hβ, γ_tanh, Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos a).ne']

private lemma boostTime_add_rapidity (c : SpeedOfLight) (a b t x : ℝ) :
    boostTime c ((c : ℝ) * Real.tanh b)
      (boostTime c ((c : ℝ) * Real.tanh a) t x)
      (boostPosition c ((c : ℝ) * Real.tanh a) t x) =
        boostTime c ((c : ℝ) * Real.tanh (a + b)) t x := by
  simp only [boostTime_rapidity, boostPosition_rapidity, Real.cosh_add, Real.sinh_add]
  field_simp
  ring

private lemma boostPosition_add_rapidity (c : SpeedOfLight) (a b t x : ℝ) :
    boostPosition c ((c : ℝ) * Real.tanh b)
      (boostTime c ((c : ℝ) * Real.tanh a) t x)
      (boostPosition c ((c : ℝ) * Real.tanh a) t x) =
        boostPosition c ((c : ℝ) * Real.tanh (a + b)) t x := by
  simp only [boostTime_rapidity, boostPosition_rapidity, Real.cosh_add, Real.sinh_add]
  field_simp
  ring

private lemma speed_of_rapidity (c : SpeedOfLight) (v : ℝ) (hv : |v| < c) :
    (c : ℝ) * Real.tanh (Real.artanh (v / c)) = v := by
  rw [Real.tanh_artanh (abs_lt.mp (subluminal_ratio c v hv))]
  field_simp

private lemma composite_rapidity (c : SpeedOfLight) (v w : ℝ)
    (hv : |v| < c) (hw : |w| < c) :
    (c : ℝ) * Real.tanh (Real.artanh (v / c) + Real.artanh (w / c)) =
      (v + w) / (1 + v * w / (c : ℝ) ^ 2) := by
  have h := velocity_rapidity c (Real.artanh (v / c)) (-Real.artanh (w / c))
  simp only [Real.tanh_neg, mul_neg, sub_neg_eq_add] at h
  rw [speed_of_rapidity c v hv, speed_of_rapidity c w hw] at h
  simpa only [velocity, mul_neg, neg_div, sub_neg_eq_add] using h.symm

/-- For subluminal boosts `|v| < c` and `|w| < c`, the time components of two
successive collinear boosts equal the time component of the boost with Einstein's
composed speed `(v+w)/(1+vw/c²)`.

Precisely, `T_w(T_v(t,x),X_v(t,x))=T_V(t,x)`, where
`T_s(t,x)=γ_s*(t-s*x/c²)`, `X_s(t,x)=γ_s*(x-s*t)`, `γ_s=1/√(1-s²/c²)`,
`V=(v+w)/(1+v*w/c²)` and `c > 0`. -/
theorem boostTime_composition (c : SpeedOfLight) (v w t x : ℝ)
    (hv : |v| < c) (hw : |w| < c) :
    boostTime c w (boostTime c v t x) (boostPosition c v t x) =
      boostTime c ((v + w) / (1 + v * w / (c : ℝ) ^ 2)) t x := by
  have h := boostTime_add_rapidity c (Real.artanh (v / c)) (Real.artanh (w / c)) t x
  simpa only [speed_of_rapidity c v hv, speed_of_rapidity c w hw,
    composite_rapidity c v w hv hw] using h

/-- For subluminal boosts `|v| < c` and `|w| < c`, the position components of two
successive collinear boosts equal the position component of the boost with Einstein's
composed speed `(v+w)/(1+vw/c²)`.

Precisely, `X_w(T_v(t,x),X_v(t,x))=X_V(t,x)`, where
`T_s(t,x)=γ_s*(t-s*x/c²)`, `X_s(t,x)=γ_s*(x-s*t)`, `γ_s=1/√(1-s²/c²)`,
`V=(v+w)/(1+v*w/c²)` and `c > 0`. -/
theorem boostPosition_composition (c : SpeedOfLight) (v w t x : ℝ)
    (hv : |v| < c) (hw : |w| < c) :
    boostPosition c w (boostTime c v t x) (boostPosition c v t x) =
      boostPosition c ((v + w) / (1 + v * w / (c : ℝ) ^ 2)) t x := by
  have h := boostPosition_add_rapidity c (Real.artanh (v / c)) (Real.artanh (w / c)) t x
  simpa only [speed_of_rapidity c v hv, speed_of_rapidity c w hw,
    composite_rapidity c v w hv hw] using h

/-! ## E. Kinematics of two events under a boost -/

/-- **Time dilation, length contraction and the relativity of simultaneity.**
Fix `c > 0` and `|v| < c`, with `γ = 1 / √(1 - v² / c²)`. The standard Lorentz boost
from `S` to the frame `S'` moving at velocity `v` along the x-axis is
`x' = γ (x - v t)` and `t' = γ (t - v x / c²)`; transverse coordinates are unchanged.
For arbitrary two events, let `Δx`, `Δt`, `Δx'` and `Δt'` be their coordinate differences.

1. If `Δx' = 0`, then `Δt = γ Δt'` and `|Δt'| ≤ |Δt|`, with equality if and only if
   `v = 0` or `Δt' = 0`. No coincidence of transverse coordinates is required.
2. If `Δt = 0`, then `|Δx| = |Δx'| / γ`. For a rod at rest along the x-axis in `S'`,
   apply this to its endpoint measurements at one common time in `S`: its fixed primed
   endpoint coordinates give rest length `L₀ = |Δx'|` and measured length `L = |Δx|`.
3. If `Δt = 0`, then `Δt' = -γ v Δx / c²`, which is nonzero if and only if
   `v ≠ 0` and `Δx ≠ 0`.
4. The longitudinal interval is invariant:
   `c² Δt'² - Δx'² = c² Δt² - Δx²`.

Derived here from `time_dilation`, `time_dilation_le`, `time_dilation_eq_iff`,
`simultaneity_time`, `simultaneity_iff` and `invariant_interval`, by linearity of the boost
in the event coordinates.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), Sections 15-4–15-7 and 16-2,
https://www.feynmanlectures.caltech.edu/I_15.html and
https://www.feynmanlectures.caltech.edu/I_16.html;
A. Einstein, *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 322 (1905), 891–921,
https://doi.org/10.1002/andp.19053221004. -/
theorem lorentzBoost_kinematics (c v : ℝ) (hc : 0 < c) (hv : |v| < c) :
    let γ : ℝ := 1 / Real.sqrt (1 - v ^ 2 / c ^ 2)
    ∀ x₁ t₁ y₁ z₁ x₂ t₂ y₂ z₂ : ℝ,
      let e₁' : ℝ × ℝ × ℝ × ℝ :=
        (γ * (x₁ - v * t₁), γ * (t₁ - v * x₁ / c ^ 2), y₁, z₁)
      let e₂' : ℝ × ℝ × ℝ × ℝ :=
        (γ * (x₂ - v * t₂), γ * (t₂ - v * x₂ / c ^ 2), y₂, z₂)
      let Δx : ℝ := x₂ - x₁
      let Δt : ℝ := t₂ - t₁
      let Δx' : ℝ := e₂'.1 - e₁'.1
      let Δt' : ℝ := e₂'.2.1 - e₁'.2.1
      (e₁'.2.2 = (y₁, z₁) ∧ e₂'.2.2 = (y₂, z₂)) ∧
      (Δx' = 0 → Δt = γ * Δt' ∧ |Δt'| ≤ |Δt| ∧
        (|Δt| = |Δt'| ↔ v = 0 ∨ Δt' = 0)) ∧
      (Δt = 0 → |Δx| = |Δx'| / γ) ∧
      (Δt = 0 → Δt' = -γ * v * Δx / c ^ 2 ∧
        (Δt' ≠ 0 ↔ v ≠ 0 ∧ Δx ≠ 0)) ∧
      (c ^ 2 * Δt' ^ 2 - Δx' ^ 2 = c ^ 2 * Δt ^ 2 - Δx ^ 2) := by
  intro g x₁ t₁ y₁ z₁ x₂ t₂ y₂ z₂ e₁' e₂' Δx Δt Δx' Δt'
  let C : SpeedOfLight := ⟨c, hc⟩
  have hC : (C : ℝ) = c := rfl
  have hvC : |v| < (C : ℝ) := hv
  have hg : g = γ (v / (C : ℝ)) := by
    show 1 / Real.sqrt (1 - v ^ 2 / c ^ 2) = 1 / Real.sqrt (1 - (v / c) ^ 2)
    rw [div_pow]
  have hx' : Δx' = boostPosition C v Δt Δx := by
    show g * (x₂ - v * t₂) - g * (x₁ - v * t₁) =
      γ (v / (C : ℝ)) * ((x₂ - x₁) - v * (t₂ - t₁))
    rw [hg]
    ring
  have ht' : Δt' = boostTime C v Δt Δx := by
    show g * (t₂ - v * x₂ / c ^ 2) - g * (t₁ - v * x₁ / c ^ 2) =
      γ (v / (C : ℝ)) * ((t₂ - t₁) - v * (x₂ - x₁) / (C : ℝ) ^ 2)
    rw [hg, hC]
    ring
  have hgpos : 0 < g := by
    rw [hg]
    exact gamma_pos _ (subluminal_ratio C v hvC)
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hx'] at h
    rw [ht', hg]
    exact ⟨time_dilation C v Δt Δx hvC h, time_dilation_le C v Δt Δx hvC h,
      time_dilation_eq_iff C v Δt Δx hvC h⟩
  · intro h
    rw [hx', h]
    unfold boostPosition
    rw [← hg, mul_zero, sub_zero, abs_mul, abs_of_pos hgpos, eq_div_iff hgpos.ne']
    ring
  · intro h
    rw [ht', h]
    have h1 := simultaneity_time C v Δx
    rw [← hg, hC] at h1
    exact ⟨h1, simultaneity_iff C v Δx hvC⟩
  · rw [ht', hx']
    have h4 := invariant_interval C v Δt Δx hvC
    rwa [hC] at h4

/-! ## F. The velocity laws in one statement -/

/-- **Relativistic composition of longitudinal and transverse velocities.**

For `c > 0` and a standard Lorentz boost with signed velocity `v`, `|v| < c`, the
frame `S'` moves along the unprimed x-axis. We use `boostTime` and `boostPosition` from
the kinematics of `lorentzBoost_kinematics`; Physlib's time coordinate is `c * t`.

An affine worldline `x = x₀ + u * t`, with `|u| ≤ c`, remains affine in primed
coordinates with velocity `u' = (u - v) / (1 - u * v / c²)` and intercept
`γ * x₀ * (1 - v² / c²) / (1 - u * v / c²)`, where `γ = LorentzGroup.γ (v / c)`.
The denominator is positive, the light-cone factorization holds, `|u'| ≤ c`, and
`|u'| = c` exactly when `|u| = c`, including both signed light-speed endpoints.
For `|u| < c`, `u = c * tanh a` and `v = c * tanh b` give `u' = c * tanh (a - b)`.

Transverse coordinates are unchanged by the boost. A worldline with `x' = 0`,
`y' = w * t'` and `z' = 0` has unprimed coordinates `(v * t, (w / γ) * t, 0)`;
its velocity is therefore `(v, w / γ, 0)`. No bound on the real speed `w` is assumed.
Uniform velocity is expressed by these coordinate worldlines, without derivatives.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), §16-3,
https://www.feynmanlectures.caltech.edu/I_16.html.

Source: A. Einstein, *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 322 (1905),
891–921, §5, https://doi.org/10.1002/andp.19053221004, English translation:
https://www.fourmilab.ch/etexts/einstein/specrel/www/.

Source: D. Tong, *Dynamics and Relativity*, §§7.2.5 (Eq. (7.9)) and 7.3.2,
https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf. -/
theorem relativistic_composition_of_velocities (c v : ℝ)
    (hc : 0 < c) (hv : |v| < c) :
    let C : SpeedOfLight := ⟨c, hc⟩
    let γ : ℝ := LorentzGroup.γ (v / c)
    (∀ u : ℝ, |u| ≤ c →
      let u' : ℝ := velocity C v u
      (0 < 1 - u * v / c ^ 2) ∧
      (u' = (u - v) / (1 - u * v / c ^ 2)) ∧
      (∀ x₀ t : ℝ,
        boostPosition C v t (x₀ + u * t) =
          u' * boostTime C v t (x₀ + u * t) +
            γ * x₀ * (1 - v ^ 2 / c ^ 2) / (1 - u * v / c ^ 2)) ∧
      (1 - u' ^ 2 / c ^ 2 =
        (1 - u ^ 2 / c ^ 2) * (1 - v ^ 2 / c ^ 2) / (1 - u * v / c ^ 2) ^ 2) ∧
      (|u'| ≤ c) ∧
      (|u'| = c ↔ |u| = c) ∧
      (∀ a b : ℝ, |u| < c → u = c * Real.tanh a → v = c * Real.tanh b →
        u' = c * Real.tanh (a - b))) ∧
    (∀ w t x y z : ℝ,
      boostPosition C v t x = 0 → y = w * boostTime C v t x → z = 0 →
        (x, y, z) = (v * t, (w / γ) * t, 0)) := by
  let C : SpeedOfLight := ⟨c, hc⟩
  constructor
  · intro u hu
    refine ⟨velocity_denominator_pos C v u hv hu, rfl,
      (fun x₀ t => velocity_worldline C v u x₀ t hv hu),
      velocity_identity C v u hv hu, velocity_bound C v u hv hu,
      velocity_eq_light_iff C v u hv hu, ?_⟩
    intro a b _ hua hvb
    rw [hua, hvb]
    exact velocity_rapidity C a b
  · intro w t x y z hx hy hz
    obtain ⟨hxt, hyt⟩ := transverse_worldline C v w t x y hv hx hy
    rw [hxt, hyt, hz]

end EinsteinKinematics
