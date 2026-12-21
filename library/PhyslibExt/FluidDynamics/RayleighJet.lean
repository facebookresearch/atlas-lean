/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rayleigh's planar jet

The displacement equations of a triangular jet separate into two symmetry classes.

## i. Overview

The three unknowns are displacements at the upper edge, centre and lower edge.
We start at Rayleigh's equation (33), not at the differential equations for the fluid.
For long waves we bound the exponential by a rational function instead of truncating a series.

## ii. Key results

- `FluidDynamics.RayleighJet.modes` gives the varicose frequency, the sinuous dispersion
  relation and the behaviour at both ends of the wavelength range.

## iii. Table of contents

- A. Sign of the discriminant
- B. Frequencies and wavelengths

## iv. References

- [Lord Rayleigh, *On the stability, or instability, of certain fluid motions*
  (Scientific Papers I, art. 66, pp. 477–482, (31)–(38))][rayleigh1899stability].
-/

open Filter Topology Real

namespace FluidDynamics.RayleighJet

/-! ## A. Sign of the discriminant -/

private lemma discriminant (q : ℝ) :
    discrim 1 (2 * q - 3 + exp (-q) ^ 2) (exp (-q) ^ 2 * (1 + 2 * q)) =
      (5 + 2 * q - exp (-q) ^ 2) ^ 2 - 16 * (1 + 2 * q) := by
  unfold discrim
  ring

private lemma long_wave {q : ℝ} (hq : 0 < q) (h : q < 1) :
    discrim 1 (2 * q - 3 + exp (-q) ^ 2) (exp (-q) ^ 2 * (1 + 2 * q)) < 0 := by
  have he : (2 - q) / (2 + q) < exp (-q) := by
    rw [exp_neg, ← one_div, div_lt_div_iff₀ (by positivity) (exp_pos _), one_mul, mul_comm]
    exact (lt_div_iff₀ (by linarith)).mp (exp_lt_two_add_div_two_sub hq (by linarith))
  have hs := pow_lt_pow_left₀ he (div_nonneg (by linarith) (by positivity)) (by decide : 2 ≠ 0)
  have hu : exp (-q) ^ 2 ≤ 1 := pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
  rw [discriminant]
  have hbound : (5 + 2 * q - exp (-q) ^ 2) ^ 2 <
      (5 + 2 * q - ((2 - q) / (2 + q)) ^ 2) ^ 2 := by
    apply pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  -- Clearing the positive denominator leaves a cubic factor times a negative polynomial.
  have hn : q ^ 3 + 4 * q ^ 2 - 16 < 0 := by
    linarith [pow_le_one₀ hq.le h.le (n := 2), pow_le_one₀ hq.le h.le (n := 3)]
  have hrat : (5 + 2 * q - ((2 - q) / (2 + q)) ^ 2) ^ 2 < 16 * (1 + 2 * q) := by
    field_simp
    linear_combination 4 * q ^ 3 * hn
  linarith only [hbound.trans hrat]

private lemma short_wave {q : ℝ} (h : 4 < q) :
    0 < discrim 1 (2 * q - 3 + exp (-q) ^ 2) (exp (-q) ^ 2 * (1 + 2 * q)) := by
  have hu : exp (-q) ^ 2 ≤ 1 := pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
  rw [discriminant]
  have hbound : (4 + 2 * q) ^ 2 ≤ (5 + 2 * q - exp (-q) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  nlinarith

/-! ## B. Frequencies and wavelengths -/

private lemma frequencies {a A B : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : (discrim 1 A B : ℝ) = s * s) (n : ℂ) :
    (1 + a * n) ^ 2 + A * (1 + a * n) + B = 0 ↔
      n = ((-A + s) / 2 - 1) / a ∨ n = ((-A - s) / 2 - 1) / a := by
  have hc : discrim (1 : ℂ) A B = s * s := by
    rw [← hs]
    simp [discrim]
  have h := quadratic_eq_zero_iff one_ne_zero hc (1 + a * n)
  have he (z : ℂ) : 1 + a * n = z ↔ n = (z - 1) / a := by
    rw [eq_div_iff (by exact_mod_cast ha.ne'), eq_sub_iff_add_eq, mul_comm, add_comm]
  simpa only [one_mul, mul_one, ← sq, he] using h

/-- Varicose and sinuous frequencies of Rayleigh's broken-line planar jet, with centre speed
`V > 0`, half-width `b > 0` and time factor `exp(i n t)`. We adopt the planar-jet page's
mode definition: a nonzero triple of displacements `x, y, z` at `b, 0, -b` satisfying
Rayleigh's system (33). The reduction from the interface conditions to this system,
including the case `n + kU(a) = 0`, is not formalised here.
We write `m = 1 + (2b/V)n`, `q = kb` and `γ = exp(-q)`.
The restriction `_hk : 0 < k` is physical; neither algebraic equivalence needs it.

For each positive wavenumber `k`, varicose displacements (`y = 0` and `z = -x`) admit precisely the
real frequency `-V (1 - exp(-2kb))/(2b)`. Equal edge displacements admit precisely the
roots of `m² + (2q - 3 + γ²)m + γ²(1 + 2q) = 0`. For wavelength ratio `r = λ/(2b)` we
substitute `k = 2π/(2br)`. Eventually as `r → ∞` some sinuous frequency has negative
imaginary part (growth); eventually as `r → 0⁺` there are exactly two distinct real ones.
The converse constructions and strict separation of the short-wave roots are derived here.

Source: [Lord Rayleigh, *On the stability, or instability, of certain fluid motions*
(Scientific Papers I, art. 66, pp. 480–482, (31)–(38))][rayleigh1899stability]. -/
public theorem modes {V b : ℝ} (hV : 0 < V) (hb : 0 < b) :
    let q := fun k : ℝ ↦ k * b
    let γ := fun k : ℝ ↦ exp (-q k)
    let m := fun n : ℂ ↦ 1 + (2 * b / V : ℝ) * n
    let mode := fun (k : ℝ) (n x y z : ℂ) ↦
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      m n * x - 2 * γ k * y + (γ k : ℂ) ^ 2 * z = 0 ∧
      γ k * x + (m n + 2 * q k - 3) * y + γ k * z = 0 ∧
      (γ k : ℂ) ^ 2 * x - 2 * γ k * y + m n * z = 0
    let varicose := fun k n ↦ ∃ x : ℂ, mode k n x 0 (-x)
    let sinuous := fun k n ↦ ∃ x y : ℂ, mode k n x y x
    let waveNumber := fun r : ℝ ↦ 2 * π / (2 * b * r)
    (∀ (k : ℝ) (_hk : 0 < k) (n : ℂ),
      (varicose k n ↔ n = ((-V / (2 * b) * (1 - exp (-2 * k * b)) : ℝ) : ℂ)) ∧
      (sinuous k n ↔ m n ^ 2 + (2 * q k - 3 + γ k ^ 2 : ℝ) * m n +
        (γ k ^ 2 * (1 + 2 * q k) : ℝ) = 0)) ∧
    (∀ᶠ r in atTop, ∃ n : ℂ, sinuous (waveNumber r) n ∧ n.im < 0) ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ u v : ℝ, u ≠ v ∧
      ∀ n : ℂ, sinuous (waveNumber r) n ↔ n = u ∨ n = v) := by
  intro q γ m mode varicose sinuous waveNumber
  have ha : 0 < 2 * b / V := by positivity
  have hv (k : ℝ) (n : ℂ) : varicose k n ↔ m n = (γ k : ℂ) ^ 2 := by
    constructor
    · rintro ⟨x, hx, h, _⟩
      have hne : x ≠ 0 := by simpa using hx
      apply mul_right_cancel₀ hne
      linear_combination h
    · intro h
      refine ⟨1, .inl one_ne_zero, ?_, ?_, ?_⟩ <;> rw [h] <;> ring
  have hs (k : ℝ) (n : ℂ) : sinuous k n ↔ m n ^ 2 + (2 * q k - 3 + γ k ^ 2 : ℝ) * m n +
      (γ k ^ 2 * (1 + 2 * q k) : ℝ) = 0 := by
    have hg : (γ k : ℂ) ≠ 0 := by exact_mod_cast (exp_pos _).ne'
    push_cast
    constructor
    · rintro ⟨x, y, hxy, h₁, h₂, _⟩
      have hx : x ≠ 0 := by
        rintro rfl
        simp [hg] at h₁
        simp [h₁] at hxy
      apply (mul_eq_zero.mp (show _ * x = 0 from ?_)).resolve_right hx
      linear_combination (m n + 2 * q k - 3) * h₁ + 2 * γ k * h₂
    · intro h
      exact ⟨2 * (γ k : ℂ), m n + (γ k : ℂ) ^ 2, .inl (mul_ne_zero two_ne_zero hg),
        by ring, by linear_combination h, by ring⟩
  have hq (r : ℝ) : q (waveNumber r) = π / r := by
    dsimp [q, waveNumber]
    rw [div_mul_eq_mul_div]
    have he : 2 * π * b = π * (2 * b) := by ring
    rw [he, mul_comm π, mul_div_mul_left _ _ (by positivity)]
  refine ⟨fun k _hk n ↦ ⟨?_, hs k n⟩, ?_, ?_⟩
  · apply (hv k n).trans
    have he : exp (-2 * k * b) = γ k ^ 2 := by
      rw [show -2 * k * b = -q k + -q k by dsimp [q]; ring, exp_add, sq]
    rw [he]
    dsimp [m]
    push_cast
    have hv : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
    have hB : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    constructor <;> intro h <;> linear_combination h
  · filter_upwards [eventually_gt_atTop π] with r hr
    have hr' := pi_pos.trans hr
    let k := waveNumber r
    let A := 2 * q k - 3 + γ k ^ 2
    let B := γ k ^ 2 * (1 + 2 * q k)
    have hd : discrim 1 A B < 0 := by
      apply long_wave (q := q k)
      · rw [hq]; positivity
      · rw [hq, div_lt_one hr']; exact hr
    let t := √(-discrim 1 A B)
    have ht : 0 < t := sqrt_pos_of_pos (neg_pos.mpr hd)
    have hsq : (discrim 1 A B : ℝ) = (t * Complex.I) * (t * Complex.I) := by
      rw [← sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (neg_nonneg.mpr hd.le)]
      simp
    refine ⟨((-A - t * Complex.I) / 2 - 1) / (2 * b / V : ℝ),
      (hs _ _).mpr ((frequencies ha hsq _).mpr (.inr rfl)), ?_⟩
    rw [Complex.div_ofReal_im]
    apply div_neg_of_neg_of_pos _ ha
    simp
    linarith
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (show (0 : ℝ) < π / 4 by positivity)), self_mem_nhdsWithin]
      with r hr hr'
    let k := waveNumber r
    let A := 2 * q k - 3 + γ k ^ 2
    let B := γ k ^ 2 * (1 + 2 * q k)
    have hd : 0 < discrim 1 A B := by
      apply short_wave (q := q k)
      rw [hq, lt_div_iff₀ (show 0 < r from hr')]
      linarith
    let t := √(discrim 1 A B)
    have ht : 0 < t := sqrt_pos_of_pos hd
    have hsq : (discrim 1 A B : ℝ) = (t : ℂ) * t := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
    refine ⟨((-A + t) / 2 - 1) / (2 * b / V), ((-A - t) / 2 - 1) / (2 * b / V),
      fun h ↦ ?_, fun n ↦ (hs _ _).trans ?_⟩
    · rw [div_left_inj₀ ha.ne'] at h
      linarith
    · simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_mul,
        Complex.ofReal_pow, A, B, m, k] using frequencies ha hsq n

end FluidDynamics.RayleighJet
