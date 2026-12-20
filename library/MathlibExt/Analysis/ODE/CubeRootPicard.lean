/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Picard's criterion for a real cube-root vector field

The positive-state rectangle stays away from the singular slope at zero. Positive cubes tending
to zero show directly why no local Lipschitz constant works there, although a solution exists.
-/

public section

open Set Metric
open scoped NNReal

namespace Real

/-- **The real cube-root vector field.**
At time $t$ and state $y$, the field is $t$ times the real cube root of $y$, with the negative
root used when $y<0$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.3,
Exercise 6.3.8, p. 253, specifies this differential equation. -/
@[expose] noncomputable def cubeRootPicardField (t y : ℝ) : ℝ :=
  t * (if 0 ≤ y then y ^ (3 : ℝ)⁻¹ else -((-y) ^ (3 : ℝ)⁻¹))

private theorem cube_est {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    (y ^ (3 : ℝ)⁻¹) ^ (3 : ℕ) = y ∧ y ^ (3 : ℝ)⁻¹ ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  have hy0 : 0 ≤ y := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hy.1
  have hp : (y ^ (3 : ℝ)⁻¹) ^ (3 : ℕ) = y := rpow_inv_natCast_pow (n := 3) hy0 (by decide)
  have hmono : StrictMono (fun t : ℝ => t ^ (3 : ℕ)) := Odd.strictMono_pow (by decide)
  refine ⟨hp, hmono.le_iff_le.mp ?_, hmono.le_iff_le.mp ?_⟩
  · change (1 / 2 : ℝ) ^ (3 : ℕ) ≤ (y ^ (3 : ℝ)⁻¹) ^ (3 : ℕ)
    rw [hp]; linarith [hy.1]
  · change (y ^ (3 : ℝ)⁻¹) ^ (3 : ℕ) ≤ (3 / 2 : ℝ) ^ (3 : ℕ)
    rw [hp]; linarith [hy.2]

private theorem cube_box (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    LipschitzOnWith 2 (cubeRootPicardField t) (Icc (1 / 2) (3 / 2)) ∧
      ∀ y ∈ Icc (1 / 2 : ℝ) (3 / 2), ‖cubeRootPicardField t y‖ ≤ 3 := by
  have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1
  constructor
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    let u := y ^ (3 : ℝ)⁻¹
    let v := z ^ (3 : ℝ)⁻¹
    obtain ⟨huy, hu, _⟩ := cube_est hy
    obtain ⟨hvz, hv, _⟩ := cube_est hz
    change 1 / 2 ≤ u at hu
    change 1 / 2 ≤ v at hv
    have hab : |y - z| = |u - v| * (u ^ 2 + u * v + v ^ 2) := by
      rw [← huy, ← hvz]
      change |u ^ 3 - v ^ 3| = _
      rw [show u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) by ring, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ u ^ 2 + u * v + v ^ 2)]
    have hfactor : t ≤ 2 * (u ^ 2 + u * v + v ^ 2) := by
      nlinarith [mul_le_mul hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 0 ≤ u),
        sq_nonneg (u - 1 / 2), sq_nonneg (v - 1 / 2), ht.2]
    have hy0 : 0 ≤ y := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hy.1
    have hz0 : 0 ≤ z := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hz.1
    simp only [Real.dist_eq, cubeRootPicardField, ite_eq_left hy0, ite_eq_left hz0, ← mul_sub,
      abs_mul, abs_of_nonneg ht0, NNReal.coe_ofNat, hab]
    change t * |u - v| ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hfactor (abs_nonneg (u - v))]
  · intro y hy
    have hy0 : 0 ≤ y := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hy.1
    rw [cubeRootPicardField, ite_eq_left hy0, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg ht0 (rpow_nonneg hy0 _))]
    have hle := mul_le_mul ht.2 (cube_est hy).2.2 (rpow_nonneg hy0 _) (by norm_num)
    linarith

-- With α = 1/2, M = 3 and L = 2, the step size min α (α / (M + L α)) of Picard's proof in the
-- textbook is 1/8, which matches the half-width of the time interval used below.
/-- **Picard's criterion applies to the cube-root equation at time one and state one.**
On the time and state square $[1/2,3/2]^2$, the field $t\sqrt[3]{y}$ has norm at most $3$ and
is $2$-Lipschitz in the state. With radius $1/2$ about state one, norm bound $3$ and Lipschitz
constant $2$, the field satisfies the Picard–Lindelöf hypotheses on the time interval $[7/8,9/8]$
(half-width $1/8$) at initial state one.

Source: Finding suitable constants is posed as an exercise in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.3, Exercise 6.3.8(a),
p. 253. The radius, bounds and time interval, and their estimates, are derived here. -/
theorem cubeRootPicard_at_one :
    (∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2),
      LipschitzOnWith 2 (cubeRootPicardField t) (Icc (1 / 2) (3 / 2)) ∧
      ∀ y ∈ Icc (1 / 2 : ℝ) (3 / 2), ‖cubeRootPicardField t y‖ ≤ 3) ∧
    IsPicardLindelof cubeRootPicardField (⟨1, by norm_num⟩ : Icc (7 / 8 : ℝ) (9 / 8))
      1 (1 / 2) 0 3 2 := by
  have hI : Icc (7 / 8 : ℝ) (9 / 8) ⊆ Icc (1 / 2) (3 / 2) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hball : closedBall (1 : ℝ) ((1 / 2 : ℝ≥0) : ℝ) ⊆ Icc (1 / 2) (3 / 2) := by
    intro y hy
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    norm_num at hy
    constructor <;> linarith [hy.1, hy.2]
  exact ⟨cube_box, ⟨fun t ht => (cube_box t (hI ht)).1.mono hball,
    fun _ _ => (continuous_id.mul continuous_const).continuousOn,
    fun t ht y hy => (cube_box t (hI ht)).2 y (hball hy), by norm_num⟩⟩

/-- **Picard's state Lipschitz hypothesis fails at zero although a solution exists.**
At time one the field $t\sqrt[3]{y}$ is not Lipschitz on any positive-radius interval centered
at state zero. Nevertheless there is a differentiable solution of $y'=t\sqrt[3]{y}$ with $y(1)=0$.

Source: Posed as an exercise in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §6.3, Exercise 6.3.8(b,c),
p. 253. The global solution used as a witness is constructed here. -/
theorem cubeRootPicard_at_zero :
    (∀ r : ℝ, 0 < r → ∀ K : ℝ≥0, ¬ LipschitzOnWith K (cubeRootPicardField 1) (Icc (-r) r)) ∧
    ∃ y : ℝ → ℝ, y 1 = 0 ∧ ∀ t, HasDerivAt y (cubeRootPicardField t (y t)) t := by
  constructor
  · intro r hr K h
    obtain ⟨u, hu, hub⟩ := exists_between (lt_min (lt_min one_pos hr)
      (by positivity : 0 < (1 / ((K : ℝ) + 1))))
    obtain ⟨hur, hK⟩ := lt_min_iff.mp hub
    obtain ⟨hu1, hur⟩ := lt_min_iff.mp hur
    have hc : u ^ 3 ≤ u := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ u * (u + 1)) (sub_nonneg.mpr hu1.le)]
    have hmem : u ^ 3 ∈ Icc (-r) r := ⟨by linarith [show 0 ≤ u ^ 3 by positivity], hc.trans hur.le⟩
    have hineq := h.dist_le_mul (u ^ 3) hmem 0 ⟨by linarith, hr.le⟩
    have he : (u ^ 3) ^ (3 : ℝ)⁻¹ = u := pow_rpow_inv_natCast (n := 3) hu.le (by decide)
    have hc0 : 0 ≤ u ^ 3 := by positivity
    simp only [Real.dist_eq, cubeRootPicardField, ite_eq_left hc0, ite_eq_left le_rfl, he,
      Real.zero_rpow (by norm_num : (3 : ℝ)⁻¹ ≠ 0), one_mul, sub_zero, abs_of_pos hu,
      abs_of_nonneg hc0] at hineq
    have hsmall := (lt_div_iff₀ (by positivity : 0 < (K : ℝ) + 1)).mp hK
    have hku : (K : ℝ) * u < 1 := by linarith
    have hku2 : (K : ℝ) * u ^ 2 < 1 := by nlinarith [mul_lt_mul_of_pos_right hku hu]
    nlinarith [mul_lt_mul_of_pos_right hku2 hu]
  · refine ⟨fun _ => 0, rfl, fun t => ?_⟩
    simpa [cubeRootPicardField] using hasDerivAt_const t (0 : ℝ)

end Real
