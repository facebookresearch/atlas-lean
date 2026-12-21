/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.RegularSolutionConvexity
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Spinodal of the regular solution

For the regular-solution free energy $g$ of an intercalation host
(`Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation.freeEnergy`) with an attractive
interaction $\Omega > 0$, Boltzmann's constant $k_B > 0$ and temperature $T > 0$, the curvature
$g''(x) = -2\Omega + k_BT/(x(1-x))$ on $0 < x < 1$ is negative exactly where
$x(1-x) > k_BT/(2\Omega)$. This set is empty when $\Omega \le 2k_BT$, and
when $\Omega > 2k_BT$ it is the open interval between the spinodal compositions
$x_\pm = \frac12\left(1 \pm \sqrt{1 - 2k_BT/\Omega}\right)$, where $g''$ vanishes; there the
chemical potential $g'$ decreases and the homogeneous-branch voltage increases with filling.

## Main results

* `regularSolution_spinodal`: the curvature criterion, positive curvature where
  $x(1-x) < k_BT/(2\Omega)$, the empty and interval cases, the spinodal compositions, and the
  monotonicity of $g'$ and of the voltage between them.
-/

public section

open Set

namespace Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

/-- **Spinodal of the regular solution.** Let
$g(x) = \Omega x(1-x) + k_BT\,[x\ln x + (1-x)\ln(1-x)]$ be the free energy per site of the
regular solution at filling fraction $x$, with interaction $\Omega > 0$, Boltzmann's constant
$k_B > 0$ and temperature $T > 0$. For every $0 < x < 1$, the curvature satisfies

$$g''(x) < 0 \iff x(1-x) > \frac{k_BT}{2\Omega},$$

and $g''(x) > 0$ when $x(1-x) < k_BT/(2\Omega)$. If $\Omega \le 2k_BT$, no $0 < x < 1$ has
$g''(x) < 0$; if $\Omega = 2k_BT$, the only $0 < x < 1$ with $g''(x) = 0$ is $x = \frac12$. If
$\Omega > 2k_BT$, let

$$x_\pm = \frac12\left(1 \pm \sqrt{1 - \frac{2k_BT}{\Omega}}\right).$$

Then $0 < x_- < x_+ < 1$, the set of $0 < x < 1$ with $g''(x) < 0$ is the open interval
$(x_-, x_+)$, and $g''(x_-) = g''(x_+) = 0$. A real number $x$ is one of $x_-$ and $x_+$ if and
only if $y = 2x - 1$ satisfies $1 - y^2 = 2k_BT/\Omega$. On $(x_-, x_+)$ the chemical potential
$\mu = g'$ is strictly decreasing, and for every reference voltage $V_0$ and every charge magnitude
$e > 0$ the homogeneous-branch voltage $V_0 - \mu(x)/e$ is strictly increasing there.

Source: the ATLAS roadmap page *Spinodal of the regular solution*, which states these results
and, in its Expansion and Sources, credits the spinodal criterion
$g''(x) < 0 \iff x(1-x) > k_BT/(2\Omega)$ and the spinodal $1 - y^2 = 2k_BT/\Omega$ in
$y = 2x - 1$ to MIT Student (and M. Z. Bazant), *10.626 Electrochemical Energy Systems*, MIT
OpenCourseWare, Spring 2014, lecture notes, Lecture 11: Reconstitution electrodes, Sec. 1.4,
Eq. (8) (not read; unverified). The proofs, the bounds $0 < x_- < x_+ < 1$ and the strictness of
the two monotonicity statements are derived here. -/
theorem regularSolution_spinodal {Ω k_B T : ℝ} (hΩ : 0 < Ω) (hk : 0 < k_B) (hT : 0 < T) :
    let g'' : ℝ → ℝ := deriv (deriv (freeEnergy Ω k_B T))
    let xm : ℝ := (1 - Real.sqrt (1 - 2 * k_B * T / Ω)) / 2
    let xp : ℝ := (1 + Real.sqrt (1 - 2 * k_B * T / Ω)) / 2
    (∀ x ∈ Ioo (0 : ℝ) 1, g'' x < 0 ↔ k_B * T / (2 * Ω) < x * (1 - x)) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, x * (1 - x) < k_B * T / (2 * Ω) → 0 < g'' x) ∧
    (Ω ≤ 2 * k_B * T → {x ∈ Ioo (0 : ℝ) 1 | g'' x < 0} = ∅) ∧
    (Ω = 2 * k_B * T → ∀ x ∈ Ioo (0 : ℝ) 1, g'' x = 0 ↔ x = 1 / 2) ∧
    (2 * k_B * T < Ω →
      0 < xm ∧ xm < xp ∧ xp < 1 ∧
      {x ∈ Ioo (0 : ℝ) 1 | g'' x < 0} = Ioo xm xp ∧
      g'' xm = 0 ∧ g'' xp = 0 ∧
      (∀ x : ℝ, x = xm ∨ x = xp ↔ 1 - (2 * x - 1) ^ 2 = 2 * k_B * T / Ω) ∧
      StrictAntiOn (deriv (freeEnergy Ω k_B T)) (Ioo xm xp) ∧
      ∀ V₀ e : ℝ, 0 < e →
        StrictMonoOn (fun x ↦ V₀ - deriv (freeEnergy Ω k_B T) x / e) (Ioo xm xp)) := by
  -- Uses the curvature formula `deriv_deriv_freeEnergy` and, at `Ω = 2 * k_B * T`,
  -- `Domains.Chemistry.regularSolution_convexity_threshold`.
  dsimp only
  have hkT : 0 < k_B * T := mul_pos hk hT
  have h2Ω : (0 : ℝ) < 2 * Ω := by positivity
  have hcurv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      deriv (deriv (freeEnergy Ω k_B T)) x < 0 ↔ k_B * T / (2 * Ω) < x * (1 - x) := by
    have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    rw [deriv_deriv_freeEnergy Ω k_B T hx, div_lt_iff₀ h2Ω]
    constructor
    · intro h
      have h' : k_B * T / (x * (1 - x)) < 2 * Ω := by linarith
      rw [div_lt_iff₀ hp] at h'
      linarith
    · intro h
      have h' : k_B * T / (x * (1 - x)) < 2 * Ω := by
        rw [div_lt_iff₀ hp]
        linarith
      linarith
  have hpos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (h : x * (1 - x) < k_B * T / (2 * Ω)) :
      0 < deriv (deriv (freeEnergy Ω k_B T)) x := by
    have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    rw [lt_div_iff₀ h2Ω] at h
    have h' : 2 * Ω < k_B * T / (x * (1 - x)) := by
      rw [lt_div_iff₀ hp]
      linarith
    rw [deriv_deriv_freeEnergy Ω k_B T hx]
    linarith
  refine ⟨hcurv, hpos, fun hsub ↦ ?_, fun hcrit ↦ ?_, fun hsup ↦ ?_⟩
  · ext x
    simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx hneg
    have hq : 1 / 4 ≤ k_B * T / (2 * Ω) := by
      rw [le_div_iff₀ h2Ω]
      linarith
    have hle : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    linarith [(hcurv x hx).1 hneg]
  · have h := regularSolution_convexity_threshold Ω k_B T 0 1 hk hT one_pos
    dsimp only at h
    exact h.2.2.2.2.2.2.1 hcrit
  · set s := Real.sqrt (1 - 2 * k_B * T / Ω) with hs
    have ha0 : 0 < 2 * k_B * T / Ω := by positivity
    have ha1 : 2 * k_B * T / Ω < 1 := by rwa [div_lt_one hΩ]
    have hs2 : s ^ 2 = 1 - 2 * k_B * T / Ω := Real.sq_sqrt (by linarith)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs1 : s < 1 := by nlinarith
    have hq : k_B * T / (2 * Ω) = (1 - s ^ 2) / 4 := by
      rw [hs2]
      field_simp
      ring
    have hkey (x : ℝ) :
        x * (1 - x) - k_B * T / (2 * Ω) = -((x - (1 - s) / 2) * (x - (1 + s) / 2)) := by
      rw [hq]
      ring
    have hm0 : 0 < (1 - s) / 2 := by linarith
    have hmp : (1 - s) / 2 < (1 + s) / 2 := by linarith
    have hp1 : (1 + s) / 2 < 1 := by linarith
    have hset : {x ∈ Ioo (0 : ℝ) 1 | deriv (deriv (freeEnergy Ω k_B T)) x < 0} =
        Ioo ((1 - s) / 2) ((1 + s) / 2) := by
      ext x
      simp only [mem_Ioo]
      constructor
      · rintro ⟨hx, hneg⟩
        have h := (hcurv x hx).1 hneg
        have hprod : (x - (1 - s) / 2) * (x - (1 + s) / 2) < 0 := by linarith [hkey x]
        constructor
        · by_contra hle
          have hle' := le_of_not_gt hle
          nlinarith
        · by_contra hle
          have hle' := le_of_not_gt hle
          nlinarith
      · rintro ⟨hl, hr⟩
        have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨hx.1, hx.2⟩, (hcurv x hx).2 ?_⟩
        have hprod : (x - (1 - s) / 2) * (x - (1 + s) / 2) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) (by linarith)
        linarith [hkey x]
    have hzero (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
        (hroot : (x - (1 - s) / 2) * (x - (1 + s) / 2) = 0) :
        deriv (deriv (freeEnergy Ω k_B T)) x = 0 := by
      have hxx : x * (1 - x) = k_B * T / (2 * Ω) := by linarith [hkey x]
      rw [deriv_deriv_freeEnergy Ω k_B T hx, hxx]
      field_simp
      ring
    have he : EqOn (deriv (freeEnergy Ω k_B T)) (chemPot Ω k_B T) (Ioo 0 1) :=
      fun y hy ↦ (hasDerivAt_freeEnergy Ω k_B T hy).deriv
    have hanti : StrictAntiOn (deriv (freeEnergy Ω k_B T)) (Ioo ((1 - s) / 2) ((1 + s) / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact ((hasDerivAt_chemPot Ω k_B T hx').congr_of_eventuallyEq
          (he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx'))).continuousAt.continuousWithinAt
      · rw [interior_Ioo] at hx
        have hmem : x ∈ {x ∈ Ioo (0 : ℝ) 1 | deriv (deriv (freeEnergy Ω k_B T)) x < 0} := by
          rw [hset]
          exact hx
        exact hmem.2
    refine ⟨hm0, hmp, hp1, hset, hzero _ ⟨hm0, by linarith⟩ (by ring),
      hzero _ ⟨by linarith, hp1⟩ (by ring), fun x ↦ ?_, hanti, fun V₀ e he ↦ ?_⟩
    · have hy : 1 - (2 * x - 1) ^ 2 - 2 * k_B * T / Ω =
          -4 * ((x - (1 - s) / 2) * (x - (1 + s) / 2)) := by
        have h4 : 2 * k_B * T / Ω = 4 * (k_B * T / (2 * Ω)) := by
          field_simp
          ring
        rw [h4]
        linarith [hkey x]
      have hiff : 1 - (2 * x - 1) ^ 2 = 2 * k_B * T / Ω ↔
          (x - (1 - s) / 2) * (x - (1 + s) / 2) = 0 :=
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hiff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · intro a ha b hb hab
      have h := (div_lt_div_iff_of_pos_right he).2 (hanti ha hb hab)
      simp only
      linarith

end Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
