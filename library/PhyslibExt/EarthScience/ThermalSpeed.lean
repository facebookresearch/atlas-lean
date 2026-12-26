/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Speed of an entraining thermal in uniform fluid

The volume and momentum balances determine the rise speed from a virtual time origin.

## i. Overview

An isolated parcel entrains ambient fluid as it rises. Its volume is `V = m R³` and
its positive total buoyancy `B` is constant. Write `Q = V w`. Added mass makes the
momentum balance `(3 Q / 2)′ = B`, so the right limit at zero gives `Q = 2 B t / 3`.

Differentiating `(V / m)^(4/3)` uses only the volume balance. After multiplication by
`m² B` its derivative agrees with that of `a Q²`. Both quantities tend to zero at
the virtual origin. Their equality and the expression for `Q` determine the speed.

## ii. Key results

- `thermal_speed` gives the inverse square root of time with the full coefficient
  for a general shape factor and an added mass of half the displaced mass.

## iii. Table of contents

- A. Matching balances on positive time
- B. Recovering the positive speed
- C. Rise of a thermal in homogeneous fluid

## iv. References

- [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*
  (Spring 2026, p. 9)][cushman2026plumes]
- [B. Cushman-Roisin, *Environmental Fluid Mechanics*
  (§10.4, Eqs. (10.29)–(10.34), pp. 174–175)][cushman2022environmental]
-/

namespace PhyslibExt.EarthScience.ThermalSpeed

open Filter Topology

/-! ## A. Matching balances on positive time -/

private lemma eq_of_equal_rates {f g d : ℝ → ℝ} {t : ℝ}
    (hf : ∀ s : ℝ, 0 < s → HasDerivAt f (d s) s)
    (hg : ∀ s : ℝ, 0 < s → HasDerivAt g (d s) s)
    (hf₀ : Tendsto f (𝓝[>] 0) (𝓝 0)) (hg₀ : Tendsto g (𝓝[>] 0) (𝓝 0))
    (ht : 0 < t) : f t = g t := by
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (f - g) 0 s :=
    ((hf s hs).sub (hg s hs)).congr_deriv (sub_self _)
  have heq : f - g =ᶠ[𝓝[>] 0] fun _ => (f - g) t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (f := f - g) isPreconnected_Ioi
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun {x} hx => (hd x hx).deriv) hs ht
  have hlim : Tendsto (f - g) (𝓝[>] 0) (𝓝 0) := by
    have h := hf₀.sub hg₀
    rw [sub_self] at h
    exact h
  have hzero : (f - g) t = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' heq)
  exact sub_eq_zero.mp hzero

/-! ## B. Recovering the positive speed -/

private lemma speed_of_balances {m a B r v t : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hB : 0 < B) (hr : 0 < r) (hv : 0 < v) (ht : 0 < t)
    (hQ : m * r ^ 3 * v = 2 / 3 * B * t)
    (hI : m ^ 2 * B * r ^ 4 = a * (m * r ^ 3 * v) ^ 2) :
    v = (9 * m ^ 2 / (4 * a ^ 3)) ^ (1 / 4 : ℝ) *
      (B ^ (1 / 4 : ℝ) / Real.sqrt t) := by
  have hb : B = a * r ^ 2 * v ^ 2 := by
    apply mul_left_cancel₀ (show m ^ 2 * r ^ 4 ≠ 0 by positivity)
    calc
      _ = m ^ 2 * B * r ^ 4 := by ring
      _ = a * (m * r ^ 3 * v) ^ 2 := hI
      _ = _ := by ring
  have hv4 : 4 * a ^ 3 * t ^ 2 * v ^ 4 = 9 * m ^ 2 * B := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hB.ne')
    calc
      _ = 9 * a ^ 3 * (2 / 3 * B * t) ^ 2 * v ^ 4 := by ring
      _ = 9 * a ^ 3 * (m * r ^ 3 * v) ^ 2 * v ^ 4 := by rw [hQ]
      _ = 9 * m ^ 2 * (a * r ^ 2 * v ^ 2) ^ 3 := by ring
      _ = _ := by rw [← hb]; ring
  have hroot (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    simpa [one_div] using Real.rpow_inv_natCast_pow hx (by decide : (4 : ℕ) ≠ 0)
  have ht4 : Real.sqrt t ^ 4 = t ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht.le]
  apply (pow_left_inj₀ hv.le (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [mul_pow, div_pow, hroot _ (by positivity), hroot B hB.le, ht4,
    div_mul_div_comm, eq_div_iff (by positivity), mul_comm]
  exact hv4

/-! ## C. Rise of a thermal in homogeneous fluid -/

/-- **Speed of an entraining thermal.** In an unbounded homogeneous fluid at rest,
let the positive radius `R`, volume `V = m R³` and positive rise speed `w` satisfy the
entrainment and added-mass momentum balances. The constant total buoyancy `B` equals
volume times the mean buoyancy acceleration, recovered as `B / V` on positive time.
If `V` and `V w` tend to zero from the right, the speed is proportional to
`B^(1/4) / √t`. The right limits impose no values at time zero. The proof requires
no independent regularity assumption on the radius or speed.

Source: [B. Cushman-Roisin, *Environmental Fluid Mechanics: Plumes & Thermals*
(Spring 2026, p. 9)][cushman2026plumes] and [B. Cushman-Roisin, *Environmental
Fluid Mechanics* (§10.4, Eqs. (10.29)–(10.34) and the following discussion of the
virtual origin, pp. 174–175)][cushman2022environmental]. -/
public theorem thermal_speed {m a B : ℝ} {R V w : ℝ → ℝ} {t : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hB : 0 < B)
    (hR : ∀ s : ℝ, 0 < s → 0 < R s) (hw : ∀ s : ℝ, 0 < s → 0 < w s)
    (hV : ∀ s : ℝ, 0 < s → V s = m * R s ^ 3)
    (hdV : ∀ s : ℝ, 0 < s → HasDerivAt V (a * R s ^ 2 * w s) s)
    (hdQ : ∀ s : ℝ, 0 < s → HasDerivAt (fun u => (3 / 2 : ℝ) * (V u * w u)) B s)
    (hV₀ : Tendsto V (𝓝[>] 0) (𝓝 0))
    (hQ₀ : Tendsto (fun s => V s * w s) (𝓝[>] 0) (𝓝 0)) (ht : 0 < t) :
    w t = (9 * m ^ 2 / (4 * a ^ 3)) ^ (1 / 4 : ℝ) *
      (B ^ (1 / 4 : ℝ) / Real.sqrt t) := by
  let Q (s : ℝ) := V s * w s
  have hQ (s : ℝ) (hs : 0 < s) : HasDerivAt Q (2 / 3 * B) s := by
    have h := (hdQ s hs).const_mul (2 / 3 : ℝ)
    rw [show (fun u => (2 / 3 : ℝ) * (3 / 2 * (V u * w u))) = Q by
      funext u
      dsimp [Q]
      ring] at h
    exact h
  have hlinear : Q t = 2 / 3 * B * t := by
    refine eq_of_equal_rates (d := fun _ => 2 / 3 * B) (g := fun s => 2 / 3 * B * s)
      hQ (fun s _ => hasDerivAt_const_mul _) hQ₀ ?_ ht
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_mul (2 / 3 * B)
  have hcube (s : ℝ) (hs : 0 < s) : V s / m = R s ^ 3 := by
    rw [hV s hs, mul_div_cancel_left₀ _ hm.ne']
  let F (s : ℝ) := m ^ 2 * B * (V s / m) ^ (4 / 3 : ℝ)
  have hF (s : ℝ) (hs : 0 < s) : HasDerivAt F (2 * a * Q s * (2 / 3 * B)) s := by
    have h := (((hdV s hs).div_const m).rpow_const (p := (4 / 3 : ℝ))
      (Or.inr (by norm_num))).const_mul (m ^ 2 * B)
    refine h.congr_deriv ?_
    have hroot : (V s / m) ^ ((4 / 3 : ℝ) - 1) = R s := by
      rw [hcube s hs, show (4 / 3 : ℝ) - 1 = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (hR s hs).le (by decide)
    dsimp [Q]
    rw [hroot, hV s hs]
    field_simp
    ring
  have hF₀ : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hv₀ : Tendsto (fun s => V s / m) (𝓝[>] 0) (𝓝 0) := by
      simpa using hV₀.div_const m
    simpa [F] using (hv₀.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 4 / 3)).const_mul
      (m ^ 2 * B)
  have hI : F t = a * Q t ^ 2 := by
    refine eq_of_equal_rates (g := fun s => a * Q s ^ 2)
      (d := fun s => 2 * a * Q s * (2 / 3 * B)) hF ?_ hF₀ ?_ ht
    · intro s hs
      refine (((hQ s hs).pow 2).const_mul a).congr_deriv ?_
      norm_num
      ring
    · simpa [Q] using (hQ₀.pow 2).const_mul a
  have hr4 : (V t / m) ^ (4 / 3 : ℝ) = R t ^ 4 := by
    rw [hcube t ht, ← Real.rpow_natCast_mul (hR t ht).le]
    norm_num
  dsimp [F, Q] at hI
  dsimp [Q] at hlinear
  rw [hr4, hV t ht] at hI
  rw [hV t ht] at hlinear
  exact speed_of_balances hm ha hB (hR t ht) (hw t ht) ht hlinear hI

end PhyslibExt.EarthScience.ThermalSpeed
