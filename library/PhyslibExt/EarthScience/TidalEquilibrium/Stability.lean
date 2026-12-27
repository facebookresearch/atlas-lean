/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.TidalEquilibrium.Reduced
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the reduced tidal energy

An exact energy difference decides strict minimality, including at the critical threshold.

## i. Overview

Write `r = v ⬝ᵥ v` for the squared orbital angular momentum at equilibrium and
`s = u ⬝ᵥ u` at a nearby point. After multiplication by `2 C r² s`, the orbital part
of the energy difference is

`(r² + C H) s ((u - v) ⬝ᵥ (u - v)) - C H (s - r)²`.

The spin difference and the eccentricity contribute nonnegative squares. Applying
Cauchy–Schwarz to `s - r = (u + v) ⬝ᵥ (u - v)` bounds the orbital part from below by
a multiple of the squared displacement. At equilibrium the multiplier is
`r (r² - 3 C H)`. When this fails to be positive, contracting the orbital vector
strictly lowers the energy, even at equality. Varying the eccentricity raises it.

## ii. Key results

`reduced_stability` gives the strict local minimum criterion and the two energy
comparisons in every neighborhood below the threshold.

## iii. Table of contents

- A. Exact energy difference and a positive lower bound
- B. Nearby states of lower and higher energy
- C. The stability criterion

## iv. References

- [P. Hut, *Stability of Tidal Equilibrium* (§3 after (3.6) and §4 (4.2), p. 169)][hut1980tidal].
- Mathlib, `Finset.sum_mul_sq_le_sq_mul_sq`, for the squared Cauchy–Schwarz inequality.
- `PhyslibExt.EarthScience.TidalEquilibrium.Reduced`, for the coordinates and energy.
-/

namespace PhyslibExt.EarthScience.TidalEquilibrium

open Matrix Filter
open scoped Topology

noncomputable section

variable {C D H : ℝ} {L : Fin 3 → ℝ} {z y : OrbitCoord}

/-! ## A. Exact energy difference and a positive lower bound -/

private lemma scaled_gap (hC : 0 < C) (hz : OrbitCoord.Valid z) (hd : z.2.1 = 0)
    (he : z.2.2 = 0) (hL : L = (1 + C * H / (z.1 ⬝ᵥ z.1) ^ 2) • z.1)
    (hy : OrbitCoord.Valid y) :
    (2 * C * (z.1 ⬝ᵥ z.1) ^ 2 * (y.1 ⬝ᵥ y.1)) *
        (reducedEnergy C D H L y - reducedEnergy C D H L z) =
      ((z.1 ⬝ᵥ z.1) ^ 2 + C * H) * (y.1 ⬝ᵥ y.1) * ((y.1 - z.1) ⬝ᵥ (y.1 - z.1)) -
        C * H * ((y.1 ⬝ᵥ y.1) - (z.1 ⬝ᵥ z.1)) ^ 2 +
        C * D * (z.1 ⬝ᵥ z.1) ^ 2 * (y.1 ⬝ᵥ y.1) * (y.2.1 ⬝ᵥ y.2.1) +
        C * H * (z.1 ⬝ᵥ z.1) ^ 2 * y.2.2 ^ 2 := by
  have hr := hz.1
  have hs := hy.1
  simp only [reducedEnergy, hd, he, hL, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm z.1 y.1, dotProduct_zero]
  field_simp
  ring

private lemma positive_form {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : z.2.1 = 0) (he : z.2.2 = 0) (hne : y ≠ z) :
    0 < a * ((y.1 - z.1) ⬝ᵥ (y.1 - z.1)) + b * (y.2.1 ⬝ᵥ y.2.1) + c * y.2.2 ^ 2 := by
  have hn (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hp (v : Fin 3 → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (hn v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  have hu := mul_nonneg ha.le (hn (y.1 - z.1))
  have hw := mul_nonneg hb.le (hn y.2.1)
  have ht := mul_nonneg hc.le (sq_nonneg y.2.2)
  by_cases hv : y.1 = z.1
  · by_cases hs : y.2.1 = 0
    · have h : y.2.2 ≠ 0 := fun e =>
        hne (Prod.ext hv (Prod.ext (hs.trans hd.symm) (e.trans he.symm)))
      exact add_pos_of_nonneg_of_pos (add_nonneg hu hw) (mul_pos hc (sq_pos_of_ne_zero h))
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hu (mul_pos hb (hp _ hs))) ht
  · have h := mul_pos ha (hp _ (sub_ne_zero.mpr hv))
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h hw) ht

private lemma energy_rises (hC : 0 < C) (hD : 0 < D) (hH : 0 < H)
    (hz : OrbitCoord.Valid z) (hd : z.2.1 = 0) (he : z.2.2 = 0)
    (hL : L = (1 + C * H / (z.1 ⬝ᵥ z.1) ^ 2) • z.1)
    (hy : OrbitCoord.Valid y) (hne : y ≠ z)
    (ha : 0 < ((z.1 ⬝ᵥ z.1) ^ 2 + C * H) * (y.1 ⬝ᵥ y.1) -
      C * H * ((y.1 + z.1) ⬝ᵥ (y.1 + z.1))) :
    reducedEnergy C D H L z < reducedEnergy C D H L y := by
  have hr := hz.1
  have hs := hy.1
  have hdiff : (y.1 + z.1) ⬝ᵥ (y.1 - z.1) = (y.1 ⬝ᵥ y.1) - (z.1 ⬝ᵥ z.1) := by
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm z.1 y.1]
    ring
  have hcs : ((y.1 ⬝ᵥ y.1) - (z.1 ⬝ᵥ z.1)) ^ 2 ≤
      ((y.1 + z.1) ⬝ᵥ (y.1 + z.1)) * ((y.1 - z.1) ⬝ᵥ (y.1 - z.1)) := by
    rw [← hdiff]
    simpa only [dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (y.1 + z.1) (y.1 - z.1)
  have hp := positive_form (b := C * D * (z.1 ⬝ᵥ z.1) ^ 2 * (y.1 ⬝ᵥ y.1))
    (c := C * H * (z.1 ⬝ᵥ z.1) ^ 2) ha (by positivity) (by positivity) hd he hne
  have hscale : 0 < 2 * C * (z.1 ⬝ᵥ z.1) ^ 2 * (y.1 ⬝ᵥ y.1) := by positivity
  apply sub_pos.mp
  rw [← mul_pos_iff_of_pos_left hscale, scaled_gap hC hz hd he hL hy]
  linarith only [hp, mul_le_mul_of_nonneg_left hcs (mul_pos hC hH).le]

/-! ## B. Nearby states of lower and higher energy -/

private lemma nearby {γ : ℝ → OrbitCoord} (hγ : Continuous γ) (h0 : γ 0 = z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ dist (γ t) z < δ := by
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.mp (hγ.continuousAt (x := 0)) δ hδ
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min zero_lt_one hε)
  obtain ⟨ht₁, htε⟩ := lt_min_iff.mp ht'
  refine ⟨t, ht, ht₁, ?_⟩
  rw [← h0]
  exact h (by simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using htε)

/-- Contracting the orbital vector lowers the energy throughout the weak inequality case.
The strict factor `(1 - a) (3 a + 1)` for `0 < a < 1` handles the degenerate threshold. -/
private lemma lower_nearby (hC : 0 < C) (hH : 0 < H) (hz : OrbitCoord.Valid z)
    (hd : z.2.1 = 0) (he : z.2.2 = 0)
    (hL : L = (1 + C * H / (z.1 ⬝ᵥ z.1) ^ 2) • z.1)
    (hthreshold : (z.1 ⬝ᵥ z.1) ^ 2 ≤ 3 * C * H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : OrbitCoord, OrbitCoord.Valid y ∧ dist y z < δ ∧
      reducedEnergy C D H L y < reducedEnergy C D H L z := by
  let γ (t : ℝ) : OrbitCoord := ((1 - t) • z.1, 0, 0)
  have h0 : γ 0 = z := Prod.ext (by simp [γ]) (Prod.ext hd.symm he.symm)
  obtain ⟨t, ht, ht₁, hnear⟩ := nearby (γ := γ) (by unfold γ; fun_prop) h0 hδ
  let a := 1 - t
  have ha : 0 < a := sub_pos.mpr ht₁
  have hb : a < 1 := sub_lt_self _ ht
  have hr := hz.1
  let y : OrbitCoord := (a • z.1, 0, 0)
  have hy : OrbitCoord.Valid y := by
    constructor
    · simp only [y, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      exact mul_pos ha (mul_pos ha hr)
    · simp [y]
  refine ⟨y, hy, hnear, ?_⟩
  have hfactor : (z.1 ⬝ᵥ z.1) ^ 2 * a ^ 2 - C * H * (2 * a + 1) < 0 := by
    apply sub_neg.mpr
    calc
      _ ≤ 3 * C * H * a ^ 2 := mul_le_mul_of_nonneg_right hthreshold (sq_nonneg _)
      _ = C * H * (3 * a ^ 2) := by ring
      _ < _ := by
        apply mul_lt_mul_of_pos_left _ (mul_pos hC hH)
        linarith only [mul_pos (sub_pos.mpr hb) (show 0 < 3 * a + 1 by positivity)]
  have hs := hy.1
  have hscale : 0 < 2 * C * (z.1 ⬝ᵥ z.1) ^ 2 * (y.1 ⬝ᵥ y.1) := by positivity
  apply sub_neg.mp
  rw [← mul_lt_mul_iff_right₀ hscale, mul_zero, scaled_gap hC hz hd he hL hy]
  calc
    _ = (z.1 ⬝ᵥ z.1) ^ 2 * (a - 1) ^ 2 *
        ((z.1 ⬝ᵥ z.1) ^ 2 * a ^ 2 - C * H * (2 * a + 1)) := by
      simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_zero]
      ring
    _ < 0 := mul_neg_of_pos_of_neg
      (mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero (sub_ne_zero.mpr hb.ne))) hfactor

private lemma higher_nearby (hH : 0 < H) (hz : OrbitCoord.Valid z) (he : z.2.2 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : OrbitCoord, OrbitCoord.Valid y ∧ dist y z < δ ∧
      reducedEnergy C D H L z < reducedEnergy C D H L y := by
  let γ (t : ℝ) : OrbitCoord := (z.1, z.2.1, t)
  have h0 : γ 0 = z := Prod.ext rfl (Prod.ext rfl he.symm)
  obtain ⟨t, ht, ht₁, hnear⟩ := nearby (γ := γ) (by unfold γ; fun_prop) h0 hδ
  have ht₂ : t ^ 2 < 1 := by nlinarith
  refine ⟨γ t, ⟨hz.1, ht₂⟩, hnear, ?_⟩
  simp only [γ, reducedEnergy, he]
  apply sub_lt_sub_left
  apply (div_lt_div_iff_of_pos_right (mul_pos zero_lt_two hz.1)).mpr
  exact mul_lt_mul_of_pos_left (by linarith only [sq_pos_of_pos ht]) hH

/-! ## C. The stability criterion -/

/-- At a valid circular state with zero spin difference, fixed angular momentum `L`
satisfying the critical point relation, and positive `C`, `D`, `H`, the reduced energy
has a strict local minimum exactly when the fourth power of the orbital angular momentum
exceeds `3 C H`. Equality gives no strict minimum. Below the threshold every neighborhood
contains valid states of both lower and higher energy. The energy comparison in these
coordinates is derived here.

Source: [P. Hut, *Stability of Tidal Equilibrium* (§3 after (3.6) and §4 (4.2),
p. 169)][hut1980tidal]. -/
public lemma reduced_stability {C D H : ℝ} {L : Fin 3 → ℝ} {z : OrbitCoord}
    (hC : 0 < C) (hD : 0 < D) (hH : 0 < H) (hz : OrbitCoord.Valid z)
    (hd : z.2.1 = 0) (he : z.2.2 = 0)
    (hL : L = (1 + C * H / (z.1 ⬝ᵥ z.1) ^ 2) • z.1) :
    ((∃ δ > 0, ∀ y : OrbitCoord, OrbitCoord.Valid y → y ≠ z → dist y z < δ →
        reducedEnergy C D H L z < reducedEnergy C D H L y) ↔
      3 * C * H < (z.1 ⬝ᵥ z.1) ^ 2) ∧
    ((z.1 ⬝ᵥ z.1) ^ 2 < 3 * C * H → ∀ δ > 0,
      (∃ y : OrbitCoord, OrbitCoord.Valid y ∧ dist y z < δ ∧
        reducedEnergy C D H L y < reducedEnergy C D H L z) ∧
      (∃ y : OrbitCoord, OrbitCoord.Valid y ∧ dist y z < δ ∧
        reducedEnergy C D H L z < reducedEnergy C D H L y)) := by
  constructor
  · constructor
    · rintro ⟨δ, hδ, hmin⟩
      by_contra! h
      obtain ⟨y, hy, hnear, hlt⟩ := lower_nearby (D := D) hC hH hz hd he hL h hδ
      have hne : y ≠ z := fun e => hlt.ne (congrArg (reducedEnergy C D H L) e)
      exact hlt.not_ge (hmin y hy hne hnear).le
    · intro h
      let A (y : OrbitCoord) := ((z.1 ⬝ᵥ z.1) ^ 2 + C * H) * (y.1 ⬝ᵥ y.1) -
        C * H * ((y.1 + z.1) ⬝ᵥ (y.1 + z.1))
      have hA : Continuous A := by unfold A; fun_prop
      have hp : 0 < A z := by
        unfold A
        simp only [add_dotProduct, dotProduct_add]
        convert mul_pos hz.1 (sub_pos.mpr h) using 1
        ring
      have hn : ∀ᶠ y in 𝓝 z, 0 < A y :=
        continuousAt_const.eventually_lt hA.continuousAt hp
      obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp hn
      exact ⟨δ, hδ, fun y hy hne hdist =>
        energy_rises hC hD hH hz hd he hL hy hne (hclose hdist)⟩
  · intro h δ hδ
    exact ⟨lower_nearby hC hH hz hd he hL h.le hδ, higher_nearby hH hz he hδ⟩

end

end PhyslibExt.EarthScience.TidalEquilibrium
