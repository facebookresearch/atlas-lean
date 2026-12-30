/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.ScaleRounding
public import MathlibExt.GraphTheory.RamseyInducedSizes.FiniteSetupColumn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous scales for the two reservoir orders

The deletion scale is linear, while the common augmented vertex count is proportional to the
square root of the ambient order. Both are fixed before the reservoir size and the petal size
are known.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter

/-- For positive switching fraction `c`, gap coefficient `η`, augmentation tolerance `ξ` and
yield coefficient `γ`, choose `b>0` and a finite bin count once. For every large `n` there are
a linear deletion scale `f ≥ m₀` and a common augmented vertex count `h`. For each petal size
`k` from 1 to 65 there are `z` petals with `kz=h`; the column scales hold simultaneously for
all `m` between `f` and `2f`. -/
public theorem eventually_column_scales {c η ξ γ : ℝ} (hc : 0 < c) (hη : 0 < η) (hξ : 0 < ξ)
    (hγ : 0 < γ) (m₀ : ℕ) : ∃ b > (0 : ℝ), ∃ q : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ f h : ℕ, 0 < f ∧ m₀ ≤ f ∧ 6 * (f : ℝ) ≤ c * n ∧ ∀ k : ℕ, 0 < k → k ≤ 65 →
        ∃ z : ℕ, k * z = h ∧ ∀ m : ℕ, f ≤ m → m ≤ 2 * f → ColumnScales n m z q η ξ b γ := by
  let p := min (c/6) (min (1/2) ((η/48000)^2))
  have hp : 0 < p := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hpc : p ≤ c/6 := min_le_left ..
  have hp₁ : p ≤ 1/2 := (min_le_right ..).trans (min_le_left ..)
  have hpη : p ≤ (η/48000)^2 := (min_le_right ..).trans (min_le_right ..)
  let θ := Real.sqrt (p/2)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hη' : Real.sqrt (2*p) ≤ η/24000 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hpη,sq_nonneg η]
  let φ := min 1 (min (ξ*θ) η)
  have hφ : 0 < φ := lt_min zero_lt_one (lt_min (mul_pos hξ hθ) hη)
  have hφ₁ : φ ≤ 1 := min_le_left ..
  have hφ₂ : φ ≤ ξ*θ := (min_le_right ..).trans (min_le_left ..)
  have hφ₃ : φ ≤ η := (min_le_right ..).trans (min_le_right ..)
  let b := γ * (φ/130) * θ
  let q := ⌈521 / (ξ*θ)⌉₊
  have hq : 520 < (q : ℝ)*(ξ*θ) := by
    have h := (div_le_iff₀ (mul_pos hξ hθ)).mp (Nat.le_ceil (521/(ξ*θ)))
    linarith only [h]
  have root := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨b,show 0 < b by dsimp only [b]; positivity,q,?_⟩
  filter_upwards [root.eventually_ge_atTop (1010/η),cast.eventually_ge_atTop ((m₀+2)/p),
    root.eventually_ge_atTop (2*(65).factorial/φ),eventually_population_budget q,
    eventually_ge_atTop 1] with n h1 h2 h3 hpop hn
  let x := Real.sqrt n
  let f := ⌊p*n⌋₊
  have hx : 0 < x := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsq : x^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpn := (div_le_iff₀ hp).mp (show ((m₀ : ℝ)+2)/p ≤ n from h2)
  have hpn₂ : 2 ≤ p*n := by linarith only [hpn,Nat.cast_nonneg (α := ℝ) m₀]
  have hf₀ : 0 < f := Nat.floor_pos.mpr (by linarith only [hpn₂])
  have hfu : (f : ℝ) ≤ p*n := Nat.floor_le (by positivity)
  obtain ⟨h,hV⟩ := rounded_petal_vertices (φ*x) (by
    linarith only [(div_le_iff₀ hφ).mp (show 2*(65).factorial/φ ≤ x from h3)])
  refine ⟨f,h,hf₀,Nat.le_floor (by linarith only [hpn]),?_,fun k hk hk' => ?_⟩
  · linarith only [hfu,mul_le_mul_of_nonneg_right hpc (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨z,hz,hv,hzl,hzu⟩ := hV k hk hk'
  refine ⟨z,hv,fun m hfm hmf => ?_⟩
  obtain ⟨hl,hu⟩ := deletion_roots hp hpn₂ hfm hmf
  change θ*x ≤ Real.sqrt m at hl
  change Real.sqrt m ≤ Real.sqrt (2*p)*x at hu
  have hmle : m ≤ n := by
    have hcast : (m : ℝ) ≤ 2*(f : ℝ) := by exact_mod_cast hmf
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [hcast,hfu,mul_le_mul_of_nonneg_right hp₁ (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨hz,?_,?_,?_,?_,?_,?_,hpop m hmle,?_⟩
  · linarith only [hzu,mul_le_mul_of_nonneg_right hφ₂ hx.le,mul_le_mul_of_nonneg_left hl hξ.le]
  · linarith only [hzu,mul_le_mul_of_nonneg_right hφ₁ hx.le]
  · linarith only [hzu,mul_le_mul_of_nonneg_right hφ₃ hx.le,mul_pos hη hx]
  · linarith only [(div_le_iff₀ hη).mp (show 1010/η ≤ x from h1)]
  · linarith only [hu,mul_le_mul_of_nonneg_right hη' hx.le]
  · have hq' := mul_lt_mul_of_pos_right hq hx
    have hu' := mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hξ.le)
    linarith only [hq',hu']
  · have hz' : (φ/130)*x ≤ (z : ℝ) := by linarith only [hzl]
    have hprod := mul_le_mul hz' hl (mul_nonneg hθ.le hx.le) (Nat.cast_nonneg _)
    have he : (φ/130*x)*(θ*x) = φ/130*θ*n := by rw [← hsq]; ring
    rw [he] at hprod
    dsimp only [b]
    linarith only [mul_le_mul_of_nonneg_left hprod hγ.le]

end MathlibExt.GraphTheory.RamseyInducedSizes
