/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.ProgressionPhases
import Mathlib.Tactic

/-!
# Uniform progression discrepancy

For a reduced progression modulo the primorial through `w ≥ 1`, the bound `2N/w` holds for all
sufficiently large `N` uniformly on `[0,1]`. Otherwise a sequence avoiding every fixed
rational window contradicts minor frequency cancellation. There is then a threshold `K` giving
the bound `4b'/w` on intervals `[a,b')` with `K ≤ a ≤ b'` in the same frequency range.
-/

open Finset Real Filter
open scoped Topology FourierTransform

namespace MathlibExt.NumberTheory.PrimeClosure

variable {w b : ℕ}

private theorem window (hw : 1 ≤ w) (hb : Reduced (primorial w) b)
    (h : ℕ) (hh : 0 < h) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (N : ℝ) * ‖((θ * h : ℝ) : UnitAddCircle)‖ ≤ B →
      ‖discrepancy (primorial w) b N θ‖ ≤ 2 / (w : ℝ) * N := by
  have hw₀ : (0 : ℝ) < w := by exact_mod_cast (show 0 < w from hw)
  have ht : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Icc (-1 : ℤ) (h + 1), ∀ θ : ℝ,
      |θ - ((j / (h : ℚ) : ℚ) : ℝ)| * N ≤ |B| →
        ‖discrepancy (primorial w) b N θ‖ ≤ 2 / (w : ℝ) * N := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    rw [show 2 / (w : ℝ) = 1 / w + 1 / w by ring]
    exact major_bound hw hb _ (abs_nonneg _) (by positivity)
  filter_upwards [ht] with N hn θ hθ he
  let j := round (θ * h)
  have hj : |θ * h - j| ≤ 1 / 2 := abs_sub_round _
  have h₁ : θ * h ≤ h := mul_le_of_le_one_left (by positivity) hθ.2
  have h₂ : 0 ≤ θ * h := mul_nonneg hθ.1 (by positivity)
  have h₃ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h₄ : (0 : ℝ) < h := by linarith
  have hj' : j ∈ Icc (-1 : ℤ) (h + 1) := by
    rw [mem_Icc]
    exact_mod_cast (show (-1 : ℝ) ≤ j ∧ (j : ℝ) ≤ h + 1 by
      obtain ⟨ha, hb⟩ := abs_le.mp hj
      constructor <;> linarith)
  apply hn j hj' θ
  rw [UnitAddCircle.norm_eq, mul_comm] at he
  push_cast
  rw [← mul_div_cancel_right₀ θ h₄.ne', ← sub_div, abs_div, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) h₃)
    (Nat.cast_nonneg N)).trans (he.trans (le_abs_self _))

/-- For a reduced progression modulo the primorial through `w ≥ 1`,
all sufficiently long prefixes have discrepancy at most `2N/w`
uniformly in the real frequency in `[0,1]`. -/
public theorem uniform_discrepancy (hw : 1 ≤ w) (hb : Reduced (primorial w) b) :
    ∀ᶠ N : ℕ in atTop, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖discrepancy (primorial w) b N θ‖ ≤ 2 / (w : ℝ) * N := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose N hn θ ht hf using h
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hm : Minor atTop N θ := by
    intro d hd
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [hN.eventually (window hw hb d hd B)] with i hi
    exact le_of_not_gt fun he => (hf i).not_ge (hi _ (ht i) he.le)
  have hw₀ : (0 : ℝ) < w := by exact_mod_cast (show 0 < w from hw)
  have hu := Metric.tendsto_nhds.mp (hm.progression hN hb)
    (2 / (w : ℝ)) (by positivity)
  obtain ⟨i, hi, hn⟩ := (hu.and (hN.eventually (eventually_gt_atTop 0))).exists
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ (by positivity)] at hi
  exact (hf i).not_ge hi.le

/-- For a reduced progression modulo the primorial through `w ≥ 1`,
there is `K` such that on every interval `[a,b')` with `K ≤ a ≤ b'`
the discrepancy is at most `4 b'/w` in norm at all frequencies in `[0,1]`. -/
public theorem interval_discrepancy (hw : 1 ≤ w) (hb : Reduced (primorial w) b) :
    ∃ K : ℕ, ∀ a b' : ℕ, K ≤ a → a ≤ b' → ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ n ∈ Ico a b', ((primeWeight (primorial w) b n : ℂ) - 1) * (𝐞 (θ * n) : ℂ)‖ ≤
        4 / (w : ℝ) * b' := by
  obtain ⟨K, hk⟩ := eventually_atTop.mp (uniform_discrepancy hw hb)
  refine ⟨K, fun a b' ha hab θ ht => ?_⟩
  rw [sum_Ico_eq_sub _ hab]
  refine (norm_sub_le ..).trans ((add_le_add (hk b' (ha.trans hab) θ ht)
    (hk a ha θ ht)).trans ?_)
  calc
    _ ≤ 2 / (w : ℝ) * b' + 2 / (w : ℝ) * b' := by gcongr
    _ = _ := by ring

end MathlibExt.NumberTheory.PrimeClosure
