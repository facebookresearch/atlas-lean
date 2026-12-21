/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialDensityOne
import Mathlib.Data.Nat.Sqrt

/-!
# Tests of the integer density-one sheaf theorem

Removing the nonnegative squares leaves a density-one set with infinite complement.
The points `-3` and `-1` in that set detect an obstruction to local interpolation.
-/

open Filter Topology MetaMathlibExt

private theorem squareComplement_densityOne :
    let U := (Set.range fun n : ℕ ↦ (n : ℤ) ^ 2)ᶜ
    Tendsto (fun x : ℕ ↦ ((U ∩ Set.Icc (-(x : ℤ)) x).ncard : ℝ) / (2 * x + 1)) atTop (𝓝 1) := by
  let Q := Set.range fun n : ℕ ↦ (n : ℤ) ^ 2
  let I (x : ℕ) := Set.Icc (-(x : ℤ)) x
  have bound (x : ℕ) : ((I x ∩ Q).ncard : ℝ) ≤ √(x : ℝ) + 1 := by
    let R := Finset.range (x.sqrt + 1)
    have sub : I x ∩ Q ⊆ (fun n : ℕ ↦ (n : ℤ) ^ 2) '' (R : Set ℕ) := by
      rintro _ ⟨hz, n, rfl⟩
      have hz' : (n : ℤ) ^ 2 ≤ x := hz.2
      have hn : n ^ 2 ≤ x := by exact_mod_cast hz'
      exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hn)), rfl⟩
    have h := (Set.ncard_le_ncard sub (R.finite_toSet.image _)).trans
      (Set.ncard_image_le R.finite_toSet)
    have hc : (I x ∩ Q).ncard ≤ x.sqrt + 1 := by
      simpa only [Set.ncard_coe_finset, R, Finset.card_range] using h
    have hs : (x.sqrt : ℝ) ≤ √(x : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' x)
    exact (show ((I x ∩ Q).ncard : ℝ) ≤ x.sqrt + 1 by exact_mod_cast hc).trans (by linarith)
  have hroot : Tendsto (fun x : ℕ ↦ √(x : ℝ) / x) atTop (𝓝 0) := by
    simpa only [Real.sqrt_div_self, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hzero : Tendsto (fun x : ℕ ↦ ((I x ∩ Q).ncard : ℝ) / (2 * x + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun x ↦ by positivity) ?_
      (by simpa only [zero_add] using hroot.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
    filter_upwards [eventually_gt_atTop 0] with x hx
    change _ ≤ √(x : ℝ) / x + 1 / x
    rw [← add_div]
    exact div_le_div₀ (by positivity) (bound x) (by positivity) (by linarith : (x : ℝ) ≤ 2 * x + 1)
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub hzero using 1
  · funext x
    have hcard : (I x).ncard = 2 * x + 1 := by
      simp only [I, ← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
      omega
    have hsum := (Set.ncard_inter_add_ncard_sdiff_eq_ncard (I x) Q (Set.finite_Icc ..)).trans hcard
    have he : Qᶜ ∩ I x = I x \ Q := Set.ext fun _ ↦ and_comm
    change ((Qᶜ ∩ I x).ncard : ℝ) / _ = _
    rw [he, eq_sub_iff_add_eq, ← add_div, div_eq_iff (by positivity)]
    rw [one_mul, add_comm]
    exact_mod_cast hsum
  · simp

-- The complement is infinite, and the domain contains negative integers. Thus neither
-- a cofinite-domain nor a positive-integer gluing theorem covers this example.
example : (Set.range fun n : ℕ ↦ (n : ℤ) ^ 2).Infinite := by
  apply Set.infinite_range_of_injective
  intro i j h
  change (i : ℤ) ^ 2 = (j : ℤ) ^ 2 at h
  apply Nat.pow_left_inj (by decide : 2 ≠ 0) |>.mp
  exact_mod_cast h

-- Local patches for these data would glue to a global interpolant at -3 and -1.
-- Its values would differ by one at arguments differing by two, which is impossible.
example :
    let U := (Set.range fun n : ℕ ↦ (n : ℤ) ^ 2)ᶜ
    let f := fun z : ℤ ↦ if z = -1 then (1 : ℤ) else 0
    ¬ ∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧
      Tendsto (fun x : ℕ ↦ ((W ∩ Set.Icc (-(x : ℤ)) x).ncard : ℝ) / (2 * x + 1)) atTop (𝓝 1) ∧
      W.domRestrict f ∈ lipSubring W := by
  dsimp only
  let U := (Set.range fun n : ℕ ↦ (n : ℤ) ^ 2)ᶜ
  let f := fun z : ℤ ↦ if z = -1 then (1 : ℤ) else 0
  intro hlocal
  have hf := (lip_sheaf_densityOne_int U squareComplement_densityOne f).mp hlocal
  have neg_mem {z : ℤ} (hz : z < 0) : z ∈ U := by
    rintro ⟨n, rfl⟩
    exact (not_lt_of_ge (sq_nonneg (n : ℤ))) hz
  let a : U := ⟨-3, neg_mem (by decide)⟩
  let b : U := ⟨-1, neg_mem (by decide)⟩
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf {a, b}
  have ha : p.eval (-3) = 0 := by simpa [a, f, Set.domRestrict] using hp a (by simp)
  have hb : p.eval (-1) = 1 := by simpa [b, f, Set.domRestrict] using hp b (by simp)
  have hd := Polynomial.sub_dvd_eval_sub (-1 : ℤ) (-3) p
  rw [ha, hb] at hd
  norm_num at hd
