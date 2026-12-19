/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CountableRenyiDivergence
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.ProbabilityMassFunction.Monad

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.InformationTheory.RenyiDivergence

namespace MathlibExtTest.InformationTheory.CountableRenyiDivergence

/-- **Singular point masses.** At order two, the Rényi moment of the point mass at `0 : ℕ`
relative to the point mass at `1` is infinite.

Source: derived here. -/
example : renyiMoment (PMF.pure (0 : ℕ)).toMeasure (PMF.pure 1).toMeasure 2 = ∞ := by
  rw [renyiMoment_toMeasure_eq_tsum _ _ (by norm_num)]
  apply top_unique
  simp [PMF.pure_apply]

-- Support restriction without inclusion drops the entire moment of these distinct point masses.
example : (∑' x : (PMF.pure (1 : ℕ)).support,
    (PMF.pure (0 : ℕ)) x ^ (2 : ℝ) / (PMF.pure (1 : ℕ)) x ^ ((2 : ℝ) - 1)) = 0 := by
  calc
    _ = ∑' _ : (PMF.pure (1 : ℕ)).support, (0 : ℝ≥0∞) := by
      refine tsum_congr fun x => ?_
      have hx : (x : ℕ) = 1 := by
        by_contra hn
        exact (((PMF.pure (1 : ℕ)).mem_support_iff x).mp x.property) (PMF.pure_apply_of_ne _ _ hn)
      norm_num [hx, PMF.pure_apply]
    _ = 0 := by simp

-- With inclusion the support formula applies even on the uncountable Borel space ℝ.
example (p q : PMF ℝ) (hs : p.support ⊆ q.support) :
    renyiMoment p.toMeasure q.toMeasure 2 = ∑' x : q.support, p x ^ (2 : ℝ) / q x := by
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] using
    renyiMoment_toMeasure_eq_tsum_support hs (by norm_num : (1 : ℝ) < 2)

/-- **Geometric probability mass function.** For `p ∈ [0, 1]`, `geometricLaw p` is the PMF
on `ℕ` obtained from `geometricMeasure p` by `toPMF`.

Source: derived here from Mathlib's geometric measure. -/
private noncomputable abbrev geometricLaw (p : unitInterval) : PMF ℕ := (geometricMeasure p).toPMF

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev threeQuarters : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

private lemma half_ne_zero : half ≠ 0 :=
  fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0) (congrArg Subtype.val h)

private lemma threeQuarters_ne_zero : threeQuarters ≠ 0 :=
  fun h => (by norm_num : (3 / 4 : ℝ) ≠ 0) (congrArg Subtype.val h)

private lemma geometric_term (n : ℕ) : geometricLaw half n *
    (geometricLaw half n / geometricLaw threeQuarters n) = ENNReal.ofReal (1 / 3) := by
  have h (r : unitInterval) (hr : r ≠ 0) : geometricLaw r n =
      ENNReal.ofReal ((1 - (r : ℝ)) ^ n * r) := geometricMeasure_singleton hr n
  rw [h half half_ne_zero, h threeQuarters threeQuarters_ne_zero]
  change ENNReal.ofReal ((1 - 1 / 2 : ℝ) ^ n * (1 / 2)) *
    (ENNReal.ofReal ((1 - 1 / 2 : ℝ) ^ n * (1 / 2)) /
      ENNReal.ofReal ((1 - 3 / 4 : ℝ) ^ n * (3 / 4))) = _
  norm_num only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num]
  rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2 n, pow_mul]
  field_simp
  ring

/-- **Infinite divergence without a singular atom.** The geometric law of parameter `1/2`
is absolutely continuous with respect to the geometric law of parameter `3/4`, yet its
order-two Rényi divergence from that law is `⊤`.

Source: derived here. -/
example : (geometricLaw half).toMeasure ≪ (geometricLaw threeQuarters).toMeasure ∧
    renyiDiv (geometricLaw half).toMeasure (geometricLaw threeQuarters).toMeasure 2 = ⊤ := by
  constructor
  · apply PMF.toMeasure_absolutelyContinuous_iff.mpr
    intro n _
    apply ((geometricLaw threeQuarters).mem_support_iff n).mpr
    change geometricMeasure threeQuarters {n} ≠ 0
    rw [geometricMeasure_singleton threeQuarters_ne_zero]
    exact (ENNReal.ofReal_pos.mpr (geometricMeasure_pos threeQuarters_ne_zero
      (fun h => (by norm_num : (3 / 4 : ℝ) ≠ 1) (congrArg Subtype.val h)) n)).ne'
  · rw [renyiDiv_toMeasure_eq_log_tsum _ _ (by norm_num : (1 : ℝ) < 2)]
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, inv_one, EReal.coe_one,
      one_mul, geometric_term]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num : ENNReal.ofReal (1 / 3) ≠ 0),
      ENNReal.log_top]

/-- **Moment of a point mass relative to itself.** At order two, the Rényi moment of the
point mass at `0 : ℕ` relative to itself is one.

Source: derived here. -/
example : renyiMoment (PMF.pure (0 : ℕ)).toMeasure (PMF.pure 0).toMeasure 2 = 1 := by
  rw [renyiMoment_toMeasure_eq_tsum _ _ (by norm_num : (1 : ℝ) < 2),
    tsum_eq_single 0 (fun n hn => by simp [PMF.pure_apply_of_ne _ _ hn])]
  simp [PMF.pure_apply]

end MathlibExtTest.InformationTheory.CountableRenyiDivergence
