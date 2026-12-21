/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# A lazy discrete power law

Half the mass is at zero. The remaining mass is normalized on the positive integers, not on
all nonnegative integers: zero represents a one-step pause in the walk application.
-/

@[expose] public section

open scoped ENNReal

namespace ProbabilityTheory

/-- **Lazy power-law distribution.** For real exponent `a > 1`, the mass at zero is `1/2` and the
mass at each positive integer `d` is `d⁻ᵃ / (2 ∑_{j≥1} j⁻ᵃ)`.

Sources: Clementi, d'Amore, Giakkoupis and Natale, *Search via Parallel Lévy Walks on ℤ²*,
arXiv:2004.01562v6, Definition 3.3, equation (3). -/
noncomputable def lazyPowerLaw (a : ℝ) (ha : 1 < a) : PMF ℕ := by
  let w (n : ℕ) := ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ a)⁻¹)
  let p := PMF.normalize w (by
    intro h
    have h₀ := (tsum_eq_zero_iff.mp h) 0
    simp at h₀) (by
      have hs := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.mpr ha)
      exact hs.tsum_ofReal_ne_top)
  refine ⟨fun | 0 => 2⁻¹ | n + 1 => (2 : ℝ≥0∞)⁻¹ * p n, ?_⟩
  apply CompleteLattice.summable.hasSum_iff.mpr
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  change (2 : ℝ≥0∞)⁻¹ + (∑' n, (2 : ℝ≥0∞)⁻¹ * p n) = 1
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- For every real exponent `a > 1`, the probability of a zero draw is exactly `1/2`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, (3). -/
@[simp] theorem lazyPowerLaw_zero (a : ℝ) (ha : 1 < a) :
    lazyPowerLaw a ha 0 = (2 : ℝ≥0∞)⁻¹ := rfl

/-- For `a > 1` and natural `n`, the probability of drawing `n + 1` is half its inverse-power
weight divided by the sum of the positive-integer weights.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6, (3). -/
theorem lazyPowerLaw_succ (a : ℝ) (ha : 1 < a) (n : ℕ) :
    lazyPowerLaw a ha (n + 1) = (2 : ℝ≥0∞)⁻¹ *
      (ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) ^ a)⁻¹) /
        ∑' j : ℕ, ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ a)⁻¹)) := rfl

/-- **Power-law tail bounds.** For `a > 1` and a positive natural `m`, put `c = P(d = 1)`.
The probability of drawing a length strictly greater than `m` lies between
`c (m+1)^(1-a)/(a-1)` and `c m^(1-a)/(a-1)`. In particular the power of the tail is `1-a`,
not the point-mass exponent `-a`.

Sources: Clementi et al., *Search via Parallel Lévy Walks on ℤ²*, arXiv:2004.01562v6,
equations (3)–(4) and Lemma A.4; explicit integral-comparison constants derived here. -/
theorem lazyPowerLaw_tail_bounds (a : ℝ) (ha : 1 < a) (m : ℕ) (hm : 0 < m) :
    let p := lazyPowerLaw a ha
    p 1 * ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ (1 - a) / (a - 1)) ≤
      (∑' j : ℕ, p (j + m + 1)) ∧
    (∑' j : ℕ, p (j + m + 1)) ≤ p 1 * ENNReal.ofReal ((m : ℝ) ^ (1 - a) / (a - 1)) := by
  dsimp only
  let f (x : ℝ) := x ^ (-a)
  have hneg : -a < -1 := by linarith
  have hs : Summable (fun j : ℕ => f j) := Real.summable_nat_rpow.mpr hneg
  have anti (s : ℕ) (hs : 0 < s) : AntitoneOn f (Set.Ici (s : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos ((Nat.cast_pos.mpr hs).trans_le hx) hxy (by linarith)
  have pos (s : ℕ) (x : ℝ) (hx : x ∈ Set.Ioi (s : ℝ)) : 0 ≤ f x :=
    Real.rpow_nonneg ((Nat.cast_nonneg s).trans hx.le) _
  have int (s : ℕ) (hs : 0 < s) : (∫ x in Set.Ioi (s : ℝ), f x) =
      (s : ℝ) ^ (1 - a) / (a - 1) := by
    rw [integral_Ioi_rpow_of_lt hneg (Nat.cast_pos.mpr hs), show -a + 1 = 1 - a by ring,
      show 1 - a = -(a - 1) by ring, neg_div_neg_eq]
  have lo := (anti (m + 1) (by omega)).integral_le_tsum_comp_add (m + 1) hs (pos _)
  have hi := (anti m hm).tsum_comp_add_le_integral m
    (integrableOn_Ioi_rpow_of_lt hneg (Nat.cast_pos.mpr hm)) (pos m)
  rw [int (m + 1) (by omega)] at lo
  rw [int m hm] at hi
  have mass (j : ℕ) : lazyPowerLaw a ha (j + 1) =
      lazyPowerLaw a ha 1 * ENNReal.ofReal (f (j + 1 : ℕ)) := by
    change lazyPowerLaw a ha (j + 1) = lazyPowerLaw a ha 1 *
      ENNReal.ofReal (((j + 1 : ℕ) : ℝ) ^ (-a))
    rw [Real.rpow_neg (Nat.cast_nonneg _) a, lazyPowerLaw_succ, lazyPowerLaw_succ a ha 0]
    simp [div_eq_mul_inv, mul_left_comm, mul_comm]
  have eq : (∑' j : ℕ, lazyPowerLaw a ha (j + m + 1)) =
      lazyPowerLaw a ha 1 * ENNReal.ofReal (∑' j : ℕ, f (j + m + 1 : ℕ)) := by
    rw [tsum_congr (fun j : ℕ => mass (j + m)), ENNReal.tsum_mul_left]
    congr 1
    refine (ENNReal.ofReal_tsum_of_nonneg
      (fun j : ℕ => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_).symm
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (m + 1)).2 hs
  rw [eq]
  exact ⟨mul_le_mul_right (ENNReal.ofReal_le_ofReal (by simpa only [Nat.add_assoc] using lo)) _,
    mul_le_mul_right (ENNReal.ofReal_le_ofReal hi) _⟩

end ProbabilityTheory
