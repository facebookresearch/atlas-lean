/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BinomialMoments
import Mathlib.Tactic

/-!
# Expected size of the smaller class of a fair split

Count the successes and the failures among $k$ independent fair trials. The smaller count
has mean at least $k/4$ once $k≥2$. This is an expectation bound, not a tail estimate.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §15.6.3, Claim 15.6.10, p. 283. The full equality characterization
is proved here.
-/

namespace ProbabilityTheory

open MeasureTheory
open scoped unitInterval

local notation "half" => (⟨1 / 2, by constructor <;> norm_num⟩ : I)

private noncomputable def smallerMean (k : ℕ) : ℝ :=
  ∫ x, min x (k - x) ∂Bin(ℝ, k, half)

private theorem small_values : smallerMean 2 = 1 / 2 ∧ smallerMean 3 = 3 / 4 ∧
    smallerMean 4 = 5 / 4 := by
  norm_num [smallerMean, integral_map_cast_binomial, ← Nat.range_succ_eq_Iic,
    Finset.sum_range_succ, Nat.choose, min_def, smul_eq_mul]

private theorem quarter_lt_smallerMean {k : ℕ} (hk : 5 ≤ k) : (k : ℝ) / 4 < smallerMean k := by
  let μ := Bin(ℝ, k, half)
  let d (x : ℝ) := |x - (k : ℝ) / 2|
  have hmean : ∫ x, x ∂μ = (k : ℝ) / 2 := by
    have h := integral_of_hasLaw_binomial (n := k) (p := half) HasLaw.id
    change (∫ x, x ∂μ) = (1 / 2 : ℝ) * k at h
    linarith
  have hvar := variance_id_map_cast_binomial (n := k) (p := half)
  rw [variance_eq_integral aemeasurable_id] at hvar
  change (∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ) = (k : ℝ) * (1 / 2) * (1 - 1 / 2) at hvar
  rw [hmean] at hvar
  have hsq : ∫ x, d x ^ 2 ∂μ = (k : ℝ) / 4 := by
    simp only [d, sq_abs]
    rw [hvar]
    ring
  have hm : MemLp d 2 μ := (memLp_two_iff_integrable_sq (by dsimp [d]; fun_prop)).2
    (integrable_map_cast_binomial _)
  have h := variance_nonneg d μ
  rw [variance_eq_sub hm] at h
  change 0 ≤ (∫ x, d x ^ 2 ∂μ) - (∫ x, d x ∂μ) ^ 2 at h
  rw [hsq] at h
  have hk' : (4 : ℝ) < k := by exact_mod_cast (show 4 < k by omega)
  have habs : (∫ x, d x ∂μ) < (k : ℝ) / 4 := by
    by_contra! hge
    nlinarith [mul_self_le_mul_self (show 0 ≤ (k : ℝ) / 4 by positivity) hge,
      mul_pos (show 0 < (k : ℝ) by positivity) (sub_pos.mpr hk')]
  have hmin (x : ℝ) : min x (k - x) = (k : ℝ) / 2 - d x := by
    dsimp only [d]
    rcases le_total x (k - x) with hx | hx
    · rw [min_eq_left hx, abs_of_nonpos (by linarith : x - k / 2 ≤ 0)]; ring
    · rw [min_eq_right hx, abs_of_nonneg (by linarith : 0 ≤ x - k / 2)]; ring
  change (k : ℝ) / 4 < ∫ x, min x (k - x) ∂μ
  simp_rw [hmin]
  rw [integral_sub (integrable_const _) (integrable_map_cast_binomial _), integral_const]
  simpa [μ] using (show (k : ℝ) / 4 < k / 2 - ∫ x, d x ∂μ by linarith)

/-- **Sharp quarter bound for a fair binomial split.** If $X$ counts successes among $k≥2$
fair independent trials, the expected smaller count is at least $k/4$. It attains that value
precisely at $k=2$ and $k=3$; every larger trial count gives a strict inequality.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016 text, §15.6.3, Claim 15.6.10, p. 283, for the bound and its two small
equality cases. The converse equality statement is proved here. -/
public theorem integral_min_sub_of_hasLaw_fair_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k : ℕ} (hk : 2 ≤ k) (hX : HasLaw X Bin(ℝ, k, half) P) :
    (k : ℝ) / 4 ≤ ∫ ω, min (X ω) (k - X ω) ∂P ∧
      ((∫ ω, min (X ω) (k - X ω) ∂P) = (k : ℝ) / 4 ↔ k = 2 ∨ k = 3) := by
  have h : (∫ ω, min (X ω) (k - X ω) ∂P) = smallerMean k :=
    hX.integral_comp (f := fun x : ℝ => min x (k - x)) (by fun_prop)
  rw [h]
  rcases lt_or_ge k 5 with hlt | hge
  · interval_cases k <;> norm_num [small_values.1, small_values.2.1, small_values.2.2]
  · have hgt := quarter_lt_smallerMean hge
    exact ⟨hgt.le, iff_of_false hgt.ne' (by omega)⟩

end ProbabilityTheory
