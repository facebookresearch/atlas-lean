/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.AMSSketch
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Complexity.FourthMomentTestTails
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourth moment and small-ball bounds for Rademacher sums

The AMS sketch identities give the mean and variance of `S²`. Writing the off-diagonal
sum in the variance as `(∑ i, a i ^ 2) ^ 2 - ∑ i, a i ^ 4` and adding the squared mean
gives the fourth moment of `S`. We then apply the Paley–Zygmund lower bound from
`MathlibExt.Complexity.fourth_moment_test_tails`, taking `t = √(1/2)` for the bound `1/12`.
-/

open Finset MeasureTheory Real MathlibExt.Probability.Streaming.AMS
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [hμ : IsProbabilityMeasure μ]
  [hι : Fintype ι] {ε : ι → Ω → ℝ}

private lemma memLp_sq_rademacher_sum (a : ι → ℝ) (hmeas : ∀ i, AEMeasurable (ε i) μ)
    (hsign : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1) :
    MemLp (fun ω => (∑ i, a i * ε i ω) ^ 2) 2 μ := by
  have hε (i : ι) : MemLp (ε i) ∞ μ := by
    apply MemLp.of_bound (hmeas i).aestronglyMeasurable 1
    filter_upwards [hsign i] with ω hω
    rcases hω with h | h <;> simp [h]
  have hS : MemLp (fun ω => ∑ i, a i * ε i ω) ∞ μ :=
    memLp_finsetSum univ fun i _ => (hε i).const_mul (a i)
  simp only [sq]
  exact (hS.mul hS : MemLp _ ∞ μ).mono_exponent le_top

/-- **Second and fourth moments of a Rademacher sum.** On a probability space let
$\varepsilon_i$ be a finite family of almost everywhere measurable real random variables,
each of mean zero and almost surely equal to $1$ or $-1$. Suppose every subfamily of at
most four signs is independent. For real coefficients $a_i$, set $S=\sum_i a_i\varepsilon_i$
and $V=\sum_i a_i^2$. The second moment of $S$ is $V$ and its fourth moment is
$3V^2-2\sum_i a_i^4$, at most three times the square of its second moment. This includes
the empty family and zero coefficients. -/
public theorem rademacher_sum_fourth_moment (a : ι → ℝ) (hmeas : ∀ i, AEMeasurable (ε i) μ)
    (hsign : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1) (hmean : ∀ i, μ[ε i] = 0)
    (hind : FourWiseIndependent ε μ) :
    let S := fun ω => ∑ i, a i * ε i ω
    let V := ∑ i, a i ^ 2
    (∫ ω, S ω ^ 2 ∂μ) = V ∧
      (∫ ω, S ω ^ 4 ∂μ) = 3 * V ^ 2 - 2 * ∑ i, a i ^ 4 ∧
      (∫ ω, S ω ^ 4 ∂μ) ≤ 3 * (∫ ω, S ω ^ 2 ∂μ) ^ 2 := by
  classical
  intro S V
  -- The AMS identities use measurable representatives taking sign values everywhere.
  choose δ hm hr heq using fun i => (hmeas i).exists_ae_eq_range_subset
    (t := {x | x = 1 ∨ x = -1}) (hsign i) ⟨1, Or.inl rfl⟩
  have hs (i : ι) (ω : Ω) : δ i ω = 1 ∨ δ i ω = -1 := hr i ⟨ω, rfl⟩
  have hz (i : ι) : μ[δ i] = 0 := (integral_congr_ae (heq i)).symm.trans (hmean i)
  have hi : FourWiseIndependent δ μ := fun s h =>
    (hind s h).congr fun i => heq i
  have hsq : (fun ω => S ω ^ 2) =ᵐ[μ] fun ω => (∑ i, a i * δ i ω) ^ 2 := by
    filter_upwards [ae_all_iff.mpr heq] with ω hω
    simp only [S, hω]
  have h₂ : (∫ ω, S ω ^ 2 ∂μ) = V :=
    (integral_congr_ae hsq).trans (integral_sq_weightedSum hm hs hz hi a)
  have hv := (variance_congr hsq).trans (variance_sq_weightedSum hm hs hz hi a)
  rw [variance_eq_sub (memLp_sq_rademacher_sum a hmeas hsign)] at hv
  change (∫ ω, (S ω ^ 2) ^ 2 ∂μ) - (∫ ω, S ω ^ 2 ∂μ) ^ 2 = _ at hv
  rw [h₂] at hv
  simp only [← pow_mul] at hv
  have hdiag : (∑ i, ∑ j ∈ univ.erase i, a i ^ 2 * a j ^ 2) + ∑ i, a i ^ 4 = V ^ 2 := by
    unfold V
    rw [← sum_add_distrib, sq, sum_mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring]
    exact sum_erase_add univ (fun j => a i ^ 2 * a j ^ 2) hi
  have h₄ : (∫ ω, S ω ^ 4 ∂μ) = 3 * V ^ 2 - 2 * ∑ i, a i ^ 4 := by
    linarith only [hv, hdiag]
  refine ⟨h₂, h₄, ?_⟩
  rw [h₂, h₄]
  exact sub_le_self _ (by positivity)

/-- **Small-ball bounds for a Rademacher sum.** Let $S=\sum_i a_i\varepsilon_i$ on a
probability space, with finitely many real coefficients satisfying $\sum_i a_i^2>0$.
Each sign $\varepsilon_i$ is almost everywhere measurable, has mean zero and takes values
in $\{-1,1\}$ almost surely. Suppose every subfamily of at most four signs is independent.
For $m=\mathbb E[S^2]$, the probability that $S^2\ge m/2$ is at least $1/12$. For every
real $0\le t\le1$, the probability that $|S|>t\sqrt m$ is at least $(1-t^2)^2/3$. -/
public theorem rademacher_sum_small_ball (a : ι → ℝ) (hmeas : ∀ i, AEMeasurable (ε i) μ)
    (hsign : ∀ i, ∀ᵐ ω ∂μ, ε i ω = 1 ∨ ε i ω = -1) (hmean : ∀ i, μ[ε i] = 0)
    (hind : FourWiseIndependent ε μ) (ha : 0 < ∑ i, a i ^ 2) :
    let S := fun ω => ∑ i, a i * ε i ω
    let m := ∫ ω, S ω ^ 2 ∂μ
    1 / 12 ≤ μ.real {ω | m / 2 ≤ S ω ^ 2} ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t ^ 2) ^ 2 / 3 ≤ μ.real {ω | t * √m < |S ω|} := by
  intro S m
  obtain ⟨h₂, -, h₄⟩ := rademacher_sum_fourth_moment a hmeas hsign hmean hind
  have hm : 0 < m := ha.trans_eq h₂.symm
  have lower := (MathlibExt.Complexity.fourth_moment_test_tails μ S
    (memLp_sq_rademacher_sum a hmeas hsign) 3 (by norm_num) hm h₄).2
  refine ⟨?_, fun t ht => lower ⟨t, ht⟩⟩
  have hhalf : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  calc
    1 / 12 = (1 - √(1 / 2 : ℝ) ^ 2) ^ 2 / 3 := by rw [hhalf]; norm_num
    _ ≤ μ.real {ω | √(1 / 2 : ℝ) * √m < |S ω|} :=
      lower ⟨_, sqrt_nonneg _, sqrt_le_one.mpr (by norm_num)⟩
    _ ≤ μ.real {ω | m / 2 ≤ S ω ^ 2} := by
      refine measureReal_mono ?_
      intro ω hω
      have h := (sq_lt_sq₀ (mul_nonneg (sqrt_nonneg (1 / 2)) (sqrt_nonneg m))
        (abs_nonneg (S ω))).mpr hω
      rw [mul_pow, hhalf, sq_sqrt hm.le, sq_abs, one_div, inv_mul_eq_div] at h
      exact h.le

end ProbabilityTheory
