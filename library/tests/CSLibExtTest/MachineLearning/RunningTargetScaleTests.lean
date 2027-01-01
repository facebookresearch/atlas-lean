/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RunningTargetScale
public import CSLibExt.MachineLearning.GroupRelativeAdvantage

/-!
# Running normalization of targets tests

* For $b = 1/2$ and $\mu^2 \le \nu$ the bound on the absolute normalized target is $1$, reached by
  the target $2$ after the state $\mu = \nu = 0$: the new mean is $1$, the new second moment $2$,
  the new variance $1$.
* For $b = 1/100$ the first target $1$ after the state $\mu = \nu = 0$ has normalized value
  $\sqrt{99}$, the bound.
* A target equal to the running mean has normalized value $0$.
* With $b = 1/2$, $\mu = 1$, $\nu = 5$ and $y = 5$ the new variance is $6$, which is
  $(1 - b)(\sigma^2 + b(y - \mu)^2)$ with $\sigma^2 = 4$.
* With weights $1/2, 1/4, 1/4$ on the points $2, 0, 0$ the mean is $1$, the variance $1$, and the
  first point reaches the weighted bound; a point of weight $1$ is the mean.
* A standardized value of $G$ data is at most $\sqrt{G - 1}$ in absolute value, and so is the
  group-relative advantage without regularization; the data $1, 0, 0$ reach $\sqrt 2$.
* The layer $2(3x) + 1$ on the real line becomes $4(\frac32 x - \frac12) + 3$ for the statistics
  $\mu' = 3$, $\sigma' = 4$, the only rescaling that keeps the outputs on all of $\mathbb{R}$; on
  the set $\{0\}$ two different layers agree.
* One gradient step of size $\frac1{10}$ on the example $x = 1$, $y = 10$ moves the output at
  $x' = 2$ from $13$ to $\frac{139}{10}$, as the same step on the layer $6x + 1$ without
  normalization does; the derivative in the features is divided by $\sigma'^2 = 16$.
-/

@[expose] public section

namespace Cslib.MachineLearning.RunningTargetScaleTests

open Cslib.MachineLearning.RunningTargetScale
open MathlibExt.Probability.FiniteProbability (expectation variance sampleMean sampleVar
  standardize sampleMean_eq_expectation sampleVar_eq_variance sum_inv_card_eq_one
  sampleMean_eq_sum_div)
open scoped RealInnerProductSpace

/-- **For $b = 1/2$ and a running state with $\mu^2 \le \nu$, a target normalized with the updated
statistics is at most $1$ in absolute value.** For real numbers $\mu$, $\nu$ and $y$ with $\mu^2 \le
\nu$, let $\mu' = \frac12\mu + \frac12 y$, $\nu' = \frac12\nu + \frac12 y^2$ and $\sigma' =
\sqrt{\nu' - \mu'^2}$; then $|y - \mu'|/\sigma' \le 1$, with $t/0 = 0$.

Source: for $\sigma' > 0$, the case $b = 1/2$ of the bound of H. van Hasselt, A. Guez, M. Hessel, V.
Mnih and D. Silver, *Learning values across many orders of magnitude*, NeurIPS 2016 (not read;
unverified); derived here for $\sigma' = 0$. -/
theorem normalized_target_le_one {μ ν : ℝ} (h : μ ^ 2 ≤ ν) (y : ℝ) :
    |y - meanUpdate (1 / 2) μ y| / √(momentUpdate (1 / 2) ν y - meanUpdate (1 / 2) μ y ^ 2) ≤
      1 := by
  have := (normalized_target_le (b := 1 / 2) (by norm_num) (by norm_num) h y).2.1 (by norm_num)
  rwa [show (1 - 1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.sqrt_one] at this

example : meanUpdate (1 / 2) 0 2 = 1 ∧ momentUpdate (1 / 2) 0 2 = 2 ∧
    |2 - meanUpdate (1 / 2) 0 2| / √(momentUpdate (1 / 2) 0 2 - meanUpdate (1 / 2) 0 2 ^ 2) =
      1 := by
  norm_num [meanUpdate, momentUpdate]

example : |1 - meanUpdate (1 / 100) 0 1| /
    √(momentUpdate (1 / 100) 0 1 - meanUpdate (1 / 100) 0 1 ^ 2) = √99 := by
  have := ((normalized_target_le (b := 1 / 100) (μ := 0) (ν := 0) (by norm_num) (by norm_num)
    (by norm_num) 1).2.2 (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  rw [this]
  norm_num

example (b μ ν : ℝ) :
    |μ - meanUpdate b μ μ| / √(momentUpdate b ν μ - meanUpdate b μ μ ^ 2) = 0 := by
  have h : meanUpdate b μ μ = μ := by
    simp only [meanUpdate]
    ring
  rw [h]
  simp

example : momentUpdate (1 / 2) 5 5 - meanUpdate (1 / 2) 1 5 ^ 2 = 6 := by
  rw [(running_variance (1 / 2) 1 5 5).1]
  norm_num

example : momentUpdate (1 / 2) 5 5 - meanUpdate (1 / 2) 1 5 ^ 2 = 6 := by
  norm_num [momentUpdate, meanUpdate]

-- The weights `1/2, 1/4, 1/4` on the points `2, 0, 0`.
private noncomputable def w₃ : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
private noncomputable def x₃ : Fin 3 → ℝ := ![2, 0, 0]

example : expectation w₃ x₃ = 1 ∧ variance w₃ x₃ = 1 := by
  have hm : expectation w₃ x₃ = 1 := by
    norm_num [expectation, w₃, x₃, Fin.sum_univ_three]
  refine ⟨hm, ?_⟩
  rw [MathlibExt.Probability.FiniteProbability.variance, hm]
  norm_num [expectation, w₃, x₃, Fin.sum_univ_three]

example : w₃ 0 * (x₃ 0 - expectation w₃ x₃) ^ 2 = (1 - w₃ 0) * variance w₃ x₃ ∧
    |x₃ 0 - expectation w₃ x₃| = √((1 - w₃ 0) / w₃ 0) * √(variance w₃ x₃) := by
  have hw : ∀ j, 0 ≤ w₃ j := by
    intro j
    fin_cases j <;> norm_num [w₃]
  have hw1 : ∑ j, w₃ j = 1 := by norm_num [w₃, Fin.sum_univ_three]
  have heq := (deviation_of_an_atom hw hw1 x₃ 0).2.1.2 ⟨0, fun j hj _ => by
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl⟩
  refine ⟨heq, ?_⟩
  have hm : expectation w₃ x₃ = 1 := by
    norm_num [expectation, w₃, x₃, Fin.sum_univ_three]
  have hv : variance w₃ x₃ = 1 := by
    rw [MathlibExt.Probability.FiniteProbability.variance, hm]
    norm_num [expectation, w₃, x₃, Fin.sum_univ_three]
  rw [hm, hv]
  norm_num [w₃, x₃]

-- A point of weight `1`: the weights `1, 0` on the points `5, 7`.
example : (![5, 7] : Fin 2 → ℝ) 0 - expectation ![1, 0] ![5, 7] = 0 ∧
    (![1, 0] : Fin 2 → ℝ) 0 * ((![5, 7] : Fin 2 → ℝ) 0 - expectation ![1, 0] ![5, 7]) ^ 2 =
      (1 - (![1, 0] : Fin 2 → ℝ) 0) * variance ![1, 0] ![5, 7] := by
  have hw : ∀ j, 0 ≤ (![1, 0] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j <;> norm_num
  have hw1 : ∑ j, (![1, 0] : Fin 2 → ℝ) j = 1 := by norm_num [Fin.sum_univ_two]
  refine ⟨by norm_num [expectation, Fin.sum_univ_two], ?_⟩
  exact (deviation_of_an_atom hw hw1 ![5, 7] 0).2.1.2 ⟨0, fun j hj hwj => by
    fin_cases j
    · exact absurd rfl hj
    · exact absurd rfl hwj⟩

/-- **For $G \ge 1$ data, a standardized value is at most $\sqrt{G - 1}$ in absolute value.** For
real numbers $r_1, \dots, r_G$ let $\bar r = \frac1G\sum_j r_j$ and $s = \sqrt{\frac1G\sum_j (r_j -
\bar r)^2}$. Every $i$ satisfies $|r_i - \bar r|/s \le \sqrt{G - 1}$, with $t/0 = 0$.

Source: for $s > 0$ the bound is known: P. A. Samuelson, *How Deviant Can You Be?*, Journal of the
American Statistical Association 63 (1968) (not read; unverified); derived here for $s = 0$. -/
theorem abs_standardize_le {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (i : ι) :
    |standardize r i| ≤ √((Fintype.card ι : ℝ) - 1) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h := (deviation_of_an_atom (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (fun _ => inv_nonneg.2 hn.le) sum_inv_card_eq_one r i).2.2 (inv_pos.2 hn)
  rw [← sampleMean_eq_expectation, ← sampleVar_eq_variance,
    show (1 - (Fintype.card ι : ℝ)⁻¹) / (Fintype.card ι : ℝ)⁻¹ = Fintype.card ι - 1 by
      field_simp] at h
  unfold standardize
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (sampleVar r)) with h0 | hpos
  · rw [← h0, div_zero, abs_zero]
    exact Real.sqrt_nonneg _
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact h

/-- **For a group of $G \ge 1$ responses, the group-relative advantage without regularization is at
most $\sqrt{G - 1}$ in absolute value.** For real rewards $r_1, \dots, r_G$ let $\bar r =
\frac1G\sum_j r_j$ and $s = \sqrt{\frac1G\sum_j (r_j - \bar r)^2}$. The advantage $(r_i - \bar r)/s$
has absolute value at most $\sqrt{G - 1}$, with $t/0 = 0$.

Source: for $s > 0$ the bound for standardized values is known: P. A. Samuelson, *How Deviant Can
You Be?*, Journal of the American Statistical Association 63 (1968) (not read; unverified). Derived
here: its application to the group-relative advantage, and the case $s = 0$. -/
theorem abs_groupAdvantage_zero_le {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (i : ι) :
    |GroupRelativeAdvantage.groupAdvantage r 0 i| ≤ √((Fintype.card ι : ℝ) - 1) := by
  rw [GroupRelativeAdvantage.groupAdvantage_zero_eq_standardize]
  exact abs_standardize_le r i

example : standardize (![1, 0, 0] : Fin 3 → ℝ) 0 = √((Fintype.card (Fin 3) : ℝ) - 1) := by
  have hm : sampleMean (![1, 0, 0] : Fin 3 → ℝ) = 1 / 3 := by
    norm_num [sampleMean_eq_sum_div, Fin.sum_univ_three]
  have hv : sampleVar (![1, 0, 0] : Fin 3 → ℝ) = 2 / 9 := by
    norm_num [sampleVar, hm, Fin.sum_univ_three]
  have hs : √(2 / 9 : ℝ) = √2 / 3 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : 0 < √(2 : ℝ) := by positivity
  rw [standardize, hm, hv, hs]
  norm_num
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

example : ∀ x : ℝ, scaledLayer 4 3 ((2 / 4 : ℝ) • (3 : ℝ)) ((2 * 0 + 1 - 3) / 4) x =
    scaledLayer 2 1 (3 : ℝ) 0 x :=
  (rescaled_layer (by norm_num) (3 : ℝ) 0).1

example : (2 / 4 : ℝ) • (3 : ℝ) = 3 / 2 ∧ ((2 * 0 + 1 - 3) / 4 : ℝ) = -1 / 2 := by
  norm_num

example (v d : ℝ) (h : ∀ x : ℝ, scaledLayer 4 3 v d x = scaledLayer 2 1 (3 : ℝ) 0 x) :
    v = 3 / 2 ∧ d = -1 / 2 := by
  have := (rescaled_layer (σ := 2) (μ := 1) (σ' := 4) (μ' := 3) (by norm_num) (3 : ℝ) 0).2
    Set.univ (AffineSubspace.span_univ ℝ ℝ ℝ) v d fun x _ => h x
  norm_num at this ⊢
  exact this

example : scaledLayer 1 0 (1 : ℝ) 0 0 = scaledLayer 1 0 (2 : ℝ) 0 0 ∧
    scaledLayer 1 0 (1 : ℝ) 0 1 ≠ scaledLayer 1 0 (2 : ℝ) 0 1 := by
  norm_num [scaledLayer, Real.inner_apply]

example : scaledLayer (4 : ℝ) 3
    ((3 / 2 : ℝ) - (1 / 10 : ℝ) •
      ∑ _k : Fin 1, (⟪(3 / 2 : ℝ), 1⟫ + -1 / 2 - (10 - 3) / 4) • (1 : ℝ))
    (-1 / 2 - 1 / 10 * ∑ _k : Fin 1, (⟪(3 / 2 : ℝ), 1⟫ + -1 / 2 - (10 - 3) / 4)) 2 =
      139 / 10 := by
  rw [(normalized_step (σ' := 4) (by norm_num) 3 (1 / 10) (fun _ : Fin 1 => (1 : ℝ))
    (fun _ => 10) (3 / 2) (-1 / 2)).2.2 2]
  norm_num [scaledLayer, Real.inner_apply]

example : scaledLayer 1 0
    ((6 : ℝ) - (1 / 10 : ℝ) • ∑ _k : Fin 1, (⟪(6 : ℝ), 1⟫ + 1 - (10 - 0) / 1) • (1 : ℝ))
    (1 - 1 / 10 * ∑ _k : Fin 1, (⟪(6 : ℝ), 1⟫ + 1 - (10 - 0) / 1)) 2 = 139 / 10 := by
  norm_num [scaledLayer, Real.inner_apply]

example : HasFDerivAt (fun z : ℝ => (1 / 2 : ℝ) * (⟪(3 / 2 : ℝ), z⟫ + -1 / 2 - (10 - 3) / 4) ^ 2)
    ((1 / (4 : ℝ) ^ 2) • ((scaledLayer 4 3 (3 / 2 : ℝ) (-1 / 2) 1 - 10) •
      innerSL ℝ ((4 : ℝ) • (3 / 2 : ℝ)))) 1 :=
  (feature_gradient (σ' := 4) (by norm_num) 3 (3 / 2 : ℝ) (-1 / 2) 10 1).2.2

end Cslib.MachineLearning.RunningTargetScaleTests
