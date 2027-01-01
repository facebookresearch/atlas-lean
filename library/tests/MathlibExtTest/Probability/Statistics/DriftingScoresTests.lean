/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.DriftingScores

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Probability.Statistics.DriftingScores BooleanCube

namespace MathlibExtTest.Probability.Statistics.DriftingScores

/-- With one score of each answer, the block order and the alternating order both have the
drift contribution $d_0 - d_1$. -/
theorem one_pair (d : ℕ → ℝ) :
    differenceEstimate 1 (blockOrder 1) d = d 0 - d 1 ∧
    differenceEstimate 1 alternatingOrder d = d 0 - d 1 := by
  constructor <;> simp [differenceEstimate, blockOrder, alternatingOrder, cubeVal,
    sum_range_succ] <;> ring

/-- With two scores of each answer and the linear drift $d_t = a + \delta t$, the block order
has the drift contribution $-2\delta$, the alternating order $-\delta$ and the mirrored order
$0$. -/
theorem linear_n2 (a δ : ℝ) :
    differenceEstimate 2 (blockOrder 2) (fun t => a + δ * t) = -(2 * δ) ∧
    differenceEstimate 2 alternatingOrder (fun t => a + δ * t) = -δ ∧
    differenceEstimate 2 mirroredOrder (fun t => a + δ * t) = 0 := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩ := three_orders 2 a δ
  exact ⟨by simpa using h1, h2 (by norm_num), by rw [h3.2]; simp⟩

/-- With two scores of each answer the mirrored order $A\,B\,B\,A$ has the drift contribution
$2$ under the drift $d_t = t^2$. -/
theorem mirrored_quadratic :
    differenceEstimate 2 mirroredOrder (fun t => (t : ℝ) ^ 2) = 2 := by
  simp [differenceEstimate, mirroredOrder, cubeVal, sum_range_succ]
  norm_num

/-- A jump $J$ of the drift between the times $1$ and $2$, with two scores of each answer: the
total variation is $|J|$, the block order has the drift contribution $-J$ and the alternating
order the drift contribution $0$. With three scores of each answer and the jump between the
times $2$ and $3$, the alternating order has the drift contribution $-J/3$. -/
theorem jump_in_middle (J : ℝ) :
    ∑ t ∈ range 3, |(if 2 ≤ t + 1 then J else 0) - (if 2 ≤ t then J else 0)| = |J| ∧
    differenceEstimate 2 (blockOrder 2) (fun t => if 2 ≤ t then J else 0) = -J ∧
    differenceEstimate 2 alternatingOrder (fun t => if 2 ≤ t then J else 0) = 0 ∧
    differenceEstimate 3 alternatingOrder (fun t => if 3 ≤ t then J else 0) = -J / 3 := by
  obtain ⟨h1, h2⟩ := (total_variation_bound (n := 2)).2 (by norm_num) J
  refine ⟨by simpa using h2, h1, ?_, ?_⟩
  · simp [differenceEstimate, alternatingOrder, cubeVal, sum_range_succ]
  · simp [differenceEstimate, alternatingOrder, cubeVal, sum_range_succ]

/-- With zero drift the drift contribution is $0$ for every order and every $n$. -/
theorem no_drift (n : ℕ) (y : ℕ → Bool) : differenceEstimate n y (fun _ => 0) = 0 := by
  simp [differenceEstimate]

/-- The integral of a function of $2$ independent fair coins is the mean of its $4$ values. -/
@[nolint docBlame]
theorem integral_two_coins (f : (Fin 2 → Bool) → ℝ) :
    ∫ x, f x ∂(fairLaw (Fin 2)) =
      (∑ a : Bool, ∑ b : Bool, f ((piFinTwoEquiv fun _ => Bool).symm (a, b))) / 4 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [fairLaw_eq_uniformOn, Measure.real, uniformOn_univ, Measure.count_singleton,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, ← Fintype.sum_prod_type', sum_div]
  refine sum_congr rfl fun p _ => ?_
  norm_num
  ring

/-- Two independent signs $\pm 1$, from $2$ independent fair coins, at the times $0$ and $1$,
and $0$ at the later times. -/
@[nolint docBlame]
noncomputable def signNoise (t : ℕ) (x : Fin 2 → Bool) : ℝ :=
  if t = 0 then cubeVal (x 0) else if t = 1 then cubeVal (x 1) else 0

/-- The independent signs from $2$ independent fair coins are square integrable, have the mean
$0$ and the variance $1$, and are uncorrelated. -/
@[nolint docBlame]
theorem signNoise_moments :
    (∀ t < 2 * 1, MemLp (signNoise t) 2 (fairLaw (Fin 2))) ∧
    (∀ t < 2 * 1, ∫ x, signNoise t x ∂(fairLaw (Fin 2)) = 0) ∧
    (∀ j < 2 * 1, ∀ k < 2 * 1, ∫ x, signNoise j x * signNoise k x ∂(fairLaw (Fin 2)) =
      if j = k then (1 : ℝ) ^ 2 else 0) := by
  refine ⟨fun t _ => MemLp.of_discrete, fun t ht => ?_, fun j hj k hk => ?_⟩
  · rw [integral_two_coins]
    interval_cases t <;> simp [signNoise, cubeVal]
  · rw [integral_two_coins]
    interval_cases j <;> interval_cases k <;> simp [signNoise, cubeVal] <;> norm_num

/-- For one score of each answer, scored $A$ then $B$, with independent signs $\pm 1$ as
noises, the estimate has the mean $m(A) - m(B) + d_0 - d_1$ and the variance $2$. -/
theorem one_pair_with_signs (m : Bool → ℝ) (d : ℕ → ℝ) :
    ∫ x, differenceEstimate 1 alternatingOrder
        (driftingScores m alternatingOrder d fun t => signNoise t x) ∂(fairLaw (Fin 2)) =
      m true - m false + (d 0 - d 1) ∧
    Var[fun x => differenceEstimate 1 alternatingOrder
        (driftingScores m alternatingOrder d fun t => signNoise t x); fairLaw (Fin 2)] = 2 := by
  obtain ⟨h2, h0, hcov⟩ := signNoise_moments
  have hy : #{t ∈ range (2 * 1) | alternatingOrder t} = 1 := (three_orders 1 0 0).2.1.1
  obtain ⟨hE, hV⟩ := fixed_order (le_refl 1) hy m d h2 h0 hcov
  refine ⟨by rw [hE, (one_pair d).2], by rw [hV]; norm_num⟩

/-- With two scores of each answer, independent fair coins, one in each pair, no noise and the
linear drift $d_t = t$, the estimate has the mean $m(A) - m(B)$ and the variance $1/2$, while
the alternating order has the drift contribution $-1$. -/
theorem coins_linear_n2 (m : Bool → ℝ) :
    ∫ c, differenceEstimate 2 (coinOrder c)
        (driftingScores m (coinOrder c) (fun t => (t : ℝ)) fun _ => 0) ∂(fairLaw (Fin 2)) =
      m true - m false ∧
    Var[fun c => differenceEstimate 2 (coinOrder c)
        (driftingScores m (coinOrder c) (fun t => (t : ℝ)) fun _ => 0); fairLaw (Fin 2)] =
      1 / 2 ∧
    differenceEstimate 2 alternatingOrder (fun t => (t : ℝ)) = -1 := by
  obtain ⟨hE, hV⟩ := coin_in_every_pair (μ := fairLaw (Fin 2)) (ε := fun _ _ => (0 : ℝ))
    (σ := 0) (by norm_num) m (fun t => (t : ℝ)) HasLaw.id (indepFun_const_right _ _)
    (fun _ _ => MemLp.zero) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
  refine ⟨hE, ?_, ?_⟩
  · convert hV using 1
    simp
    norm_num
  · simpa using (linear_n2 0 1).2.1

/-- With one score of each answer, a fair coin for the order, independent of the independent
signs $\pm 1$ that are the noises, and any drift, the estimate has the mean $m(A) - m(B)$ and
the variance $2 + (d_0 - d_1)^2$. -/
theorem coin_one_pair_with_signs (m : Bool → ℝ) (d : ℕ → ℝ) :
    ∫ ω, differenceEstimate 1 (coinOrder ω.1)
        (driftingScores m (coinOrder ω.1) d fun t => signNoise t ω.2)
        ∂((fairLaw (Fin 1)).prod (fairLaw (Fin 2))) = m true - m false ∧
    Var[fun ω => differenceEstimate 1 (coinOrder ω.1)
        (driftingScores m (coinOrder ω.1) d fun t => signNoise t ω.2);
        (fairLaw (Fin 1)).prod (fairLaw (Fin 2))] = 2 + (d 0 - d 1) ^ 2 := by
  obtain ⟨h2, h0, hcov⟩ := signNoise_moments
  have hsnd : HasLaw (fun ω : (Fin 1 → Bool) × (Fin 2 → Bool) => ω.2) (fairLaw (Fin 2))
      ((fairLaw (Fin 1)).prod (fairLaw (Fin 2))) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hfst : HasLaw (fun ω : (Fin 1 → Bool) × (Fin 2 → Bool) => ω.1) (fairLaw (Fin 1))
      ((fairLaw (Fin 1)).prod (fairLaw (Fin 2))) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hg : Measurable (fun (x : Fin 2 → Bool) (t : ℕ) => signNoise t x) :=
    measurable_of_countable _
  have hind := indepFun_prod (μ := fairLaw (Fin 1)) (ν := fairLaw (Fin 2)) measurable_id hg
  obtain ⟨hE, hV⟩ := coin_in_every_pair (ε := fun t ω => signNoise t ω.2) (σ := 1)
    (le_refl 1) m d hfst hind
    (fun t ht => (h2 t ht).comp_measurePreserving ⟨measurable_snd, hsnd.map_eq⟩)
    (fun t ht => by
      rw [← h0 t ht]
      exact hsnd.integral_comp (f := signNoise t) (measurable_of_countable _).aestronglyMeasurable)
    (fun j hj k hk => by
      rw [← hcov j hj k hk]
      exact hsnd.integral_comp (f := fun x => signNoise j x * signNoise k x)
        (measurable_of_countable _).aestronglyMeasurable)
  refine ⟨hE, ?_⟩
  rw [hV]
  simp

/-- The order $B\,A\,A\,B$ on the times $0, \dots, 3$. -/
@[nolint docBlame]
def mixedOrder (t : ℕ) : Bool := decide (t = 1 ∨ t = 2)

/-- The drift $0, 1, 2, 1$ on the times $0, \dots, 3$, and $1$ later. -/
@[nolint docBlame]
noncomputable def bentDrift (t : ℕ) : ℝ := if t = 0 then 0 else if t = 2 then 2 else 1

/-- The order $B\,A\,A\,B$ scores one of each answer in each pair: with the drift $0, 1, 2, 1$ it
gives $A$ twice, its drift contribution is $1$, the absolute changes of the drift inside the pairs
sum to $2$ and its total variation is $3$; the consecutive drifts differ by at most $1$, and the
bound $1$ is reached. -/
theorem mixed_pair_order :
    #{t ∈ range (2 * 2) | mixedOrder t} = 2 ∧
    differenceEstimate 2 mixedOrder bentDrift = 1 ∧
    ∑ i ∈ range 2, |bentDrift (2 * i + 1) - bentDrift (2 * i)| = 2 ∧
    ∑ t ∈ range (2 * 2 - 1), |bentDrift (t + 1) - bentDrift t| = 3 ∧
    |differenceEstimate 2 mixedOrder bentDrift| ≤ 1 := by
  have hy : ∀ i < 2, mixedOrder (2 * i + 1) = !mixedOrder (2 * i) := by
    intro i hi
    interval_cases i <;> decide
  obtain ⟨hc, hb, -, -, hη⟩ := pair_orders hy bentDrift
  have hb1 : differenceEstimate 2 mixedOrder bentDrift = 1 := by
    rw [hb]
    norm_num [sum_range_succ, mixedOrder, bentDrift, cubeVal]
  refine ⟨hc, hb1, ?_, ?_, hη (by norm_num) 1 fun t ht => ?_⟩
  · norm_num [sum_range_succ, bentDrift]
  · norm_num [sum_range_succ, bentDrift]
  · have : t < 3 := by omega
    interval_cases t <;> norm_num [bentDrift]

/-- The bound by the total variation for the order $B\,A\,A\,B$, which does not score all of
one answer first, and the drift $0, 1, 2, 1$: the drift contribution $1$ is at most the total
variation $3$. -/
theorem variation_bound_nonblock :
    |differenceEstimate 2 mixedOrder bentDrift| ≤
      ∑ t ∈ range (2 * 2 - 1), |bentDrift (t + 1) - bentDrift t| :=
  (total_variation_bound (n := 2)).1 mixedOrder mixed_pair_order.1 bentDrift

/-- With no pair, $n = 0$, the estimate and the total variation of the drift are $0$. -/
theorem zero_pairs (y : ℕ → Bool) (x d : ℕ → ℝ) :
    differenceEstimate 0 y x = 0 ∧ ∑ t ∈ range (2 * 0 - 1), |d (t + 1) - d t| = 0 := by
  simp [differenceEstimate]

/-- With three scores of each answer and the linear drift $d_t = a + \delta t$, the mirrored
order gives $A$ three times and has the drift contribution $-\delta/3$. -/
theorem mirrored_odd_linear (a δ : ℝ) :
    #{t ∈ range (2 * 3) | mirroredOrder t} = 3 ∧
    differenceEstimate 3 mirroredOrder (fun t => a + δ * t) = -δ / 3 := by
  obtain ⟨-, -, hc, hb⟩ := three_orders 3 a δ
  refine ⟨hc, ?_⟩
  rw [hb]
  simp only [show ¬ Even 3 by decide, ↓reduceIte]
  norm_num

end MathlibExtTest.Probability.Statistics.DriftingScores
