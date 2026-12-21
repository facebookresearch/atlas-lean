/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineConvexLowerBound
public import MathlibExt.Analysis.Convex.OnlineGradientDescent
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A step-size lower bound for constant-step online gradient descent

In the setting of `CSLibExt.MachineLearning.OnlineConvexLowerBound` (plays in `[-D / 2, D / 2]`,
linear losses `x ↦ σ_t * G * x` with signs `σ_t ∈ {±1}`), run projected online gradient descent
with a constant step `η ≥ 0` (`ogdIter` of `MathlibExt.Analysis.Convex.OnlineGradientDescent`)
from `x_0 = 0`. `ogd_constant_step_regret` computes or bounds its regret on two sign sequences:

* on the all-plus sequence its regret is `G ∑ t < T, max 0 (D / 2 - t η G)`, the cost of a slow
  drift to the comparator, large when `η` is small;
* on the alternating sequence its regret is at least `⌊T / 2⌋ G min (η G) (D / 2)`, the cost of
  an oscillation, large when `η` is large;
* so for every step size the larger of the two is at least `D G √T / 12`.

For `η > 0`, these two costs are of the order of the two terms `D² / (2η)` and `η G² T / 2` of the
regret bound of online gradient descent only in a range of steps: when the iterates reach `-D / 2`
within the horizon for the drift, and when `η G ≤ D / 2` for the oscillation. Outside it the
bounded domain and the finite horizon cap them.

## Implementation notes

The algorithm is written in the statement as a deterministic algorithm of that framework: at
round `t` it plays `ogdIter` with the projection `y ↦ max (-(D / 2)) (min (D / 2) y)` and the
gradients `σ_i G` of the earlier rounds `i < t`. On the all-plus sequence the iterates are
`max (-(D / 2)) (-(t η G))`. On the alternating sequence, each pair of rounds costs
`x_{2n} - x_{2n + 1} ≥ min (η G) (D / 2)`, as the even iterates stay at least
`min (η G) (D / 2) - D / 2`.
-/

open scoped BigOperators

@[expose] public section

namespace Cslib.MachineLearning.OnlineConvexLowerBound

open Finset

-- The iterate of round `t` depends only on the gradients of the earlier rounds.
private theorem ogdIter_congr {proj : ℝ → ℝ} {g g' : ℕ → ℝ → ℝ} {η x0 : ℝ} :
    ∀ t, (∀ i < t, g i = g' i) → ogdIter proj g η x0 t = ogdIter proj g' η x0 t
  | 0, _ => rfl
  | t + 1, h => by
      have ih := ogdIter_congr (proj := proj) (η := η) (x0 := x0) t
        fun i hi => h i (Nat.lt_succ_of_lt hi)
      simp only [ogdIter, ih, h t (Nat.lt_succ_self t)]

-- The play of the algorithm on a sign sequence that extends to all rounds.
private theorem playAt_ogd {D G η : ℝ} {T : ℕ} (σ : ℕ → Bool) (t : Fin T) :
    playAt T (fun t s => ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
        (fun i _ => if h : i < t then BooleanCube.cubeVal (s ⟨i, h⟩) * G else 0) η 0 t)
      (fun t : Fin T => σ t.val) t =
    ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
      (fun i _ => BooleanCube.cubeVal (σ i) * G) η 0 t := by
  simp only [playAt]
  refine ogdIter_congr _ fun i hi => ?_
  funext x
  simp [hi]

-- The iterates on the all-plus sequence.
private theorem ogdIter_plus {D G η : ℝ} (hD : 0 ≤ D) (hk : 0 ≤ η * G) : ∀ t : ℕ,
    ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
      (fun _ _ => BooleanCube.cubeVal true * G) η 0 t = max (-(D / 2)) (-(t * (η * G)))
  | 0 => by
      simp only [ogdIter, Nat.cast_zero, zero_mul, neg_zero]
      exact (max_eq_right (by linarith)).symm
  | t + 1 => by
      change max (-(D / 2)) (min (D / 2) (ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
        (fun _ _ => BooleanCube.cubeVal true * G) η 0 t - η • (BooleanCube.cubeVal true * G))) = _
      rw [ogdIter_plus hD hk t, BooleanCube.cubeVal_true, one_mul, smul_eq_mul]
      set k := η * G
      have ha : max (-(D / 2)) (-(t * k)) ≤ 0 :=
        max_le (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
      rw [min_eq_right (by linarith)]
      push_cast
      rcases le_total (-(D / 2)) (-(t * k)) with h | h
      · rw [max_eq_right h]
        congr 1
        ring
      · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by nlinarith)]

-- The iterates and the losses on the alternating sequence, over the first `2 n` rounds.
private theorem ogdIter_alt {D G η : ℝ} (hD : 0 ≤ D) (hk : 0 ≤ η * G) (n : ℕ) :
    min (η * G) (D / 2) - D / 2 ≤ ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
        (fun i _ => BooleanCube.cubeVal (decide (Even i)) * G) η 0 (2 * n) ∧
      n * min (η * G) (D / 2) ≤ ∑ t ∈ range (2 * n), BooleanCube.cubeVal (decide (Even t)) *
        ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
          (fun i _ => BooleanCube.cubeVal (decide (Even i)) * G) η 0 t ∧
      ∑ t ∈ range (2 * n), BooleanCube.cubeVal (decide (Even t)) = 0 := by
  set k := η * G
  set m := min k (D / 2)
  set z := ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
    (fun i _ => BooleanCube.cubeVal (decide (Even i)) * G) η 0
  have hm0 : 0 ≤ m := le_min hk (by linarith)
  have hmk : m ≤ k := min_le_left _ _
  have hmD : m ≤ D / 2 := min_le_right _ _
  have hle : ∀ t, z t ≤ D / 2 := by
    intro t
    cases t with
    | zero => change (0 : ℝ) ≤ D / 2; linarith
    | succ t => exact max_le (by linarith) (min_le_left _ _)
  induction n with
  | zero =>
    refine ⟨?_, by simp, by simp⟩
    change m - D / 2 ≤ 0
    linarith
  | succ n ih =>
    obtain ⟨hL, hS, hc⟩ := ih
    have he : BooleanCube.cubeVal (decide (Even (2 * n))) = 1 := by simp
    have ho : BooleanCube.cubeVal (decide (Even (2 * n + 1))) = -1 := by
      simp
    have hz1 : z (2 * n + 1) = max (-(D / 2)) (z (2 * n) - k) := by
      change max (-(D / 2)) (min (D / 2) (z (2 * n) - η • (BooleanCube.cubeVal
        (decide (Even (2 * n))) * G))) = _
      rw [he, one_mul, smul_eq_mul, min_eq_right (by linarith [hle (2 * n)])]
    have hz2 : z (2 * n + 2) = max (-(D / 2)) (min (D / 2) (z (2 * n + 1) + k)) := by
      change max (-(D / 2)) (min (D / 2) (z (2 * n + 1) - η • (BooleanCube.cubeVal
        (decide (Even (2 * n + 1))) * G))) = _
      rw [ho, smul_eq_mul]
      congr 2
      ring
    have hz1ge : z (2 * n) - k ≤ z (2 * n + 1) := hz1 ▸ le_max_right _ _
    -- one pair of rounds costs at least `m`
    have hpair : m ≤ z (2 * n) - z (2 * n + 1) := by
      rw [hz1]
      rcases le_total (-(D / 2)) (z (2 * n) - k) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [show 2 * (n + 1) = 2 * n + 2 by ring, hz2]
      exact le_max_of_le_right (le_min (by linarith) (by linarith))
    · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, he, ho]
      push_cast
      linarith
    · rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, he, ho, hc]
      ring

-- The larger of the two lower bounds is at least `D G √T / 12`.
private theorem sqrt_le_max_bounds {D G k : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hk : 0 ≤ k) (T : ℕ) :
    D * G * √T / 12 ≤ max (G * ∑ t ∈ range T, max 0 (D / 2 - t * k))
      (((T / 2 : ℕ) : ℝ) * G * min k (D / 2)) := by
  have hA0 : 0 ≤ G * ∑ t ∈ range T, max 0 (D / 2 - t * k) :=
    mul_nonneg hG (sum_nonneg fun t _ => le_max_left _ _)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero, zero_div]
    exact le_max_of_le_left hA0
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hs1 : 1 ≤ √(T : ℝ) := Real.one_le_sqrt.2 hT1
  have hss : √(T : ℝ) * √(T : ℝ) = T := Real.mul_self_sqrt (by linarith)
  by_cases hkD : k * (2 * √(T : ℝ)) < D
  · -- a small step: the first `⌈√T / 2⌉` rounds of the all-plus sequence each cost `D G / 4`
    set n := ⌈√(T : ℝ) / 2⌉₊
    have hn1 : √(T : ℝ) / 2 ≤ n := Nat.le_ceil _
    have hn2 : (n : ℝ) < √(T : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hnT : n ≤ T := by
      have h1 : (n : ℝ) < T + 1 := by nlinarith
      have h2 : n < T + 1 := by exact_mod_cast h1
      omega
    have hterm : ∀ t ∈ range n, D / 4 ≤ max 0 (D / 2 - t * k) := by
      intro t ht
      have ht1 : t + 1 ≤ n := mem_range.1 ht
      have ht' : (t : ℝ) + 1 ≤ n := by exact_mod_cast ht1
      have htk : (t : ℝ) * k ≤ √(T : ℝ) / 2 * k :=
        mul_le_mul_of_nonneg_right (by linarith) hk
      exact le_max_of_le_right (by linarith)
    have hsum : n * (D / 4) ≤ ∑ t ∈ range T, max 0 (D / 2 - t * k) := by
      calc (n : ℝ) * (D / 4) = ∑ _t ∈ range n, D / 4 := by simp
        _ ≤ ∑ t ∈ range n, max 0 (D / 2 - t * k) := sum_le_sum hterm
        _ ≤ ∑ t ∈ range T, max 0 (D / 2 - t * k) :=
            sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hnT)
              fun t _ _ => le_max_left _ _
    refine le_max_of_le_left ?_
    have h1 : √(T : ℝ) / 2 * (D / 4) ≤ n * (D / 4) :=
      mul_le_mul_of_nonneg_right hn1 (by linarith)
    have h2 : G * (√(T : ℝ) / 2 * (D / 4)) ≤ G * ∑ t ∈ range T, max 0 (D / 2 - t * k) :=
      mul_le_mul_of_nonneg_left (h1.trans hsum) hG
    linarith [mul_nonneg (mul_nonneg hD hG) (Real.sqrt_nonneg (T : ℝ))]
  · replace hkD : D ≤ k * (2 * √(T : ℝ)) := not_lt.1 hkD
    rcases Nat.lt_or_ge T 2 with hT2 | hT2
    · -- one round: the all-plus sequence costs `D G / 2`
      obtain rfl : T = 1 := by omega
      refine le_max_of_le_left ?_
      simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one,
        Real.sqrt_one, mul_one]
      rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg hD hG]
    · -- a large step: the alternating sequence costs `min (η G) (D / 2)` every two rounds
      refine le_max_of_le_right ?_
      have hq : (T : ℝ) ≤ 3 * ((T / 2 : ℕ) : ℝ) := by
        have : T ≤ 3 * (T / 2) := by omega
        exact_mod_cast this
      have hm : D ≤ 2 * √(T : ℝ) * min k (D / 2) := by
        rcases le_total k (D / 2) with h' | h'
        · rw [min_eq_left h']; linarith
        · rw [min_eq_right h']; nlinarith
      have hq0 : (0 : ℝ) ≤ ((T / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm0 : 0 ≤ min k (D / 2) := le_min hk (by linarith)
      have hspos : 0 < √(T : ℝ) := by linarith
      have hprod : √(T : ℝ) * √(T : ℝ) * D ≤
          3 * ((T / 2 : ℕ) : ℝ) * (2 * √(T : ℝ) * min k (D / 2)) := by
        rw [hss]
        exact mul_le_mul hq hm hD (by positivity)
      have hkey : √(T : ℝ) * D ≤ 6 * ((T / 2 : ℕ) : ℝ) * min k (D / 2) :=
        le_of_mul_le_mul_left (by nlinarith) hspos
      nlinarith [mul_le_mul_of_nonneg_left hkey hG, mul_nonneg (mul_nonneg hq0 hG) hm0]

/-- **A step-size lower bound for constant-step online gradient descent.** Let $T$ be a
number of rounds and $D, G, \eta \ge 0$. In each round $t = 0, \dots, T - 1$ a player chooses
$x_t \in [-D/2, D/2]$, then a sign $\sigma_t \in \{\pm 1\}$ is revealed and the player loses
$\sigma_t G x_t$. Its regret, its total loss minus that of the best fixed point of
$[-D/2, D/2]$, is
$$\sum_{t < T} \sigma_t G x_t + \frac{DG}{2} \left| \sum_{t < T} \sigma_t \right|.$$
Projected online gradient descent with constant step $\eta$ plays $x_0 = 0$ and
$x_{t+1} = \Pi(x_t - \eta \sigma_t G)$, where $\Pi(y) = \max(-D/2, \min(D/2, y))$ is the
projection onto $[-D/2, D/2]$. Then:

1. on the sequence with every $\sigma_t = 1$, its regret equals
   $G \sum_{t < T} \max(0, D/2 - t \eta G)$;
2. on the sequence with $\sigma_t = 1$ for even $t$ and $\sigma_t = -1$ for odd $t$, its regret is
   at least $\lfloor T/2 \rfloor\, G \min(\eta G, D/2)$;
3. the larger of these two regrets is at least $D G \sqrt T / 12$.

Source: derived here. -/
theorem ogd_constant_step_regret {D G η : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hη : 0 ≤ η) (T : ℕ) :
    let A : ∀ t : ℕ, (Fin t → Bool) → ℝ := fun t s =>
      ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
        (fun i _ => if h : i < t then BooleanCube.cubeVal (s ⟨i, h⟩) * G else 0) η 0 t
    regret T A D G (fun _ => true) = G * ∑ t ∈ range T, max 0 (D / 2 - t * (η * G)) ∧
      ((T / 2 : ℕ) : ℝ) * G * min (η * G) (D / 2) ≤
        regret T A D G (fun t => decide (Even t.val)) ∧
      D * G * √T / 12 ≤
        max (regret T A D G (fun _ => true)) (regret T A D G (fun t => decide (Even t.val))) := by
  intro A
  have hk : 0 ≤ η * G := mul_nonneg hη hG
  -- the all-plus sequence
  have hplus : regret T A D G (fun _ => true) =
      G * ∑ t ∈ range T, max 0 (D / 2 - t * (η * G)) := by
    have hp : ∀ t : Fin T, playAt T A (fun _ => true) t = max (-(D / 2)) (-(t * (η * G))) :=
      fun t => (playAt_ogd (D := D) (G := G) (η := η) (fun _ => true) t).trans
        (ogdIter_plus hD hk t)
    simp only [regret, hp, BooleanCube.cubeVal_true, one_mul, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.abs_cast]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => G * max (-(D / 2)) (-((t : ℝ) * (η * G)))) T]
    have hT : (T : ℝ) = ∑ _t ∈ range T, (1 : ℝ) := by simp
    rw [hT, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_one, ← mul_add]
    congr 1
    rcases le_total (-(D / 2)) (-(t * (η * G))) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  -- the alternating sequence
  have halt : ((T / 2 : ℕ) : ℝ) * G * min (η * G) (D / 2) ≤
      regret T A D G (fun t => decide (Even t.val)) := by
    set z := ogdIter (fun y => max (-(D / 2)) (min (D / 2) y))
      (fun i _ => BooleanCube.cubeVal (decide (Even i)) * G) η 0 with hzdef
    have hp : ∀ t : Fin T, playAt T A (fun t => decide (Even t.val)) t = z t :=
      fun t => playAt_ogd (D := D) (G := G) (η := η) (fun i => decide (Even i)) t
    simp only [regret, hp]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => BooleanCube.cubeVal (decide (Even t)) * G * z t) T,
      Fin.sum_univ_eq_sum_range (fun t : ℕ => BooleanCube.cubeVal (decide (Even t))) T]
    have hfac : ∑ t ∈ range T, BooleanCube.cubeVal (decide (Even t)) * G * z t =
        G * ∑ t ∈ range T, BooleanCube.cubeVal (decide (Even t)) * z t := by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [hfac]
    have hm0 : 0 ≤ min (η * G) (D / 2) := le_min hk (by linarith)
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' T
    · obtain ⟨-, hS, -⟩ := ogdIter_alt hD hk n
      rw [show 2 * n / 2 = n by omega]
      linarith [mul_le_mul_of_nonneg_left hS hG, mul_nonneg (mul_nonneg hG
        (by linarith : (0 : ℝ) ≤ D / 2))
        (abs_nonneg (∑ t ∈ range (2 * n), BooleanCube.cubeVal (decide (Even t))))]
    · obtain ⟨hL, hS, hc⟩ := ogdIter_alt hD hk n
      have he : BooleanCube.cubeVal (decide (Even (2 * n))) = 1 := by simp
      rw [show (2 * n + 1) / 2 = n by omega, sum_range_succ, sum_range_succ, hc]
      simp only [he, zero_add, abs_one, one_mul, mul_one]
      linarith [mul_le_mul_of_nonneg_left hS hG, mul_le_mul_of_nonneg_left hL hG,
        mul_nonneg hG hm0]
  refine ⟨hplus, halt, ?_⟩
  calc D * G * √T / 12 ≤ max (G * ∑ t ∈ range T, max 0 (D / 2 - t * (η * G)))
        (((T / 2 : ℕ) : ℝ) * G * min (η * G) (D / 2)) := sqrt_le_max_bounds hD hG hk T
    _ ≤ _ := max_le_max hplus.ge halt

end Cslib.MachineLearning.OnlineConvexLowerBound
