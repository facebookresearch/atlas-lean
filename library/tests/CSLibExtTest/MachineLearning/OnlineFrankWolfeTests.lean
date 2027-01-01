/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OnlineFrankWolfe
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for online learning with one linear problem per round

* On the interval $[-1, 1]$ with the start $0$, the rates $\eta = 1/4$ and $\sigma = 1/2$ and the
  losses $1, -1$, which change sign: the points are $0, -1/2, 1/4$, the sum
  $\sum_{t < 2} g_t (x_t - u)$ is $1/2$ for every $u$, and the bound of `regret_le` applies.
* One round: the tuned bound reads $\langle g_0, x_0 - u \rangle \le 4 G D$.
* A single point, $D = 0$: the tuned bound is $0$.
* The convex losses $|x - 2|$ on $[-1, 1]$, with the subgradient $-1$: the tuned bound applies.
-/

namespace CSLibExtTest.MachineLearning.OnlineFrankWolfe

open Finset
open scoped InnerProductSpace
open Cslib.MachineLearning.OnlineFrankWolfe

-- The inner product of two real numbers is their product.
private theorem inner_real (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply]
  simp [mul_comm]

/-- **The linear oracle of the interval $[-1, 1]$.** It returns $-1$ for a positive coefficient
and $1$ otherwise. -/
noncomputable def intervalOracle (c : ℝ) : ℝ := if 0 < c then -1 else 1

/-- **The oracle of the interval $[-1, 1]$ is a linear oracle.** -/
theorem intervalOracle_spec : IsLinearOracle (Set.Icc (-1 : ℝ) 1) intervalOracle := by
  intro c
  unfold intervalOracle
  split_ifs with hc
  · refine ⟨by norm_num, fun u hu => ?_⟩
    rw [inner_real, inner_real]
    nlinarith [hu.1]
  · refine ⟨by norm_num, fun u hu => ?_⟩
    rw [inner_real, inner_real]
    nlinarith [hu.2]

-- The interval has diameter at most `2`.
private theorem interval_diam : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    ‖x - y‖ ≤ 2 := by
  intro x hx y hy
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- **The losses $1, -1, -1, \dots$.** -/
def signLoss (t : ℕ) : ℝ := if t = 0 then 1 else -1

/-- **The points of two rounds on $[-1, 1]$.** With the start $0$, $\eta = 1/4$, $\sigma = 1/2$ and
the losses $1, -1$, the points are $x_1 = -1/2$ and $x_2 = 1/4$. -/
theorem interval_points :
    run intervalOracle (1 / 4) (1 / 2) 0 signLoss 1 = -1 / 2 ∧
    run intervalOracle (1 / 4) (1 / 2) 0 signLoss 2 = 1 / 4 := by
  have h1 : run intervalOracle (1 / 4) (1 / 2) 0 signLoss 1 = -1 / 2 := by
    simp [run, intervalOracle, signLoss]
    norm_num
  refine ⟨h1, ?_⟩
  rw [run, h1]
  simp [intervalOracle, signLoss, sum_range_succ]
  norm_num

/-- **The regret of two rounds on $[-1, 1]$.** With the start $0$, $\eta = 1/4$, $\sigma = 1/2$ and
the losses $1, -1$, $\sum_{t < 2} g_t (x_t - u) = 1/2$ for every $u$. -/
theorem interval_regret (u : ℝ) :
    ∑ t ∈ range 2, ⟪signLoss t, run intervalOracle (1 / 4) (1 / 2) 0 signLoss t - u⟫_ℝ =
      1 / 2 := by
  rw [sum_range_succ, sum_range_one, inner_real, inner_real, interval_points.1]
  simp [signLoss, run]
  ring

/-- **The bound for any rates, on two rounds of $[-1, 1]$.** With $D = 2$, $G = 1$, the start $0$,
$\eta = 1/4$, $\sigma = 1/2$ and the losses $1, -1$: $1/2 \le 16 + 2 (2 \cdot 1 + 1/8)$. -/
theorem interval_bound (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ 2 ^ 2 / (1 / 4) + (2 : ℕ) * 1 * (2 * √(2 * (1 / 2)) + 1 / 4 * 1 / 2) := by
  have hηG : 2 * (1 / 4 : ℝ) * 1 ≤ 1 / 2 * √(1 / 2) * 2 := by
    have : (1 / 2 : ℝ) ≤ √(1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have h := regret_le (convex_Icc (-1) 1) isClosed_Icc.isComplete interval_diam
    intervalOracle_spec (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num) (by norm_num)
    (by norm_num) hηG (g := signLoss) (T := 2)
    (fun t _ => by unfold signLoss; split_ifs <;> norm_num) hu
  rw [interval_regret] at h
  exact h

/-- **One round.** For one round the tuned bound reads $\langle g_0, x_0 - u \rangle \le 4 G D$. -/
theorem one_round {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}
    (hX : Convex ℝ X) (hXc : IsComplete X) {D : ℝ} (hD : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {v : E → E} (hv : IsLinearOracle X v) {x₀ : E} (hx₀ : x₀ ∈ X) {G : ℝ} {g : ℕ → E}
    (hg : ‖g 0‖ ≤ G) {u : E} (hu : u ∈ X) : ⟪g 0, x₀ - u⟫_ℝ ≤ 4 * G * D := by
  have h := regret_le_tuned hX hXc hD hv hx₀ (T := 1) (fun t ht => by
    obtain rfl : t = 0 := by omega
    exact hg) hu
  simpa [run] using h

/-- **A single point.** On the set $\{0\}$ of the real line, $D = 0$, and for all losses with $|g_t|
\le G$ the tuned bound gives $\sum_{t < T} g_t (x_t - 0) \le 0$. -/
theorem single_point (v : ℝ → ℝ) (hv : IsLinearOracle {(0 : ℝ)} v) {G : ℝ} {g : ℕ → ℝ} {T : ℕ}
    (hg : ∀ t < T, ‖g t‖ ≤ G) :
    ∑ t ∈ range T, ⟪g t, run v (0 / (2 * G * (T : ℝ) ^ (3 / 4 : ℝ))) (1 / √T) 0 g t - 0⟫_ℝ ≤
      0 := by
  have h := regret_le_tuned (convex_singleton 0) isClosed_singleton.isComplete (D := 0)
    (fun x hx y hy => by rw [Set.mem_singleton_iff] at hx hy; simp [hx, hy]) hv rfl hg rfl
  simpa using h

/-- **Convex losses on $[-1, 1]$.** The losses $|x - 2|$ have the subgradient $-1$ on $[-1, 1]$,
and the tuned bound applies with $D = 2$ and $G = 1$. -/
theorem interval_convex (T : ℕ) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ t ∈ range T, (|run intervalOracle (2 / (2 * 1 * (T : ℝ) ^ (3 / 4 : ℝ))) (1 / √T) 0
        (fun _ => -1) t - 2| - |u - 2|) ≤ 4 * 1 * 2 * (T : ℝ) ^ (3 / 4 : ℝ) := by
  have hrun : ∀ t, run intervalOracle (2 / (2 * 1 * (T : ℝ) ^ (3 / 4 : ℝ))) (1 / √T) 0
      (fun _ => -1) t ∈ Set.Icc (-1 : ℝ) 1 := by
    have hσ0 : 0 ≤ 1 / √(T : ℝ) := by positivity
    have hσ1 : 1 / √(T : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · rw [div_le_one (by positivity)]
        exact Real.one_le_sqrt.2 (by exact_mod_cast hT)
    intro t
    induction t with
    | zero => simp [run]
    | succ t ih =>
      exact (convex_Icc (-1 : ℝ) 1) ih (intervalOracle_spec _).1 (by linarith) hσ0 (by ring)
  have h := regret_convex_le (convex_Icc (-1) 1) isClosed_Icc.isComplete interval_diam
    intervalOracle_spec (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (G := 1)
    (g := fun _ => -1) (f := fun _ x => |x - 2|) (T := T) (fun _ _ => by norm_num)
    (fun t _ w hw => by
      have hx := hrun t
      rw [inner_real, abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hw.2])]
      linarith) hu
  exact h

end CSLibExtTest.MachineLearning.OnlineFrankWolfe
