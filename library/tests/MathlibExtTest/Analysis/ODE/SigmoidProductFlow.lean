/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.SigmoidProductFlow
import Mathlib.Tactic

/-!
# Tests for the gradient flows of a product and of a sum of logistic functions

* Two requirements at `θ = (0, 0)`, each met with probability `1/2`: the derivative of the product
  in the first coordinate is `1/8`, that of the sum is `1/4`; the product `1/4` is below each
  factor, and `1 - 1/4 ≤ 2 - 1 ≤ 2 (1 - 1/4)`.
* Along `θ = (a, a)` with `a → ∞` the product tends to `1` and the sum to `2`.
* With `m = 4` requirements started at `p₀ = 1/10`, a solution of the all-or-nothing equation
  needs a time at least `2496` to reach one half, while a solution of the equation for one reward
  per requirement (`m = 1`) reaches it by the time `32`. No explicit solution is used: the
  solution is a hypothesis of these two examples.
* The constant `1` solves `p' = p^{m+1}(1 - p)²` on every interval, with `p₀ = 1 ≥ 1/2`: every
  hypothesis is proved, and the bound says that it is at least one half at every time.
* With no requirement (`m = 0`) the product is `1` and the sum `0`.
-/

open Filter Topology Real MathlibExt.Analysis.ODE.SigmoidProductFlow

namespace MathlibExtTest.SigmoidProductFlow

-- The partial derivatives at `θ = (0, 0)`: `1/8` for the product, `1/4` for the sum.
example : HasDerivAt (fun x ↦ ∏ j, sigmoid (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 x j))
      (1 / 8) 0 ∧
    HasDerivAt (fun x ↦ ∑ j, sigmoid (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 x j))
      (1 / 4) 0 := by
  obtain ⟨h1, h2, -, -⟩ := gradientFlow_prod_sigmoid_sum_sigmoid (m := 2)
  refine ⟨?_, ?_⟩
  · convert h1 (fun _ ↦ 0) 0 using 1
    simp
    norm_num
  · convert h2 (fun _ ↦ 0) 0 using 1
    simp
    norm_num

-- The comparison at `θ = (0, 0)`: `1/4 ≤ 1/2` and `3/4 ≤ 1 ≤ 3/2`.
example : (∏ j : Fin 2, sigmoid ((fun _ ↦ (0 : ℝ)) j)) = 1 / 4 ∧
    (∑ j : Fin 2, sigmoid ((fun _ ↦ (0 : ℝ)) j)) = 1 ∧
    (1 : ℝ) - 1 / 4 ≤ 2 - 1 ∧ (2 : ℝ) - 1 ≤ 2 * (1 - 1 / 4) := by
  have h := (tendsto_prod_sigmoid_iff_tendsto_sum_sigmoid (m := 2) (⊤ : Filter ℕ)).1
    (fun _ ↦ 0)
  have hp : (∏ j : Fin 2, sigmoid ((fun _ ↦ (0 : ℝ)) j)) = 1 / 4 := by
    simp; norm_num
  have hs : (∑ j : Fin 2, sigmoid ((fun _ ↦ (0 : ℝ)) j)) = 1 := by
    simp
  rw [hp, hs] at h
  push_cast at h
  exact ⟨hp, hs, h.2.1, h.2.2⟩

-- Along `θ = (a, a)`, `a → ∞`: the product tends to `1` and the sum to `2`.
example : Tendsto (fun a : ℝ ↦ ∏ j : Fin 2, sigmoid ((fun _ ↦ a) j)) atTop (𝓝 1) ∧
    Tendsto (fun a : ℝ ↦ ∑ j : Fin 2, sigmoid ((fun _ ↦ a) j)) atTop (𝓝 2) := by
  have h := (tendsto_prod_sigmoid_iff_tendsto_sum_sigmoid (m := 2) atTop).2
    (fun a : ℝ ↦ fun _ ↦ a)
  have hj : ∀ j : Fin 2, Tendsto (fun a : ℝ ↦ sigmoid ((fun _ ↦ a) j)) atTop (𝓝 1) :=
    fun _ ↦ tendsto_sigmoid_atTop
  exact ⟨h.1.2 hj, by exact_mod_cast h.2.2 hj⟩

-- Four requirements started at `1/10` along a solution of the all-or-nothing equation: reaching
-- one half takes a time at least `2496`.
example {p : ℝ → ℝ} {T : ℝ} (hp0 : p 0 = 1 / 10)
    (hp : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt p (p t ^ (4 + 1) * (1 - p t) ^ 2) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (hpt : 1 / 2 ≤ p t) : 2496 ≤ t := by
  have h := (time_to_half_of_hasDerivWithinAt (m := 4) (by norm_num) (by rw [hp0]; norm_num)
    hp).1 t ht hpt
  rw [hp0] at h
  norm_num at h
  exact h

-- One reward per requirement: each probability follows the equation with `m = 1`, and started at
-- `1/10` it is at least one half from the time `32` on.
example {p : ℝ → ℝ} {T : ℝ} (hp0 : p 0 = 1 / 10)
    (hp : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt p (p t ^ (1 + 1) * (1 - p t) ^ 2) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (h32 : 32 ≤ t) : 1 / 2 ≤ p t := by
  refine (time_to_half_of_hasDerivWithinAt (m := 1) le_rfl (by rw [hp0]; norm_num) hp).2 t ht ?_
  rw [hp0]
  norm_num
  exact h32

-- The constant solution `1`, with `m = 3` and any `T ≥ 0`: every hypothesis holds, the lower bound
-- `(1 - 2^3)/3` is negative, and the solution is at least one half at every time.
example (T : ℝ) : (∀ t ∈ Set.Icc 0 T, (1 - 2 ^ 3 : ℝ) / 3 ≤ t) ∧
    ∀ t ∈ Set.Icc 0 T, (1 : ℝ) / 2 ≤ (fun _ ↦ (1 : ℝ)) t := by
  have h := time_to_half_of_hasDerivWithinAt (m := 3) (p := fun _ ↦ (1 : ℝ)) (T := T)
    (by norm_num) (by norm_num) fun t _ ↦ by
      simpa using hasDerivWithinAt_const t (Set.Icc 0 T) (1 : ℝ)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ h.2 t ht ?_⟩
  · have := h.1 t ht (by norm_num)
    norm_num at this ⊢
    linarith
  · norm_num; linarith [ht.1]

-- Along a symmetric solution of the all-or-nothing flow with two requirements, each probability
-- follows `p' = p³ (1 - p)²`.
example {θ : ℝ → Fin 2 → ℝ}
    (hθ : ∀ t i, HasDerivAt (fun s ↦ θ s i) ((1 - sigmoid (θ t i)) * ∏ j, sigmoid (θ t j)) t)
    (hsym : ∀ t i j, θ t i = θ t j) (t : ℝ) :
    HasDerivAt (fun s ↦ sigmoid (θ s 0)) (sigmoid (θ t 0) ^ 3 * (1 - sigmoid (θ t 0)) ^ 2) t :=
  (gradientFlow_prod_sigmoid_sum_sigmoid (m := 2)).2.2.1 θ hθ hsym t 0

-- With no requirement the product is `1` and the sum `0`, and the comparison is an equality.
example (θ : Fin 0 → ℝ) : (∏ j, sigmoid (θ j)) = 1 ∧ (∑ j, sigmoid (θ j)) = 0 ∧
    1 - ∏ j, sigmoid (θ j) ≤ (0 : ℕ) - ∑ j, sigmoid (θ j) := by
  refine ⟨by simp, by simp, ?_⟩
  exact ((tendsto_prod_sigmoid_iff_tendsto_sum_sigmoid (m := 0) (⊤ : Filter ℕ)).1 θ).2.1

end MathlibExtTest.SigmoidProductFlow
