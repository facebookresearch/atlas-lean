/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LSVIUCB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for LSVI-UCB

Two actions `true` and `false` and `λ = 1`.

* One state, dimension `1`: the features of `true` and `false` are `3/4` and `1/2`, the rewards
  are `1` for `true` and `0` for `false`, the horizon is `2`, and every episode takes `true` at
  both stages.
  - First episode: `Λ = 1`, `w = 0`, and the values are the bonus alone: `3/4` and `1/2` for
    `β = 1` (the cap `2` does not bind), `2` and `2` for `β = 5` (it binds for both actions).
  - Second episode: `Λ = 1 + (3/4)² = 25/16`; for `β = 1` the weights are `12/25` at stage `1`
    and `588/625` at stage `0`, with values `24/25`, `16/25` at stage `1` and `816/625`,
    `544/625` at stage `0`, so the greedy action is `true`; for `β = 3` the stage-`1` values
    are `2` (cap binding) and `36/25` (not binding). The ridge objective at the weight
    `12/25` is `16/25`.
  - Bonus multipliers that depend on the episode, `β₀ = 4` and `β₁ = 1`: the stage-`1` value of
    `true` is `2` in the first episode and `24/25` in the second.
  - With the reward `-1` for `true` and `β = 0`, the stage-`1` value of `true` is `-9/25`: the
    cap does not make the values nonnegative.
  - Taking `true` in the first two episodes is a run for `β = 1`.
* One state, dimension `2`: after one episode with the feature `(3/4, 0)` and reward `1` (horizon
  `1`), the features `(3/4, 0)` of `true` and `(0, 1)` of `false` have the values `9/25` and `0`
  for `β = 0` but `24/25` and `1` for `β = 1`: the bonus turns the greedy action from `true` to
  the unexplored direction `false`. In the first episode the values are `3/4` and `1`, so taking
  `true` is not a run.
* Two states, dimension `1`, `β = 1`, horizon `2`: every episode takes `true` at the state `false`
  and then `false`, which is not greedy there, at the state `true`. In the second episode the
  maximum over the actions at the next state `true` is `16/15`, so the stage-`0` target is
  `1 + 16/15 = 31/15`; the value `3/5` of the action taken there, or the maximum `3/5` at the
  current state `false`, would give `1 + 3/5 = 8/5`. The stage-`0` weight is `124/125`.
* Generated runs (`run`), which start in the state `false` and move to the state named by the
  action taken, `β = 1`. On the two states above, the first episode takes `true` at `false`
  (`3/4 > 1/2`), moves to the state `true` and takes `true` there (`4/3 > 3/4`). With the
  features `(3/4, 0)` of `true` and `(0, 2/3)` of `false`, zero rewards and horizon `1`, the first
  episode takes `true` (`3/4 > 2/3`) and moves to `true`; the second, whose Gram matrix holds the
  first episode's feature, takes `false` (`2/3 > 3/5`, the bonus of `true` having shrunk) and
  moves to `false`.
* The features `1` and `-1` give first-episode values that are not linear in the features.
* For `d = 1`, two actions and horizon `2`, the program performs `73` operations in one episode
  and `172` in two, chooses `true` at stage `0` of the second episode, and keeps `2` records and
  `20` cells after two episodes.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset
open scoped InnerProductSpace

namespace Cslib.MachineLearning.LSVIUCBTests

open Cslib.MachineLearning.LSVIUCB Cslib.MachineLearning.LeastSquares
  Cslib.MachineLearning.RecursiveLeastSquares Cslib.MachineLearning.LinearBandit

-- The bonus term `(φᵀ (c I) φ)^{1/2}` of a one-dimensional feature vector `φ = (x)`.
theorem sqrt_bonus_one (x c : ℝ) (hc : 0 ≤ c) :
    √((WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)).ofLp ⬝ᵥ
      ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (WithLp.toLp 2 ![x]).ofLp)) = √c * |x| := by
  rw [show (WithLp.toLp 2 ![x] : EuclideanSpace ℝ (Fin 1)).ofLp ⬝ᵥ
      ((c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (WithLp.toLp 2 ![x]).ofLp) = c * x ^ 2 by
    simp [dotProduct, smul_mulVec]
    ring, Real.sqrt_mul hc, Real.sqrt_sq_eq_abs]

-- The supremum of two real numbers indexed by `Bool`.
theorem ciSup_bool (f : Bool → ℝ) : ⨆ b, f b = max (f true) (f false) :=
  le_antisymm (ciSup_le fun b => by cases b <;> simp)
    (max_le (le_ciSup (Finite.bddAbove_range f) true) (le_ciSup (Finite.bddAbove_range f) false))

/-! ### Dimension one -/

-- Features `3/4` for `true` and `1/2` for `false`.
noncomputable def φ₁ : Unit × Bool → EuclideanSpace ℝ (Fin 1) :=
  fun z => WithLp.toLp 2 ![if z.2 then 3 / 4 else 1 / 2]

-- Rewards `1` for `true` and `0` for `false`, at both stages.
noncomputable def r₁ : Fin 2 → Unit × Bool → ℝ := fun _ z => if z.2 then 1 else 0

-- Every episode takes `true` at every stage.
def ω₁ : ℕ → ℕ → Unit × Bool := fun _ _ => ((), true)

theorem gram₁_zero (h : ℕ) : gramMatrix φ₁ 1 ω₁ 0 h = 1 := by
  simp [gramMatrix, ellipticalGram]

theorem weight₁_zero (h : Fin 2) : weight φ₁ r₁ 1 (fun _ => 1) ω₁ 0 h = 0 :=
  ((sweep_spec φ₁ r₁ 1 (fun _ => 1) ω₁).1 h).2

-- First episode, `β = 1`: the values `3/4` and `1/2` are the bonus alone; the cap does not bind.
theorem qValue₁_zero {h : ℕ} (hh : h < 2) (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 0 h ((), b) = if b then 3 / 4 else 1 / 2 := by
  rw [qValue_of_lt φ₁ r₁ 1 _ ω₁ hh, weight₁_zero, gram₁_zero, inv_one, one_mulVec, zero_dotProduct,
    zero_add]
  cases b <;> simp [φ₁, dotProduct] <;>
    norm_num

-- First episode, `β = 5`: the cap `2` binds for both actions (the bonuses are `15/4` and `5/2`).
theorem qValue₁_zero_cap {h : ℕ} (hh : h < 2) (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => 5) ω₁ 0 h ((), b) = 2 := by
  rw [qValue_of_lt φ₁ r₁ 1 _ ω₁ hh, ((sweep_spec φ₁ r₁ 1 (fun _ => 5) ω₁).1 ⟨h, hh⟩).2, gram₁_zero,
    inv_one, one_mulVec, zero_dotProduct, zero_add]
  cases b <;> simp [φ₁, dotProduct] <;>
    norm_num

theorem gram₁_one (h : ℕ) : gramMatrix φ₁ 1 ω₁ 1 h = (25 / 16 : ℝ) • 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [gramMatrix, ellipticalGram, ω₁, φ₁]
  norm_num

theorem gram₁_one_inv (h : ℕ) : (gramMatrix φ₁ 1 ω₁ 1 h)⁻¹ = (16 / 25 : ℝ) • 1 := by
  rw [gram₁_one]
  apply inv_eq_right_inv
  rw [smul_mul_smul_comm, Matrix.one_mul]
  norm_num

-- The bonus terms of the second episode: `(φᵀ Λ⁻¹ φ)^{1/2}` is `3/5` for `true` and `2/5` for
-- `false`.
theorem sqrt₁ (b : Bool) : √((φ₁ ((), b)).ofLp ⬝ᵥ
    (((16 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (φ₁ ((), b)).ofLp)) =
      if b then 3 / 5 else 2 / 5 := by
  have hq : (φ₁ ((), b)).ofLp ⬝ᵥ (((16 / 25 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ
      (φ₁ ((), b)).ofLp) = (if b then 3 / 5 else 2 / 5) ^ 2 := by
    cases b <;> simp [φ₁, dotProduct, smul_mulVec, one_mulVec] <;> norm_num
  rw [hq, Real.sqrt_sq (by cases b <;> norm_num)]

-- Second episode, stage `1`, for any bonus multipliers: the weight `12/25` and the values
-- `min (9/25 + 3β₁/5, 2)` and `min (6/25 + 2β₁/5, 2)`, with the multiplier `β₁` of the second
-- episode.
theorem weight₁_one_one (β : ℕ → ℝ) : weight φ₁ r₁ 1 β ω₁ 1 ⟨1, by norm_num⟩ = ![12 / 25] := by
  rw [weight, gram₁_one_inv, sum_range_one]
  have ht : target φ₁ r₁ 1 β ω₁ 1 ⟨1, by norm_num⟩ 0 = 1 := by
    simp [target, qValue_of_le, r₁, ω₁]
  rw [ht]
  ext i
  fin_cases i
  simp [φ₁, ω₁, mulVec, dotProduct]
  norm_num

theorem qValue₁_one_one (β : ℕ → ℝ) (b : Bool) :
    qValue φ₁ r₁ 1 β ω₁ 1 1 ((), b) =
      if b then min (9 / 25 + 3 / 5 * β 1) 2 else min (6 / 25 + 2 / 5 * β 1) 2 := by
  rw [qValue_of_lt φ₁ r₁ 1 _ ω₁ (by norm_num), weight₁_one_one, gram₁_one_inv, sqrt₁]
  cases b <;> simp [φ₁, dotProduct] <;> ring_nf

-- `β = 1`: the stage-`1` values `24/25` and `16/25`, below the cap.
theorem qValue₁_one_one_beta_one (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 1 1 ((), b) = if b then 24 / 25 else 16 / 25 := by
  rw [qValue₁_one_one]
  cases b <;> norm_num

-- `β = 3`: the cap binds for `true` and not for `false`.
theorem qValue₁_one_one_beta_three :
    qValue φ₁ r₁ 1 (fun _ => 3) ω₁ 1 1 ((), true) = 2 ∧
      qValue φ₁ r₁ 1 (fun _ => 3) ω₁ 1 1 ((), false) = 36 / 25 := by
  rw [qValue₁_one_one, qValue₁_one_one]
  norm_num

-- Bonus multipliers that depend on the episode, `β₀ = 4` and `β₁ = 1`: the stage-`1` value of
-- `true` is `2` in the first episode (cap binding, the bonus is `3`) and `24/25` in the second.
theorem qValue₁_beta_per_episode :
    qValue φ₁ r₁ 1 (fun k => if k = 0 then 4 else 1) ω₁ 0 1 ((), true) = 2 ∧
      qValue φ₁ r₁ 1 (fun k => if k = 0 then 4 else 1) ω₁ 1 1 ((), true) = 24 / 25 := by
  constructor
  · rw [qValue_of_lt φ₁ r₁ 1 _ ω₁ (by norm_num),
      ((sweep_spec φ₁ r₁ 1 _ ω₁).1 ⟨1, by norm_num⟩).2, gram₁_zero, inv_one, one_mulVec,
      zero_dotProduct, zero_add]
    simp [φ₁, dotProduct]
    norm_num
  · rw [qValue₁_one_one]
    norm_num

-- Second episode, stage `0`, `β = 1`: the target `1 + 24/25`, the weight `588/625` and the values
-- `816/625` and `544/625`.
theorem weight₁_one_zero : weight φ₁ r₁ 1 (fun _ => 1) ω₁ 1 ⟨0, by norm_num⟩ = ![588 / 625] := by
  rw [weight, gram₁_one_inv, sum_range_one]
  have ht : target φ₁ r₁ 1 (fun _ => 1) ω₁ 1 ⟨0, by norm_num⟩ 0 = 49 / 25 := by
    simp only [target, zero_add, ω₁]
    rw [ciSup_bool, qValue₁_one_one_beta_one, qValue₁_one_one_beta_one]
    norm_num [r₁]
  rw [ht]
  ext i
  fin_cases i
  simp [φ₁, ω₁, mulVec, dotProduct]
  norm_num

theorem qValue₁_one_zero (b : Bool) :
    qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 1 0 ((), b) = if b then 816 / 625 else 544 / 625 := by
  rw [qValue_of_lt φ₁ r₁ 1 _ ω₁ (by norm_num), weight₁_one_zero, gram₁_one_inv, sqrt₁]
  cases b <;> simp [φ₁, dotProduct] <;> norm_num

-- The greedy action at stage `0` of the second episode is `true`.
theorem greedy₁ : greedy (fun b => qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 1 0 ((), b)) = true := by
  by_contra hne
  have h := le_greedy (fun b => qValue φ₁ r₁ 1 (fun _ => 1) ω₁ 1 0 ((), b)) true
  rw [Bool.eq_false_iff.2 hne, qValue₁_one_zero, qValue₁_one_zero] at h
  norm_num at h

-- The ridge objective of stage `1` at the weight `12/25` is `(1 - 9/25)² + (12/25)² = 16/25`.
theorem ridge₁ : ridge (designMatrix (fun τ => (φ₁ (ω₁ τ 1)).ofLp) 1)
    (fun τ : Fin 1 => target φ₁ r₁ 1 (fun _ => 1) ω₁ 1 1 τ) 1 ![12 / 25] = 16 / 25 := by
  rw [ridge_eq_sum]
  simp [target, qValue_of_le, r₁, ω₁, φ₁, dotProduct]
  norm_num

-- Rewards `-1` for `true` and `0` for `false`, at both stages.
noncomputable def r₁' : Fin 2 → Unit × Bool → ℝ := fun _ z => if z.2 then -1 else 0

-- With the reward `-1` for `true` and `β = 0`, the stage-`1` value of `true` is `-9/25`.
theorem qValue₁_negative : qValue φ₁ r₁' 1 (fun _ => 0) ω₁ 1 1 ((), true) = -9 / 25 := by
  have hw : weight φ₁ r₁' 1 (fun _ => 0) ω₁ 1 ⟨1, by norm_num⟩ = ![-12 / 25] := by
    rw [weight, gram₁_one_inv, sum_range_one]
    have ht : target φ₁ r₁' 1 (fun _ => 0) ω₁ 1 ⟨1, by norm_num⟩ 0 = -1 := by
      simp [target, qValue_of_le, ω₁, r₁']
    rw [ht]
    ext i
    fin_cases i
    simp [φ₁, ω₁, mulVec, dotProduct]
    norm_num
  rw [qValue_of_lt φ₁ r₁' 1 _ ω₁ (by norm_num), hw, gram₁_one_inv]
  simp [φ₁, dotProduct]
  norm_num

/-! ### Dimension two: the bonus explores -/

-- Features `(3/4, 0)` for `true` and `(0, 1)` for `false`.
noncomputable def φ₂ : Unit × Bool → EuclideanSpace ℝ (Fin 2) :=
  fun z => WithLp.toLp 2 (if z.2 then ![3 / 4, 0] else ![0, 1])

-- The reward `1` for every pair, horizon `1`.
noncomputable def r₂ : Fin 1 → Unit × Bool → ℝ := fun _ _ => 1

theorem gram₂_one_inv (h : ℕ) : (gramMatrix φ₂ 1 ω₁ 1 h)⁻¹ = !![16 / 25, 0; 0, 1] := by
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix, ellipticalGram, ω₁, φ₂, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

-- The bonus terms: `(φᵀ Λ⁻¹ φ)^{1/2}` is `3/5` for `true` and `1` for `false`.
theorem sqrt₂ (b : Bool) :
    √((φ₂ ((), b)).ofLp ⬝ᵥ ((gramMatrix φ₂ 1 ω₁ 1 0)⁻¹ *ᵥ (φ₂ ((), b)).ofLp)) =
      if b then 3 / 5 else 1 := by
  have hq : (φ₂ ((), b)).ofLp ⬝ᵥ ((gramMatrix φ₂ 1 ω₁ 1 0)⁻¹ *ᵥ (φ₂ ((), b)).ofLp) =
      (if b then 3 / 5 else 1) ^ 2 := by
    rw [gram₂_one_inv]
    cases b <;> simp [φ₂, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  rw [hq, Real.sqrt_sq (by cases b <;> norm_num)]

theorem qValue₂ (β : ℝ) (b : Bool) :
    qValue φ₂ r₂ 1 (fun _ => β) ω₁ 1 0 ((), b) =
      if b then min (9 / 25 + 3 / 5 * β) 1 else min β 1 := by
  have hw : weight φ₂ r₂ 1 (fun _ => β) ω₁ 1 ⟨0, by norm_num⟩ = ![12 / 25, 0] := by
    rw [weight, gram₂_one_inv, sum_range_one]
    have ht : target φ₂ r₂ 1 (fun _ => β) ω₁ 1 ⟨0, by norm_num⟩ 0 = 1 := by
      simp [target, qValue_of_le, r₂]
    rw [ht]
    ext i
    fin_cases i <;> simp [φ₂, ω₁, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [qValue_of_lt φ₂ r₂ 1 _ ω₁ (by norm_num), hw, sqrt₂]
  cases b
  · simp [φ₂, dotProduct, Fin.sum_univ_two]
  · simp [φ₂, dotProduct, Fin.sum_univ_two]
    ring_nf

-- Without the bonus the greedy action is `true` (`9/25 > 0`); with `β = 1` it is `false`
-- (`1 > 24/25`).
theorem greedy₂ :
    greedy (fun b => qValue φ₂ r₂ 1 (fun _ => 0) ω₁ 1 0 ((), b)) = true ∧
      greedy (fun b => qValue φ₂ r₂ 1 (fun _ => 1) ω₁ 1 0 ((), b)) = false := by
  constructor
  · by_contra hne
    have h := le_greedy (fun b => qValue φ₂ r₂ 1 (fun _ => 0) ω₁ 1 0 ((), b)) true
    rw [Bool.eq_false_iff.2 hne, qValue₂, qValue₂] at h
    norm_num at h
  · by_contra hne
    have h := le_greedy (fun b => qValue φ₂ r₂ 1 (fun _ => 1) ω₁ 1 0 ((), b)) false
    rw [Bool.not_eq_false] at hne
    rw [hne, qValue₂, qValue₂] at h
    norm_num at h

/-! ### Runs -/

-- Taking `true` at every stage of the first two episodes is a run for `β = 1`: `true` is greedy
-- for the values `3/4 > 1/2` (first episode), `24/25 > 16/25` (stage `1`) and
-- `816/625 > 544/625` (stage `0`) of the second.
theorem isRun₁ : IsRun φ₁ r₁ 1 (fun _ => 1) ω₁ 2 := by
  intro k hk h hh b
  have hω : ∀ k h, ω₁ k h = ((), true) := fun _ _ => rfl
  rw [hω]
  interval_cases k <;> interval_cases h
  · rw [qValue₁_zero (by norm_num), qValue₁_zero (by norm_num)]
    cases b <;> norm_num
  · rw [qValue₁_zero (by norm_num), qValue₁_zero (by norm_num)]
    cases b <;> norm_num
  · rw [qValue₁_one_zero, qValue₁_one_zero]
    cases b <;> norm_num
  · rw [qValue₁_one_one_beta_one, qValue₁_one_one_beta_one]
    cases b <;> norm_num

-- In dimension `2` the first-episode values are `3/4` for `true` and `1` for `false`, so taking
-- `true` is not a run.
theorem not_isRun₂ : ¬ IsRun φ₂ r₂ 1 (fun _ => 1) ω₁ 1 := by
  intro hrun
  have h := hrun 0 (by norm_num) 0 (by norm_num) false
  have hq : ∀ b, qValue φ₂ r₂ 1 (fun _ => 1) ω₁ 0 0 ((), b) =
      min √((φ₂ ((), b)).ofLp ⬝ᵥ (φ₂ ((), b)).ofLp) 1 := fun b => by
    rw [qValue_of_lt φ₂ r₂ 1 _ ω₁ (by norm_num), ((sweep_spec φ₂ r₂ 1 _ ω₁).1 ⟨0, by norm_num⟩).2,
      gramMatrix_zero, one_smul, inv_one, one_mulVec, zero_dotProduct, zero_add, one_mul,
      Nat.cast_one]
  rw [show ω₁ 0 0 = ((), true) from rfl, hq, hq] at h
  simp [φ₂, dotProduct, Fin.sum_univ_two] at h
  norm_num at h

/-! ### Two states: the targets use the next state and the maximum over its actions -/

-- Features on the states `false` and `true`: `3/4` and `1/2` for the actions `true` and `false`
-- at `false`, and `4/3` and `3/4` at `true`.
noncomputable def φ₃ : Bool × Bool → EuclideanSpace ℝ (Fin 1) :=
  fun z => WithLp.toLp 2 ![if z.1 then (if z.2 then 4 / 3 else 3 / 4)
    else (if z.2 then 3 / 4 else 1 / 2)]

-- Rewards `1` for the action `true` and `0` for `false`, at both stages.
noncomputable def r₃ : Fin 2 → Bool × Bool → ℝ := fun _ z => if z.2 then 1 else 0

-- Every episode takes `true` at the state `false` in stage `0` and then `false` at the state `true`
-- in stage `1`; at stage `1` of the second episode, `false` is not the greedy action at `true`.
def ω₃ : ℕ → ℕ → Bool × Bool := fun _ h => if h = 1 then (true, false) else (false, true)

theorem gram₃_one_inv (h : ℕ) (hh : h < 2) : (gramMatrix φ₃ 1 ω₃ 1 h)⁻¹ = (16 / 25 : ℝ) • 1 := by
  have hg : gramMatrix φ₃ 1 ω₃ 1 h = (25 / 16 : ℝ) • 1 := by
    ext i j
    fin_cases i; fin_cases j
    interval_cases h <;> simp [gramMatrix, ellipticalGram, ω₃, φ₃] <;> norm_num
  rw [hg]
  apply inv_eq_right_inv
  rw [smul_mul_smul_comm, Matrix.one_mul]
  norm_num

-- Stage `1` of the second episode: the target is the reward `0` of `false`, so the weight is `0`,
-- and the values are the bonuses `4|φ|/5`: `16/15` and `3/5` at `true`, `3/5` and `2/5` at
-- `false`.
theorem qValue₃_one_one (s b : Bool) :
    qValue φ₃ r₃ 1 (fun _ => 1) ω₃ 1 1 (s, b) =
      if s then (if b then 16 / 15 else 3 / 5) else (if b then 3 / 5 else 2 / 5) := by
  have hw : weight φ₃ r₃ 1 (fun _ => 1) ω₃ 1 ⟨1, by norm_num⟩ = 0 := by
    rw [weight, sum_range_one]
    have ht : target φ₃ r₃ 1 (fun _ => 1) ω₃ 1 ⟨1, by norm_num⟩ 0 = 0 := by
      simp [target, qValue_of_le, r₃, ω₃]
    rw [ht, zero_smul, mulVec_zero]
  rw [qValue_of_lt φ₃ r₃ 1 _ ω₃ (by norm_num), hw, gram₃_one_inv 1 (by norm_num)]
  cases s <;> cases b <;> simp only [φ₃, Bool.false_eq_true, ↓reduceIte] <;>
    rw [sqrt_bonus_one _ _ (by norm_num)] <;> simp <;> norm_num

-- Stage `0` of the second episode: the target is `1 + max_b Q(true, b) = 1 + 16/15 = 31/15`, with
-- the next state `true` and its maximizing action `true`; the action `false` taken there would
-- give `1 + 3/5 = 8/5`, and so would the current state `false`. The weight is `124/125` and the
-- values are `168/125` and `112/125`.
theorem target₃ : target φ₃ r₃ 1 (fun _ => 1) ω₃ 1 ⟨0, by norm_num⟩ 0 = 31 / 15 := by
  simp only [target, zero_add, ω₃]
  rw [ciSup_bool]
  simp only [↓reduceIte, qValue₃_one_one, r₃]
  norm_num

theorem qValue₃_one_zero (b : Bool) :
    qValue φ₃ r₃ 1 (fun _ => 1) ω₃ 1 0 (false, b) = if b then 168 / 125 else 112 / 125 := by
  have hw : weight φ₃ r₃ 1 (fun _ => 1) ω₃ 1 ⟨0, by norm_num⟩ = ![124 / 125] := by
    rw [weight, sum_range_one, target₃, gram₃_one_inv 0 (by norm_num)]
    ext i
    fin_cases i
    simp [φ₃, ω₃, mulVec, dotProduct]
    norm_num
  rw [qValue_of_lt φ₃ r₃ 1 _ ω₃ (by norm_num), hw, gram₃_one_inv 0 (by norm_num)]
  cases b <;> simp only [φ₃, Bool.false_eq_true, ↓reduceIte] <;>
    rw [sqrt_bonus_one _ _ (by norm_num)] <;> simp [dotProduct] <;> norm_num

/-! ### Generated runs -/

-- Generated runs start in the state `false`, and the next state is the action taken.
def init₃ : ℕ → Bool := fun _ => false

def env₃ : ℕ → ℕ → Bool × Bool → Bool := fun _ _ z => z.2

-- The action of a generated run is greedy at the state the run reaches.
theorem run_snd_eq_greedy {S A ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℕ} [Fintype A]
    [Nonempty A] (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ) (lam : ℝ) (β : ℕ → ℝ)
    (init : ℕ → S) (env : ℕ → ℕ → S × A → S) (k h : ℕ) :
    (run φ r lam β init env k h).2 = greedy fun b =>
      qValue φ r lam β (run φ r lam β init env) k h ((run φ r lam β init env k h).1, b) := by
  rw [run_eq]

-- Between two actions with distinct values, the greedy action is the one with the larger value.
theorem greedy_eq_true {f : Bool → ℝ} (h : f false < f true) : greedy f = true := by
  by_contra hne
  have := le_greedy f true
  rw [Bool.eq_false_iff.2 hne] at this
  linarith

theorem greedy_eq_false {f : Bool → ℝ} (h : f true < f false) : greedy f = false := by
  by_contra hne
  have := le_greedy f false
  rw [Bool.not_eq_false] at hne
  rw [hne] at this
  linarith

-- First-episode values on the two states, on any history: the bonuses `|φ|` alone, `3/4` and `1/2`
-- at `false` and `4/3` and `3/4` at `true`, below the cap `2`.
theorem qValue₃_zero (ω : ℕ → ℕ → Bool × Bool) {h : ℕ} (hh : h < 2) (s b : Bool) :
    qValue φ₃ r₃ 1 (fun _ => 1) ω 0 h (s, b) =
      if s then (if b then 4 / 3 else 3 / 4) else (if b then 3 / 4 else 1 / 2) := by
  rw [qValue_of_lt φ₃ r₃ 1 _ ω hh, ((sweep_spec φ₃ r₃ 1 _ ω).1 ⟨h, hh⟩).2, gramMatrix_zero,
    one_smul, inv_one, one_mulVec, zero_dotProduct, zero_add, one_mul]
  cases s <;> cases b <;> simp [φ₃, dotProduct] <;> norm_num

-- The generated run on the two states: the first episode takes `true` at the state `false`
-- (`3/4 > 1/2`), moves to the state `true`, and takes `true` there (`4/3 > 3/4`).
theorem run₃_zero :
    run φ₃ r₃ 1 (fun _ => 1) init₃ env₃ 0 0 = (false, true) ∧
      run φ₃ r₃ 1 (fun _ => 1) init₃ env₃ 0 1 = (true, true) := by
  have h00 : run φ₃ r₃ 1 (fun _ => 1) init₃ env₃ 0 0 = (false, true) := by
    refine Prod.ext (run_init _ _ _ _ _ _ 0) ?_
    rw [run_snd_eq_greedy, run_init]
    exact greedy_eq_true (by
      rw [qValue₃_zero _ (by norm_num), qValue₃_zero _ (by norm_num)]
      norm_num [init₃])
  have h01 : (run φ₃ r₃ 1 (fun _ => 1) init₃ env₃ 0 1).1 = true := by
    rw [run_succ, h00]
    rfl
  refine ⟨h00, Prod.ext h01 ?_⟩
  rw [run_snd_eq_greedy, h01]
  exact greedy_eq_true (by
    rw [qValue₃_zero _ (by norm_num), qValue₃_zero _ (by norm_num)]
    norm_num)

-- Features `(3/4, 0)` for `true` and `(0, 2/3)` for `false`, at both states.
noncomputable def φ₄ : Bool × Bool → EuclideanSpace ℝ (Fin 2) :=
  fun z => WithLp.toLp 2 (if z.2 then ![3 / 4, 0] else ![0, 2 / 3])

-- Zero rewards, horizon `1`.
noncomputable def r₄ : Fin 1 → Bool × Bool → ℝ := fun _ _ => 0

-- First-episode values on any history: the bonuses `3/4` for `true` and `2/3` for `false`, below
-- the cap `1`.
theorem qValue₄_zero (ω : ℕ → ℕ → Bool × Bool) (s b : Bool) :
    qValue φ₄ r₄ 1 (fun _ => 1) ω 0 0 (s, b) = if b then 3 / 4 else 2 / 3 := by
  rw [qValue_of_lt φ₄ r₄ 1 _ ω (by norm_num), ((sweep_spec φ₄ r₄ 1 _ ω).1 ⟨0, by norm_num⟩).2,
    gramMatrix_zero, one_smul, inv_one, one_mulVec, zero_dotProduct, zero_add, one_mul]
  cases b <;> simp [φ₄, dotProduct, Fin.sum_univ_two] <;> norm_num

-- The first episode of the generated run takes `true` (`3/4 > 2/3`).
theorem run₄_zero_zero : run φ₄ r₄ 1 (fun _ => 1) init₃ env₃ 0 0 = (false, true) := by
  refine Prod.ext (run_init _ _ _ _ _ _ 0) ?_
  rw [run_snd_eq_greedy, run_init]
  exact greedy_eq_true (by rw [qValue₄_zero, qValue₄_zero]; norm_num)

-- In the second episode the Gram matrix holds the feature `(3/4, 0)` of the first, so
-- `Λ⁻¹ = diag(16/25, 1)`; the weight is `0` (zero rewards), and the values are the bonuses `3/5`
-- for `true` and `2/3` for `false`.
theorem gram₄_one_inv :
    (gramMatrix φ₄ 1 (run φ₄ r₄ 1 (fun _ => 1) init₃ env₃) 1 0)⁻¹ = !![16 / 25, 0; 0, 1] := by
  apply inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramMatrix, ellipticalGram, run₄_zero_zero, φ₄, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

theorem sqrt₄ (s b : Bool) :
    √((φ₄ (s, b)).ofLp ⬝ᵥ (!![16 / 25, 0; 0, 1] *ᵥ (φ₄ (s, b)).ofLp)) =
      if b then 3 / 5 else 2 / 3 := by
  have hq : (φ₄ (s, b)).ofLp ⬝ᵥ (!![16 / 25, 0; 0, 1] *ᵥ (φ₄ (s, b)).ofLp) =
      (if b then 3 / 5 else 2 / 3) ^ 2 := by
    cases b <;> simp [φ₄, dotProduct, mulVec, Fin.sum_univ_two] <;> norm_num
  rw [hq, Real.sqrt_sq (by cases b <;> norm_num)]

theorem qValue₄_one (s b : Bool) :
    qValue φ₄ r₄ 1 (fun _ => 1) (run φ₄ r₄ 1 (fun _ => 1) init₃ env₃) 1 0 (s, b) =
      if b then 3 / 5 else 2 / 3 := by
  have hw : weight φ₄ r₄ 1 (fun _ => 1) (run φ₄ r₄ 1 (fun _ => 1) init₃ env₃) 1
      ⟨0, by norm_num⟩ = 0 := by
    rw [weight, sum_range_one]
    have ht : target φ₄ r₄ 1 (fun _ => 1) (run φ₄ r₄ 1 (fun _ => 1) init₃ env₃) 1
        ⟨0, by norm_num⟩ 0 = 0 := by
      simp [target, qValue_of_le, r₄]
    rw [ht, zero_smul, mulVec_zero]
  rw [qValue_of_lt φ₄ r₄ 1 _ _ (by norm_num), hw, gram₄_one_inv, sqrt₄]
  cases b <;> simp <;> norm_num

-- The generated run uses its earlier episodes: the second episode takes `false` (`2/3 > 3/5`),
-- whereas the first-episode values `3/4 > 2/3` would give `true`; each episode moves to the
-- state named by its action.
theorem run₄ :
    run φ₄ r₄ 1 (fun _ => 1) init₃ env₃ 0 0 = (false, true) ∧
      (run φ₄ r₄ 1 (fun _ => 1) init₃ env₃ 0 1).1 = true ∧
      run φ₄ r₄ 1 (fun _ => 1) init₃ env₃ 1 0 = (false, false) ∧
      (run φ₄ r₄ 1 (fun _ => 1) init₃ env₃ 1 1).1 = false := by
  have h10 : run φ₄ r₄ 1 (fun _ => 1) init₃ env₃ 1 0 = (false, false) := by
    refine Prod.ext (run_init _ _ _ _ _ _ 1) ?_
    rw [run_snd_eq_greedy, run_init]
    exact greedy_eq_false (by rw [qValue₄_one, qValue₄_one]; norm_num)
  refine ⟨run₄_zero_zero, ?_, h10, ?_⟩
  · rw [run_succ, run₄_zero_zero]
    rfl
  · rw [run_succ, h10]
    rfl

/-! ### Values that are not linear in the features -/

theorem not_linear :
    ¬ ∃ θ : EuclideanSpace ℝ (Fin 1), ∀ z,
      qValue (fun z : Unit × Bool => WithLp.toLp 2 ![if z.2 then (1 : ℝ) else -1]) r₁ 1
        (fun _ => 1) ω₁ 0 0 z = ⟪WithLp.toLp 2 ![if z.2 then (1 : ℝ) else -1], θ⟫_ℝ := by
  refine (sweep_spec _ r₁ 1 (fun _ => 1) ω₁).2.2.1 one_pos one_pos 0 ((), true) ((), false)
    ?_ ?_
  · intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp at this
  · ext i
    fin_cases i
    simp

/-! ### Operation counts -/

-- For `d = 1`, two actions and horizon `2`, a step of the first episode costs `36`; the steps of
-- the second episode cost `60` (stage `0`) and `39` (stage `1`).
theorem stepCost_values :
    stepCost 1 2 2 0 0 = 36 ∧ stepCost 1 2 2 0 1 = 36 ∧ stepCost 1 2 2 1 0 = 60 ∧
      stepCost 1 2 2 1 1 = 39 := by
  decide

theorem runT_time_values :
    (runT φ₁ r₁ 1 (fun _ => 1) ω₁ 1).time = 73 ∧ (runT φ₁ r₁ 1 (fun _ => 1) ω₁ 2).time = 172 := by
  rw [(runT_spec φ₁ r₁ 1 (fun _ => 1) ω₁ 1).1, (runT_spec φ₁ r₁ 1 (fun _ => 1) ω₁ 2).1]
  decide

-- The program chooses `true` at stage `0` of the second episode, as LSVI-UCB does.
theorem runT_action : (runT φ₁ r₁ 1 (fun _ => 1) ω₁ 2).ret.2 1 0 = true := by
  rw [((runT_spec φ₁ r₁ 1 (fun _ => 1) ω₁ 2).2.2.2.1 one_pos).2.2.1 1 (by norm_num) 0]
  exact greedy₁

-- After two episodes the memory holds two records and `2 + 2 + 2 · 2 · (2 + 2) = 20` cells.
theorem runT_memory : (runT φ₁ r₁ 1 (fun _ => 1) ω₁ 2).ret.1.records.length = 2 ∧
    (runT φ₁ r₁ 1 (fun _ => 1) ω₁ 2).ret.1.cells = 20 := by
  have h := runT_spec φ₁ r₁ 1 (fun _ => 1) ω₁ 2
  refine ⟨h.2.2.2.2.1, ?_⟩
  rw [h.2.2.2.2.2.2.2.2.1]
  simp

end Cslib.MachineLearning.LSVIUCBTests
