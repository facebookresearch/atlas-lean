/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.TargetNetwork

/-!
# Tests for target networks

* One step per refresh is the temporal-difference step `w̄ - α (A w̄ - b - M w̄)`.
* Supervised regression (`M = 0`): the targets converge for rare refreshes.
* The first example of `targetNetwork_helps_or_hurts` comes from a decision process: two states
  with data (features `e₁`, `e₂`, data law `(10/11, 1/11)`) lead to two states without data
  (features `(3/2, -3) / γ` and `(1, -2) / γ`). Then `Φᵀ D Φ = (10/11) diag(1, 1/10)` and
  `γ Φᵀ D P Φ = (10/11) diag(1, 1/10) K`, and a step of size `α` on these matrices is a step of
  size `(10/11) α` on `diag(1, 1/10)` and `diag(1, 1/10) K`.
-/

open Matrix Filter
open scoped Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.TargetNetwork

/-! ### One step per refresh -/

-- With one step per refresh, the next target is the temporal-difference step.
example {d : Type*} [Fintype d] [DecidableEq d] (α : ℝ) (A M : Matrix d d ℝ) (b wt : d → ℝ) :
    targetUpdate α A M b 1 wt = wt - α • (A *ᵥ wt - b - M *ᵥ wt) := rfl

/-! ### Supervised regression -/

-- With `M = 0` (no bootstrapping) the targets converge for rare refreshes.
example {d : Type*} [Fintype d] [DecidableEq d] {α : ℝ} {A : Matrix d d ℝ} (hA : IsUnit A)
    (hα : Tendsto (fun N ↦ (1 - α • A) ^ N) atTop (𝓝 0)) (b : d → ℝ) :
    ∃ N₀, ∀ N ≥ N₀, ∀ w₀, Tendsto (targetIterate α A 0 b N w₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det _).1 hA
  have hw : (A - 0) *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [sub_zero, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hK : Tendsto (fun k ↦ (A⁻¹ * 0) ^ k) atTop (𝓝 (0 : Matrix d d ℝ)) := by
    rw [mul_zero]
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk ↦
      (zero_pow (Nat.one_le_iff_ne_zero.1 hk)).symm⟩)
  exact (targetIterate_sub hA hw).2.2.2 hα hK

/-! ### A decision process for the first example -/

-- Features `e₁`, `e₂`, `(3/2, -3) / γ`, `(1, -2) / γ` of four states.
private noncomputable def features (γ : ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; 0, 1; 3 / 2 / γ, -3 / γ; 1 / γ, -2 / γ]

-- The data law `(10/11, 1/11, 0, 0)` as a diagonal matrix.
private noncomputable def dataLaw : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![10 / 11, 1 / 11, 0, 0]

-- The transitions `s₁ → s₃`, `s₂ → s₄`, and `s₃`, `s₄` absorbing.
private def transitions : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 0, 0, 1]

-- The matrices of expected updates of the process are `10/11` times those of the first example.
example {γ : ℝ} (hγ : γ ≠ 0) :
    (features γ)ᵀ * dataLaw * features γ = (10 / 11 : ℝ) • !![1, 0; 0, 1 / 10] ∧
    γ • ((features γ)ᵀ * dataLaw * transitions * features γ) =
      (10 / 11 : ℝ) • (!![1, 0; 0, 1 / 10] * !![3 / 2, -3; 1, -2]) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [features, dataLaw, Matrix.mul_apply, Fin.sum_univ_four]; norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [features, dataLaw, transitions, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp

-- A step of size `α` on `c A`, `c M` and `c b` is a step of size `c α` on `A`, `M` and `b`.
example {d : Type*} [Fintype d] [DecidableEq d] (α c : ℝ) (A M : Matrix d d ℝ) (b : d → ℝ)
    (N : ℕ) (w₀ : d → ℝ) :
    targetIterate α (c • A) (c • M) (c • b) N w₀ = targetIterate (c * α) A M b N w₀ := by
  have hstep : tdStep α (c • A) (c • M) (c • b) = tdStep (c * α) A M b := by
    funext wt v
    simp only [tdStep, smul_mulVec, ← smul_sub, smul_smul, mul_comm α c]
  have hupd : targetUpdate α (c • A) (c • M) (c • b) N = targetUpdate (c * α) A M b N := by
    funext wt
    simp only [targetUpdate, hstep]
  funext k
  simp only [targetIterate, hupd]

end Cslib.Algorithms.Lean.MarkovDecision.TargetNetwork
