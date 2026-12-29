/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.DissipativeNetworkConsensus
import Mathlib.Tactic.FinCases

/-!
# Tests for consensus and the characterization of dissipative networks

The two-node network with matrix $\mathbf{D} = \begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$:
its kernel is spanned by the vector of ones, the first-difference matrix is $(-1\ \ 1)$, and
$\mathbf{S}\mathbf{D} = (-2)\,\mathbf{S}$, so $\mathbf{D}$ is dissipative with
$\hat{\mathbf{D}} = (-2)$.

* Every solution of $\dot x = \mathbf{D} x$ synchronizes.
* Dissipativity gives a factorization $\mathbf{D} = \mathbf{Q}\mathbf{S}^T\mathbf{S}$ with
  negative definite symmetric part, and the factorization with $\mathbf{Q} = -I$ gives back
  dissipativity.
-/

namespace DomainsTest.Biology.Neuroscience.DissipativeNetworkConsensus

open Matrix Filter Topology
open Domains.Biology.Neuroscience.DissipativeNetworkConsensus
open WantedExt.Biology.CoupledLimitCycleSynchronizationWanted (firstDifference symmetricPart)

/-- The two-node network matrix. -/
def twoNode : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then -1 else 1

/-- The reduced matrix of the two-node network. -/
def twoNodeHat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => -2

theorem twoNode_kernel : LinearMap.ker (Matrix.toLin' twoNode) =
    Submodule.span ℝ {fun _ : Fin 2 => (1 : ℝ)} := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [mulVec, dotProduct, Fin.sum_univ_two, twoNode] at h0
    refine ⟨v 0, funext fun i => ?_⟩
    fin_cases i
    · simp
    · simp
      linarith
  · rintro ⟨a, rfl⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, twoNode]

theorem twoNode_reduction : firstDifference 1 * twoNode = twoNodeHat * firstDifference 1 := by
  ext i j
  fin_cases i
  fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, firstDifference, twoNode, twoNodeHat] <;> norm_num

theorem twoNode_dissipative (y : Fin 1 → ℝ) (hy : y ≠ 0) : y ⬝ᵥ (twoNodeHat *ᵥ y) < 0 := by
  have hy0 : y 0 ≠ 0 := fun h => hy (funext fun i => by fin_cases i; exact h)
  have : y ⬝ᵥ (twoNodeHat *ᵥ y) = -2 * y 0 ^ 2 := by
    simp [dotProduct, mulVec, twoNodeHat]
    ring
  rw [this]
  have := pow_pos (abs_pos.2 hy0) 2
  rw [sq_abs] at this
  linarith

/-- Every solution of the two-node linear system synchronizes. -/
theorem twoNode_synchronizes (x : ℝ → Fin 2 → ℝ)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (twoNode *ᵥ x t) t) :
    Tendsto (fun t => x t 0 - x t 1) atTop (𝓝 0) :=
  tendsto_sub_of_dissipative twoNode twoNode_kernel twoNodeHat twoNode_reduction
    twoNode_dissipative x hx 0 1

/-- Dissipativity of the two-node network gives a factorization. -/
theorem twoNode_factorization : ∃ Q : Matrix (Fin 2) (Fin 2) ℝ,
    twoNode = Q * (firstDifference 1)ᵀ * firstDifference 1 ∧
      ∀ w : Fin 2 → ℝ, w ≠ 0 → w ⬝ᵥ (symmetricPart Q *ᵥ w) < 0 :=
  (dissipative_iff_eq_mul_transpose_mul twoNode twoNode_kernel).1
    ⟨twoNodeHat, twoNode_reduction, twoNode_dissipative⟩

/-- The factorization with `Q = -1` gives back dissipativity. -/
theorem twoNode_dissipative_of_factorization : ∃ Dhat : Matrix (Fin 1) (Fin 1) ℝ,
    firstDifference 1 * twoNode = Dhat * firstDifference 1 ∧
      ∀ y : Fin 1 → ℝ, y ≠ 0 → y ⬝ᵥ (Dhat *ᵥ y) < 0 := by
  refine (dissipative_iff_eq_mul_transpose_mul twoNode twoNode_kernel).2 ⟨-1, ?_, fun w hw => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, firstDifference, twoNode]
  · have hv : symmetricPart (-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = -w := by
      simp only [symmetricPart, transpose_neg, transpose_one, smul_mulVec, add_mulVec,
        neg_mulVec, one_mulVec]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rw [hv, dotProduct_neg, neg_lt_zero]
    have hpos : 0 < ∑ i, w i * w i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
    simpa [dotProduct] using hpos

end DomainsTest.Biology.Neuroscience.DissipativeNetworkConsensus
