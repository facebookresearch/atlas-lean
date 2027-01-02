/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.PerturbationLemma

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.PerturbationLemmaTests

open scoped Matrix Matrix.Norms.L2Operator
open Matrix
open Cslib.Complexity.Classes.QMA

/-- Projector onto the first basis vector of $\mathbb{C}^2$. -/
noncomputable def projLow : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]

/-- Unperturbed Hamiltonian $\operatorname{diag}(0, 2)$: zero on the range of the projector and
gap $2$ above it. -/
noncomputable def hamGap : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 2]

/-- The projector is Hermitian. -/
theorem projLow_isHermitian : projLow.IsHermitian := by
  simp [projLow, IsHermitian, diagonal_conjTranspose]

/-- The projector is idempotent. -/
theorem projLow_mul_self : projLow * projLow = projLow := by
  simp [projLow, diagonal_mul_diagonal]

/-- The unperturbed Hamiltonian is at least $2$ on the kernel of the projector. -/
theorem hamGap_gap (w : Fin 2 → ℂ) (hw : projLow *ᵥ w = 0) :
    2 * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (hamGap *ᵥ w)).re := by
  have h0 : w 0 = 0 := by
    have := congrFun hw 0
    simpa [projLow, mulVec_diagonal] using this
  simp [hamGap, dotProduct, Fin.sum_univ_two, mulVec_diagonal, h0]
  exact le_of_eq (by ring)

/-- The resolvent of $\operatorname{diag}(0, 2)$ at $z = 1$ on the high-energy subspace is
$\operatorname{diag}(0, (1 - 2)^{-1}) = \operatorname{diag}(0, -1)$. -/
theorem plusResolvent_hamGap :
    plusResolvent hamGap projLow 1 = diagonal ![0, -1] := by
  refine plusResolvent_eq_of projLow_isHermitian projLow_mul_self hamGap_gap
    (by norm_num : (1 : ℝ) < 2) _ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [projLow]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projLow, hamGap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply, diagonal, show (1 : ℂ) - 2 = -1 by norm_num]

/-- Without a perturbation the self-energy of a Hamiltonian vanishing on the low-energy subspace
is zero. -/
theorem selfEnergy_hamGap (z : ℝ) : selfEnergy hamGap projLow z = 0 := by
  have h : projLow * hamGap = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [projLow, hamGap]
  simp [selfEnergy, h]

/-- The third-order expansion applies to the gapped example with any perturbation of norm at
most $1/2$ at $z = 1$. -/
example (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : ‖V‖ ≤ 1 / 2) :
    ‖selfEnergy (hamGap + V) projLow 1 -
        (projLow * V * projLow + projLow * V * plusResolvent hamGap projLow 1 * V * projLow +
          projLow * V * plusResolvent hamGap projLow 1 * V * plusResolvent hamGap projLow 1 *
            V * projLow)‖ ≤
      (1 / 2) ^ 4 / ((2 - 1) ^ 2 * (2 - 1 / 2 - 1)) :=
  selfEnergy_third_order
    (by rw [IsHermitian, hamGap, diagonal_conjTranspose]; congr 1; ext i; fin_cases i <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [projLow, hamGap])
    projLow_isHermitian projLow_mul_self hamGap_gap hV (by norm_num)

end Cslib.Complexity.Classes.QMA.PerturbationLemmaTests
