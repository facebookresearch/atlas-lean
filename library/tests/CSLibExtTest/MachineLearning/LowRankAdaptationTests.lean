/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LowRankAdaptation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for the first step of low-rank adaptation

For $2 \times 2$ weights, rank $1$, $A = (1, 0)$ and the linear loss
$L(W) = \sum_{i, j} G_{ij} W_{ij}$ with $G = \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$:

* from $B = 0$ the gradient in $B$ is $G A^\top = (1, 3)^\top$, the gradient in $A$ is $0$, and the
  step of size $\eta$ gives the weight $W_0 - \eta\, G A^\top A$, with
  $G A^\top A = \begin{pmatrix} 1 & 0 \\ 3 & 0 \end{pmatrix}$;
* $A A^\top = 1$, and the squared Frobenius norms of $G A^\top A$ and $G$ are $10$ and $30$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.MachineLearning.LowRankAdaptation

open Matrix Finset Cslib.MachineLearning.LowRankAdaptation
open scoped Matrix.Norms.Frobenius

-- The gradient of the linear loss.
private noncomputable def G : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]

-- The rank-one factor.
private noncomputable def A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

-- The transpose of the rank-one factor.
private lemma A_transpose : Aᵀ = !![1; 0] := by
  ext k j
  fin_cases k <;> fin_cases j <;> rfl

-- The linear loss with gradient `G`, as a linear map.
private noncomputable def linLoss : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun W := ∑ k, ∑ j, G k j * W k j
  map_add' X Y := by
    simp only [Matrix.add_apply, mul_add, sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

-- The linear loss as a continuous linear map.
private noncomputable def L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap linLoss

-- The derivative of the linear loss is the loss itself.
private lemma fderiv_L (W H : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ (⇑L) W H = ∑ k, ∑ j, G k j * H k j :=
  (congrArg (fun T => T H) (L.hasFDerivAt (x := W)).fderiv).trans rfl

/-- From $B = 0$, the gradient in $B$ is $G A^\top$, the gradient in $A$ is $0$, and one step of
size $\eta$ gives the weight $W_0 - \eta \begin{pmatrix} 1 & 0 \\ 3 & 0 \end{pmatrix}$. -/
example (W₀ : Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ) :
    G * Aᵀ = !![1; 3] ∧
      W₀ + (0 - η • (G * Aᵀ)) * (A - η • (0 : Matrix (Fin 1) (Fin 2) ℝ)) =
        W₀ - η • !![1, 0; 3, 0] := by
  have hd := fderiv_lowRank (L := ⇑L) W₀ (0 : Matrix (Fin 2) (Fin 1) ℝ) A G
    (by rw [Matrix.zero_mul, add_zero]; exact L.differentiableAt)
    (by rw [Matrix.zero_mul, add_zero]; exact fderiv_L W₀)
  have hΓ : ∀ (dB : Matrix (Fin 2) (Fin 1) ℝ) (dA : Matrix (Fin 1) (Fin 2) ℝ),
      fderiv ℝ (fun p : Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 1) (Fin 2) ℝ =>
          L (W₀ + p.1 * p.2)) (0, A) (dB, dA) =
        ∑ k, ∑ a, (G * Aᵀ) k a * dB k a + ∑ a, ∑ j, (0 : Matrix (Fin 1) (Fin 2) ℝ) a j * dA a j :=
    fun dB dA => by rw [hd.2]; simp
  obtain ⟨-, -, -, hstep⟩ := first_step W₀ A G (L.differentiableAt (x := W₀)) (fderiv_L W₀) hΓ η
  refine ⟨?_, hstep.trans ?_⟩
  · rw [A_transpose]
    ext k j
    fin_cases k <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [A_transpose]
    congr 2
    ext k j
    fin_cases k <;> fin_cases j <;> simp [G, A, Matrix.mul_apply]

/-- With $A A^\top = 1$, the projected gradient $G A^\top A$ has squared Frobenius norm $10$,
against $30$ for $G$. -/
example : A * Aᵀ = 1 ∧ ∑ k, ∑ j, (G * (Aᵀ * A)) k j ^ 2 = 10 ∧ ∑ k, ∑ j, G k j ^ 2 = 30 ∧
    ∑ k, ∑ j, (G * (Aᵀ * A)) k j ^ 2 ≤ ∑ k, ∑ j, G k j ^ 2 := by
  have hA : A * Aᵀ = 1 := by
    rw [A_transpose]
    ext k j
    fin_cases k; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hA, ?_, ?_, ((projection hA).2.2.2 G).2.1⟩
  · rw [A_transpose]
    simp [G, A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · simp [G, Fin.sum_univ_two]
    norm_num

end CSLibExtTest.MachineLearning.LowRankAdaptation
