/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.ExactLinearLumping

/-!
# Tests for exact linear lumping

* A linear system: the field $\dot x_1 = x_2$, $\dot x_2 = x_1$ has its coefficient matrix as
  Jacobian matrix, and the row $(1, 1)$ is a lumping whose row space the Jacobian matrix keeps.
* A rational exchange between two species: $\dot x_1 = (x_2 - x_1)/(1 + x_1^2 + x_2^2)$ and
  $\dot x_2 = (x_1 - x_2)/(1 + x_1^2 + x_2^2)$ conserve the total, which lumps the system into a
  constrained lumping for the total.
* A non-lumping: the first coordinate of the shear $\dot x_1 = x_2$, $\dot x_2 = 0$.
* A minimal invariant subspace: the nilpotent matrix with rows $(0, 1)$ and $(0, 0)$ carries the
  first coordinate vector to the second.
* The sampler: for $\mathbf f = (h(x_2)^2 (x_3 + x_4^2), 0, 0, 0)$ with
  $h(t) = (t - 1)(t - 2)(t - 3)$, degree bounds $8$ and $0$ and tolerance $1/10$, every sampling
  range is $81$; the Jacobian matrix vanishes where $x_2 = 2$; and the sampler returns no point
  when its first draw has $x_2 = 2$.
-/

namespace MathlibExtTest.Dynamics.ExactLinearLumping

open MathlibExt.Dynamics.ExactLinearLumping MvPolynomial Matrix Submodule

/-- The row $(1, 1)$, which has rank one. -/
noncomputable def sumRow : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => 1

theorem rank_sumRow : sumRow.rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have h : Set.range (Matrix.row sumRow) = {fun _ => (1 : ℝ)} := by
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun ⟨_, hk⟩ => hk ▸ rfl, fun hv => ⟨0, hv ▸ rfl⟩⟩
  rw [h, finrank_span_singleton]
  exact Function.ne_iff.mpr ⟨0, one_ne_zero⟩

/-- The linear system $\dot x_1 = x_2$, $\dot x_2 = x_1$. -/
noncomputable def swapField : RationalVectorField 2 where
  num := ![X 1, X 0]
  den := fun _ => 1
  den_ne_zero := fun _ => one_ne_zero

theorem jacobian_swapField (x : Fin 2 → ℝ) :
    swapField.jacobian x = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RationalVectorField.jacobian_apply, swapField, pderiv_X]

theorem domain_swapField : swapField.domain = Set.univ :=
  Set.eq_univ_of_forall fun _ => RationalVectorField.mem_domain.mpr fun _ => by simp [swapField]

/-- The total $x_1 + x_2$ obeys $\dot y = y$. -/
theorem isLumping_swapField : IsLumping swapField sumRow := by
  rw [isLumping_iff]
  refine ⟨rank_sumRow, ⟨fun _ => X 0, fun _ => 1, fun _ => one_ne_zero⟩, fun x _ => ⟨?_, ?_⟩⟩
  · simp [RationalVectorField.mem_domain]
  · ext k
    simp [RationalVectorField.toFun_apply, swapField, sumRow, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, add_comm]

example (x : Fin 2 → ℝ) :
    span ℝ (Set.range (sumRow * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ))) ≤
      span ℝ (Set.range sumRow) := by
  rw [← jacobian_swapField x]
  exact isLumping_swapField.span_range_mul_jacobian_le (by simp [domain_swapField])

/-- The linear system $\dot x_1 = x_2$, $\dot x_2 = 0$. -/
noncomputable def shearField : RationalVectorField 2 where
  num := ![X 1, 0]
  den := fun _ => 1
  den_ne_zero := fun _ => one_ne_zero

/-- The row $(1, 0)$. -/
noncomputable def firstRow : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j => if j = 0 then 1 else 0

/-- The first coordinate does not lump the shear. -/
example : ¬ IsLumping shearField firstRow := by
  -- The Jacobian matrix carries the row `(1, 0)` to `(0, 1)`, which is not a multiple of `(1, 0)`.
  intro h
  have hJ := h.span_range_mul_jacobian_le (x := 0)
    (by simp [RationalVectorField.mem_domain, shearField])
  have hrow : (firstRow * shearField.jacobian 0) 0 = fun j => if j = 1 then 1 else 0 := by
    ext j
    fin_cases j <;> simp [RationalVectorField.jacobian_apply, shearField, firstRow,
      Matrix.mul_apply, pderiv_X]
  have hmem := hJ (subset_span ⟨0, hrow⟩)
  have hrange : Set.range firstRow = {fun j => if j = 0 then 1 else 0} := by
    ext v
    simp only [Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hk⟩ => hk ▸ rfl, fun hv => ⟨0, hv ▸ rfl⟩⟩
  rw [hrange, mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have h1 := congrFun ha 1
  simp at h1

/-- The exchange $\dot x_1 = (x_2 - x_1)/q$, $\dot x_2 = (x_1 - x_2)/q$ with
$q = 1 + x_1^2 + x_2^2$. -/
noncomputable def exchangeField : RationalVectorField 2 where
  num := ![X 1 - X 0, X 0 - X 1]
  den := fun _ => 1 + X 0 ^ 2 + X 1 ^ 2
  den_ne_zero := fun _ h => by
    have := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) h
    simp at this

/-- The single-class partition lumps the exchange, with $\dot y = 0$. -/
theorem isLumping_exchangeField :
    IsLumping exchangeField (partitionMatrix fun _ => (0 : Fin 1)) := by
  have hL : partitionMatrix (fun _ : Fin 2 => (0 : Fin 1)) = sumRow := by
    ext j i
    simp [partitionMatrix_apply, sumRow, Subsingleton.elim j 0]
  rw [hL, isLumping_iff]
  refine ⟨rank_sumRow, ⟨fun _ => 0, fun _ => 1, fun _ => one_ne_zero⟩, fun x _ => ⟨?_, ?_⟩⟩
  · simp [RationalVectorField.mem_domain]
  · ext k
    simp only [RationalVectorField.toFun_apply, exchangeField, sumRow, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    simp
    ring

example : IsConstrainedLumping exchangeField (Matrix.of fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ))
    (partitionMatrix fun _ => (0 : Fin 1)) :=
  isLumping_exchangeField.isConstrainedLumping_partitionMatrix

/-- The second coordinate vector lies in the minimal subspace that contains the first and is
invariant under the matrix with rows $(0, 1)$ and $(0, 0)$. -/
example : (![0, 1] : Fin 2 → ℝ) ∈
    minimalInvariant {(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)}
      (span ℝ {(![1, 0] : Fin 2 → ℝ)}) := by
  have h₁ : (![1, 0] : Fin 2 → ℝ) ∈ minimalInvariant {(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)}
      (span ℝ {![1, 0]}) :=
    le_minimalInvariant (subset_span rfl)
  have h₂ := isInvariant_iff.mp isInvariant_minimalInvariant _ rfl _ h₁
  convert h₂ using 1
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The same vector, as a word: the first coordinate vector times the nilpotent matrix. -/
example : (![0, 1] : Fin 2 → ℝ) ∈
    minimalInvariant {(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)}
      (span ℝ {(![1, 0] : Fin 2 → ℝ)}) := by
  rw [minimalInvariant_eq_span_words]
  refine subset_span ⟨![1, 0], subset_span rfl, [!![0, 1; 0, 0]], by simp, ?_⟩
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The cubic $h(t) = (t - 1)(t - 2)(t - 3)$ in the second variable. -/
noncomputable def trapCubic : MvPolynomial (Fin 4) ℝ := (X 1 - 1) * (X 1 - 2) * (X 1 - 3)

/-- The field $\mathbf f = (h(x_2)^2 (x_3 + x_4^2), 0, 0, 0)$. -/
noncomputable def trapField : RationalVectorField 4 where
  num := ![trapCubic ^ 2 * (X 2 + X 3 ^ 2), 0, 0, 0]
  den := fun _ => 1
  den_ne_zero := fun _ => one_ne_zero

/-- Every sampling range for the degree bounds $8$ and $0$ and the tolerance $1/10$ in dimension
$4$ is $81$. -/
example (k : ℕ) : RationalVectorField.samplingRange 4 8 0 k (1 / 10) = 81 := by
  simp only [RationalVectorField.samplingRange_def, Nat.cast_zero, mul_zero, add_zero]
  norm_num

/-- The Jacobian matrix of the field vanishes at every point with $x_2 = 2$. -/
theorem jacobian_trapField {x : Fin 4 → ℝ} (hx : x 1 = 2) : trapField.jacobian x = 0 := by
  have h : MvPolynomial.eval x trapCubic = 0 := by simp [trapCubic, hx]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RationalVectorField.jacobian_apply, trapField, Derivation.leibniz,
      Derivation.leibniz_pow, h]

/-- The sampler returns no point when its first draw has $x_2 = 2$. -/
example {K : ℕ} (z : Fin (K + 1) → Fin 4 → ℕ) (hz : z 0 1 = 2) : trapField.samplerCount z = 0 := by
  rw [RationalVectorField.samplerCount_eq_iff]
  refine ⟨Or.inr ⟨Nat.succ_pos K, ?_⟩, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  rw [jacobian_trapField (by simp [hz])]
  exact zero_mem _

end MathlibExtTest.Dynamics.ExactLinearLumping
