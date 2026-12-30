/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Classification.LogisticSVM
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hard-margin support vector machines

The zero set of the unpenalized hinge loss gives the feasible classifiers. In both programs
the objective is the squared Euclidean norm of the weight vector, written as its dot product
with itself. Feasibility is a separate requirement because `IsMinOn` compares values without
requiring the candidate to belong to the constraint set.
-/

@[expose] public section

namespace Cslib.MachineLearning.LogisticSVM

open Matrix

variable {m d : ℕ}

/-- For any real labels and finitely many features, the SVM objective with zero penalty
vanishes exactly when every signed affine score is at least one. -/
theorem svmObjective_zero_eq_zero_iff {ι : Type*} [Fintype ι] (X : Matrix (Fin m) ι ℝ)
    (y : Fin m → ℝ) (w : ι → ℝ) (b : ℝ) :
    svmObjective X y 0 w b = 0 ↔ ∀ i, 1 ≤ y i * (w ⬝ᵥ X i + b) := by
  rw [svmObjective, zero_mul, add_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_left _ _)]
  simp only [Finset.mem_univ, forall_const, max_eq_left_iff, sub_nonpos, mulVec]
  exact forall_congr' fun i => by rw [dotProduct_comm (X i) w]

variable (X : Matrix (Fin m) (Fin d) ℝ) (y : Fin m → ℝ)

/-- **Affine hard-margin SVM.** On a nonempty sample in positive dimension with labels
in $\{-1,1\}$, the pair `(w, b)` attains signed scores of at least one and minimizes the
squared Euclidean norm of `w` among all such pairs. The offset `b` is unpenalized.

The proofs `_hm`, `_hd`, and `_hy` record the sample assumptions. The score and norm
formulas are independent of those proofs.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms* (§§15.1 and 15.1.1, (15.2) and (15.3), pp. 204–205; §26.3, (26.19),
p. 384)][shalevshwartz2014understanding] (not read; unverified). -/
def IsAffineHardMarginSolution (_hm : 0 < m) (_hd : 0 < d) (_hy : ∀ i, y i = 1 ∨ y i = -1)
    (w : Fin d → ℝ) (b : ℝ) : Prop :=
  svmObjective X y 0 w b = 0 ∧
    IsMinOn (fun p : (Fin d → ℝ) × ℝ => p.1 ⬝ᵥ p.1)
      {p | svmObjective X y 0 p.1 p.2 = 0} (w, b)

/-- **Homogeneous hard-margin SVM.** On a nonempty sample in positive dimension with
labels in $\{-1,1\}$, a solution is a vector `w` of minimum squared Euclidean norm among
those giving signed scores of at least one with zero offset. The solution is the minimizing
vector itself, without normalization.

The proofs `_hm`, `_hd`, and `_hy` record the sample assumptions. The score and norm
formulas are independent of those proofs.

Source: [S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms* (§§15.1 and 15.1.1, (15.2) and (15.3), pp. 204–205; §26.3, (26.19),
p. 384)][shalevshwartz2014understanding] (not read; unverified). -/
def IsHomogeneousHardMarginSolution (_hm : 0 < m) (_hd : 0 < d)
    (_hy : ∀ i, y i = 1 ∨ y i = -1) (w : Fin d → ℝ) : Prop :=
  svmObjective X y 0 w 0 = 0 ∧
    IsMinOn (fun v => v ⬝ᵥ v) {v | svmObjective X y 0 v 0 = 0} w

variable (hm : 0 < m) (hd : 0 < d) (hy : ∀ i, y i = 1 ∨ y i = -1)

/-- For a nonempty sample in positive dimension with labels in $\{-1,1\}$, a pair solves
the affine program exactly when it satisfies every margin constraint and its squared
weight norm is at most that of every feasible pair. -/
theorem isAffineHardMarginSolution_iff (w : Fin d → ℝ) (b : ℝ) :
    IsAffineHardMarginSolution X y hm hd hy w b ↔
      (∀ i, 1 ≤ y i * (w ⬝ᵥ X i + b)) ∧
      ∀ v c, (∀ i, 1 ≤ y i * (v ⬝ᵥ X i + c)) → w ⬝ᵥ w ≤ v ⬝ᵥ v := by
  simp only [IsAffineHardMarginSolution, isMinOn_iff, Prod.forall, Set.mem_ofPred_eq,
    svmObjective_zero_eq_zero_iff]

/-- For a nonempty sample in positive dimension with labels in $\{-1,1\}$, a vector solves
the homogeneous program exactly when it satisfies every zero-offset margin constraint and
minimizes squared norm over those same constraints. -/
theorem isHomogeneousHardMarginSolution_iff (w : Fin d → ℝ) :
    IsHomogeneousHardMarginSolution X y hm hd hy w ↔
      (∀ i, 1 ≤ y i * (w ⬝ᵥ X i)) ∧
      ∀ v, (∀ i, 1 ≤ y i * (v ⬝ᵥ X i)) → w ⬝ᵥ w ≤ v ⬝ᵥ v := by
  simp only [IsHomogeneousHardMarginSolution, isMinOn_iff, Set.mem_ofPred_eq,
    svmObjective_zero_eq_zero_iff, add_zero]

end Cslib.MachineLearning.LogisticSVM
