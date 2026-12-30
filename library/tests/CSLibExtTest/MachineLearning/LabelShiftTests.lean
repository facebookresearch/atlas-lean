/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LabelShift
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for label shift

Two labels, $0$ (negative) and $1$ (positive), the training label law $(1/2, 1/2)$ and a classifier
of sensitivity $9/10$ and specificity $4/5$, whose input is its own prediction:

* the confusion matrix on training data has the rows $(2/5, 1/20)$ and $(1/10, 9/20)$ and the
  determinant $7/40$;
* for the test label law $(6/7, 1/7)$, a share $3/10$ of the predictions is positive;
* every test label law with this law of predictions is $(6/7, 1/7)$, and the ratios of the label
  laws are $(12/7, 2/7)$;
* the classifier that predicts $1$ at every input gives the same law of predictions for the test
  label laws $(1/2, 1/2)$ and $(6/7, 1/7)$.

No example assumes a hypothesis.
-/

namespace CSLibExtTest.MachineLearning.LabelShift

open Finset Matrix Cslib.MachineLearning.LabelShift

-- the conditional law of the prediction given the label: specificity `4/5`, sensitivity `9/10`
private noncomputable def K : Fin 2 → Fin 2 → ℝ := ![![4 / 5, 1 / 10], ![1 / 5, 9 / 10]]

-- the training label law
private noncomputable def p : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- the test label law
private noncomputable def q : Fin 2 → ℝ := ![6 / 7, 1 / 7]

-- the training label law is positive
private lemma hp : ∀ y, 0 < p y := fun y => by fin_cases y <;> norm_num [p]

-- the confusion matrix of the classifier that returns its input
private lemma confusion_id : confusion K p id = !![2 / 5, 1 / 20; 1 / 10, 9 / 20] := by
  ext ŷ y
  fin_cases ŷ <;> fin_cases y <;> norm_num [confusion, K, p, Fin.sum_univ_two]

-- the law of the predictions of the classifier that returns its input
private lemma predLaw_id (r : Fin 2 → ℝ) :
    predLaw K r id = fun ŷ => K ŷ 0 * r 0 + K ŷ 1 * r 1 := by
  funext ŷ
  fin_cases ŷ <;> simp [predLaw, Fin.sum_univ_two]

/-- The confusion matrix has the rows $(2/5, 1/20)$ and $(1/10, 9/20)$ and the determinant
$7/40$. -/
example : confusion K p id = !![2 / 5, 1 / 20; 1 / 10, 9 / 20] ∧
    (confusion K p id).det = 7 / 40 := by
  refine ⟨confusion_id, ?_⟩
  rw [confusion_id, det_fin_two_of]
  norm_num

/-- For the test label law $(6/7, 1/7)$, a share $3/10$ of the predictions is positive. -/
example : predLaw K q id = ![7 / 10, 3 / 10] := by
  rw [predLaw_id]
  funext ŷ
  fin_cases ŷ <;> norm_num [K, q]

/-- Every test label law with the law of predictions $(7/10, 3/10)$ is $(6/7, 1/7)$, and the ratios
of the label laws are $(12/7, 2/7)$. -/
example : (∀ q' : Fin 2 → ℝ, predLaw K q' id = ![7 / 10, 3 / 10] → q' = ![6 / 7, 1 / 7]) ∧
    (fun y => q y / p y) = ![12 / 7, 2 / 7] := by
  have hq : predLaw K q id = ![7 / 10, 3 / 10] := by
    rw [predLaw_id]
    funext ŷ
    fin_cases ŷ <;> norm_num [K, q]
  have hdet : IsUnit (confusion K p id).det := by
    rw [confusion_id, det_fin_two_of]
    norm_num
  refine ⟨fun q' hq' => ?_, ?_⟩
  · exact (identify hp q hdet).2 q' (hq'.trans hq.symm)
  · funext y
    fin_cases y <;> norm_num [p, q]

/-- The classifier that predicts $1$ at every input gives the same law of predictions for the test
label laws $(1/2, 1/2)$ and $(6/7, 1/7)$. -/
example : predLaw K ![1 / 2, 1 / 2] (fun _ => 1) = predLaw K q (fun _ => 1) := by
  refine (predLaw_const (fun y => ?_) 1).1 _ _ ?_
  · fin_cases y <;> norm_num [K, Fin.sum_univ_two]
  · norm_num [q, Fin.sum_univ_two]

end CSLibExtTest.MachineLearning.LabelShift
