/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.LayerwiseSpectralNorm
import Mathlib.Tactic.NormNum

/-!
# Tests for the layerwise spectral-norm bound

The examples apply
`Cslib.MachineLearning.Backpropagation.Net.norm_forward_sub_le_prod_spectral_norm`
to a biased depth-one affine network and a depth-two network with absolute-value hidden
activation and affine output. Both use nonzero rectangular weights and distinct inputs.
The forward-value checks include a negative output, distinguishing the affine output
from an activated one.

The private fixtures are `CSLibExtTest.ComputerScience.LayerwiseSpectralNorm.widths`,
`CSLibExtTest.ComputerScience.LayerwiseSpectralNorm.weights`,
`CSLibExtTest.ComputerScience.LayerwiseSpectralNorm.biases`,
`CSLibExtTest.ComputerScience.LayerwiseSpectralNorm.affine`,
`CSLibExtTest.ComputerScience.LayerwiseSpectralNorm.hidden`,
`CSLibExtTest.ComputerScience.LayerwiseSpectralNorm.negativeInput`, and
`CSLibExtTest.ComputerScience.LayerwiseSpectralNorm.positiveInput`.

## References

* M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas,
  *Efficient and accurate estimation of Lipschitz constants for deep neural networks*,
  NeurIPS 2019, Section 2,
  https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html.
* A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
  efficient estimation*, NeurIPS 2018, Proposition 1 (Section 4),
  https://proceedings.neurips.cc/paper/2018/hash/d54e99a6c03704e95e6965532dec148b-Abstract.html.
-/

set_option autoImplicit false

namespace CSLibExtTest.ComputerScience.LayerwiseSpectralNorm

open Cslib.MachineLearning.Backpropagation
open scoped Matrix Matrix.Norms.L2Operator BigOperators

private def widths (k : ℕ) : ℕ := k + 1

private def weights (k : ℕ) : Matrix (Fin (widths (k + 1))) (Fin (widths k)) ℝ :=
  fun _ _ => (k : ℝ) + 2

private def biases (k : ℕ) : EuclideanSpace ℝ (Fin (widths (k + 1))) :=
  WithLp.toLp 2 (fun _ => if k = 0 then 1 else -10)

private noncomputable def affine : Net widths where
  layer k x := WithLp.toLp 2 (fun i => (weights k *ᵥ x) i + biases k i)

private noncomputable def hidden : Net widths where
  layer k x := WithLp.toLp 2 (fun i =>
    if k = 0 then |(weights k *ᵥ x) i + biases k i|
    else (weights k *ᵥ x) i + biases k i)

private def negativeInput : EuclideanSpace ℝ (Fin (widths 0)) :=
  WithLp.toLp 2 (fun _ => -1)

private def positiveInput : EuclideanSpace ℝ (Fin (widths 0)) :=
  WithLp.toLp 2 (fun _ => 2)

example : ‖affine.forward 1 negativeInput - affine.forward 1 positiveInput‖ ≤
    ‖weights 0‖ * ‖negativeInput - positiveInput‖ := by
  have h := affine.norm_forward_sub_le_prod_spectral_norm 1 (by decide)
    (fun k _ => Nat.succ_le_succ (Nat.zero_le k)) weights biases
    (fun t : ℝ => |t|)
    (by
      convert (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ)) using 1)
    (by
      intro k hk
      exact (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le k)) hk).elim)
    (by intro k _ x i; rfl) negativeInput positiveInput
  simpa only [Finset.prod_range_one] using h

example : ‖hidden.forward 2 negativeInput - hidden.forward 2 positiveInput‖ ≤
    (‖weights 0‖ * ‖weights 1‖) * ‖negativeInput - positiveInput‖ := by
  have h := hidden.norm_forward_sub_le_prod_spectral_norm 2 (by decide)
    (fun k _ => Nat.succ_le_succ (Nat.zero_le k)) weights biases
    (fun t : ℝ => |t|)
    (by
      convert (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ)) using 1)
    (by
      intro k hk x i
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hk))
      subst k
      rfl)
    (by
      intro k hk x i
      have hk1 : k = 1 := Nat.add_right_cancel hk
      subst k
      rfl) negativeInput positiveInput
  simpa only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul] using h

example : affine.forward 1 negativeInput = WithLp.toLp 2 (fun _ => -1) := by
  ext i
  norm_num [Net.forward, affine, weights, biases, negativeInput, widths,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example : affine.forward 1 positiveInput = WithLp.toLp 2 (fun _ => 5) := by
  ext i
  norm_num [Net.forward, affine, weights, biases, positiveInput, widths,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example : hidden.forward 2 negativeInput = WithLp.toLp 2 (fun _ => -4) := by
  ext i
  norm_num [Net.forward, hidden, weights, biases, negativeInput, widths,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example : hidden.forward 2 positiveInput = WithLp.toLp 2 (fun _ => 20) := by
  ext i
  norm_num [Net.forward, hidden, weights, biases, positiveInput, widths,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end CSLibExtTest.ComputerScience.LayerwiseSpectralNorm
