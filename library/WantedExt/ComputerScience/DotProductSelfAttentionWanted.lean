/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.SoftmaxJacobian
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Attention

open scoped ENNReal NNReal

/-- Dot-product self-attention on `n` tokens with `d` coordinates, flattened as
`X (i, k)`, where `i` is the token index and `k` is the coordinate index. Both the
domain and codomain carry the flattened vector ℓₚ norm through `PiLp p`.

The output is `F(X)_{i,k} = ∑_j softmax_j((X A Xᵀ)_{i,·}) X_{j,k}`, equivalently
`F(X) = softmax(X A Xᵀ) X`, with softmax applied row-wise over the `n × n` score matrix.

As an implementation note, the existing `attn` realizes this map with `dk = d`,
`WQ = √d • A`, and `WK = WV = I`: its scaled scores equal `X A Xᵀ` and its value
rows equal `X`. The parameter `hd` supplies the required `NeZero d` instance. -/
noncomputable def dot_product_self_attention (n d : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (p : ℝ≥0∞) :
    PiLp p (fun _ : Fin n × Fin d => ℝ) → PiLp p (fun _ : Fin n × Fin d => ℝ) :=
  fun X => WithLp.toLp p fun ik =>
    @attn n d d d (NeZero.of_pos hd) (fun i k => X (i, k))
      (Real.sqrt (d : ℝ) • A) (1 : Matrix (Fin d) (Fin d) ℝ)
      (1 : Matrix (Fin d) (Fin d) ℝ) ik.1 ik.2

/-- For `n ≥ 2`, `d ≥ 1`, and any nonzero real score matrix `A`, the map
`F(X) = softmax(X A Xᵀ) X`, with row-wise softmax and identity values, has unbounded
Fréchet derivative operator norm and no global Lipschitz constant for every
flattened vector ℓₚ norm, `1 ≤ p ≤ ∞`. No symmetry or definiteness is required of `A`.
Unboundedness is stated by exceeding every real bound, rather than a real supremum.

Source: H. Kim, G. Papamakarios, and A. Mnih, *The Lipschitz constant of self-attention*,
ICML 2021, PMLR 139, 5562–5571, Theorem 3.1 and Appendix C,
https://proceedings.mlr.press/v139/kim21i.html. -/
theorem_wanted dot_product_self_attention_not_globally_lipschitz
    (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A ≠ 0)
    (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] :
    let F := dot_product_self_attention n d hd A p
    (∀ B : ℝ, ∃ X : PiLp p (fun _ : Fin n × Fin d => ℝ),
      B < ‖fderiv ℝ F X‖) ∧
    (∀ K : ℝ≥0, ¬LipschitzWith K F)

end Cslib.MachineLearning.Attention
