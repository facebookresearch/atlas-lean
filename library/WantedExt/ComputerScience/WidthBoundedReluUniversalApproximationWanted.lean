/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.DepthSeparationPieces
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Width-bounded universal approximation for deep ReLU networks

Lu, Pu, Wang, Hu and Wang prove that feedforward ReLU networks of arbitrary finite depth and
hidden width at most `n + 4` are dense in `L¹(ℝⁿ)`, while hidden width at most `n` cannot
approximate any integrable function with support of positive measure.

The existing `Net` and `IsReluNetUpTo` APIs describe the hidden layers. The predicate
`RealizableWithWidthAtMost` adds the source's affine output layer, whose activation is the identity;
this matters because the target functions may have either sign. Depth zero denotes an affine map
with no hidden layer. For positive depth, every hidden width is positive and at most the stated
bound.

## References

* Zhou Lu, Hongming Pu, Feicheng Wang, Zhiqiang Hu and Liwei Wang, *The expressive power of
  neural networks: a view from the width*, Advances in Neural Information Processing Systems 30
  (2017), Theorems 1 and 2,
  <https://proceedings.neurips.cc/paper/2017/hash/32cbf687880eb1674a07bf717761dd3a-Abstract.html>.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.WidthBoundedRelu

open Cslib.MachineLearning.Backpropagation
open Cslib.MachineLearning.DepthSeparationPieces
open MeasureTheory
open scoped BigOperators ENNReal

/-- Layer widths obtained by prepending the input dimension to the sequence of hidden widths:
layer zero has width `input`, and layer `k + 1` has width `hidden k`. -/
def layerWidths (input : ℕ) (hidden : ℕ → ℕ) : ℕ → ℕ
  | 0 => input
  | k + 1 => hidden k

/-- A scalar function on `ℝⁿ` is realized by a fully connected ReLU network with hidden width at
most `width` when some finite sequence of positive-width ReLU hidden layers, each no wider than
`width`, is followed by an affine scalar readout. The depth may be zero, in which case the function
is affine and the hidden-width condition is vacuous.

`Net` supplies a full weight matrix and bias vector at each layer through `IsReluNetUpTo`, so
this is the fully connected architecture of Lu et al.; weights are allowed to vanish. The readout is
kept outside `IsReluNetUpTo` because the source gives output neurons the identity activation. -/
def RealizableWithWidthAtMost (input width : ℕ)
    (F : EuclideanSpace ℝ (Fin input) → ℝ) : Prop :=
  ∃ (depth : ℕ) (hidden : ℕ → ℕ)
    (N : Net (layerWidths input hidden))
    (a : Fin (layerWidths input hidden depth) → ℝ) (b : ℝ),
    (∀ k < depth, 0 < hidden k ∧ hidden k ≤ width) ∧
      IsReluNetUpTo (layerWidths input hidden) N depth ∧
      ∀ x, F x = (∑ j, a j * (N.forward depth x) j) + b

/-- **Universal approximation by width-bounded ReLU networks** (Lu et al., Theorem 1).
For every positive input dimension `n`, every Lebesgue-integrable `f : ℝⁿ → ℝ`, and every
`ε > 0`, a finite-depth fully connected ReLU network with every hidden layer of width at most
`n + 4` and an affine scalar output has `L¹` error less than `ε`.

The error is stated with Mathlib's extended-valued `eLpNorm`; unlike the Bochner integral, this is
`∞` rather than `0` for a non-integrable error, so the inequality cannot hold vacuously. -/
theorem_wanted exists_realizableWithWidthAtMost_eLpNorm_sub_lt
    (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Integrable f volume) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ,
      RealizableWithWidthAtMost n (n + 4) F ∧
        eLpNorm (fun x => f x - F x) 1 volume < ENNReal.ofReal ε

/-- **Width `n` does not approximate non-negligible integrable functions** (Lu et al., Theorem 2).
Let `n ≥ 1`, let `f : ℝⁿ → ℝ` be Lebesgue integrable, and suppose its nonzero set has positive
Lebesgue measure. For every function `F` represented by a finite-depth fully connected ReLU network
with every hidden layer of width at most `n` and an affine scalar output, its `L¹` error from `f` is
either infinite or exactly the `L¹` norm of `f`.

The second alternative is attained by the identically zero network. The source concludes the
stated disjunction; it does not assert here that zero is the only network attaining the finite
alternative. -/
theorem_wanted eLpNorm_sub_eq_top_or_eq_of_realizableWithWidthAtMost
    (n : ℕ) (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Integrable f volume)
    (hsupport : 0 < volume {x | f x ≠ 0})
    (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (hF : RealizableWithWidthAtMost n n F) :
    eLpNorm (fun x => f x - F x) 1 volume = ∞ ∨
      eLpNorm (fun x => f x - F x) 1 volume = eLpNorm f 1 volume

end Cslib.MachineLearning.WidthBoundedRelu
