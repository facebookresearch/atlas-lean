/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralNetworks.SobolevUnitBall

/-!
# The Lipschitz representative of a Sobolev function on the cube (wanted statement)

For $n \ge 1$, every function in the Sobolev unit ball $F_{n,d}$ on the cube $Q = [0, 1]^d$
(`Cslib.MachineLearning.sobolevUnitBall`) agrees almost everywhere on the interior of $Q$ with a
function that is $n - 1$ times continuously differentiable on $Q$, derivatives at the boundary
being taken within $Q$, whose $(n-1)$-th order derivative is Lipschitz on $Q$.

## References

The ATLAS page takes pointwise values of elements of $F_{n,d}$ from this representative. Source:
D. Yarotsky, "Error bounds for approximations with deep ReLU networks", Neural Networks 94 (2017),
103–114 (not read; unverified); read in arXiv:1610.01145v3, whose numbering and pages are used:
Section 3.2, p. 9, where $W^{n,\infty}([0, 1]^d)$ is described equivalently, without proof,
through the functions of $C^{n-1}([0, 1]^d)$ with Lipschitz $(n-1)$-th order derivatives.
-/

set_option autoImplicit false

namespace Cslib.MachineLearning.SobolevUnitBall

open MeasureTheory

/-- **Lipschitz representative of a function in the Sobolev unit ball.** Let $n \ge 1$ and $d$ be
integers, let $Q = [0, 1]^d$ in the Euclidean space `EuclideanSpace ℝ (Fin d)`, and let $f$ lie in
the Sobolev unit ball $F_{n,d}$ (`Cslib.MachineLearning.sobolevUnitBall n d`). Then there is a
function $g : \mathbb R^d \to \mathbb R$ such that $g = f$ almost everywhere on the interior of $Q$
for Lebesgue measure, $g$ is $n - 1$ times continuously differentiable on $Q$ (`ContDiffOn`, with
derivatives within $Q$ at its boundary), and its derivative of order $n - 1$ within $Q$
(`iteratedFDerivWithin`) is Lipschitz on $Q$ for some constant.

Source: D. Yarotsky, "Error bounds for approximations with deep ReLU networks", Neural Networks 94
(2017) (not read; unverified); read in arXiv:1610.01145v3, whose numbering and pages are used:
Section 3.2, p. 9, the sentence describing $W^{n,\infty}([0, 1]^d)$ through $C^{n-1}$ functions
with Lipschitz $(n-1)$-th order derivatives, which the source states without proof; the ATLAS
page's sentence on pointwise values. -/
public theorem_wanted exists_lipschitz_representative {n d : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ Cslib.MachineLearning.sobolevUnitBall n d) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ᵐ x ∂(volume.restrict
        (interior {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1})), g x = f x) ∧
      ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) g
        {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1} ∧
      ∃ K : NNReal, LipschitzOnWith K
        (iteratedFDerivWithin ℝ (n - 1) g {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1})
        {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1}

end Cslib.MachineLearning.SobolevUnitBall
