/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public noncomputable section

open scoped TensorProduct

namespace WantedExt.QuantumInformation.OperatorVectorCorrespondenceWanted

/-- **Operator-vector correspondence.** Let $X = \mathbb{C}^{\Sigma}$ and
$Y = \mathbb{C}^{\Gamma}$ be complex Euclidean spaces over the finite index sets
$\Sigma$ and $\Gamma$, with standard bases $(e_a)_{a \in \Sigma}$ and
$(e_b)_{b \in \Gamma}$. Write $\mathrm{L}(Y, X)$ for the space of linear operators
from $Y$ to $X$, and $E_{a,b} \in \mathrm{L}(Y, X)$ for the matrix unit whose entry
in row $a$ and column $b$ is $1$ and whose other entries are $0$. The
operator-vector correspondence is the linear map
$\operatorname{vec} : \mathrm{L}(Y, X) \to X \otimes Y$ determined by
$\operatorname{vec}(E_{a,b}) = e_a \otimes e_b$ for all $a \in \Sigma$ and
$b \in \Gamma$. J. Watrous, *The Theory of Quantum Information*, Cambridge
University Press, 2018, Chapter 1, equations (1.127)–(1.128), p. 23. -/
public def_wanted operatorVectorCorrespondence {S G : Type*} [Fintype S] [Fintype G]
    [DecidableEq S] [DecidableEq G] :
    { f : ((G → ℂ) →ₗ[ℂ] (S → ℂ)) →ₗ[ℂ] (S → ℂ) ⊗[ℂ] (G → ℂ) //
      ∀ a b, f ((LinearMap.single ℂ (fun _ : S => ℂ) a).comp (LinearMap.proj b)) =
        Pi.single a 1 ⊗ₜ[ℂ] Pi.single b 1 }

end WantedExt.QuantumInformation.OperatorVectorCorrespondenceWanted
