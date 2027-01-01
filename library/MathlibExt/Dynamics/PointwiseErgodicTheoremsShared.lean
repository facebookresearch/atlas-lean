/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Dynamics/PointwiseErgodicTheorems.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), module `LeanEval.Dynamics.PointwiseErgodicTheorems`,
problem `annals_pointwise_ergodic_theorems` (manifest
`manifests/problems/annals_pointwise_ergodic_theorems.toml`, rev 1, submitter David Ledvinka,
status active), whose statement is taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2022-195-3-PointwiseErgodicTheorems.lean`. Source: B. Krause,
M. Mirek, and T. Tao, `Pointwise ergodic theorems for non-conventional bilinear polynomial
averages`, Annals of Math, 195 (3) 2022.

Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except
in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Attribution and modification notice (Apache License 2.0, Section 4): the adapted portion is the
definition `A`. ATLAS placed it in the `MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted`
namespace of its wanted library and subsequently moved it to this module, unchanged.
-/

module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Bilinear polynomial ergodic averages

The averages `A_N^{P₁, P₂}(f, g)` in the statements of the four parts of Theorem 1.17 of Krause,
Mirek and Tao. The definition was moved unchanged out of
`WantedExt/Dynamics/PointwiseErgodicTheoremsWanted.lean`, so that proved libraries can use it.
-/

@[expose] public section

namespace MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted

namespace PointwiseErgodicTheorems

open Polynomial Finset

open scoped NNReal

variable {𝓧 : Type*} [σX : MeasurableSpace 𝓧]

/-- **Bilinear polynomial ergodic averages.** Let $X$ be a measurable space and let
$T : X \to X$ be a measurable bijection with measurable inverse. For a real number $N \ge 0$,
polynomials $P_1, P_2 \in \mathbb{Z}[t]$, functions $f, g : X \to \mathbb{C}$ and a point
$x \in X$, the bilinear average is the complex number

$$A_N^{P_1, P_2}(f, g)(x) = \frac{1}{\lfloor N \rfloor}
\sum_{n=1}^{\lfloor N \rfloor} f(T^{P_1(n)} x)\, g(T^{P_2(n)} x),$$

where $T^k$ for $k \in \mathbb{Z}$ is the $k$-th power of $T$ in the group of bijections of $X$
(so negative powers are iterates of $T^{-1}$), and $A_N^{P_1, P_2}(f, g)(x) = 0$ when
$\lfloor N \rfloor = 0$. -/
noncomputable def A (T : 𝓧 ≃ᵐ 𝓧) (N : ℝ≥0) (P₁ : ℤ[X]) (P₂ : ℤ[X]) (f g : 𝓧 → ℂ) (x : 𝓧) : ℂ :=
  (Nat.floor N : ℝ)⁻¹ * ∑ n ∈ Icc 1 (Nat.floor N),
    f ((T ^ (P₁.eval (n : ℤ)) : 𝓧 ≃ 𝓧) x) * g ((T ^ (P₂.eval (n : ℤ)) : 𝓧 ≃ 𝓧) x)

end PointwiseErgodicTheorems

end MathlibExt.Dynamics.PointwiseErgodicTheoremsWanted
