/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Existence of a 779247-dim irreducible e₈-representation with 40 tensor-square isotypic components

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.RepresentationTheory.ExceptionalLieTensorSquare` —
e8_irrep_tensor_square_decomp (manifest `manifests/problems/e8_irrep_tensor_square_decomp.toml`,
rev 1, submitter Kim Morrison, status active). Copyright 2026 Lean FRO, LLC.
Distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the
`MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted` namespace. Mathematical
statements are unchanged.
Source: Classical: representation theory of the exceptional Lie algebra e₈.
The companion g₂ statement and the shared instance moved to
`MathlibExt.Algebra.Lie.G2TensorSquare`.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Lie.G2TensorSquare

/-!
# Tensor square of an irreducible representation of 𝔢₈

The Lie algebra is given by the Serre construction. The tensor square is a module over its
universal enveloping algebra via the scoped instance `lieModuleToEnvelopingModule`.
-/

namespace MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted
namespace RepresentationTheory

open scoped TensorProduct

/-- **Tensor square of an irreducible $\mathfrak{e}_8$-representation of dimension $779247$.**
There exist a complex vector space $V$ and a representation of the exceptional Lie algebra
$\mathfrak{e}_8$ over $\mathbb{C}$ on $V$ such that $V$ has dimension $779247$ over $\mathbb{C}$,
$V$ is irreducible, and the tensor square $V \otimes_{\mathbb{C}} V$, with the representation
$x \cdot (v \otimes w) = (x \cdot v) \otimes w + v \otimes (x \cdot w)$ viewed as a module over the
universal enveloping algebra of $\mathfrak{e}_8$, has exactly $40$ isotypic components.

Source: Classical: representation theory of the exceptional Lie algebra e₈. Via
leanprover/lean-eval@38361be, problem `e8_irrep_tensor_square_decomp`. -/
public theorem_wanted e8_irrep_tensor_square_decomp :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
      Module.finrank ℂ V = 779247 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).ncard = 40

end RepresentationTheory

end MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted
