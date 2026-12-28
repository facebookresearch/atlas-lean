/-
# Nielsen and Chuang, Chapter 2: linear-algebra statements from AxQM

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4): the statements below are
taken from Axiomatic-AI/AxQM at commit 2ccf167efca86eb5164f1df8cedb72b84626b479 (branch
`independent`), "AxQM, a proof-synthesis benchmark for quantum computing and quantum
information, Copyright (c) 2026 Axiomatic AI", whose source files carry the header "Copyright
(c) 2026 Axiomatic_AI. All rights reserved. Released under Apache 2.0 license as described in
the file LICENSE. Authors: Winston Yin, Frank Koppens." Files:
`AxQM/ToMathlib/Analysis/InnerProductSpace/JointEigenspace.lean`. AxQM's NOTICE file states that
each task is a Lean 4 statement of a result or exercise from *Quantum Computation and Quantum
Information* by Michael A. Nielsen and Isaac L. Chuang (Cambridge University Press), cited by
item number, that the book is not reproduced and no passage of it is quoted, and that rights in
the book remain with its rights holders; the attribution notices of that NOTICE file that
pertain to this file are reproduced in `WantedExt/Sources/AxQM.md`. Changes made: each `theorem
… := sorry` became a Batteries `theorem_wanted`, renamed to the unqualified name shown and
placed in namespace `MathlibExt.QuantumInformation.NielsenChuang.Chapter2Wanted` (the source
namespace is opened instead of entered); each statement keeps its source context in its own
section, except that the source's `variable [FiniteDimensional 𝕜 E]` is a binder of the statement;
`import`s are replaced by `public import Mathlib`. Mathematical statements are unchanged.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter2Wanted

section
open LinearMap.IsSymmetric
open Module.End
open Module.End Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A B : E →ₗ[𝕜] E}
/-- **Simultaneous diagonalization theorem** (Nielsen & Chuang, *Quantum Computation and Quantum
Information*, Theorem 2.2). Two symmetric operators `A` and `B` on a finite-dimensional inner
product space commute if and only if there is an orthonormal basis of common eigenvectors — an
orthonormal basis with respect to which both `A` and `B` are diagonal. (Over `𝕜 = ℂ`, `IsSymmetric`
is Hermiticity, recovering the textbook statement.)

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 2.2;
formalized by Axiomatic AI as
`LinearMap.IsSymmetric.commute_iff_exists_orthonormalBasis_forall_apply_eq_smul` in
`AxQM/ToMathlib/Analysis/InnerProductSpace/JointEigenspace.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band small).
-/
public theorem_wanted commute_iff_exists_orthonormalBasis_forall_apply_eq_smul
    [FiniteDimensional 𝕜 E] (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    Commute A B ↔ ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      (∀ i, ∃ μ : 𝕜, A (b i) = μ • b i) ∧ ∀ i, ∃ ν : 𝕜, B (b i) = ν • b i
end

end MathlibExt.QuantumInformation.NielsenChuang.Chapter2Wanted
