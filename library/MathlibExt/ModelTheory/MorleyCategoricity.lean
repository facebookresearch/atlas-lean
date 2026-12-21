/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Morley's categoricity theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4): taken from leanprover/lean-eval
at commit 38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.ModelTheory.MorleyCategoricity`
— morley_categoricity_theorem (manifest `manifests/problems/morley_categoricity_theorem.toml`, rev
1, submitter A. M. Berns, status archived) — distributed under the Apache License, Version 2.0.
lean-eval ships no `NOTICE` file. Changes made: converted each `@[eval_problem]` theorem into a
Batteries `theorem_wanted` (data/instance holes into `def_wanted`), replaced `EvalTools.Markers`
with `Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules, and placed the
declarations in the `MathlibExt.ModelTheory.MorleyCategoricityWanted` namespace. Mathematical
statements are unchanged. Source: N. Ramsey, *Morley's Categoricity Theorem* (UChicago VIGRE REU
2010), Corollary 7.3. https://www.math.uchicago.edu/~may/VIGRE/VIGRE2010/REUPapers/RamseyN.pdf

Later change (ATLAS, 2026): the `theorem_wanted` was proved and the declaration moved from
`WantedExt/ModelTheory/MorleyCategoricityWanted.lean` to this `MathlibExt` module with unchanged
name, statement and docstring, and the import of `Batteries.Util.ProofWanted` was replaced by
imports of the proof's modules. The source's author initial was corrected from "M. Ramsey" to
"N. Ramsey" (the author of the cited paper is Nick Ramsey), in the source line above and in the
docstring. The rest of this file is new ATLAS work, not adapted from lean-eval: the proof of
`morley_categoricity_theorem`.
-/
module

public import Mathlib.ModelTheory.Satisfiability
import MathlibExt.ModelTheory.Morley.BaldwinLachlan
import MathlibExt.ModelTheory.Morley.NoVaughtianPair
import MathlibExt.ModelTheory.Morley.OmegaStableOfCategorical

/-!
# Morley's categoricity theorem: proof outline

The proof follows the Baldwin–Lachlan route (N. Ramsey, *Morley's Categoricity Theorem*, UChicago
VIGRE REU 2010, §§4–7 and Corollary 7.3; D. Marker, *Model Theory: An Introduction*, 2002, §6.1).
If `T` is `κ`-categorical for some `κ > ℵ₀`, then `T` is `ω`-stable
(`FirstOrder.Language.Theory.omegaStable_of_categorical`) and has no Vaughtian pair
(`FirstOrder.Language.Theory.not_hasVaughtianPair_of_categorical`); an `ω`-stable theory without
Vaughtian pairs is `μ`-categorical for every `μ > ℵ₀`
(`FirstOrder.Language.Theory.categorical_of_omegaStable_of_not_hasVaughtianPair`).

## Implementation notes

The namespace keeps the wanted module's name and repeats `ModelTheory`, so the `dupNamespace`
linter is turned off for this declaration only.
-/

@[expose] public section

namespace MathlibExt.ModelTheory.MorleyCategoricityWanted
namespace ModelTheory

open Cardinal

/-!
Morley's categoricity theorem.

A complete theory in a countable language, all of whose models are infinite, that is
categorical in some uncountable cardinal is categorical in every uncountable cardinal.  -/

set_option linter.dupNamespace false in
/-- **Morley's categoricity theorem.** Let $L$ be a first-order language with at most countably
many symbols, and let $T$ be a complete $L$-theory all of whose models are infinite. Call $T$
$\kappa$-categorical if any two models of $T$ of cardinality $\kappa$ are isomorphic. If $T$ is
$\kappa$-categorical for some uncountable cardinal $\kappa$, then $T$ is $\mu$-categorical for
every uncountable cardinal $\mu$.

Source: N. Ramsey, *Morley's Categoricity Theorem* (UChicago VIGRE REU 2010), Corollary 7.3.
https://www.math.uchicago.edu/~may/VIGRE/VIGRE2010/REUPapers/RamseyN.pdf Via
leanprover/lean-eval@38361be, problem `morley_categoricity_theorem`. -/
public theorem morley_categoricity_theorem
    (L : FirstOrder.Language.{0, 0}) (hL : L.card ≤ ℵ₀)
    (T : L.Theory) (hT : T.IsComplete)
    (hInf : ∀ M : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T, Infinite M)
    {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (hcat : κ.Categorical T)
    {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) :
    μ.Categorical T := by
  exact FirstOrder.Language.Theory.categorical_of_omegaStable_of_not_hasVaughtianPair hL T hT hInf
    (FirstOrder.Language.Theory.omegaStable_of_categorical hL T hInf hκ hcat)
    (FirstOrder.Language.Theory.not_hasVaughtianPair_of_categorical hL T hInf hκ hcat) hμ

end ModelTheory

end MathlibExt.ModelTheory.MorleyCategoricityWanted
