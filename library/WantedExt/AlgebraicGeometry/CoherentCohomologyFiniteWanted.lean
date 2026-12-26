/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Coherent cohomology of a proper scheme over ℚ is finite-dimensional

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
`LeanEval.AlgebraicGeometry.CoherentCohomologyFinite` — coherent_cohomology_finite_dimensional
(manifest `manifests/problems/coherent_cohomology_finite_dimensional.toml`, rev 1, submitter Brian
Nugent, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.AlgebraicGeometry.CoherentCohomologyFiniteWanted`
namespace. Mathematical
statements are unchanged. Source: https://leanprover.zulipchat.com/#narrow/channel/583341-Model-comparisons-for-Lean/topic/LeanEval/near/603798763
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.CoherentCohomologyFiniteWanted
/-!
# Finite-dimensionality of coherent cohomology

Author: Brian Nugent.


Brian Nugent's formalization of the statement that a coherent sheaf on a scheme
proper over `ℚ` has finite-dimensional cohomology in every degree (Grothendieck's
coherent finiteness theorem). Posted to the leanprover Zulip:
<https://leanprover.zulipchat.com/#narrow/channel/583341-Model-comparisons-for-Lean/topic/LeanEval/near/603798763>.

`M.sheaf.H n` is the degree-`n` sheaf cohomology of the underlying sheaf of
abelian groups of the `𝒪_X`-module `M`, which for a quasi-coherent sheaf computes
coherent cohomology. Since `X` is a scheme over `ℚ`, this cohomology is a
`ℚ`-vector space, but Mathlib only exposes its underlying abelian group; tensoring
with `ℚ` over `ℤ` recovers the `ℚ`-vector space (the natural map `V → ℚ ⊗[ℤ] V` is
an isomorphism for any `ℚ`-vector space `V`), so
`Module.Finite ℚ (ℚ ⊗[ℤ] (sheafOfModules (M := M)).H n)`
faithfully expresses "`Hⁿ(X, M)` is finite-dimensional over `ℚ`".
-/

open CategoryTheory _root_.AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry

-- `X` and `M` are implicit at the variable level so that the eval pipeline's
-- generated `Solution.lean` can delegate to `Submission` without threading `X`
-- and `M` through every call: they are inferred from `f` and the conclusion.
variable {X : Scheme.{0}} {M : X.Modules}

/-- The category of abelian sheaves on `X` has enough injectives, hence
`Ext`-groups, hence the sheaf cohomology `Sheaf.H` used below is available. -/
instance instHasExtOpens :
    HasExt.{0}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives _

/-- The underlying sheaf of abelian groups of an `𝒪_X`-module `M`. -/
noncomputable abbrev sheafOfModules :
    TopCat.Sheaf AddCommGrpCat.{0} X :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj M

/-- A coherent sheaf `M` (here: quasi-coherent and of finite type, which on the
locally Noetherian `X` is coherent) on a scheme `X` proper over `ℚ` has
finite-dimensional cohomology in every degree.

Source: https://leanprover.zulipchat.com/#narrow/channel/583341-Model-comparisons-for-Lean/topic/LeanEval/near/603798763
Via leanprover/lean-eval@38361be, problem `coherent_cohomology_finite_dimensional`. -/
public theorem_wanted coherent_cohomology_finite_dimensional
    (f : X ⟶ Spec (CommRingCat.of ℚ)) [IsProper f]
    [M.IsFiniteType] [M.IsQuasicoherent] (n : ℕ) :
    Module.Finite ℚ (ℚ ⊗[ℤ] (sheafOfModules (M := M)).H n)

end AlgebraicGeometry

end MathlibExt.AlgebraicGeometry.CoherentCohomologyFiniteWanted
