/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fáry–Milnor theorem (knot total curvature ≤ 4π implies unknotted)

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
taken from leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Geometry.FaryMilnor` — fary_milnor (manifest `manifests/problems/fary_milnor.toml`, rev 1,
submitter Kim Morrison, status archived) — distributed under the Apache License, Version 2.0.
lean-eval ships no `NOTICE` file. Changes made: converted each `@[eval_problem]` theorem into a
Batteries `theorem_wanted` (data/instance holes into `def_wanted`), replaced `EvalTools.Markers`
with `Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules, and placed the
declarations in the `MathlibExt.Geometry.FaryMilnorWanted` namespace. Mathematical statements are
unchanged. The `theorem_wanted` was then proved here. Source: I. Fáry, 'Sur la courbure totale d'une
courbe gauche faisant un nœud', Bull. Soc. Math. France 77 (1949) 128–138; J. Milnor, 'On the total
curvature of knots', Ann. of Math. (2) 52 (1950) 248–257. §161 in O. Knill, *Some Fundamental
Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import MathlibExt.Geometry.FaryMilnor.Analytic
public import MathlibExt.Geometry.FaryMilnor.Direction
public import MathlibExt.Geometry.FaryMilnor.Morse
public import MathlibExt.Geometry.FaryMilnor.NormalForm
public import MathlibExt.Geometry.FaryMilnor.Reparam

/-!
# Fáry–Milnor theorem

A smooth knot in `ℝ³` whose total curvature is at most `4π` is unknotted. István Fáry (1949) and
John Milnor (1950), independently. §161 in Knill's *Some Fundamental Theorems in Mathematics*.

The proof follows Milnor. Averaged over the unit sphere, the number of strict local maxima of the
height `⟪v, r⟫` is at most `totalCurvature r / (2π) ≤ 2`
(`MathlibExt.Geometry.FaryMilnor.lintegral_maxCount_le`); if every direction had at least two
maxima, an open set of directions would have three
(`MathlibExt.Geometry.FaryMilnor.exists_isOpen_three_le_maxCount`), so some direction has exactly
one (`MathlibExt.Geometry.FaryMilnor.exists_maxCount_eq_one`). A curve with one maximum and one
minimum in some direction is isotopic to the standard circle through `C¹` embedded closed curves
(`MathlibExt.Geometry.FaryMilnor.exists_isMorseUnimodal`,
`MathlibExt.Geometry.FaryMilnor.IsMorseUnimodal.exists_isHeightNormalForm`,
`MathlibExt.Geometry.FaryMilnor.IsHeightNormalForm.c1Isotopic_standardCircle`), and such an
isotopy can be made jointly analytic (`MathlibExt.Geometry.FaryMilnor.isUnknotted_of_c1Isotopic`).
-/

@[expose] public section

namespace MathlibExt.Geometry.FaryMilnorWanted
namespace Geometry
namespace FaryMilnorProblem

open MathlibExt.Geometry.FaryMilnor

set_option linter.dupNamespace false in
/-- **Fáry–Milnor theorem.** Let $r \colon \mathbb{R} \to \mathbb{R}^3$ be a smooth knot, that is,
a real-analytic, $2\pi$-periodic curve that is injective on $[0, 2\pi)$ and has nonzero velocity
everywhere. If the total curvature of $r$ is at most $4\pi$, then $r$ is unknotted: there is a
real-analytic isotopy from $r$ to the standard circle through smooth knots.

Source: I. Fáry, 'Sur la courbure totale d'une courbe gauche faisant un nœud', Bull. Soc. Math.
France 77 (1949) 128–138; J. Milnor, 'On the total curvature of knots', Ann. of Math. (2) 52 (1950)
248–257. §161 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `fary_milnor`. -/
theorem fary_milnor_total_curvature
    {r : ℝ → Space} (_hknot : IsSmoothKnot r)
    (_hK : totalCurvature r ≤ 4 * Real.pi) :
    IsUnknotted r := by
  obtain ⟨v, hv, hnc, h1⟩ := exists_maxCount_eq_one _hknot _hK
  obtain ⟨r', t₁, t₂, hM, h₁⟩ := exists_isMorseUnimodal _hknot hv hnc h1
  obtain ⟨ρ, hN, h₂⟩ := hM.exists_isHeightNormalForm
  exact isUnknotted_of_c1Isotopic _hknot ((h₁.trans h₂).trans hN.c1Isotopic_standardCircle)

end FaryMilnorProblem
end Geometry
end MathlibExt.Geometry.FaryMilnorWanted
