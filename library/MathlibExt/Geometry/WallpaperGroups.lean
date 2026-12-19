/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Seventeen wallpaper groups (Pólya–Niggli 1924)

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.WallpaperGroups` —
wallpaper_groups_17 (manifest `manifests/problems/wallpaper_groups_17.toml`, rev 1, submitter Kim
Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: removed the `@[eval_problem]` marker and
`EvalTools.Markers`, inlined any `LeanEval` helper modules, placed the
declarations in the `MathlibExt.Geometry.WallpaperGroupsWanted` namespace, and
added a proof. Mathematical statements are unchanged. Source: G. Pólya, 'Über die Analogie der
Kristallsymmetrie in der Ebene', Z. Kristallogr. 60 (1924) 278–282; P. Niggli, 'Die
Flächensymmetrien homogener Diskontinuen', Z. Kristallogr. 60 (1924) 283–298. Listed as §94 in O.
Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import MathlibExt.Geometry.CrystallographicShared
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Classification
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Invariants
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Models

@[expose] public section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.WallpaperGroupsWanted
namespace Geometry
namespace WallpaperGroupsProblem

/-!
# Seventeen wallpaper groups (Pólya–Niggli 1924)

There are exactly 17 wallpaper groups, the discrete cocompact subgroups
of the Euclidean motion group `E_2` (planar affine isometries), counted
up to affine equivalence. Pólya–Niggli 1924; §94 in Knill's *Some
Fundamental Theorems in Mathematics*.

The discreteness definition uses a properly discontinuous action
(local finiteness of the return set at each point: for every `x` and
every `ε > 0`, only finitely many group elements move `x` by at most
`ε`) rather than a topological formulation on the Euclidean motion
group, since mathlib does not equip the affine-isometry equivalence
type with a default topology. The two formulations agree for subgroups
of `E_d` once `E_d` is given the standard Lie-group topology
(`MathlibExt.Geometry.CrystallographicShared.isDiscrete_iff_discreteTopology` proves this for the
topology of pointwise convergence).

The proof, in `MathlibExt/Geometry/Euclidean/Crystallographic/Wallpaper/`, conjugates a plane
crystallographic group to an integral group (translations exactly `ℤ²`), brings its point group to
one of the 13 conjugacy classes of finite subgroups of `GL₂(ℤ)`, classifies the cocycles of each
class into 17 integral models, realizes each model by isometries, and separates the models by
affine invariants.
-/

set_option linter.dupNamespace false in
/-- **Euclidean space for wallpaper groups.** For a natural number $d$, the $d$-dimensional real
Euclidean space $\mathbb{R}^d$ with its standard inner product. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

set_option linter.dupNamespace false in
open MathlibExt.Geometry.Wallpaper in
/-- **There are exactly 17 wallpaper groups.** Call a group $G$ of isometries of the Euclidean
plane $\mathbb{R}^2$ crystallographic if it is discrete, meaning that for every point $x$ and
every $\varepsilon > 0$ only finitely many $g \in G$ satisfy
$\operatorname{dist}(g x, x) \le \varepsilon$, and it contains translations by two linearly
independent vectors. Call two such groups $G_1$ and $G_2$ affinely equivalent if some invertible
affine map $\varphi$ of $\mathbb{R}^2$ satisfies $\{\varphi g \varphi^{-1} : g \in G_1\} = G_2$.
Up to affine equivalence there are exactly $17$ crystallographic groups of the plane.

Source: G. Pólya, 'Über die Analogie der Kristallsymmetrie in der Ebene', Z. Kristallogr. 60 (1924)
278–282; P. Niggli, 'Die Flächensymmetrien homogener Diskontinuen', Z. Kristallogr. 60 (1924)
283–298. Listed as §94 in O. Knill, *Some Fundamental Theorems in Mathematics*
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `wallpaper_groups_17`. -/
theorem there_are_17_wallpaper_groups :
    crystallographicCount 2 = 17 := by
  choose G hG hGw using WallpaperType.exists_isCrystallographicGroup_affConj
  let M : WallpaperType → CrystallographicGroup 2 := fun w ↦ ⟨G w, hG w⟩
  rw [crystallographicCount_eq_of_classification M, WallpaperType.card_eq]
  · rfl
  · intro w w' h
    rw [affinelyEquivalent_iff_affConj] at h
    exact WallpaperType.eq_of_affConj_intModel ((hGw w).symm.trans (h.trans (hGw w')))
  · intro H
    obtain ⟨w, hw⟩ := exists_affConj_intModel_of_isCrystallographicGroup H.2
    exact ⟨w, affinelyEquivalent_iff_affConj.2 ((hGw w).trans hw.symm)⟩

end WallpaperGroupsProblem
end Geometry

end MathlibExt.Geometry.WallpaperGroupsWanted
