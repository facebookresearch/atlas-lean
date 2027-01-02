/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Equichordal point theorem (at most one equichordal point)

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
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.Equichordal` —
`equichordal_point_unique` (manifest `manifests/problems/equichordal_point_unique.toml`,
rev 1, submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Geometry.EquichordalWanted` namespace. Mathematical
statements are unchanged. The target is proved here using the definitions in the profiles module. Source: M. R. Rychlik, A complete solution to the equichordal point problem of Fujiwara, Blaschke, Rothe and Weizenböck, Invent. Math. 129 (1997). Listed as §205 in O. Knill, Some Fundamental Theorems in Mathematics (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Knill, §205.
-/
module

public import MathlibExt.Geometry.Equichordal.Profiles
import MathlibExt.Geometry.Equichordal.CompactLimit
import MathlibExt.Geometry.Equichordal.Continuation
import Mathlib.Tactic

/-!
# At most one equichordal point

The analytic limit for the second center recovers both signed geometric profiles. Shifting
its complement once would give a bounded analytic function for the first center, contrary
to continuation of the opposite-chord identity.
-/

open Complex Set
open MathlibExt.Geometry.Equichordal

namespace MathlibExt.Geometry.EquichordalWanted.Geometry.Equichordal

-- Retain the original namespace and `hne`, already implied by either equichordal point.
set_option linter.dupNamespace false in
set_option linter.unusedVariables false in
/-- **Equichordal point theorem.** Let $K$ be a compact convex subset of the Euclidean plane
with nonempty interior. Then $K$ does not have two distinct equichordal points: there are no
points $P \ne Q$ of the plane such that both $P$ and $Q$ are equichordal points of $K$.

Source: M. R. Rychlik, A complete solution to the equichordal point problem of Fujiwara, Blaschke,
Rothe and Weizenböck, Invent. Math. 129 (1997). Listed as §205 in O. Knill, Some Fundamental
Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Knill, §205. Via
leanprover/lean-eval@38361be, problem `equichordal_point_unique`. -/
@[nolint unusedArguments]
public theorem equichordal_point_unique {K : Set Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : (interior K).Nonempty) :
    ¬ ∃ P Q : Plane,
      P ≠ Q ∧ IsEquichordalPoint K P ∧ IsEquichordalPoint K Q := by
  rintro ⟨x, y, hxy, hx, hy⟩
  obtain ⟨P⟩ := exists_profiles hK hconv hxy hx hy
  obtain ⟨F, hf, he⟩ := P.analytic_profile true
  have hm : 1 < P.A - P.β true := by linarith [P.total true, P.mass_pos (!true)]
  have hm' := one_pos.trans hm
  have hle : P.A - P.β true ≤ P.A := sub_le_self _ (P.mass_pos true).le
  have hw := hf.complement P.length_pos
  obtain ⟨G, t⟩ := hw.transform hm
  have ha := P.length_pos
  refine no_bounded_shift (G := G) P (by positivity : 0 < 16 * P.A ^ 3) hw.hol
    (fun _ hz => hw.low hm' hz) (by simpa using hw.loss hm 0) t.rel ?_
    (fun _ hz => t.bound hw hm' hle hz) (chord_real_hol P.A) (chord_real P.A)
    (chord_axis P.A) ?_
  · intro z hz
    rw [t.symm z hz, neg_im, conj_im, neg_neg]
  · intro s p hp
    rw [chord_axis, he s p hp]
    push_cast
    ring

end MathlibExt.Geometry.EquichordalWanted.Geometry.Equichordal
