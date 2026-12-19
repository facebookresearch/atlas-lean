/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IndirectReciprocityPunishment
import Mathlib.Tactic.NormNum

/-! Tests for `Domains.Biology.Ecology.IndirectReciprocityPunishment`, with `b = 4`,
`c = α = β = 1` and `μ = 1/4`, so that `q = 1/2`, unless said otherwise:

* **equilibrium**: under the norm that gives a good reputation only for cooperating with good
  recipients and for defecting against bad ones, `CD` residents are good with probability
  `1 - μ = 3/4`, the rest point of the reputation dynamics, computed from the definitions;
* **resident payoffs**: `CD` residents under that norm earn `(1 - μ)(b - c)/2 = 9/8`, and `CP`
  residents under the norm that gives a good reputation only for cooperating with good
  recipients and for punishing bad ones earn `((1 - μ)(b - c) - μ(α + β))/2 = 7/8`: the source's
  average payoffs, times `1 - ω`;
* **strict threshold**: with `b = 2`, so that `q = c/b`, `CD` is not evolutionarily stable
  under the first norm;
* **equal costs**: with `α = c`, a norm that also gives a good reputation for punishing good
  recipients stabilizes `CD` for no `q`, here `q = 1/2 > c/b = 1/4`. -/

namespace DomainsTest.Biology.Ecology.IndirectReciprocityPunishment

open MathlibExt.GameTheory Domains.Biology.Ecology.IndirectReciprocityPunishment

/-- The norm that gives a good reputation only for cooperating with good recipients and for
defecting against bad ones. -/
private def judgingTestNorm : SocialNorm := fun X J =>
  match X, J with
  | .C, .G => .G
  | .D, .B => .G
  | _, _ => .B

/-- The norm that gives a good reputation only for cooperating with good recipients and for
punishing bad ones. -/
private def shunningTestNorm : SocialNorm := fun X J =>
  match X, J with
  | .C, .G => .G
  | .P, .B => .G
  | _, _ => .B

/-- `judgingTestNorm`, but also giving a good reputation for punishing good recipients. -/
private def lenientTestNorm : SocialNorm := fun X J =>
  match X, J with
  | .C, .G => .G
  | .D, .B => .G
  | .P, .G => .G
  | _, _ => .B

example : equilibriumGood (1 / 4) judgingTestNorm (actionRule .C .D) = 3 / 4 := by
  norm_num [equilibriumGood, goodRecord, judgingTestNorm]

example : goodChance (1 / 4) judgingTestNorm (actionRule .C .D) (3 / 4) = 3 / 4 := by
  norm_num [goodChance, goodRecord, judgingTestNorm]

example :
    invasionPayoff 4 1 1 1 (1 / 4) judgingTestNorm (actionRule .C .D) (actionRule .C .D) =
      9 / 8 := by
  norm_num [invasionPayoff, equilibriumGood, goodChance, goodRecord, judgingTestNorm, cost,
    benefit]

example :
    invasionPayoff 4 1 1 1 (1 / 4) shunningTestNorm (actionRule .C .P) (actionRule .C .P) =
      7 / 8 := by
  norm_num [invasionPayoff, equilibriumGood, goodChance, goodRecord, shunningTestNorm, cost,
    benefit]

example : ¬ EvolutionaryGame.IsEvolutionarilyStable
    (invasionPayoff 2 1 1 1 (1 / 4) judgingTestNorm) (actionRule .C .D) := by
  have h := (evolutionarilyStable_cooperative_action_rules (b := 2) (c := 1) (α := 1) (β := 1)
    (μ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.1 judgingTestNorm ⟨rfl, rfl, rfl, fun _ => rfl⟩
  beta_reduce at h
  rw [h]
  norm_num

example : ¬ Stabilizes 4 1 1 1 (1 / 4) lenientTestNorm (actionRule .C .D) := by
  rw [(evolutionarilyStable_cooperative_action_rules (b := 4) (c := 1) (α := 1) (β := 1)
    (μ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2.2.2.2.2.2.1 lenientTestNorm]
  rintro ⟨⟨-, -, -, h⟩, -⟩
  exact absurd (h le_rfl) (by decide)

end DomainsTest.Biology.Ecology.IndirectReciprocityPunishment
