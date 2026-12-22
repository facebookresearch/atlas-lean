/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HonestHypocriticalStability
import Mathlib.Tactic.NormNum

/-! At `p = q = 1/2` the honest rule's threshold is `3/2`. Test equality and a mixed norm
above the threshold. -/

namespace DomainsTest.Biology.Ecology.HonestHypocriticalStability

open Domains.Biology.Ecology.IndirectReciprocityPublicPrivate
open WantedExt.Biology.HonestHypocriticalStabilityWanted

example (n : SocialNorm) :
    ¬ IsStrictESSUnderRareErrors (3 / 2) 1 (1 / 2) (1 / 2) n (rule .C .D .C .D) := by
  obtain ⟨-, -, -, h, -⟩ := honest_hypocritical_stability (3 / 2) 1 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num [meanObs]

example : IsStrictESSUnderRareErrors 2 1 (1 / 2) (1 / 2)
    (fun s => if s = .inPublic then simpleStanding else shunning) (rule .C .D .C .D) := by
  obtain ⟨-, -, -, h, -⟩ := honest_hypocritical_stability 2 1 (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine (h _).2 ⟨by norm_num [meanObs], fun s => ?_⟩
  cases s <;> simp

end DomainsTest.Biology.Ecology.HonestHypocriticalStability
