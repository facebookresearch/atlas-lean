/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.Sylow
import MathlibExt.GroupTheory.SubnormalHall

/-! # Tests for normality of subnormal Hall subgroups -/

open Subgroup

variable {G : Type*} [Group G] [Finite G]

example {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : (P : Subgroup G).IsSubnormal) :
    P.Normal :=
  hP.normal_of_coprime_card_index P.card_coprime_index

example {H K : Subgroup G} (hHK : H ≤ K) (hK : K.Normal) (hH : (H.subgroupOf K).Normal)
    (hcop : (Nat.card H).Coprime H.index) : H.Normal :=
  (IsSubnormal.step H K hHK hK.isSubnormal hH).normal_of_coprime_card_index hcop

example : (⊤ : Subgroup G).Normal :=
  IsSubnormal.top.normal_of_coprime_card_index (by simp)

example : (⊥ : Subgroup G).Normal :=
  IsSubnormal.bot.normal_of_coprime_card_index (by simp)
