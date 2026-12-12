/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.DynamicalCompensation

open WantedExt.Biology.DynamicalCompensationWanted

namespace DomainsTest.Biology.Physiology.DynamicalCompensation

#check @dynamicalCompensation

-- A family with a single admissible parameter value has dynamical compensation.
example {n m q s : ℕ} (S : InitializedFamily n m q s) (p₀ : Fin s → ℝ) (hP : S.P = {p₀}) :
    (dynamicalCompensation S).1 := by
  rw [(dynamicalCompensation S).2]
  intro u _ p hp r hr t _
  rw [hP] at hp hr
  rw [Set.mem_singleton_iff.mp hp, Set.mem_singleton_iff.mp hr]

end DomainsTest.Biology.Physiology.DynamicalCompensation
