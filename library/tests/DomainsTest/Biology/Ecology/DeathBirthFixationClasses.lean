/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DeathBirthFixationClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for transient amplifiers of selection and reducers of fixation

* For every `N`, the complete graph's closed form plus `(r - 1) (2 - r)` is a transient amplifier
  of selection, with `r* = 2`.
* For every `N`, the complete graph's closed form minus `1` is a reducer of fixation.
* The complete graph's closed form itself is not a reducer of fixation.
-/

namespace DomainsTest.Biology.Ecology.DeathBirthFixationClasses

open Domains.Biology.Ecology.DeathBirthFixationClasses
open Domains.Biology.Ecology.DeathBirthWeakSelection (completeFixation)

-- Adding `(r - 1) (2 - r)` to the complete graph's closed form gives a transient amplifier with
-- `r* = 2`.
example (N : ℕ) : IsTransientAmplifier (fun r => completeFixation N r + (r - 1) * (2 - r)) N := by
  refine ⟨2, by norm_num, fun r _ hr => ?_, fun r hr => ?_, fun r hr1 hr2 => ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

-- Subtracting `1` from the complete graph's closed form gives a reducer of fixation.
example (N : ℕ) : IsReducerOfFixation (fun r => completeFixation N r - 1) N :=
  fun r _ _ => by linarith

-- The complete graph's closed form is not below itself.
example (N : ℕ) : ¬ IsReducerOfFixation (completeFixation N) N :=
  fun h => lt_irrefl _ (h 2 (by norm_num) (by norm_num))

end DomainsTest.Biology.Ecology.DeathBirthFixationClasses
