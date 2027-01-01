/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Ports

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Net.Track

-- Advancing just the gap switch across the next arm leaves main slots fixed.
example {A : Type} [DecidableEq A] (N : Net A) (a : A) :
    N.aux {(a, true)} (a, after) = (N.sig a, east) ∧
    N.aux {(a, true)} (N.sig a, east) = (a, after) ∧
    N.aux {(a, true)} (a, center) = (a, center) := by
  change N.exchange {(a, true)} (a, after) = _ ∧
    N.exchange {(a, true)} (N.sig a, east) = _ ∧ N.exchange {(a, true)} (a, center) = _
  simp [Net.exchange]

-- The main switch goes across an arm boundary only at the private dummy.
example {A : Type} (N : Net A) (a : A) :
    N.advance (N.advance (N.advance (N.advance (a, right)))) = (N.sig a, right) := rfl
