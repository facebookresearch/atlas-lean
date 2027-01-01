/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.FiniteStateConjugacy.LampAction

open Cslib.FiniteStateConjugacy

-- Moving away from a lamp, toggling and moving back changes only the translated site.
example (p : Point) (i : Index Bool) :
    slide p (toggle (0, true) (slide (-p) i)) = toggle (p, true) i := by
  rw [slide_toggle, slide_add, add_neg_cancel, slide_zero]
  simp [shiftSite]

-- Two successive applications of the same lamp leave every word unchanged.
example (a : Site Bool) (w : List (Digit Bool)) :
    probe ({a}, 0) (probe ({a}, 0) w) = w := by
  have h := congrFun (probe_toggle a ({a}, 0)) w
  have ht : toggle a ({a}, 0) = home := by simp [toggle, home]
  rw [ht, probe_home] at h
  exact h
