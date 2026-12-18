/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.TreeCaptureTime
import Mathlib.Data.Fintype.Basic

open MathlibExt.GameTheory.TreeCapture SimpleGraph

namespace MathlibExtTest.GameTheory.TreeCaptureTime

-- Exhaust the move tree directly on a path. No distance or diameter theorem is used here.
@[instance_reducible] private def search (n : ℕ) :
    (t : ℕ) → (c r : Fin n) → Decidable (Within (pathGraph n) t c r)
  | 0, c, r => inferInstanceAs (Decidable (c = r))
  | t + 1, c, r => by
    letI (u v : Fin n) : Decidable ((pathGraph n).Adj u v) :=
      decidable_of_iff _ pathGraph_adj.symm
    letI (u v : Fin n) := search n t u v
    change Decidable (c = r ∨ ∃ u, (u = c ∨ (pathGraph n).Adj c u) ∧
      (u = r ∨ ∀ v, (v = r ∨ (pathGraph n).Adj r v) → Within (pathGraph n) t u v))
    infer_instance

attribute [local instance] search

-- Placement alone captures exactly when the tokens coincide. A step onto the other token
-- in the next round ends the game before the other token could step away.
example : Within (pathGraph 4) 0 1 1 ∧ ¬ Within (pathGraph 4) 0 1 2 ∧
    Within (pathGraph 4) 1 1 2 := by decide

-- From 0 against 2, two steps suffice against a stationary token, but NOT against all plays.
-- From the endpoint the actual worst-case time is three, versus two from an interior vertex.
example : ¬ Within (pathGraph 4) 2 0 2 ∧ (∀ r, Within (pathGraph 4) 3 0 r) ∧
    (∀ r, Within (pathGraph 4) 2 1 r) := by decide

-- Odd diameter 3 and even diameter 4 have the same exact optimal deadline, two rounds.
example : (¬ ∃ c, ∀ r, Within (pathGraph 4) 1 c r) ∧
    (¬ ∃ c, ∀ r, Within (pathGraph 5) 1 c r) ∧ (∀ r, Within (pathGraph 5) 2 2 r) := by decide

end MathlibExtTest.GameTheory.TreeCaptureTime
