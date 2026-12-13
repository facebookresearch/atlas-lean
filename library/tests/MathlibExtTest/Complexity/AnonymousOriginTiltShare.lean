/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AnonymousOriginTiltShare
import Mathlib.Tactic

open Finset

-- Each name owns its own two-supplier ticket drawer. Conditioning on
-- matching names means drawing two tickets from the indicated drawer.
-- Both rosters have equal baseline name weights, so their ordinary pooled
-- supplier shares differ although neither per-name agreement panel does.
example :
    let hit := fun (k n : ℕ) => ((Finset.range n) ×ˢ (Finset.range n)).filter
      (fun z => decide (z.1<k) = decide (z.2<k)) |>.card
    let same := fun a b c d => hit a b*d^2=hit c d*b^2
    same 2 3 1 3 ∧ same 1 5 1 5 ∧ same 4 5 8 10 ∧ same 2 6 8 12 ∧
      2*5+1*3≠1*5+1*3 := by decide
