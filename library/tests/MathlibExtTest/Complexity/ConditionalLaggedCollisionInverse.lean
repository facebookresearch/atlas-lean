/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConditionalLaggedCollisionInverse
import Mathlib.Tactic

-- Enumerate original labels and the outcomes of keep/redraw before separately
-- normalizing at each setting. Two-size binary populations with different
-- baselines can give the very same pair of nonconstant matched-label reports.
example :
    let mass := fun (p : ℚ) (i : Bool) => if i then p else 1-p
    let joint := fun p (r : ℚ) i j => mass p i*((if i=j then r else 0)+(1-r)*mass p j)
    let share := fun p r => joint p r true true/(∑ i : Bool,joint p r i i)
    let eff := fun (p t : ℚ) => (1-t*(p^2+(1-p)^2))/(1+t*(1-(p^2+(1-p)^2)))
    let f := fun t => share (3/4) (eff (3/4) t)
    let g := fun t => share (7/10) (eff (7/10) t)
    f (8/75)=g (5/7) ∧ f (16/75)=g (5/6) ∧ f (8/75)≠f (16/75) := by norm_num
