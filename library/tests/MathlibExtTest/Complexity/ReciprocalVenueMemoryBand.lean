/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReciprocalVenueMemoryBand
import Mathlib.Tactic

-- Derive the adjacent and centered three-game products from actual two-state
-- venue paths, before applying any inverse formulas.
open Finset
open scoped BigOperators
example (a b w r : ℝ) :
    let p : Bool → ℝ := fun j => if j then w else 1-w
    let k := fun i j : Bool => (if i=j then r else 0)+(1-r)*p j
    let v := fun i : Bool => (if i then b else a)-(a+w*(b-a))
    let pair := ∑ i, ∑ j,p i*k i j*v i*v j
    let triple := ∑ i, ∑ j, ∑ l,p i*k i j*k j l*v i*v j*v l
    pair=r*w*(1-w)*(b-a)^2 ∧ triple=pair*r*(1-2*w)*(b-a) ∧
      1/4*a+3/4*b=(a+b)/2+(b-a)/4 := by
  simp; refine ⟨?_,?_,?_⟩ <;> ring
