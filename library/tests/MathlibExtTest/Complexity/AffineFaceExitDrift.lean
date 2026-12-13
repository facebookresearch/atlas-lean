/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineFaceExitDrift
import Mathlib.Tactic

-- Verify absorbing boundary values and the first-step equations in
-- every tested interval for both walks. Then compare registered odds
-- from the harmonic tables without using the algebraic face formula.
example :
    let den := fun k : ℕ => 2^(3+k)-1
    let l := fun i : ℕ => 2^i-1; let r := fun k i : ℕ => 2^(3+k)-2^(3+k-i)
    let equal := fun k i => (32+16*k)*l i*(den k-r k i)=(4-k)*r k i*(den k-l i)
    (∀ k : Fin 4,l 0=0 ∧ r k.val 0=0 ∧ l (3+k.val)=den k.val ∧ r k.val (3+k.val)=den k.val ∧
      ∀ i : Fin (2+k.val),3*l (i.val+1)=l (i.val+2)+2*l i.val ∧
        3*r k.val (i.val+1)=2*r k.val (i.val+2)+r k.val i.val) ∧
      equal 0 1 ∧ equal 0 2 ∧ equal 1 1 ∧ equal 2 1 ∧ ¬equal 3 1 := by
  intro den l r equal; constructor
  · intro k; fin_cases k <;> decide
  · decide
