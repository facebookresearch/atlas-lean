/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HellingerTwoLawCenter
import Mathlib.Tactic

open Finset Real InformationTheory

-- For disjoint point masses on a bit, their optimal radius is 2 - sqrt 2;
-- a law attaining it must put equal probability on the two symbols.
example (r : Bool → ℝ) (nn : ∀ i, 0 ≤ r i) (mass : ∑ i, r i = 1)
    (attains : max (2-2*sqrt (r true)) (2-2*sqrt (r false)) = 2-sqrt 2) :
    r true = r false := by
  let p := fun i : Bool => if i then (1:ℝ) else 0
  let q := fun i : Bool => if i then (0:ℝ) else 1
  have cert := hellinger_two_law_center p q (by intro i; cases i <;> norm_num [p])
    (by intro i; cases i <;> norm_num [q]) (by norm_num [p]) (by norm_num [q])
  have equal := (cert.2.2.2 r ⟨nn,mass⟩).2.2.mp (by simpa [p,q] using attains)
  have a := congrFun equal true; have b := congrFun equal false
  simp [p,q] at a b; exact a.trans b.symm
