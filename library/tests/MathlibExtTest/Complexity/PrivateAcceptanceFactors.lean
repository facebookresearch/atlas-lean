/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PrivateAcceptanceFactors
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Matrix

example {X Y A B : Type*} [Fintype A] [Fintype B] [Fintype Y]
    (p : Protocol (X × A) (Y × B)) (h : p.depth ≤ 3) :
    let M : Matrix X Y ℝ := fun x y => 𝔼 a, 𝔼 b, if p.eval (x,a) (y,b) then (1:ℝ) else 0
    M.rank ≤ 8 := (private_acceptance_factors p).2.trans (Nat.pow_le_pow_right (by decide) h)
