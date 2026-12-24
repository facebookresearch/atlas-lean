/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RobustBinaryReportVote
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (l u : I → ℝ)
    (ll : ∀ i,0≤l i) (lu : ∀ i,l i≤u i) (uu : ∀ i,u i≤1) (j : I)
    (a : l j≤1/2) (b : 1/2≤u j) :
    let q := fun i => max (l i) (min (1/2) (u i))
    let W := fun (r : I → ℝ) (S : Finset I) => ∏ i,if i∈S then r i else 1-r i
    let vote := fun S => if W (fun i => 1-q i) S≤W q S then (1:ℝ) else 0
    ∀ S,vote (insert j S)=vote S := by
  intro q W vote S
  have h := (robust_binary_report_vote l u ll lu uu).2.2.2 j S
  have eq : q j=1/2 := (congrArg (max (l j)) (min_eq_left b)).trans (max_eq_right a)
  exact le_antisymm (h.2 eq.le) (h.1 eq.ge)
