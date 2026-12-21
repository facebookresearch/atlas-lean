/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PointerLawDrift
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (p : Bool → ℝ) (pos : ∀ i, 0 ≤ p i) (mass : ∑ i,p i=1) (e : ℝ)
    (close : ∀ A : Finset Bool, |(∑ i ∈ A,p i)-A.card/Fintype.card Bool| ≤ e) :=
  pointer_law_drift p (fun (_ : Bool) (_ : Bool) => (1/2:ℝ)) pos mass (by intros; norm_num)
    (by intro; norm_num [Fintype.sum_bool]) e 0 (fun _ => 0) close (by intros; simp)
    (by intros; simp [div_eq_mul_inv])
