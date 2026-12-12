/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HammingBallExitTransform
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open MathlibExt.InformationTheory Polynomial

example (n : ℕ) (hn : 0<n) (z : ℚ) (hz : z∈Set.Ioo (0:ℚ) 1) :
    let x := (n:ℚ)*(1-1/z)/2
    let B := fun j => (binaryKrawtchouk n j).eval x/(n.choose j:ℚ)
    B 0/B 1=z := by
  intro x B
  have e := (hamming_ball_exit_transform n 1 (by decide) hn z hz).2.1 0 (by decide)
  change (if 1≤0 then (1:ℚ) else z*((0:ℚ)*(B (0-1)/B 1)+((n:ℚ)-0)*(B 1/B 1))/n)=B 0/B 1 at e
  have fixed := (hamming_ball_exit_transform n 1 (by decide) hn z hz).2.1 1 le_rfl
  change (if 1≤1 then (1:ℚ) else _)=B 1/B 1 at fixed; rw [ite_eq_left le_rfl] at fixed
  have nz : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
  simpa only [show ¬1≤(0:ℕ) by decide,ite_false,zero_mul,zero_add,sub_zero,←fixed,mul_one,
    mul_div_cancel_right₀ z nz] using e.symm
