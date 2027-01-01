/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TiltedSignSharpProxy
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (h : ℝ) (pos : 0<h) :
    log (cosh (h+h)/cosh h)-h*tanh h < tanh h/(2*h)*h^2 := by
  obtain ⟨bound,contact⟩ := (tilted_sign_sharp_proxy h pos).1 h
  apply bound.lt_of_ne; intro eq
  rcases contact.mp eq with z|z <;> linarith only [pos,z]
