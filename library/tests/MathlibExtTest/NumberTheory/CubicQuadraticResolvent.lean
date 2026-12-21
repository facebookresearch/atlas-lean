/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CubicQuadraticResolvent
import Mathlib.Algebra.Field.ZMod

open Polynomial

-- In characteristic two the resolvent of X³ + X + 1 is X² + X.
example : cubicQuadraticResolvent (0 : ZMod 2) 1 1 = X^2 + X := by
  have h : (9 : ZMod 2) = 1 := by decide
  have h' : (-3 : ZMod 2) = 1 := by decide
  have h'' : (1:ZMod 2)+1 = 0 := by decide
  simp [cubicQuadraticResolvent,h,h',h'']

#print axioms cubic_quadratic_resolvent_factor_discr
