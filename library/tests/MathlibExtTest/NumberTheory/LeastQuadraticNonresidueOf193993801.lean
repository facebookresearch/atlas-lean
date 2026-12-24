/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastQuadraticNonresidueOf193993801

import Mathlib.Tactic.NormNum.Prime

open MetaMathlibExt

example [Fact (Nat.Prime 193993801)] : legendreSym 193993801 28 = 1 :=
  least_quadratic_nonresidue_of_193993801.1 28 (by decide) le_rfl
