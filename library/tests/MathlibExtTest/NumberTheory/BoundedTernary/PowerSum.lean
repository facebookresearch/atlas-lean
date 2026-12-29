/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.PowerSum
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

-- At exponent zero the discrepancy vanishes for the integral cutoff.
example (N : ℕ) : discrepancy 0 N = 0 := by
  have hf : {x ∈ Finset.Icc 1 N | ¬x = 0} = Finset.Icc 1 N :=
    Finset.filter_eq_self.mpr fun x hx => Nat.ne_of_gt (Finset.mem_Icc.mp hx).1
  simp [discrepancy, series, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, Finset.sum_ite, hf, Nat.card_Icc]
