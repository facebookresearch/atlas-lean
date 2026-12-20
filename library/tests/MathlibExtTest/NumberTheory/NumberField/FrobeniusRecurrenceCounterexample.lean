/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.FrobeniusRecurrenceCounterexample

open MathlibExt.NumberTheory

example : ((RatFunc.X (K := ZMod 2) + 1)^8 - RatFunc.X^8) = 1 :=
  ((frobenius_recurrence_counterexample 2).2.1 8).mpr ⟨3,rfl⟩

#print axioms frobenius_recurrence_counterexample
