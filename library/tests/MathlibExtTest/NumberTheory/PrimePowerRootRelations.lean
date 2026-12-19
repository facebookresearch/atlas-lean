/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePowerRootRelations

open Polynomial

#print axioms prime_power_root_relation_iff

example {ζ : ℂ} (hz : IsPrimitiveRoot ζ 4) (f : ℚ[X]) (hd : f.natDegree < 4)
    (hf : aeval ζ f = 0) : f.coeff 3 = f.coeff 1 :=
  (prime_power_root_relation_iff Nat.prime_two 1 hz f hd).mp hf 1 (by decide) 1 (by decide)
