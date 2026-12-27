/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePowerPeriodicBinomialExpansion

open MetaMathlibExt

example (f : ℕ → ZMod 3) (hf : Function.Periodic f 9) :
    ∃! c : Fin 9 → ZMod 3, ∀ x : ℕ, f x = ∑ i, (x.choose i.val : ZMod 3) • c i :=
  (prime_power_periodic_binomial_expansion (p := 3) (t := 2) (by decide) (ZMod 3)).2 f hf
