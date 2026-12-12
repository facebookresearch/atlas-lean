/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicativeInverse

open ArithmeticFunction

example {f : ArithmeticFunction ℤ} (hf : f.IsCompletelyMultiplicative) (h : f 1 = 1)
    (u : Invertible (f 1)) (p : ℕ) (hp : p.Prime) : dirichletInverse f u p = -f p := by
  rw [hf.dirichletInverse_eq_moebius_pmul h, pmul_apply]
  simp [moebius_apply_prime hp]
