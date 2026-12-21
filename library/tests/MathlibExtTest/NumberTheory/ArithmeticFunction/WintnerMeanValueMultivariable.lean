/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.WintnerMeanValueMultivariable

open MetaMathlibExt

-- In dimension one, the two divisor sums at 2 give `f(1) + (f(2) - f(1))`.
example (f : ℕ → ℂ) : f 2 = ∑ d : Fin 2,
    if (d : ℕ) + 1 ∣ 2 then
      ∑ e : Fin ((d : ℕ) + 1), if (e : ℕ) + 1 ∣ (d : ℕ) + 1 then
        (ArithmeticFunction.moebius ((e : ℕ) + 1) : ℂ) * f (((d : ℕ) + 1) / ((e : ℕ) + 1))
      else 0
    else 0 := by
  have h := moebius_inversion_multivariable 1 (fun n => f (n 0)) (fun _ => 2) (by simp)
  have hsum (m : ℕ) (g : (Fin 1 → Fin m) → ℂ) :
      ∑ d, g d = ∑ d : Fin m, g (fun _ => d) :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun d =>
      congrArg g (funext fun i => congrArg d (Subsingleton.elim i default))
  simpa only [hsum, Fin.forall_fin_one, Fin.prod_univ_one] using h
