/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarLinearNonnegativity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for nonnegative solutions of scalar linear equations with a sign-restricted forcing

* `t ↦ e^{-t}` solves `d' = -d` with no forcing, and the lemma gives its nonnegativity.
* A solution of `d' = -P(t) max (d, 0)^{1/2}` with `d(0) ≥ 0` stays nonnegative: the loss term
  vanishes where `d ≤ 0`, although it is not `g(t) d` with `g` bounded near `d = 0`.
-/

namespace MathlibExtTest.Analysis.ODE.ScalarLinearNonnegativity

open Set MathlibExt.Analysis.ODE.ScalarLinearNonnegativity

example {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.exp (-t) :=
  nonneg_of_hasDerivAt_eq_mul_add (d := fun s => Real.exp (-s)) (g := fun _ => -1)
    (h := fun _ => 0) (fun s _ => by simpa using (hasDerivAt_neg s).exp)
    continuousOn_const (fun _ _ _ => rfl) (by simp) ht

example (d P : ℝ → ℝ)
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (-(P t * max (d t) 0 ^ (1 / 2 : ℝ))) t) (h0 : 0 ≤ d 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ d t :=
  nonneg_of_hasDerivAt_eq_mul_add (g := fun _ => 0)
    (h := fun s => -(P s * max (d s) 0 ^ (1 / 2 : ℝ))) (fun s hs => by simpa using hd s hs)
    continuousOn_const (fun s _ hle => by simp [max_eq_right hle]) h0 ht

end MathlibExtTest.Analysis.ODE.ScalarLinearNonnegativity
