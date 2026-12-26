/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PolynomialModulusTest
import Mathlib.Tactic

open Polynomial MathlibExt.PolynomialModulusTest

namespace MathlibExtTest.PolynomialModulusTest

/-- **Point evaluation misses a formal polynomial detected by a composite modulus.** Over
$\mathbb F_2$, $X^4+X$ vanishes at both field elements but has remainder $X$ modulo $X^3$.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.5, Problem 2.5, pp. 41–42, motivates formal testing above the
field size. The example and its nonzero remainder are verified here. -/
public theorem invisible :
    let f : Expr (ZMod 2) Unit := .add (.pow (.var ()) 4) (.var ())
    (∀ x : ZMod 2, f.eval id (fun _ ↦ x) = 0) ∧ residue (X^3) f = X := by
  intro f
  refine ⟨by decide, ?_⟩
  rw [(residue_spec _ (monic_X_pow 3) f).1]
  change (X^4 + X : (ZMod 2)[X]) %ₘ X^3 = X
  rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd (monic_X_pow 3)).mpr
    (pow_dvd_pow X (by decide : 3 ≤ 4)), zero_add]
  apply (modByMonic_eq_self_iff (monic_X_pow 3)).mpr; norm_num

end MathlibExtTest.PolynomialModulusTest
