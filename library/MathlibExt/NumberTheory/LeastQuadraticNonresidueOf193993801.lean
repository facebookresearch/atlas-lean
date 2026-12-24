/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! # The first quadratic nonresidue modulo 193993801 -/

namespace MetaMathlibExt

/-- **The least positive quadratic nonresidue modulo 193993801 is 29.**
The initial run of positive Legendre symbols includes every integer from $1$ through $28$;
$29$ has negative Legendre symbol.

Source: K. Conrad, [*Quadratic residue patterns modulo a prime*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/QuadraticResiduePatterns.pdf),
p. 5, paragraph before Example 2.3. Conrad gives $1$ through $20$. Extension through $28$
and the first nonresidue $29$ are derived here. -/
public theorem least_quadratic_nonresidue_of_193993801 :
    letI : Fact (Nat.Prime 193993801) := ⟨by norm_num⟩
    (∀ k : ℕ, 1 ≤ k → k ≤ 28 → legendreSym 193993801 k = 1) ∧
      legendreSym 193993801 29 = -1 := by
  let _ : Fact (Nat.Prime 193993801) := ⟨by norm_num⟩
  constructor
  · intro k lo hi; interval_cases k <;> norm_num
  · norm_num

end MetaMathlibExt
