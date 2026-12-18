/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic

/-! # A compact presentation of a unit in the field of square root of 3431 -/

namespace MetaMathlibExt

/-- **The large norm-one unit at 3431 has a compact presentation.**
Write $t=\sqrt{3431}$ and $e=152009690466840+2595140740627t$. Then $e$ is a unit of norm
one, and $7^6(59-t)^{10}e=2(1+t)^2(41+t)^6$. The gcds of its rational coordinate plus and
minus one with 3431 are respectively 1 and 3431.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§3.5, pp. 44–45. -/
public theorem pell_3431_compact_unit_identity :
    let t : ℤ√3431 := ⟨0, 1⟩
    let e : ℤ√3431 := ⟨152009690466840, 2595140740627⟩
    e.norm = 1 ∧ IsUnit e ∧ 7 ^ 6 * (59 - t) ^ 10 * e = 2 * (1 + t) ^ 2 * (41 + t) ^ 6 ∧
      Int.gcd (e.re + 1) 3431 = 1 ∧ Int.gcd (e.re - 1) 3431 = 3431 := by
  dsimp only
  refine ⟨by decide +kernel, Zsqrtd.norm_eq_one_iff.mp (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end MetaMathlibExt
