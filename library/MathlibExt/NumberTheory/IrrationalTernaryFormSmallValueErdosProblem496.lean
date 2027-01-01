/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Small values of `x² + y² - α z²` (Erdős Problem 496)

For positive irrational `α` and `ε > 0`, find positive integers `x, y, z` with
`|x² + y² - z² α| < ε`.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
import MathlibExt.NumberTheory.TernaryShear.IrrationalOrbit
import MathlibExt.NumberTheory.TernaryShear.TailRigidity

@[expose] public section

namespace MathlibExt.NumberTheory.IrrationalTernaryFormSmallValueErdosProblem496Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #496, https://www.erdosproblems.com/496 (status
PROVED). UnsolvedMath record UM-30006902 (`EP-496`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`α > 0` is assumed: for `α < 0` the form is positive definite and `x² + y² - z² α ≥ 2` at positive
integers, so the literal question fails there; Oppenheim's conjecture concerns indefinite forms.
Since the form depends only on `x², y², z²`, positive means nonzero. Margulis's theorem, as stated,
gives a nonzero integer vector with `|Q| < ε`. Positive coordinates, as erdosproblems.com/496 asks,
are covered by the remark of S. G. Dani (Pure Appl. Math. Q. 4 (2008), 147-166, after Theorem 4.1,
p. 158): for `n ≥ 3`, a nondegenerate indefinite form not a multiple of a rational form whose null
cone contains a vector with all coordinates positive has a dense set of values at points with
positive integer coordinates; here `(1, 1, √(2/α))` is such a null vector.
-/

/-- Erdős Problem 496 (Oppenheim), for `α > 0`: for every irrational `α > 0` and `ε > 0` there are
positive integers `x, y, z` with `|x ^ 2 + y ^ 2 - z ^ 2 α| < ε`. -/
def ternaryFormSmallPositiveValue : Prop :=
  ∀ α : ℝ, Irrational α → 0 < α → ∀ ε : ℝ, 0 < ε →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ |(x : ℝ) ^ 2 + (y : ℝ) ^ 2 - (z : ℝ) ^ 2 * α| < ε

/--
**Small values of x² + y² − α z² for positive irrational α.**
For every irrational $\alpha > 0$ and every $\varepsilon > 0$ there are positive integers $x, y, z$
with $|x^2 + y^2 - \alpha z^2| < \varepsilon$.

It asserts, for positive irrational $\alpha$, the proposition [Erdős Problem 496 for positive α
(small values of x² + y² − α z²)](ternary-form-small-positive-value.md) (Problem 496 is posed for
every irrational $\alpha$).

Sources:
- T. F. Bloom, Erdős Problems, Problem #496, https://www.erdosproblems.com/496 (page read 11
  December 2026, in a stored copy of 28 November 2026).
- G. A. Margulis, Discrete subgroups and ergodic theory, in Number theory, trace formulas and
  discrete groups (Oslo, 1987) (1989), 377–398.
- S. G. Dani, Pure Appl. Math. Q. 4 (2008), 147–166, remark after Theorem 4.1, p. 158.
-/
public theorem ternaryFormSmallPositiveValue_holds : ternaryFormSmallPositiveValue := by
  intro α hα ha ε he
  let s := Real.sqrt α
  have hs : 0 < s := Real.sqrt_pos_of_pos ha
  have hd : |(TernaryShear.start s).det| = s := by rw [TernaryShear.det_start, abs_of_pos hs]
  have hf : TernaryShear.form (TernaryShear.start s) = TernaryShear.diagonalForm α := by
    rw [TernaryShear.form_start, Real.sq_sqrt ha.le]
  by_contra hn
  have hg : TernaryShear.RestrictedGap ε (TernaryShear.start s) := by
    intro n h
    rw [hf, TernaryShear.value_diagonal, abs_neg]
    by_contra! hlt
    have hsq (m : ℤ) : (m.natAbs : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    apply hn
    refine ⟨(n 0).natAbs, (n 1).natAbs, (n 2).natAbs, Int.natAbs_pos.mpr (h 0),
      Int.natAbs_pos.mpr (h 1), Int.natAbs_pos.mpr (h 2), ?_⟩
    rw [hsq, hsq, hsq]
    exact hlt
  have hall := TernaryShear.unrestricted (TernaryShear.unit_of_det hs hd)
    (TernaryShear.transverse_start hs.ne') he hg
  exact TernaryShear.form_ne_diagonal hs he hα ha ⟨hd, hall⟩ hf

end MathlibExt.NumberTheory.IrrationalTernaryFormSmallValueErdosProblem496Wanted
