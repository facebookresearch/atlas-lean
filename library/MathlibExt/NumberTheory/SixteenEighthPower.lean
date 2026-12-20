/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sixteen as an eighth power

The two successive differences of squares in the eighth-power equation leave only three
square classes to test. None becomes a square in the real quadratic field of radicand seven.

## References

* K. Kedlaya, UC San Diego Math 204B, winter 2021, problem set 17, problem 4(a,b), p. 1,
  <https://kskedlaya.org/math204b-win21/ps17.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **Square classes detecting an eighth root of sixteen.**
For a field $K$ of characteristic different from two, sixteen has an eighth root in $K$
if and only if at least one of $-1$, $2$, and $-2$ is a square in $K$.

Source: posed as an exercise in K. Kedlaya, Math 204B, winter 2021, problem set 17, problem 4(a),
p. 1,
<https://kskedlaya.org/math204b-win21/ps17.pdf>. The explicit witnesses are derived here. -/
public theorem sixteen_eighth_power_iff (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (∃ x : K, x ^ 8 = 16) ↔ IsSquare (-1 : K) ∨ IsSquare (2 : K) ∨ IsSquare (-2 : K) := by
  constructor
  · rintro ⟨x,hx⟩
    have H : (x^4-4)*(x^4+4) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp H with h | h
    · have H' : (x^2-2)*(x^2+2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp H' with ht | ht
      · exact Or.inr (Or.inl ⟨x,by linear_combination -ht⟩)
      · exact Or.inr (Or.inr ⟨x,by linear_combination -ht⟩)
    · exact Or.inl ⟨x^2/2,by field_simp; linear_combination -h⟩
  · rintro (⟨u,h⟩ | ⟨u,h⟩ | ⟨u,h⟩)
    · have hu : (1+u)^2 = 2*u := by linear_combination -h
      refine ⟨1+u,?_⟩; rw [show 8 = 2*4 by decide,pow_mul,hu,mul_pow]
      have h4 : u^4 = 1 := by linear_combination -(u^2-1)*h
      rw [h4]; ring
    · refine ⟨u,?_⟩; rw [show 8 = 2*4 by decide,pow_mul, sq,← h]; ring
    · refine ⟨u,?_⟩; rw [show 8 = 2*4 by decide,pow_mul, sq,← h]; ring

private abbrev K7 := QuadraticAlgebra ℚ 7 0
private instance sepInst1 : Fact (∀ r : ℚ, r^2 ≠ 7+0*r) := ⟨by
  intro r he; have H : IsSquare (7:ℚ) := ⟨r,by linear_combination -he⟩
  exact (by norm_num : ¬IsSquare (7:ℚ)) H⟩

private lemma scalar_square (a : ℚ) (ha : IsSquare (QuadraticAlgebra.C a : K7)) :
    IsSquare a ∨ IsSquare (a/7) := by
  obtain ⟨u,h⟩ := ha
  have hr := congrArg QuadraticAlgebra.re h; have hi := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,zero_mul,add_zero] at hr hi
  have hzero : u.re * u.im = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hz | hz
  · exact Or.inr ⟨u.im,by rw [hz] at hr; linarith⟩
  · exact Or.inl ⟨u.re,by simpa [hz] using hr⟩

/-- **No global eighth root of sixteen in the square-root-of-seven field.**
In the rational quadratic field with generator $s$ satisfying $s^2=7$, the equation
$x^8=16$ has no solution.

Source: posed as an exercise in K. Kedlaya, Math 204B, winter 2021, problem set 17, problem 4(b),
p. 1,
<https://kskedlaya.org/math204b-win21/ps17.pdf>. Only the global obstruction is derived here. -/
public theorem sixteen_not_eighth_power_sqrt_seven :
    ¬ ∃ x : QuadraticAlgebra ℚ 7 0, x ^ 8 = 16 := by
  intro H; obtain h | h | h := (sixteen_eighth_power_iff K7 (by norm_num)).mp H
  · obtain h | h := scalar_square (-1) h <;> norm_num at h
  · obtain h | h := scalar_square 2 h <;> norm_num at h
  · obtain h | h := scalar_square (-2) h <;> norm_num at h

end MathlibExt.NumberTheory
