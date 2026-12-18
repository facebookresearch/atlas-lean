/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Lindemann

/-!
# Trigonometric values at nonzero algebraic arguments

## References

* [*Lindemann theorem*](https://encyclopediaofmath.org/wiki/Lindemann_theorem),
  Encyclopedia of Mathematics, corollaries immediately before the references.
-/

namespace Complex

/-- **Transcendental trigonometric values.** For a nonzero algebraic complex number $z$, each of
$\sin z$, $\cos z$ and $\tan z$ is transcendental over the rationals.

Source: [*Lindemann theorem*](https://encyclopediaofmath.org/wiki/Lindemann_theorem), Encyclopedia
of Mathematics, corollaries in the paragraph immediately before the references. -/
public theorem transcendental_sin_cos_tan_of_algebraic {z : ℂ} (hz : IsAlgebraic ℚ z) (h : z ≠ 0) :
    Transcendental ℚ (sin z) ∧ Transcendental ℚ (cos z) ∧ Transcendental ℚ (tan z) := by
  have hI := (isIntegral_I ℚ).isAlgebraic
  have he := MathlibExt.NumberTheory.LindemannWanted.hermite_lindemann (z * I)
    (mul_ne_zero h I_ne_zero) (hz.mul hI)
  rw [exp_mul_I] at he
  have one : IsAlgebraic ℚ (1 : ℂ) := isAlgebraic_one
  have sc : sin z ^ 2 + cos z ^ 2 = 1 := sin_sq_add_cos_sq z
  have hc : Transcendental ℚ (cos z) := by
    intro H
    have hs : IsAlgebraic ℚ (sin z) := IsAlgebraic.of_pow (n := 2) (by decide) <|
      (eq_sub_of_add_eq sc).symm ▸ one.sub (H.pow 2)
    exact he (H.add (hs.mul hI))
  refine ⟨?_, hc, ?_⟩
  · intro H
    have hcs : cos z ^ 2 = 1 - sin z ^ 2 := by linear_combination sc
    exact hc (IsAlgebraic.of_pow (n := 2) (by decide) (hcs ▸ one.sub (H.pow 2)))
  · intro H
    have hcos : cos z ≠ 0 := fun hz ↦ hc (hz ▸ isAlgebraic_zero)
    have heq : (cos z ^ 2)⁻¹ = 1 + tan z ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination sc + (tan z * cos z + sin z) * (tan_mul_cos hcos)
    exact hc <| IsAlgebraic.of_pow (n := 2) (by decide) <| by
      simpa using (show IsAlgebraic ℚ (cos z ^ 2)⁻¹ from heq ▸ one.add (H.pow 2)).inv

end Complex
