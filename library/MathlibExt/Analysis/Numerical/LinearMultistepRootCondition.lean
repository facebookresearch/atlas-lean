/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LinearMultistepData
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Basic

/-!
# The root condition for linear multistep methods

The root condition concerns only the first characteristic polynomial: the second polynomial,
which distinguishes explicit Euler, implicit Euler and the trapezium rule, does not enter it.

## References

* Endre Süli, [*Numerical Solution of Ordinary Differential Equations*](https://people.maths.ox.ac.uk/suli/nsodes.pdf),
  2 March 2022, §3.2, paragraph after Theorem 6 and Example 4, pp. 25–26.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

open Polynomial

variable {k : ℕ}

/-- **Root condition for a linear multistep method.** Write `ρ` for the first characteristic
polynomial of the method, with its real coefficients mapped to `ℂ`. The condition is that for
every `z : ℂ` with `ρ(z) = 0`, `|z| ≤ 1` and `|z| = 1 → mult_z(ρ) = 1`, where `mult_z(ρ)`
is the root multiplicity. There is no simplicity requirement inside the unit disk.

Source: Süli, §3.2, paragraph after Theorem 6. -/
def SatisfiesRootCondition (m : LinearMultistepData k) : Prop :=
  let p := m.rho.map Complex.ofRealHom
  ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → p.rootMultiplicity z = 1)

/-- **Derivative criterion for the root condition.** A linear multistep method satisfies the
root condition if and only if every complex root `z` of its complexified first characteristic
polynomial `ρ` satisfies `|z| ≤ 1`, with `ρ′(z) ≠ 0` whenever `|z| = 1`.

Source: derived here from the root condition in Süli, §3.2, after Theorem 6, by the formal
derivative criterion for simple roots. -/
theorem satisfiesRootCondition_iff_derivative (m : LinearMultistepData k) :
    m.SatisfiesRootCondition ↔
      let p := m.rho.map Complex.ofRealHom
      ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → p.derivative.eval z ≠ 0) := by
  let p := m.rho.map Complex.ofRealHom
  refine forall_congr' fun z ↦ imp_congr_right fun hz ↦
    and_congr Iff.rfl (imp_congr_right fun _ ↦ ?_)
  change p.rootMultiplicity z = 1 ↔ p.derivative.eval z ≠ 0
  by_cases hp : p = 0
  · simp [hp]
  have hpos := (rootMultiplicity_pos hp).2 hz
  have hmult := one_lt_rootMultiplicity_iff_isRoot (t := z) hp
  rw [and_iff_right hz] at hmult
  change 1 < p.rootMultiplicity z ↔ p.derivative.eval z = 0 at hmult
  rw [ne_eq, ← hmult, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hpos⟩

/-- **Root condition for a power times a linear factor.** For any `s : ℕ`, a linear multistep
method whose first characteristic polynomial is `ρ(X) = X^s * (X - 1)` satisfies the root
condition.

Source: Süli, §3.2, Example 4(a–b): `s = 0` covers explicit Euler, implicit Euler and the
trapezium rule; `s = 3` covers the four-step Adams–Bashforth method of Examples 3(c) and 4(b).
The statement for arbitrary `s` is derived here. -/
theorem satisfiesRootCondition_of_rho_eq_X_pow_mul (m : LinearMultistepData k) (s : ℕ)
    (hρ : m.rho = X ^ s * (X - 1)) : m.SatisfiesRootCondition := by
  rw [satisfiesRootCondition_iff_derivative, hρ]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_sub,
    Polynomial.map_one]
  intro z hz
  have h : z ^ s * (z - 1) = 0 := by simpa [IsRoot] using hz
  rcases mul_eq_zero.mp h with hzero | hone
  · have hz0 : z = 0 := by_contra fun hn ↦ (pow_ne_zero s hn) hzero
    simp [hz0]
  · have hz1 : z = 1 := sub_eq_zero.mp hone
    subst z
    simp [derivative_mul]

end MathlibExt.Analysis.Numerical.LinearMultistepData
