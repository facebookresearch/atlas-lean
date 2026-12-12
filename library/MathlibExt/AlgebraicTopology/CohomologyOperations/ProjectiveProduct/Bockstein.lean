/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The product Bockstein on two polynomial generators

The variables have degree one and the coefficient field has two elements. The derivation
is the polynomial model of the mod-two operation; no comparison with singular cochains is assumed.
-/

public noncomputable section

open MvPolynomial

namespace ProjectiveProduct

abbrev K := ZMod 2
abbrev P := MvPolynomial Bool K
abbrev x : P := X false
abbrev y : P := X true
abbrev mixed : P := x ^ 2 * y + x * y ^ 2

/-- **The two-variable polynomial Bockstein.** In the polynomial algebra over the field of
two elements, take the derivation that sends each of the two degree-one generators to its
square. On a product this acts by differentiating each factor and adding the results.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the Bockstein on the
mod-two polynomial cohomology ring of the product of two infinite real projective spaces. -/
def beta : Derivation K P P := mkDerivation K fun i => (X i : P) ^ 2

lemma beta_X (i : Bool) : beta (X i) = X i ^ 2 := mkDerivation_X ..
lemma beta_mul (f g : P) : beta (f * g) = f * beta g + g * beta f := beta.leibniz ..

private lemma beta_power (i : Bool) (n : ℕ) : beta (X i ^ n) = (n : P) * X i ^ (n + 1) := by
  cases n with
  | zero => simp
  | succ n => rw [beta.leibniz_pow, beta_X]; simp only [nsmul_eq_mul, smul_eq_mul,
      Nat.add_sub_cancel]; ring

/-- **The Bockstein on every bidegree.** On $x^m y^n$ the derivation contributes one copy
of $x^{m+1}y^n$ for odd $m$ and one copy of $x^m y^{n+1}$ for odd $n$, with no contribution
from an even exponent. All coefficients are in the field of two elements.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307. -/
theorem beta_bidegree (m n : ℕ) : beta (x ^ m * y ^ n) =
    (m : P) * x ^ (m + 1) * y ^ n + (n : P) * x ^ m * y ^ (n + 1) := by
  rw [beta_mul, beta_power, beta_power]; ring

private lemma D_sq (D : Derivation K P P) (f : P) : D (f ^ 2) = 0 := by
  rw [pow_two, D.leibniz]; exact CharTwo.add_self_eq_zero _

lemma beta_mixed : beta mixed = 0 := by
  simp only [mixed, map_add, beta_mul, D_sq, x, y, beta_X, mul_zero, zero_add, add_zero]
  rw [mul_comm (X true ^ 2), CharTwo.add_self_eq_zero]

@[expose] def parityForm (a b c d : P) := a ^ 2 + x * b ^ 2 + y * c ^ 2 + (x * y) * d ^ 2

lemma parity_parts (f : P) : ∃ a b c d, f = parityForm a b c d := by
  induction f using MvPolynomial.induction_on with
  | C k =>
    refine ⟨C k, 0, 0, 0, ?_⟩
    have h : k ^ 2 = k := by decide +revert
    simp [parityForm, ← map_pow, h]
  | add f g hf hg =>
    obtain ⟨a, b, c, d, rfl⟩ := hf; obtain ⟨e, h, i, j, rfl⟩ := hg
    exact ⟨a + e, b + h, c + i, d + j, by simp only [parityForm, add_pow_char]; ring⟩
  | mul_X f j hf =>
    obtain ⟨a, b, c, d, rfl⟩ := hf; cases j
    · exact ⟨x * b, a, x * d, c, by unfold parityForm; change _ * x = _; ring⟩
    · exact ⟨y * c, y * d, a, b, by unfold parityForm; change _ * y = _; ring⟩

private lemma partial_x (a b c d : P) :
    pderiv false (parityForm a b c d) = b ^ 2 + y * d ^ 2 := by
  simp only [parityForm, map_add, Derivation.leibniz, D_sq, x, y, pderiv_X_self,
    pderiv_X_of_ne (by decide : true ≠ false), smul_eq_mul]; ring

lemma parityForm_zero (a b c d : P) : parityForm a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro h
    have hx := congrArg (pderiv false : Derivation K P P) h
    rw [partial_x, map_zero] at hx
    have hy := congrArg (pderiv true : Derivation K P P) hx
    simp only [map_zero, map_add, D_sq, Derivation.leibniz, y, pderiv_X_self,
      smul_eq_mul, mul_zero, mul_one, zero_add] at hy
    have hd : d = 0 := by simpa using hy
    have hb : b = 0 := by simpa [hd] using hx
    have ha : a ^ 2 + y * c ^ 2 = 0 := by simpa [parityForm, hb, hd] using h
    have ht := congrArg (pderiv true : Derivation K P P) ha
    simp only [map_zero, map_add, D_sq, Derivation.leibniz, y, pderiv_X_self,
      smul_eq_mul, mul_zero, mul_one, zero_add] at ht
    have hc : c = 0 := by simpa using ht
    exact ⟨by simpa [hc] using ha, hb, hc, hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp [parityForm]

lemma beta_form (a b c d : P) : beta (parityForm a b c d) = (x * b + y * c)^2 + mixed * d ^ 2 := by
  simp only [parityForm, map_add, beta_mul, D_sq, x, y, beta_X, add_pow_char, mixed]; ring

/-- **Separating the two types of polynomial cycles.** A sum of a square and a multiple
of the mixed cubic by a square can vanish only when both square roots vanish. The mixed
cubic is the sum of the two monomials with exponent pairs $(2,1)$ and $(1,2)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the two families of
cycles. The separation using a formal partial derivative is derived here. -/
lemma normal_zero (a b : P) : a ^ 2 + mixed * b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have e := congrArg (pderiv false : Derivation K P P) h
    simp only [map_zero, map_add, Derivation.leibniz, D_sq, mixed, x, y, pderiv_X_self,
      pderiv_X_of_ne (by decide : true ≠ false), smul_eq_mul, mul_zero, mul_one, zero_add,
      add_zero] at e
    have hb : b = 0 := by simpa [X_ne_zero] using e
    exact ⟨by simpa [hb] using h, hb⟩
  · rintro ⟨rfl, rfl⟩; simp

private lemma syzygy {b c : P} (h : x * b + y * c = 0) : ∃ k, b = y * k ∧ c = x * k := by
  have e := CharTwo.add_eq_zero.mp h
  have hx : x ∣ y * c := e ▸ dvd_mul_right x b
  have hc := ((prime_X (R := K) (i := false)).dvd_mul.mp hx).resolve_left (by simp [y])
  obtain ⟨k, rfl⟩ := hc
  exact ⟨k, mul_left_cancel₀ (X_ne_zero false) (e.trans (by ring)), rfl⟩

/-- **Normal form for the product Bockstein kernel.** A two-variable polynomial is killed
by the mod-two Bockstein precisely when it is a square plus a square times the mixed cubic
$x^2y+xy^2$. The square coefficients amount to arbitrary polynomials in $x^2$ and $y^2$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307. -/
theorem closed_iff (f : P) : beta f = 0 ↔ ∃ a b : P, f = a ^ 2 + mixed * b ^ 2 := by
  constructor
  · intro h; obtain ⟨a, b, c, d, rfl⟩ := parity_parts f
    rw [beta_form, normal_zero] at h; obtain ⟨k, hb, hc⟩ := syzygy h.1
    exact ⟨a, k, by rw [hb, hc, h.2]; unfold parityForm mixed; ring⟩
  · rintro ⟨a, b, rfl⟩
    rw [map_add, D_sq, beta_mul mixed, beta_mixed, D_sq, mul_zero, mul_zero, zero_add, zero_add]

lemma beta_sq_zero (f : P) : beta (beta f) = 0 := by
  obtain ⟨a, b, c, d, rfl⟩ := parity_parts f; rw [beta_form]
  exact (closed_iff _).mpr ⟨_, _, rfl⟩

lemma split_constant {R : Type*} [CommRing R] (f : MvPolynomial Bool R) :
    ∃ a b, f = C (constantCoeff f) + X false * a + X true * b := by
  induction f using MvPolynomial.induction_on with
  | C k => exact ⟨0, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, b, ha⟩ := hf; obtain ⟨c, d, hc⟩ := hg
    exact ⟨a + c, b + d, by rw [map_add, map_add]; linear_combination ha + hc⟩
  | mul_X f j hf =>
    cases j
    · exact ⟨f, 0, by simp [mul_comm]⟩
    · exact ⟨0, f, by simp [mul_comm]⟩

/-- **The polynomial Bockstein image consists of the cycles with zero constant term.** A polynomial
is a boundary exactly when it is killed by the derivation and its constant coefficient
vanishes. Thus the unit survives, although every cycle of positive homogeneous degree is
a boundary. The image is not a unital subring.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307. -/
theorem boundary_iff (f : P) : (∃ g : P, beta g = f) ↔ beta f = 0 ∧ constantCoeff f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩; refine ⟨beta_sq_zero g, ?_⟩
    obtain ⟨a, b, c, d, rfl⟩ := parity_parts g; rw [beta_form]; simp [mixed, x, y]
  · rintro ⟨hf, hc⟩; obtain ⟨a, k, rfl⟩ := (closed_iff f).mp hf
    have hz : constantCoeff a = 0 := by simpa [mixed, x, y] using hc
    obtain ⟨b, c, h⟩ := split_constant a
    rw [hz, map_zero, zero_add] at h
    exact ⟨parityForm 0 b c k, (beta_form ..).trans (by rw [h])⟩

end ProjectiveProduct
