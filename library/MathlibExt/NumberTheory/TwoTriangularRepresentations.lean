/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PolygonalNumber
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.NumberTheory.JacobiTwoSquareDivisors
import Mathlib.Tactic

/-!
# Sums of two triangular numbers

## References

* J. A. Ewell, [*On representations of numbers by sums of two triangular numbers*](https://www.mathstat.dal.ca/FQ/Scanned/30-2/ewell.pdf),
  Fibonacci Quarterly 30 (1992), Theorem 2, p. 175, and the lemma on pp. 177–178.
-/

namespace Nat.TwoTriangular

private abbrev T := polygonalNumber 3
private abbrev Tri (n : ℕ) := {p : ℕ × ℕ // T p.1 + T p.2 = n}
private abbrev Sq (n : ℕ) := {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = 4 * (n : ℤ) + 1}
private abbrev doubled (i : ℤ) := i * (i + 1)
private abbrev Signed (n : ℕ) := {p : ℤ × ℤ // doubled p.1 + doubled p.2 = 2 * (n : ℤ)}

private def foldIndex : ℤ ≃ Bool × ℕ where
  toFun | .ofNat i => (true, i) | .negSucc i => (false, i)
  invFun | (true, i) => .ofNat i | (false, i) => .negSucc i
  left_inv i := by cases i <;> rfl
  right_inv := by rintro ⟨b, i⟩; cases b <;> rfl

private theorem fold_double (i : ℤ) : (2 : ℤ) * T (foldIndex i).2 = doubled i := by
  have h (m : ℕ) : (2 : ℤ) * T m = (m : ℤ) * (m + 1) := by
    exact_mod_cast (show 2 * T m = m * (m + 1) by
      rw [T, polygonalNumber_three, Nat.mul_div_cancel' (m.two_dvd_mul_add_one)])
  cases i with
  | ofNat i => exact h i
  | negSucc i =>
    change 2 * (T i : ℤ) = doubled (Int.negSucc i)
    rw [h]; simp only [doubled, Int.negSucc_eq]; ring

private def signs (n : ℕ) : Signed n ≃ (Bool × Bool) × Tri n where
  toFun := fun ⟨⟨a, b⟩, he⟩ ↦ ⟨((foldIndex a).1, (foldIndex b).1),
    ⟨((foldIndex a).2, (foldIndex b).2), by
      change doubled a + doubled b = _ at he
      rw [← fold_double, ← fold_double b] at he
      exact_mod_cast (by linarith : (T (foldIndex a).2 : ℤ) + T (foldIndex b).2 = n)⟩⟩
  invFun := fun ⟨⟨u, v⟩, ⟨⟨a, b⟩, he⟩⟩ ↦ ⟨(foldIndex.symm (u, a), foldIndex.symm (v, b)), by
    change T a + T b = n at he
    simp only [← fold_double, Equiv.apply_symm_apply]
    exact_mod_cast (by omega : 2 * T a + 2 * T b = 2 * n)⟩
  left_inv := by rintro ⟨⟨i, j⟩, h⟩; apply Subtype.ext; simp
  right_inv := by rintro ⟨⟨u, v⟩, ⟨⟨a, b⟩, h⟩⟩; cases u <;> cases v <;> rfl

private theorem odd_sum {n : ℕ} {x y : ℤ} (he : x ^ 2 + y ^ 2 = 4 * (n : ℤ) + 1) :
    (x + y) % 2 = 1 := by
  obtain ⟨k, hk⟩ := Int.two_dvd_mul_add_one x
  obtain ⟨l, hl⟩ := Int.two_dvd_mul_add_one y
  have H : x + y = 2 * (k + l - 2 * n) - 1 := by linear_combination hk + hl - he
  omega

private def rotate (n : ℕ) : Signed n ≃ Sq n where
  toFun := fun ⟨⟨a, b⟩, he⟩ ↦ ⟨(a + b + 1, a - b), by
    dsimp [doubled] at *; linarith only [he]⟩
  invFun := fun ⟨⟨x, y⟩, he⟩ ↦ ⟨((x + y - 1) / 2, (x - y - 1) / 2), by
    change x ^ 2 + y ^ 2 = 4 * (n : ℤ) + 1 at he
    have par := odd_sum he
    have h₁ : 2 * ((x + y - 1) / 2) + 1 = x + y := by omega
    have h₂ : 2 * ((x - y - 1) / 2) + 1 = x - y := by omega
    change doubled _ + doubled _ = _
    dsimp [doubled]; nlinarith [congrArg (fun t : ℤ ↦ t ^ 2) h₁, congrArg (fun t : ℤ ↦ t ^ 2) h₂]⟩
  left_inv := by rintro ⟨⟨a, b⟩, h⟩; apply Subtype.ext; dsimp; congr 1 <;> omega
  right_inv := by
    rintro ⟨⟨x, y⟩, h⟩
    change x ^ 2 + y ^ 2 = 4 * (n : ℤ) + 1 at h
    have par := odd_sum h
    apply Subtype.ext; dsimp; congr 1 <;> omega

/-- **Test for a sum of two triangular numbers.** A natural number $n$ is a sum of two triangular
numbers if and only if $4n+1$ is a sum of two squares. Equivalently, every prime factor
$p\equiv3\pmod4$ of $4n+1$ occurs to even order.

Source: J. A. Ewell, [*On representations of numbers by sums of two triangular numbers*](https://www.mathstat.dal.ca/FQ/Scanned/30-2/ewell.pdf#page=3),
lemma and preceding two-square criterion, pp. 177–178. -/
public theorem _root_.Nat.two_triangular_iff_two_squares (n : ℕ) :
    ((∃ a b, polygonalNumber 3 a + polygonalNumber 3 b = n) ↔
      ∃ x y : ℕ, 4 * n + 1 = x ^ 2 + y ^ 2) ∧
    ((∃ a b, polygonalNumber 3 a + polygonalNumber 3 b = n) ↔
      ∀ p ∈ (4 * n + 1).primeFactors, p % 4 = 3 → Even (padicValNat p (4 * n + 1))) := by
  have e := (signs n).symm.trans (rotate n)
  suffices H : (∃ a b, T a + T b = n) ↔ ∃ x y : ℕ, 4 * n + 1 = x ^ 2 + y ^ 2 from
    ⟨H, H.trans Nat.eq_sq_add_sq_iff⟩
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨⟨x, y⟩, he⟩ := e ((true, true), ⟨(a, b), h⟩)
    refine ⟨x.natAbs, y.natAbs, ?_⟩
    exact_mod_cast congrArg Int.natAbs he.symm |>.trans (by simp [Int.natAbs_add_of_nonneg,
      sq_nonneg, Int.natAbs_pow])
  · rintro ⟨x, y, h⟩
    obtain ⟨_, ⟨⟨a, b⟩, he⟩⟩ := e.symm ⟨(x, y), by dsimp; exact_mod_cast h.symm⟩
    exact ⟨a, b, he⟩

/-- **Ewell's two-triangle count.** The number of ordered pairs of nonnegative indices $(a,b)$
with $T_a+T_b=n$ equals the number of divisors of $4n+1$ congruent to $1$ modulo $4$ minus the
number congruent to $3$ modulo $4$.

Source: J. A. Ewell, [*On representations of numbers by sums of two triangular numbers*](https://www.mathstat.dal.ca/FQ/Scanned/30-2/ewell.pdf#page=1),
Theorem 2, p. 175. -/
public theorem _root_.Nat.card_two_triangular_eq_divisor_difference (n : ℕ) :
    (Nat.card {p : ℕ × ℕ // polygonalNumber 3 p.1 + polygonalNumber 3 p.2 = n} : ℤ) =
      (((4 * n + 1).divisors.filter (fun d ↦ d % 4 = 1)).card : ℤ) -
      ((4 * n + 1).divisors.filter (fun d ↦ d % 4 = 3)).card := by
  have H := MetaMathlibExt.card_sq_add_sq_eq (4 * n + 1) (by omega)
  have e := ((rotate n).symm.trans (signs n))
  have he := Nat.card_congr e
  simp only [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl] at he
  change Nat.card (Sq n) = 2 * 2 * Nat.card (Tri n) at he
  push_cast at H
  change (Nat.card (Sq n) : ℤ) = _ at H
  rw [he] at H; push_cast at H; linarith

end Nat.TwoTriangular
