/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare

/-!
# Primitive representations by four squares

## References

* M. Aka, A. Musso and A. Wieser, [*Equidistribution of rational subspaces and their
  shapes*](https://arxiv.org/pdf/2103.05163v1), Appendix A, p. 53, the four-square case.
-/

namespace Nat

private lemma four_sq_mod_eight : ∀ a b c d : ZMod 8,
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
    4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0 ∧ 4 * d = 0 := by decide

private lemma two_dvd_abs_of_four_mul {a : ℤ} (h : 4 * (a : ZMod 8) = 0) : 2 ∣ a.natAbs := by
  have h' : (8 : ℤ) ∣ 4 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simpa using h)
  have h₂ : (2 : ℤ) ∣ a := by omega
  exact Int.natAbs_dvd_natAbs.mpr h₂

/-- A natural number that is nonzero modulo four and not seven modulo eight is a sum of three
squares. -/
public lemma three_sq_of_residue {m : ℕ} (h₄ : m % 4 ≠ 0) (h₈ : m % 8 ≠ 7) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = m := by
  apply exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
  rintro ⟨k, t, rfl⟩
  cases k with
  | zero => simp at h₈
  | succ k => simp [pow_succ', mul_assoc] at h₄

/-- **Primitive four-square theorem.** A positive integer $n$ is the sum of four integer squares
whose coordinates have greatest common divisor one if and only if $8$ does not divide $n$.
See Aka, Musso and Wieser, *Equidistribution of rational subspaces and their shapes*,
Appendix A, p. 53. -/
public theorem exists_primitive_four_squares_iff {n : ℕ} (hn : 0 < n) :
    (∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) ∧
      a.natAbs.gcd (b.natAbs.gcd (c.natAbs.gcd d.natAbs)) = 1) ↔ ¬ 8 ∣ n := by
  constructor
  · rintro ⟨a, b, c, d, he, hg⟩ h₈
    have hz := congrArg (fun x : ℤ => (x : ZMod 8)) he
    have hn₀ := (ZMod.natCast_eq_zero_iff n 8).mpr h₈
    push_cast at hz
    obtain ⟨ha, hb, hc, hd⟩ := four_sq_mod_eight a b c d (hz.trans hn₀)
    have h := Nat.dvd_gcd (two_dvd_abs_of_four_mul ha) (Nat.dvd_gcd (two_dvd_abs_of_four_mul hb)
      (Nat.dvd_gcd (two_dvd_abs_of_four_mul hc) (two_dvd_abs_of_four_mul hd)))
    rw [hg] at h
    omega
  · intro h₈
    by_cases h₄ : n % 4 = 1 ∧ 1 < n
    · obtain ⟨a, b, c, he⟩ := three_sq_of_residue (m := n - 4) (by omega) (by omega)
      have hsum : 2 ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) = n := by omega
      refine ⟨2, a, b, c, ?_, ?_⟩
      · exact_mod_cast (show 2 ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = n by omega)
      · change Nat.Coprime 2 (a.gcd (b.gcd c))
        apply Nat.prime_two.coprime_iff_not_dvd.mpr
        intro h
        obtain ⟨ha, h⟩ := Nat.dvd_gcd_iff.mp h
        obtain ⟨hb, hc⟩ := Nat.dvd_gcd_iff.mp h
        have ha' := dvd_mul_of_dvd_left ha a
        have hb' := dvd_mul_of_dvd_left hb b
        have hc' := dvd_mul_of_dvd_left hc c
        simp only [← sq] at ha' hb' hc'
        omega
    · by_cases h₁ : n = 1
      · subst n; exact ⟨1, 0, 0, 0, by decide, by decide⟩
      obtain ⟨a, b, c, he⟩ := three_sq_of_residue (m := n - 1) (by omega) (by omega)
      refine ⟨1, a, b, c, ?_, by simp⟩
      exact_mod_cast (show 1 ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = n by omega)

/-- **Primitive four-square theorem for all natural numbers.** A natural number $n$ can be written
as a sum of four integer squares with coordinate gcd one exactly when $8$ does not divide $n$.

Source: M. Aka, A. Musso and A. Wieser, [*Equidistribution of rational subspaces and their
shapes*](https://arxiv.org/pdf/2103.05163v1), Appendix A, p. 53, for $n > 0$.
The case $n = 0$ is derived here. -/
public theorem exists_primitive_four_squares_iff_all {n : ℕ} :
    (∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) ∧
      a.natAbs.gcd (b.natAbs.gcd (c.natAbs.gcd d.natAbs)) = 1) ↔ ¬ 8 ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨?_, fun h => (h (dvd_zero 8)).elim⟩
    rintro ⟨a, b, c, d, hsum, hgcd⟩ _
    have ha := sq_nonneg a
    have hb := sq_nonneg b
    have hc := sq_nonneg c
    have hd := sq_nonneg d
    have ha₀ : a = 0 := sq_eq_zero_iff.mp (by omega)
    have hb₀ : b = 0 := sq_eq_zero_iff.mp (by omega)
    have hc₀ : c = 0 := sq_eq_zero_iff.mp (by omega)
    have hd₀ : d = 0 := sq_eq_zero_iff.mp (by omega)
    simp [ha₀, hb₀, hc₀, hd₀] at hgcd
  · exact exists_primitive_four_squares_iff hn

end Nat
