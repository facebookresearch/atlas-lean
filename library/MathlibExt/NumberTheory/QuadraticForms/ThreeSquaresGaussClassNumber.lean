/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.KroneckerFormSums
import MathlibExt.NumberTheory.QuadraticForms.ThreeSquaresThreeSquareRepresentationCountEqTwentyFourMulHurwitzClassNumber
import MathlibExt.NumberTheory.QuadraticForms.ThreeSquaresTwelveHurwitz

/-!
# Gauss's three-square formula in terms of Gauss class numbers

`MetaMathlibExt.threeSquareRepresentationCount_eq_kronecker_classNumber` evaluates the number
$r_3(n)$ of ordered triples of integers whose squares sum to $n = 2^\alpha g h^2$, with $g$ and
$h$ odd and $g$ squarefree, as an explicit multiple of the Gauss class number of
`kroneckerDiscriminant α g`.
-/

namespace MetaMathlibExt

open BinaryQuadraticForm GaussClassNumberTotient

private theorem isGaussReduced_two_mul_iff {a b c : ℤ} :
    IsGaussReduced (2 * a) (2 * b) (2 * c) ↔ IsGaussReduced a b c := by
  have hd : discrim (2 * a) (2 * b) (2 * c) = 4 * discrim a b c := by unfold discrim; ring
  rw [IsGaussReduced_iff, IsGaussReduced_iff, hd, abs_mul, abs_two]
  omega

-- Doubling the coefficients matches the forms counted by `Nat.hurwitzClassNumber n` with those
-- counted by `kroneckerFEven n`.
private theorem hurwitzClassNumber_eq_kroneckerFEven {n : ℕ} (hn : 0 < n)
    (h : n % 4 = 0 ∨ n % 4 = 3) : Nat.hurwitzClassNumber n = kroneckerFEven n := by
  rw [Nat.hurwitzClassNumber, ite_eq_right hn.ne', ite_eq_right (by omega), kroneckerFEven]
  refine Finset.sum_bij
    (fun p _ => (2 * p.1, 2 * p.2, 2 * (((n : ℤ) + p.2 ^ 2) / (4 * p.1)))) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨-, hd, hr⟩ := hp
    refine Finset.mem_filter.mpr ⟨mem_reducedForms.mpr ⟨isGaussReduced_two_mul_iff.mpr hr, ?_⟩,
      even_two_mul _, even_two_mul _⟩
    unfold discrim at hd ⊢
    linear_combination 4 * hd
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - he
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨a, b, c⟩ hq
    obtain ⟨hq, ⟨x, rfl⟩, z, rfl⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hd⟩ := mem_reducedForms.mp hq
    simp only [discrim] at hd
    obtain ⟨y, rfl⟩ : Even b := by
      refine ((Int.even_pow (n := 2)).mp ⟨2 * ((x + x) * (z + z) - n), ?_⟩).1
      linear_combination hd
    simp only [← two_mul] at hr hd ⊢
    rw [isGaussReduced_two_mul_iff] at hr
    have hx := hr.pos
    have hxz := hr.le
    have hy := hr.loose_bounds
    have hxn : x ≤ n := by nlinarith
    have hz : ((n : ℤ) + y ^ 2) / (4 * x) = z := by
      rw [show (n : ℤ) + y ^ 2 = 4 * x * z by linarith, Int.mul_ediv_cancel_left _ (by omega)]
    refine ⟨(x, y), ?_, by simp only [hz]⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hz]
    exact ⟨by omega, by unfold discrim; linarith, hr⟩
  · rintro ⟨a, b⟩ -
    simp only [reducedFormWeight]
    split_ifs <;> first | rfl | omega

private theorem threeSquareRepresentationCount_four_pow_mul (k : ℕ) {m : ℕ} (hm : 0 < m) :
    Nat.threeSquareRepresentationCount (4 ^ k * m) = Nat.threeSquareRepresentationCount m := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ', mul_assoc,
      Nat.threeSquareRepresentationCount_eq_threeSquareRepresentationCount_div_four _
        (by positivity) (Nat.mul_mod_right 4 _),
      Nat.mul_div_cancel_left _ (by decide), ih]

/-- **Gauss's three-square formula after Aygin and Williams.** Let $n$, $\alpha$, $g$, $h$ be
natural numbers with $n = 2^\alpha g h^2$, where $g$ and $h$ are odd and $g$ is squarefree. Let
$d$ be the Kronecker discriminant of $(\alpha, g)$, namely $d = -4g$ if $\alpha$ is even and
$g \equiv 1 \pmod 4$, $d = -g$ if $\alpha$ is even and $g \equiv 3 \pmod 4$, and $d = -8g$ if
$\alpha$ is odd. Put $L = \ell(d, h) \, h(d)$, where $\ell(d, h)$ is the Kronecker class
multiplier and $h(d)$ is the Gauss class number of $d$, and let $r_3(n)$ be the number of ordered
triples $(x, y, z)$ of integers with $x^2 + y^2 + z^2 = n$. Then: if $\alpha$ is even and $g = 1$,
then $r_3(n) = 6L$; if $\alpha$ is even and $g = 3$, then $r_3(n) = 8L$; if $\alpha$ is even,
$g \equiv 1 \pmod 4$ and $g \ne 1$, then $r_3(n) = 12L$; if $\alpha$ is even, $g \equiv 3 \pmod 8$
and $g \ne 3$, then $r_3(n) = 24L$; if $\alpha$ is even and $g \equiv 7 \pmod 8$, then
$r_3(n) = 0$; and if $\alpha$ is odd, then $r_3(n) = 12L$.

Source: Zafer Selcuk Aygin and Kenneth S. Williams, *A Note on the Evaluation of Two
Arithmetic Functions of Kronecker*, INTEGERS 26 (2026), Article A29, Theorem 1
(`integers-2026-A29-thm-1`). -/
public theorem threeSquareRepresentationCount_eq_kronecker_classNumber
    (n α g h : ℕ) (hn : n = 2 ^ α * g * h ^ 2) (hg : Odd g) (hgsq : Squarefree g)
    (hh : Odd h) :
    let L : ℤ := kroneckerClassMultiplier (kroneckerDiscriminant α g) h *
      gaussClassNumber (kroneckerDiscriminant α g)
    let r : ℤ := Nat.threeSquareRepresentationCount n
    (Even α → g = 1 → r = 6 * L) ∧
    (Even α → g = 3 → r = 8 * L) ∧
    (Even α → g % 4 = 1 → g ≠ 1 → r = 12 * L) ∧
    (Even α → g % 8 = 3 → g ≠ 3 → r = 24 * L) ∧
    (Even α → g % 8 = 7 → r = 0) ∧
    (Odd α → r = 12 * L) := by
  have hh8 : h ^ 2 % 8 = 1 := by
    have := Nat.eight_dvd_sq_sub_one_of_odd hh
    have := pow_pos hh.pos 2
    omega
  have hm8 : g * h ^ 2 % 8 = g % 8 := by rw [Nat.mul_mod, hh8, mul_one, Nat.mod_mod]
  have hpos : 0 < g * h ^ 2 := Nat.mul_pos hg.pos (pow_pos hh.pos 2)
  have heven (hα : Even α) :
      Nat.threeSquareRepresentationCount n = Nat.threeSquareRepresentationCount (g * h ^ 2) := by
    obtain ⟨k, rfl⟩ := hα
    rw [hn, ← two_mul, pow_mul, mul_assoc]
    exact threeSquareRepresentationCount_four_pow_mul k hpos
  have h12 {m : ℕ} (hm : 0 < m) (hr : m % 4 = 1 ∨ m % 4 = 2) :
      (Nat.threeSquareRepresentationCount m : ℚ) = 12 * kroneckerFEven (4 * m) := by
    rw [Nat.threeSquareRepresentationCount_eq_twelve_mul_hurwitzClassNumber_four_n m hm
      (by omega), hurwitzClassNumber_eq_kroneckerFEven (by omega) (by omega)]
  -- The count as a multiple of an even Kronecker sum, for `α` odd and for `α` even with `g`
  -- congruent to `1` modulo `4` or to `3` modulo `8`.
  have hodd (hα : Odd α) :
      (Nat.threeSquareRepresentationCount n : ℚ) = 12 * kroneckerFEven (2 ^ 3 * g * h ^ 2) := by
    obtain ⟨k, rfl⟩ := hα
    have := Nat.odd_iff.mp hg
    rw [show n = 4 ^ k * (2 * (g * h ^ 2)) by rw [hn, pow_succ, pow_mul]; ring,
      threeSquareRepresentationCount_four_pow_mul k (by omega), h12 (by omega) (by omega),
      show 4 * (2 * (g * h ^ 2)) = 2 ^ 3 * g * h ^ 2 by ring]
  have hone (hα : Even α) (hg4 : g % 4 = 1) :
      (Nat.threeSquareRepresentationCount n : ℚ) = 12 * kroneckerFEven (2 ^ 2 * g * h ^ 2) := by
    rw [heven hα, h12 hpos (by omega), show 4 * (g * h ^ 2) = 2 ^ 2 * g * h ^ 2 by ring]
  have hthree (hα : Even α) (hg8 : g % 8 = 3) :
      (Nat.threeSquareRepresentationCount n : ℚ) = 24 * kroneckerFEven (2 ^ 0 * g * h ^ 2) := by
    rw [heven hα, Nat.threeSquareRepresentationCount_eq_twenty_four_mul_hurwitzClassNumber _ hpos
      (by omega), hurwitzClassNumber_eq_kroneckerFEven hpos (by omega), pow_zero, one_mul]
  have hF (β : ℕ) := kroneckerFOdd_kroneckerFEven_eq_classNumber _ β g h rfl hg hgsq hh
  have hD (β : ℕ) (hβ : Even α ↔ Even β) :
      kroneckerDiscriminant α g = kroneckerDiscriminant β g := by
    simp only [kroneckerDiscriminant, hβ]
  dsimp only at hF ⊢
  refine ⟨fun hα hg1 => ?_, fun hα hg3 => ?_, fun hα hg4 hg1 => ?_, fun hα hg8 hg3 => ?_,
    fun hα hg8 => ?_, fun hα => ?_⟩ <;> qify
  · rw [hone hα (by omega), ((hF 2).1 even_two hg1).2, hD 2 (iff_of_true hα even_two)]
    norm_num
    ring
  · rw [hthree hα (by omega), ((hF 0).2.1 Even.zero hg3).2, hD 0 (iff_of_true hα Even.zero)]
    norm_num
    ring
  · rw [hone hα hg4, ((hF 2).2.2.1 even_two hg4 hg1).2, hD 2 (iff_of_true hα even_two)]
    norm_num
  · rw [hthree hα hg8, ((hF 0).2.2.2.1 Even.zero hg8 hg3).2, hD 0 (iff_of_true hα Even.zero)]
    norm_num
  · rw [heven hα, Nat.threeSquareRepresentationCount_eq_zero_of_mod_eight_eq_seven _ (by omega),
      Nat.cast_zero]
  · rw [hodd hα, ((hF 3).2.2.2.2.2 (by decide)).2,
      hD 3 (iff_of_false (Nat.not_even_iff_odd.mpr hα) (by decide))]
    norm_num

end MetaMathlibExt
