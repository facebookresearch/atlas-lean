/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two square-root computations with Hensel's lemma

## References

* A. Sutherland, [MIT 18.785, Lecture 9](https://math.mit.edu/classes/18.785/2021fa/LectureNotes9.pdf),
  Fall 2021, Example 9.18, p. 6.
-/

namespace MetaMathlibExt
open Polynomial

private lemma square_lift {p : ℕ} [Fact p.Prime] (c : ℤ_[p])
    (h : ‖1 - c‖ < ‖(2 : ℤ_[p])‖ ^ 2) :
    ∃ z : ℤ_[p], z^2 = c ∧ ‖z-1‖ < ‖(2:ℤ_[p])‖ ∧
      ∀ y : ℤ_[p], y^2 = c → ‖y-1‖ < ‖(2:ℤ_[p])‖ → y=z := by
  let F : Polynomial ℤ_[p] := X^2-C c
  have E (a : ℤ_[p]) : F.aeval a = a^2-c := by simp [F]
  have D : F.derivative.aeval (1:ℤ_[p]) = 2 := by simp [F]; ring
  have hF : ‖F.aeval (1:ℤ_[p])‖ < ‖F.derivative.aeval (1:ℤ_[p])‖^2 := by
    rwa [E,D,one_pow]
  obtain ⟨z,hz,hd,_,hu⟩ := hensels_lemma hF
  rw [E,sub_eq_zero] at hz; rw [D] at hd
  exact ⟨z,hz,hd,fun y hy hdist ↦ hu y (by rw [E,hy,sub_self]) (D ▸ hdist)⟩

/-- **The two 5-adic square roots of six.** There is a square root $r$ of six congruent to
one modulo five. Its negative is congruent to minus one, and these are distinct and are all
the square roots in $\mathbb Z_5$; $r$ is unique in its residue class.

Source: A. Sutherland, [MIT 18.785, Lecture 9](https://math.mit.edu/classes/18.785/2021fa/LectureNotes9.pdf),
Fall 2021, Example 9.18, p. 6. -/
public theorem five_adic_roots_six :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ r : ℤ_[5], r^2 = 6 ∧ (5:ℤ_[5]) ∣ r-1 ∧ (5:ℤ_[5]) ∣ (-r)-(-1) ∧ r ≠ -r ∧
      (∀ y : ℤ_[5], y^2 = 6 ↔ y=r ∨ y = -r) ∧
      (∀ y : ℤ_[5], y^2 = 6 → (5:ℤ_[5]) ∣ y-1 → y=r) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcop : IsCoprime (2:ℤ) (5:ℤ) := ⟨-2,1,by decide⟩
  have h₂ : ‖(2:ℤ_[5])‖ = 1 := by
    simpa only [Int.cast_ofNat] using (PadicInt.norm_intCast_eq_one_iff (p := 5)).mpr hcop
  have h₅ : ‖(5:ℤ_[5])‖ = (5:ℝ)⁻¹ := by exact_mod_cast @PadicInt.norm_p 5 _
  have h : ‖(1:ℤ_[5])-6‖ < ‖(2:ℤ_[5])‖^2 := by
    rw [show (1:ℤ_[5])-6 = -(5:ℤ_[5]) by ring,norm_neg,h₅,h₂]; norm_num
  obtain ⟨r,hr,hd,hu⟩ := square_lift _ h
  rw [h₂] at hd hu
  have hp := (PadicInt.norm_lt_one_iff_dvd _).mp hd
  refine ⟨r,hr,hp,?_,?_,?_,fun y hy hdiv ↦ hu y hy ((PadicInt.norm_lt_one_iff_dvd _).mpr hdiv)⟩
  · simpa only [Nat.cast_ofNat,neg_sub_neg,neg_sub] using dvd_neg.mpr hp
  · intro hh
    have h0 : r = 0 := by
      have hz : (2:ℤ_[5])*r = 0 := by linear_combination hh
      exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [h0] at hr; norm_num at hr
  · intro y; rw [← hr,sq_eq_sq_iff_eq_or_eq_neg]

/-- **A 2-adic square root of seventeen from a singular residue root.** There is a unique
$r\in\mathbb Z_2$ satisfying $r^2=17$ and $|r-1|_2<1/2$. Its negative is the only other
square root. At the starting point one the derivative of $X^2-17$ is two, not a unit.

Source: A. Sutherland, [MIT 18.785, Lecture 9](https://math.mit.edu/classes/18.785/2021fa/LectureNotes9.pdf),
Fall 2021, Example 9.18, p. 6. Uniqueness in the stated ball is derived here from Lemma 9.16. -/
public theorem two_adic_roots_seventeen :
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    ∃ r : ℤ_[2], r^2 = 17 ∧ ‖r-1‖ < 1/2 ∧ r ≠ -r ∧
      (∀ y : ℤ_[2], y^2 = 17 ↔ y=r ∨ y = -r) ∧
      (∀ y : ℤ_[2], y^2 = 17 → ‖y-1‖ < 1/2 → y=r) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h₂ : ‖(2:ℤ_[2])‖ = 1/2 := by simpa only [one_div,Nat.cast_ofNat] using @PadicInt.norm_p 2 _
  have h : ‖(1:ℤ_[2])-17‖ < ‖(2:ℤ_[2])‖^2 := by
    rw [show (1:ℤ_[2])-17 = -(2^4) by ring,norm_neg,norm_pow,h₂]; norm_num
  obtain ⟨r,hr,hd,hu⟩ := square_lift _ h
  rw [h₂] at hd hu
  refine ⟨r,hr,hd,?_,?_,hu⟩
  · intro hh; have hz : (2:ℤ_[2])*r = 0 := by linear_combination hh
    obtain h0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [h0] at hr; norm_num at hr
  · intro y; rw [← hr,sq_eq_sq_iff_eq_or_eq_neg]

end MetaMathlibExt
