/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rabin's separating shifts in an odd finite field

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 3, Theorem 3.44.
-/

namespace FiniteField
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma negatives (hF : ringChar F ≠ 2) :
    2 * (univ.filter fun x : F => quadraticChar F x = -1).card + 1 = Fintype.card F := by
  let χ := quadraticChar F
  have f (x : F) : χ x + 2 * (if χ x = -1 then 1 else 0) + (if x = 0 then 1 else 0) = 1 := by
    by_cases hx : x = 0
    · simp [hx,χ]
    · rcases quadraticChar_dichotomy hx with h | h <;> simp [χ,h,hx]
  have h := congrArg (fun g : F → ℤ => ∑ x, g x) (funext f)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_boole, sum_const,card_univ,
    nsmul_eq_mul,mul_one] at h
  have hs : ∑ x : F, χ x = 0 := quadraticChar_sum_zero hF
  have hz : univ.filter (fun x : F => x = 0) = {0} := by ext; simp
  have h0 := congrArg Finset.card hz
  rw [card_singleton] at h0
  change 2*(univ.filter fun x : F => χ x = -1).card+1 = _
  omega

/-- **Rabin’s exact count of shifts separating two field elements.**
Let $F$ be a finite field of odd characteristic and size $q$, let $a,b$ be distinct elements,
and write $\chi:F\to\mathbb Z$ for the quadratic character extended by $\chi(0)=0$.
Exactly $(q-1)/2$ shifts $d\in F$ satisfy $\chi(a+d)\chi(b+d)=-1$: neither translate is
zero, and exactly one of them is a square.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 3](https://math.mit.edu/classes/18.783/2025/LectureNotes3.pdf), Fall 2025, Theorem 3.44, p. 24. -/
public theorem card_rabin_separating_shifts (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    (univ.filter fun d : F => quadraticChar F (a+d) * quadraticChar F (b+d) = -1).card =
      (Fintype.card F - 1) / 2 := by
  let χ := quadraticChar F
  let S := univ.filter fun d : F => χ (a+d)*χ (b+d) = -1
  let T := univ.filter fun r : F => χ r = -1
  have ratio {d : F} (hn : b+d ≠ 0) : χ ((a+d)/(b+d)) = χ (a+d)*χ (b+d) := by
    have e := congrArg χ (div_mul_cancel₀ (a+d) hn)
    rw [map_mul] at e
    have hs : χ (b+d)^2 = 1 := quadraticChar_sq_one hn
    linear_combination (χ (b+d))*e - χ ((a+d)/(b+d))*hs
  have nz {d : F} (hd : d ∈ S) : b+d ≠ 0 := by
    intro h; have H := (mem_filter.mp hd).2; simp [h,χ] at H
  let g (r : F) := (a-r*b)/(r-1)
  have notone {r : F} (h : r ∈ T) : r ≠ 1 := by
    intro e; have H := (mem_filter.mp h).2; simp [e,χ] at H
  have bg {r : F} (h : r ∈ T) : b+g r ≠ 0 := by
    dsimp [g]; field_simp [sub_ne_zero.mpr (notone h)]; grind
  have rg {r : F} (h : r ∈ T) : (a+g r)/(b+g r) = r := by
    rw [div_eq_iff (bg h)]; dsimp [g]; field_simp [sub_ne_zero.mpr (notone h)]; ring
  have e : S.card = T.card := card_bij' (fun d _ => (a+d)/(b+d)) (fun r _ => g r)
    (fun d hd => mem_filter.mpr ⟨mem_univ _,(ratio (nz hd)).trans (mem_filter.mp hd).2⟩)
    (fun r hr => mem_filter.mpr ⟨mem_univ _,(ratio (bg hr)).symm.trans
      ((congrArg χ (rg hr)).trans (mem_filter.mp hr).2)⟩)
    (fun d hd => by
      have hne := nz hd
      have hn : (a+d)/(b+d)-1 ≠ 0 := by field_simp [hne]; grind
      change (a-((a+d)/(b+d))*b)/((a+d)/(b+d)-1) = d
      rw [div_eq_iff hn]; field_simp [hne]; ring)
    (fun r hr => rg hr)
  have hh := negatives hF; change 2*T.card+1 = Fintype.card F at hh
  change S.card = _; omega

end FiniteField
