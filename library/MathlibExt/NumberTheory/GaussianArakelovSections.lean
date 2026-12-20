/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# A Gaussian Arakelov section set

A divisible Gaussian integer has the form $(2+i)w$. The normalized archimedean bound is
on its squared complex absolute value, so cancellation of the norm factor five leaves
exactly the three-by-three square of integral coordinate pairs for $w$.

## References

* A. Sutherland, MIT 18.785, Fall 2021, Lecture 15, Example 15.6, p. 3,
  <https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec15.pdf>.
-/

namespace GaussianInt

private abbrev g : GaussianInt := ⟨2,1⟩
private lemma bound (w : GaussianInt) : (g*w).norm ≤ 10 ↔
    (-1 ≤ w.re ∧ w.re ≤ 1) ∧ (-1 ≤ w.im ∧ w.im ≤ 1) := by
  rw [Zsqrtd.norm_mul, show g.norm = 5 from rfl,Zsqrtd.norm_def]
  constructor
  · intro h
    have small (x y : ℤ) (H : x*x+y*y ≤ 2) : -1 ≤ x ∧ x ≤ 1 := by
      constructor <;> by_contra! hh
      · have hx : x ≤ -2 := by omega
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x+2 ≤ 0 by omega)
          (show x-2 ≤ 0 by omega),sq_nonneg y]
      · have hx : 2 ≤ x := by omega
        nlinarith [mul_nonneg (show 0 ≤ x+2 by omega) (show 0 ≤ x-2 by omega),sq_nonneg y]
    exact ⟨small w.re w.im (by linarith),small w.im w.re (by linarith)⟩
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩
    obtain ⟨a,b⟩ := w; dsimp at *; interval_cases a <;> interval_cases b <;> decide

/-- **The nine Gaussian sections in a closed Arakelov disk.**
The multiples of $2+i$ in the Gaussian integers of norm at most ten are exactly
$(2+i)(a+bi)$ with $a,b$ integers between $-1$ and $1$ inclusive. In particular the set
has nine elements, counting associates separately and including zero.

Source: A. Sutherland, MIT 18.785, Fall 2021, Lecture 15, Example 15.6, p. 3,
<https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec15.pdf>.
The explicit bijection and count are derived here. -/
public theorem arakelov_two_add_i_sections :
    let S := {z : GaussianInt | (⟨2,1⟩ : GaussianInt) ∣ z ∧ z.norm ≤ 10}
    (∀ z, z ∈ S ↔ ∃ a b : ℤ, (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧
      z = (⟨2,1⟩ : GaussianInt)*⟨a,b⟩) ∧ S.ncard = 9 := by
  intro S
  constructor
  · intro z; constructor
    · rintro ⟨⟨w,rfl⟩,h⟩; exact ⟨w.re,w.im,((bound w).mp h).1,((bound w).mp h).2,rfl⟩
    · rintro ⟨a,b,ha,hb,rfl⟩; exact ⟨⟨⟨a,b⟩,rfl⟩,(bound _).mpr ⟨ha,hb⟩⟩
  · let T := Set.Icc (-1:ℤ) 1
    let f : T × T → GaussianInt := fun w ↦ g*⟨w.1,w.2⟩
    have he : Set.range f = S := by
      ext z; constructor
      · rintro ⟨w,rfl⟩; exact ⟨⟨_,rfl⟩,(bound _).mpr ⟨w.1.property,w.2.property⟩⟩
      · rintro ⟨⟨w,rfl⟩,h⟩; obtain ⟨ha,hb⟩ := (bound w).mp h
        exact ⟨(⟨w.re,ha⟩,⟨w.im,hb⟩),rfl⟩
    have hf : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      have H := mul_left_cancel₀ (show g ≠ 0 by decide) h
      exact Prod.ext (Subtype.ext (congrArg Zsqrtd.re H)) (Subtype.ext (congrArg Zsqrtd.im H))
    rw [← he,Set.ncard_range_of_injective hf,Nat.card_prod]
    have hT : Nat.card T = 3 := by
      change Nat.card (Set.Icc (-1:ℤ) 1) = 3; rw [Nat.card_eq_fintype_card]; decide +kernel
    rw [hT]

end GaussianInt
