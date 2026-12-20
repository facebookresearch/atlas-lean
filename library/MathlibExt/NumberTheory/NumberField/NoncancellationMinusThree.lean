/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.NormNum

/-!
# Noncancellation of ideals in $\mathbb Z[\sqrt{-3}]$

The nonmaximal order has a nonzero ideal that cannot be cancelled from a product.
The second coordinate distinguishes the two ideals, while the square of $1+\sqrt{-3}$
lies in twice the two-generator ideal.

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Exercise 2-4, p. 44,
  <https://www.jmilne.org/math/CourseNotes/ANT.pdf>.
-/

namespace MathlibExt.NumberTheory

open Ideal

/-- **Ideal noncancellation in the order of radicand $-3$.** In $R=\mathbb Z[\sqrt{-3}]$,
the ideal $I=(2,1+\sqrt{-3})$ is not $(2)$, yet $I^2=(2)I$ and $I\ne0$.

Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Exercise 2-4, p. 44,
<https://www.jmilne.org/math/CourseNotes/ANT.pdf>. -/
public theorem minus_three_ideal_noncancellation :
    let w : Zsqrtd (-3) := ⟨1,1⟩
    let I : Ideal (Zsqrtd (-3)) := span {2,w}
    let J : Ideal (Zsqrtd (-3)) := span {2}
    I ≠ ⊥ ∧ I ≠ J ∧ I ^ 2 = J * I := by
  let w : Zsqrtd (-3) := ⟨1,1⟩
  let I : Ideal (Zsqrtd (-3)) := span {2,w}
  let J : Ideal (Zsqrtd (-3)) := span {2}
  have h₂ : (2 : Zsqrtd (-3)) ∈ I := subset_span (by simp)
  have hw : w ∈ I := subset_span (by simp)
  have hj : (2 : Zsqrtd (-3)) ∈ J := subset_span (by simp)
  change I ≠ ⊥ ∧ I ≠ J ∧ I ^ 2 = J * I
  constructor
  · intro H; rw [H, mem_bot] at h₂; exact (by decide : (2 : Zsqrtd (-3)) ≠ 0) h₂
  constructor
  · intro H; rw [H] at hw; obtain ⟨v,hv⟩ := mem_span_singleton.mp hw
    have hh := congrArg Zsqrtd.im hv
    change 1 = (2 * v).im at hh
    simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, zero_mul, add_zero] at hh
    omega
  · apply le_antisymm
    · change (span {2,w} : Ideal (Zsqrtd (-3))) ^ 2 ≤ J * I
      rw [sq, span_pair_mul_span_pair, span_le]
      have H : w*w = 2*(w-2) := by decide +kernel
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mul_mem_mul hj h₂
      · exact mul_mem_mul hj hw
      · rw [mul_comm w (2 : Zsqrtd (-3))]; exact mul_mem_mul hj hw
      · rw [H]; exact mul_mem_mul hj (I.sub_mem hw h₂)
    · rw [sq]; apply Ideal.mul_mono_left; apply span_le.mpr
      intro x hx; obtain rfl := Set.mem_singleton_iff.mp hx; exact h₂

end MathlibExt.NumberTheory
