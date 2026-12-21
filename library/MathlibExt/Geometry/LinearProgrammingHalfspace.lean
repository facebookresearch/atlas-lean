/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith

/-!
# Maximizers after insertion of a violated halfspace

If the unique maximizer of a linear objective on a convex subset of `ℝ^d` violates a closed
halfspace, every maximizer on the intersection, if supplied, makes the new inequality tight.
The segment from a maximizer with slack toward the old maximizer improves the objective
before leaving the halfspace.

## References

* David M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland,
  Spring 2020, Lecture 7, unnumbered lemma on p. 47 (Figure 43(c)).
  <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>
-/

public section

namespace MathlibExt.Geometry.LinearProgramming

open Set

/-- **Boundary step for a violated halfspace.** Let $S \subseteq \mathbb{R}^d$ be convex, let
`old` be the unique maximizer of $c \cdot x$ on $S$, and suppose $b < a \cdot \mathrm{old}$.
If `new` is a feasible maximizer of the same objective over $S \cap \{x \mid a \cdot x \le b\}$,
then $a \cdot \mathrm{new} = b$. The new maximizer is supplied, not assumed unique.

Source: David M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 7, p. 47, the segment argument in the unnumbered incremental LP lemma. -/
theorem dot_product_eq_of_isMaxOn_inter_halfspace {d : ℕ} {s : Set (Fin d → ℝ)}
    (hs : Convex ℝ s) (c a : Fin d → ℝ) {b : ℝ} {old new : Fin d → ℝ}
    (hold : old ∈ s) (holdMax : IsMaxOn (dotProduct c) s old)
    (hunique : ∀ x ∈ s, IsMaxOn (dotProduct c) s x → x = old) (hviol : b < a ⬝ᵥ old)
    (hnew : new ∈ s ∩ {x | a ⬝ᵥ x ≤ b})
    (hnewMax : IsMaxOn (dotProduct c) (s ∩ {x | a ⬝ᵥ x ≤ b}) new) : a ⬝ᵥ new = b := by
  have hnew_le : a ⬝ᵥ new ≤ b := hnew.2
  refine le_antisymm hnew_le ?_
  by_contra hnle
  have hslack : a ⬝ᵥ new < b := lt_of_not_ge hnle
  have hbetter : c ⬝ᵥ new < c ⬝ᵥ old := by
    refine lt_of_le_of_ne (isMaxOn_iff.mp holdMax _ hnew.1) fun heq => ?_
    have hmax : IsMaxOn (dotProduct c) s new := isMaxOn_iff.2 fun x hx => by
      rw [heq]
      exact isMaxOn_iff.mp holdMax x hx
    exact hviol.not_ge (hunique new hnew.1 hmax ▸ hnew_le)
  have hden : 0 < a ⬝ᵥ old - a ⬝ᵥ new := sub_pos.mpr (hslack.trans hviol)
  let t := (b - a ⬝ᵥ new) / (a ⬝ᵥ old - a ⬝ᵥ new)
  have ht : 0 < t := div_pos (sub_pos.mpr hslack) hden
  have ht1 : t ≤ 1 := (div_le_one₀ hden).2 (sub_le_sub_right hviol.le _)
  let w := t • old + (1 - t) • new
  have hw : w ∈ s := hs hold hnew.1 ht.le (sub_nonneg.mpr ht1) (by simp)
  have hline (v : Fin d → ℝ) : v ⬝ᵥ w = t * (v ⬝ᵥ old) + (1 - t) * (v ⬝ᵥ new) := by
    simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hface : a ⬝ᵥ w = b := by
    have ht_mul : t * (a ⬝ᵥ old - a ⬝ᵥ new) = b - a ⬝ᵥ new := div_mul_cancel₀ _ hden.ne'
    rw [hline]
    linarith only [ht_mul]
  have hgain : c ⬝ᵥ new < c ⬝ᵥ w := by
    rw [hline]
    linarith only [mul_pos ht (sub_pos.mpr hbetter)]
  exact (isMaxOn_iff.mp hnewMax w ⟨hw, hface.le⟩).not_gt hgain

end MathlibExt.Geometry.LinearProgramming
