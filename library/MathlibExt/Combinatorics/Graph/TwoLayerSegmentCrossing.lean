/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proper crossings between two parallel vertex layers

At height $t$ a straight edge from position $a$ on the first layer to position $b$ on the
second has horizontal coordinate $(1-t)a+tb$. An edge pair in strict order on the first
layer intersects in the open strip precisely when its order on the second layer reverses.
-/

public section

namespace TwoLayerDrawing

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Horizontal position of a straight edge.** Both endpoints lie on fixed parallel
lines, at heights zero and one. The open strip has heights strictly between them.

Source: the two-level straight-line drawing model in S. Caroppo, G. Da Lozzo and G. Di Battista,
*Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [§1, p.
2](https://arxiv.org/pdf/2409.01942v1#page=2). -/
@[expose] def position (a b t : K) := (1-t)*a + t*b

/-- **Strict reversal is exactly a proper crossing.** Suppose the starts are in strict
increasing order. There is a unique common point in the open strip if and only if the
ends are in strict decreasing order. A tie at the far layer does not count.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [§1, p. 2](https://arxiv.org/pdf/2409.01942v1#page=2),
for the inversion test. The common-height formula and uniqueness are verified here. -/
theorem crossing_iff {a b c d : K} (before : a < c) :
    (∃! t : K, 0 < t ∧ t < 1 ∧ position a b t = position c d t) ↔ d < b := by
  constructor
  · rintro ⟨t,⟨pos,lt,eq⟩,_⟩; by_contra! rev
    have h := mul_pos (sub_pos.mpr lt) (sub_pos.mpr before)
    have k := mul_nonneg pos.le (sub_nonneg.mpr rev); unfold position at eq; nlinarith
  · intro rev
    let den := (c-a)+(b-d)
    have positive : 0 < den := add_pos (sub_pos.mpr before) (sub_pos.mpr rev)
    let t := (c-a)/den; have eq : t*den = c-a := div_mul_cancel₀ _ positive.ne'
    refine ⟨t,⟨div_pos (sub_pos.mpr before) positive,?_,?_⟩,?_⟩
    · apply (div_lt_one positive).mpr; dsimp [den]; linarith
    · unfold position; dsimp [den] at eq; linarith only [show (1-t)*a + t*b - ((1-t)*c+t*d) =
          t*((c-a)+(b-d))-(c-a) by ring,eq]
    · rintro y ⟨_,_,hit⟩; apply (mul_right_cancel₀ positive.ne'); rw [eq]
      unfold position at hit; dsimp [den]; linarith only [show y*((c-a)+(b-d))-(c-a) =
          (1-y)*a+y*b-((1-y)*c+y*d) by ring,hit]

end TwoLayerDrawing
