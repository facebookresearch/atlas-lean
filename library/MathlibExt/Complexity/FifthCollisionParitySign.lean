/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Fifth-order coincidences resolve a hidden parity orientation missed through order four.**
Take independent draws from one law on four even and four odd sites, with the same
fixed offsets in both candidate laws. Within each class the four masses have a
common center and offsets in opposite pairs. Change the even and odd centers from
$1/8$ by opposite amounts. When the two classes have equal sums of squared offsets
but different sums of fourth powers, the two signs of a nonzero change cannot be
distinguished by coincidences of two, three or four draws. The five-draw coincidence
recovers the signed change, even without knowing its magnitude in advance, when paired
with the two-draw reading. The result applies in particular when all masses are positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks for the collision probability of a cube
density. The fifth-order test for an unresolved parity orientation is proved here. -/
theorem fifth_collision_parity_sign (a b c d : ℝ) (energy : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (spread : a ^ 4 + b ^ 4 ≠ c ^ 4 + d ^ 4) :
    let block := fun (k : ℕ) (z a b : ℝ) => (z+a)^k+(z-a)^k+(z+b)^k+(z-b)^k
    let C := fun k (t : ℝ) => block k (1/8+t) a b+block k (1/8-t) c d
    (∀ t : ℝ,∀ k∈({2,3,4}:Finset ℕ),C k t=C k (-t)) ∧
      (∀ t : ℝ,C 5 t-C 5 (-t)=20*t*(a^4+b^4-c^4-d^4)) ∧
      ∀ u t : ℝ,(C 2 t=C 2 u ∧ C 5 t=C 5 u) ↔ t=u := by
  intro block C
  have odd t : C 5 t-C 5 (-t)=20*t*(a^4+b^4-c^4-d^4) := by
    dsimp only [C,block]; linear_combination (15*t/8+40*t^3)*energy
  refine ⟨?_,odd,?_⟩
  · intro t k hk; simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> dsimp only [C,block]
    · ring
    · linear_combination 12*t*energy
    · linear_combination 6*t*energy
  · intro u t; constructor
    · rintro ⟨p,q⟩; have rt : (t-u)*(t+u)=0 := by dsimp only [C,block] at p; linear_combination p/8
      rcases mul_eq_zero.mp rt with x|x
      · exact sub_eq_zero.mp x
      · have v : u= -t := by linarith only [x]
        rw [v] at q; have z := odd t; rw [q,sub_self] at z
        have nz : a^4+b^4-c^4-d^4≠0 := by intro h; apply spread; linarith only [h]
        have e : t=0 := by rcases mul_eq_zero.mp z.symm with y|y
                           · linarith only [y]
                           · exact (nz y).elim
        linarith only [e,v]
    · rintro rfl; exact ⟨rfl,rfl⟩

end MathlibExt.Probability
