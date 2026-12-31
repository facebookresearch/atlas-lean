/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Diagonal slices of a separately affine function

Vary a finite set of coordinates together, keeping the others fixed. The resulting
function is a polynomial of degree at most the number of varying coordinates.
Its formal derivative sums their individual slopes. The proof interpolates one
coordinate at a time between its values at zero and one.
-/

open Function Polynomial

namespace MathlibExt.Combinatorics.GraceWalshSzego

variable {ι : Type*} [DecidableEq ι]

/-- Set the coordinates in `s` to `x` and keep the other coordinates of `w`. -/
@[expose] public noncomputable def fill (s : Finset ι) (w : ι → ℂ) (x : ℂ) (j : ι) : ℂ :=
  if j ∈ s then x else w j

private lemma fill_insert (s : Finset ι) (w : ι → ℂ) (i : ι) (x : ℂ) :
    fill (insert i s) w x = update (fill s w x) i x := by
  funext j
  by_cases h : j = i <;> simp [fill, h]

private lemma fill_update {s : Finset ι} {i : ι} (hi : i ∉ s) (w : ι → ℂ) (a x : ℂ) :
    fill s (update w i a) x = update (fill s w x) i a := by
  funext j
  by_cases h : j = i <;> simp [fill, h, hi]

/-- If `f` is affine in each coordinate, its diagonal slice on `s` is a polynomial of
degree at most `s.card`. Its derivative at `x` is the sum of the slopes in `s`, each
computed by varying just that coordinate from zero to one at `fill s w x`.
Derived here by induction on `s`. -/
public lemma exists_slice (f : (ι → ℂ) → ℂ)
    (haff : ∀ (i : ι) (z : ι → ℂ) (t : ℂ), f (update z i t) =
      f (update z i 0) + t * (f (update z i 1) - f (update z i 0)))
    (s : Finset ι) (w : ι → ℂ) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ s.card ∧ (∀ x, p.eval x = f (fill s w x)) ∧
      ∀ x, p.derivative.eval x = ∑ i ∈ s,
        (f (update (fill s w x) i 1) - f (update (fill s w x) i 0)) := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    have h (x : ℂ) : fill ∅ w x = w := by funext j; simp [fill]
    exact ⟨C (f w), by simp [h]⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, ep, dp⟩ := ih (update w i 0)
    obtain ⟨q, hq, eq, dq⟩ := ih (update w i 1)
    refine ⟨p + X * (q - p), ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      refine natDegree_add_le_of_degree_le (hp.trans (Nat.le_succ _)) ?_
      apply natDegree_mul_le.trans
      rw [natDegree_X, add_comm 1]
      exact Nat.add_le_add_right ((natDegree_sub_le _ _).trans (max_le hq hp)) 1
    · intro x
      rw [eval_add, eval_mul, eval_X, eval_sub, ep, eq, fill_insert, fill_update hi,
        fill_update hi, haff i _ x]
    · intro x
      rw [derivative_add, derivative_mul, derivative_X, derivative_sub, one_mul, eval_add,
        eval_add, eval_mul, eval_X, eval_sub, eval_sub, ep, eq, dp, dq, Finset.sum_insert hi,
        fill_insert]
      -- The new coordinate contributes q(x) - p(x). Interpolate the other slopes termwise.
      simp only [fill_update hi, update_idem]
      rw [add_left_comm, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [update_comm hij]
      rw [haff i _ x, haff i _ x]
      ring

end MathlibExt.Combinatorics.GraceWalshSzego
