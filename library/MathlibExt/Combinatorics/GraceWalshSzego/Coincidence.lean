/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.GraceWalshSzego.Slices
public import Mathlib.Analysis.Complex.Basic
import MathlibExt.Combinatorics.GraceWalshSzego.Polar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# Enlarging a block of coincident coordinates

For a symmetric separately affine function, restricting a block to the diagonal
gives a polynomial whose derivative is the block size times any one coordinate
slope. Changing one coordinate back to its original value therefore gives a polar
derivative, up to that same factor. This permits enlarging the block one index at
a time while preserving the existence of a zero in the open polydisc.
-/

open Function

namespace MathlibExt.Combinatorics.GraceWalshSzego

variable {ι : Type*} [DecidableEq ι]

/-- At equal coordinates, updating either one to the same value gives the same
function value if the function is invariant under permutations. -/
private lemma update_eq_of_swap (f : (ι → ℂ) → ℂ)
    (hsym : ∀ (e : Equiv.Perm ι) (z : ι → ℂ), f (z ∘ e) = f z)
    {z : ι → ℂ} {i j : ι} (h : z i = z j) (a : ℂ) :
    f (update z j a) = f (update z i a) := by
  by_cases hij : i = j
  · rw [hij]
  have hswap : update z i a ∘ Equiv.swap i j = update z j a := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [hij, Ne.symm hij, h]
    by_cases hkj : k = j
    · subst k
      simp
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  rw [← hswap, hsym]

/-- If a separately affine, permutation-invariant function has a zero in the open
polydisc of positive radius, then any finite block of coordinates can be made
equal to a common point in the disc while keeping a zero and fixing the other
coordinates at their initial values. The index type need not be finite. -/
public lemma block_zero (f : (ι → ℂ) → ℂ)
    (hsym : ∀ (e : Equiv.Perm ι) (z : ι → ℂ), f (z ∘ e) = f z)
    (haff : ∀ (i : ι) (z : ι → ℂ) (t : ℂ), f (update z i t) =
      f (update z i 0) + t * (f (update z i 1) - f (update z i 0)))
    {R : ℝ} (hR : 0 < R) {w : ι → ℂ} (hw : ∀ i, ‖w i‖ < R) (hzero : f w = 0)
    (s : Finset ι) : ∃ x : ℂ, ‖x‖ < R ∧ f (fill s w x) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    have h : fill ∅ w 0 = w := by funext j; simp [fill]
    exact ⟨0, by simpa using hR, by rw [h, hzero]⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx, hz⟩ := ih
    let t := insert i s
    let z := fill t w x
    have hit : i ∈ t := Finset.mem_insert_self i s
    have heq (j : ι) (hj : j ∈ t) : z j = x := by simp [z, fill, hj]
    have back : update z i (w i) = fill s w x := by
      funext j
      by_cases hji : j = i <;> simp [z, t, fill, hi, hji]
    let slope := f (update z i 1) - f (update z i 0)
    have rel : f z + (w i - x) * slope = 0 := by
      have hfix : update z i x = z := by rw [← heq i hit, update_eq_self]
      have step : f z = f (update z i 0) + x * slope := by
        simpa only [hfix] using haff i z x
      calc
        _ = f (update z i 0) + w i * slope := by rw [step]; ring
        _ = f (update z i (w i)) := (haff i z (w i)).symm
        _ = 0 := by rw [back, hz]
    obtain ⟨p, hdeg, hp, hd⟩ := exists_slice f haff t w
    have deriv : p.derivative.eval x = (t.card : ℂ) * slope := by
      rw [hd]
      calc
        _ = ∑ _j ∈ t, slope := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          have H := update_eq_of_swap f hsym ((heq i hit).trans (heq j hj).symm)
          exact congrArg₂ (· - ·) (H 1) (H 0)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    by_contra h
    have hfree (y : ℂ) (hy : ‖y‖ < R) : p.eval y ≠ 0 :=
      fun hpy => h ⟨y, hy, (hp y).symm.trans hpy⟩
    apply polar_ne_zero (Finset.card_pos.mpr ⟨i, hit⟩) hdeg hx (hw i) hfree
    rw [deriv, hp]
    change (t.card : ℂ) * f z + (w i - x) * ((t.card : ℂ) * slope) = 0
    rw [mul_left_comm (w i - x), ← mul_add, rel, mul_zero]

end MathlibExt.Combinatorics.GraceWalshSzego
