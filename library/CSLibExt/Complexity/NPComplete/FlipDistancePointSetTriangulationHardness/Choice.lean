/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite grid for simultaneous sign tests

Choose one bounded triple for all the nonzero determinants at once. The same argument
with one variable applies to generic perturbations of a finite height function.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open MvPolynomial Finset

/-- For a finite family of real polynomials in finitely many variables of total degree
at most `d`, a common integer grid of side `N > Fintype.card α * d` suffices to
avoid all non-identically-zero members. Apply `MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`
to the product of those members. -/
theorem avoid {α : Type} [Fintype α] {r d N : ℕ} (p : α → MvPolynomial (Fin r) ℝ)
    (hd : ∀ a, (p a).totalDegree ≤ d) (hN : Fintype.card α * d < N) :
    ∃ t : Fin r → Fin N, ∀ a, eval (fun i => ((t i).val : ℝ)) (p a) = 0 →
      ∀ v : Fin r → ℝ, eval v (p a) = 0 := by
  classical
  let S := univ.filter fun a => p a ≠ 0
  let g := ∏ a ∈ S, p a
  let X : Finset ℝ := (range N).image Nat.cast
  have hs : X.card = N := by
    rw [show X = (range N).image (Nat.cast : ℕ → ℝ) from rfl,
      card_image_of_injective _ Nat.cast_injective, card_range]
  have hn : g ≠ 0 := prod_ne_zero_iff.mpr fun a ha => (mem_filter.mp ha).2
  have hb : g.totalDegree < N := by
    apply lt_of_le_of_lt (totalDegree_finsetProd S p) _
    have hle := sum_le_card_nsmul S (fun a => (p a).totalDegree) d (fun a _ => hd a)
    rw [smul_eq_mul] at hle
    exact (hle.trans (Nat.mul_le_mul_right d (card_le_univ S))).trans_lt hN
  by_contra! bad
  apply hn
  refine eq_zero_of_eval_zero_at_prod_finset g (fun _ => X)
    (fun i => (degreeOf_le_totalDegree g i).trans_lt (hs.symm ▸ hb)) ?_
  intro x hx
  have chooseIndex (i) : ∃ j : Fin N, (j.val : ℝ) = x i := by
    obtain ⟨u,hu,he⟩ := mem_image.mp (hx i)
    exact ⟨⟨u,mem_range.mp hu⟩, he⟩
  choose t ht using chooseIndex
  obtain ⟨a,ha,v,hv⟩ := bad t
  have hp : p a ≠ 0 := fun he => hv (by rw [he, map_zero])
  rw [show x = fun i => ((t i).val : ℝ) from (funext ht).symm]
  rw [show g = ∏ a ∈ S, p a from rfl, map_prod]
  exact prod_eq_zero (mem_filter.mpr ⟨mem_univ a, hp⟩) ha

/-- Quadratic evaluation with coefficients given in increasing order. -/
noncomputable def quad (v : Fin 3 → ℝ) (x : ℝ) := v 0 + v 1 * x + v 2 * x^2

/-- Given an input `x` different from `y` and `z`, change the value at `x` to `b` while
leaving the other two evaluations fixed. The two fixed arguments need not be distinct. -/
theorem set_quad (v : Fin 3 → ℝ) {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (b : ℝ) :
    ∃ w, quad w x = b ∧ quad w y = quad v y ∧ quad w z = quad v z := by
  let k := (b - quad v x) / ((x-y)*(x-z))
  let w : Fin 3 → ℝ := fun i => v i + if i = 0 then k*y*z else if i = 1 then -k*(y+z) else k
  have eq (u : ℝ) : quad w u = quad v u + k*(u-y)*(u-z) := by
    simp [quad, w]
    ring
  refine ⟨w, ?_, by rw [eq]; ring, by rw [eq]; ring⟩
  rw [eq, mul_assoc k, div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))]
  ring

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
