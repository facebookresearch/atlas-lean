/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.RationalFiberDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Polynomial

-- The exercise allows an unreduced presentation. Exclude poles when counting quotient zeros;
-- denominator zeros (including possible removable singularities) themselves form a finite set.
example (p q : ℂ[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    {z : ℂ | q.eval z ≠ 0 ∧ p.eval z / q.eval z = 0}.Finite ∧
      {z : ℂ | q.eval z = 0}.Finite ∧ p.roots.toFinset.card ≤ p.natDegree := by
  refine ⟨p.finite_setOfPred_isRoot hp |>.subset ?_, q.finite_setOfPred_isRoot hq,
    (Multiset.toFinset_card_le _).trans (card_roots' p)⟩
  intro z hz
  exact (div_eq_zero_iff.mp hz.2).resolve_right hz.1

-- f=(z²+1)/z² has degree two. For w=1 the level polynomial is constant; the finite fiber is
-- empty, but its order at infinity is two. The totalized value at the pole z=0 is irrelevant.
example : let p : ℂ[X] := X ^ 2 + 1
    let q : ℂ[X] := X ^ 2
    (p - C 1 * q).roots = 0 ∧
      (meromorphicOrderAt (fun u : ℂ => p.eval u⁻¹ / q.eval u⁻¹ - 1) 0).untop₀.toNat = 2 := by
  intro p q
  have hc : IsCoprime p q := ⟨1, -1, by dsimp [p, q]; ring⟩
  have hq : q ≠ 0 := pow_ne_zero _ X_ne_zero
  have he : p - C 1 * q = 1 := by dsimp [p, q]; simp
  have hw : p ≠ C 1 * q := sub_ne_zero.mp (he ▸ one_ne_zero : p - C 1 * q ≠ 0)
  have h := (rational_fiber_card_add_order_infty hc hq hw).2
  have hpdeg : p.natDegree = 2 := by
    change (X ^ 2 + (1 : ℂ[X])).natDegree = 2
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp
  refine ⟨by rw [he]; simp, ?_⟩
  rw [he] at h
  simpa [hpdeg, q] using h

-- Every other level for the same presentation has full finite degree: cancellation in the
-- top coefficient occurs precisely at 1, not at a denominator zero chosen by total division.
example {w : ℂ} (hw : w ≠ 1) :
    ((X ^ 2 + 1 : ℂ[X]) - C w * X ^ 2).roots.card = 2 := by
  let p := (X ^ 2 + 1 : ℂ[X])
  let q := (X ^ 2 : ℂ[X])
  have hdiff : p ≠ C w * q := by
    intro h; have h₀ := congrArg (fun s : ℂ[X] => s.eval 0) h
    simp [p, q] at h₀
  have hp : p.natDegree = 2 := by
    change (X ^ 2 + (1 : ℂ[X])).natDegree = 2
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]; simp
  have hq : q.natDegree = 2 := by simp [q]
  have hc := level_roots_card_lt_max_degree_iff (q := q) (pow_ne_zero _ X_ne_zero) hdiff
  have hnot : ¬ (p - C w * q).roots.card < 2 := by
    intro hlt
    have he := (hc.mp (by simpa only [hp, hq, max_self] using hlt)).2
    apply hw
    simpa [hp, hq, p, q, coeff_one, coeff_X_pow] using he
  have hle := (card_roots' (p - C w * q)).trans (natDegree_sub_le_of_le hp.le
    ((natDegree_C_mul_le w q).trans hq.le))
  exact le_antisymm (by simpa using hle) (le_of_not_gt hnot)

-- Lean's totalized 1/0 is zero, but 0 is a pole of 1/z and must not count in the zero fiber.
example : (1 : ℂ) / 0 = 0 ∧ (0 : ℂ) ∉ ((1 : ℂ[X]) - C 0 * X).roots := by
  have h := (rational_fiber_card_add_order_infty (p := (1 : ℂ[X])) (q := X) (w := 0)
    ⟨1, 0, by simp⟩ X_ne_zero (by simp)).1 0
  exact ⟨by simp, fun hroot => (h.mp hroot).1 (by simp)⟩
