/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.FourSteps
public import MathlibExt.NumberTheory.BoundedTernary.RootBand
import MathlibExt.NumberTheory.BoundedTernary.ChildWidths
import Mathlib.Tactic.Linarith

/-!
# Eleven successive partial quotients equal to one

Let `t > 0` satisfy `t² = n`, let `R ≥ 1`, and let the modulus of a root datum `p`
lie in `[t/R, tR]`. Suppose `M.width * R ≤ 1` and `p.root t` belongs to the descendant
of `M` after eleven ones. After the first one both column errors at `p.root (-t)` are
nonnegative. The next ten ones give three overlapping blocks of eight whose middle
columns yield an odd split of `n`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary.Cylinder

variable {n : ℕ} (p : RootDatum n) {t R : ℝ}

private lemma above_center (M : Cylinder)
    (h : M.Contains (p.root t)) (hw : M.width * R ≤ 1)
    (hr : 1 ≤ R) (hp : p.InBand t R) : 0 ≤ (M.A : ℝ) - M.C * p.root (-t) := by
  have hc := M.c_pos
  have h₁ : 2 ≤ (p.root t - p.root (-t)) * R := by
    rw [p.root_gap, div_mul_eq_mul_div, le_div_iff₀ p.a_pos]
    linarith [hp.2]
  have h₂ := mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (M.dist_center h)) (by linarith : 0 ≤ R)
  have h₃ : p.root (-t) ≤ M.center := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < R)
    linarith
  exact sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hc).mp h₃)

variable (M : Cylinder)

/-- For a modulus in the band at a positive square root `t` of `n` and `R ≥ 1`,
membership of the root in the descendant after eleven ones yields an odd split
of `n`, provided the starting width times `R` is at most one. -/
public theorem oddSplit_of_eleven (ht : t ^ 2 = n) (ht' : 0 < t) (hr : 1 ≤ R)
    (hp : p.InBand t R) (hw : M.width * R ≤ 1) (hx : (M.ones 11).Contains (p.root t)) :
    OddSplit n := by
  have h₁ : (M.child 0).Contains (p.root t) :=
    (M.child 0).contains_of_ones (m := 10) hx
  have hw₁ : (M.child 0).width * R ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((M.half_width 0).trans (half_le_self M.width_pos.le))
      (by linarith : 0 ≤ R)).trans hw
  have hy : (M.child 0).Above (p.root (-t)) := ⟨above_center p _ h₁ hw₁ hr hp,
    above_center p M (M.contains_of_child h₁) hw hr hp⟩
  exact p.oddSplit_of_small (M.ones 5)
    ((M.ones 1).small_middle p ht ht' hy ((M.ones 9).contains_of_ones (m := 2) hx))
    ((M.ones 2).small_middle p ht ht' hy.next ((M.ones 10).contains_of_ones (m := 1) hx))
    ((M.ones 3).small_middle p ht ht' hy.next.next hx)

end MathlibExt.NumberTheory.BoundedTernary.Cylinder
