/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.FaceFunctional
import Mathlib.Tactic.FinCases

/-!
# Three guard groups separate alternating intervals

In homogeneous order type the plane through representatives of three unused groups has an
alternating sign on the four gaps. The sign holds for every point of each remaining group.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

local notation "Space" => EuclideanSpace ℝ (Fin 3)

/-- **Three guards separate alternating intervals of groups.** Suppose every increasing
transversal of four distinct groups in $\mathbb R^3$ has nonzero augmented determinant of one
fixed sign. Choose representatives of the groups at $a<b<c$. There is an affine functional
positive on the groups before $a$ and between $b,c$, and negative on those between $a,b$ and
after $c$. No condition is asserted on the three guard groups themselves. -/
public theorem alternating_guard_separator {k : ℕ} (C : Fin k → Set (EuclideanSpace ℝ (Fin 3)))
    (positive : Bool) (h : ∀ t : Fin 4 → Fin k, StrictMono t → ∀ q : Fin 4 → Space,
      (∀ i, q i ∈ C (t i)) → if positive then 0 < augmentedDet q else augmentedDet q < 0)
    {a b c : Fin k} (hab : a < b) (hbc : b < c) {A B D : Space} (ha : A ∈ C a)
    (hb : B ∈ C b) (hc : D ∈ C c) :
    ∃ f : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ, ∀ j, j ≠ a → j ≠ b → j ≠ c → ∀ z ∈ C j,
      if j < a ∨ b < j ∧ j < c then 0 < f z else f z < 0 := by
  let sign (x : ℝ) := if positive then x else -x
  let f := if positive then faceFunctional A B D else -faceFunctional A B D
  have eval (z : Space) : f z = sign (augmentedDet ![z, A, B, D]) := by
    cases positive <;> simp [f, sign, faceFunctional_apply]
  have neg (x : ℝ) : sign (-x) = -sign x := by cases positive <;> simp [sign]
  have sorted {w x y z : Fin k} (hwx : w < x) (hxy : x < y) (hyz : y < z)
      {W X Y Z : Space} (hw : W ∈ C w) (hx : X ∈ C x) (hy : Y ∈ C y) (hz : Z ∈ C z) :
      0 < sign (augmentedDet ![W, X, Y, Z]) := by
    have ht : StrictMono ![w, x, y, z] := Fin.strictMono_iff_lt_succ.mpr (by
      intro i; fin_cases i <;> assumption)
    have hs := h _ ht ![W, X, Y, Z] (by intro i; fin_cases i <;> assumption)
    cases hpos : positive <;> simpa [hpos, sign] using hs
  refine ⟨f, ?_⟩
  intro j hja hjb hjc z hz
  rw [eval]
  rcases lt_or_gt_of_ne hja with hj | aj
  · simpa only [hj, true_or, ite_true] using sorted hj hab hbc hz ha hb hc
  rcases lt_or_gt_of_ne hjb with jb | bj
  · rw [ite_eq_right (by simp [aj.not_gt, jb.not_gt]),
      (augmentedDet_move_to_front A z B D).1, neg]
    exact neg_neg_of_pos (sorted aj jb hbc ha hz hb hc)
  rcases lt_or_gt_of_ne hjc with jc | cj
  · rw [ite_eq_left (Or.inr ⟨bj, jc⟩), (augmentedDet_move_to_front A B z D).2.1]
    exact sorted hab bj jc ha hb hz hc
  · rw [ite_eq_right (by simp [aj.not_gt, cj.not_gt]),
      (augmentedDet_move_to_front A B D z).2.2, neg]
    exact neg_neg_of_pos (sorted hab hbc cj ha hb hc hz)

end MathlibExt.Combinatorics.ConvexPosition3D
