/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.TaxicabFaces
import Mathlib.Tactic.FinCases

open Set Metric TaxicabFaces

-- Jiří Lebl, Basic Analysis II, v6.3, §8.2, Exercise 8.2.4(a,b), p. 31, https://www.jirka.org/ra/.
-- Use the existing sum norm: this triangle inequality is not the sup-norm one on ordinary Pi.
example {n : ℕ} (x y : PiLp 1 (fun _ : Fin n => ℝ)) :
    (∑ i, |x i + y i|) ≤ (∑ i, |x i|) + ∑ i, |y i| := by
  simpa only [PiLp.norm_eq_of_L1, PiLp.add_apply, Real.norm_eq_abs] using norm_add_le x y

-- A signed vertex belongs to the hull but not the open ball. An open-ball point is an
-- interior point of that hull; the finite hull in the exercise's hint includes the boundary.
example {n : ℕ} [NeZero n] (i : Fin n) :
    let V := {x : PiLp 1 (fun _ : Fin n => ℝ) | ∃ j, x = PiLp.single 1 j 1 ∨
      x = PiLp.single 1 j (-1)}
    PiLp.single 1 i (-1) ∈ convexHull ℝ V ∧ PiLp.single 1 i (-1) ∉ interior (convexHull ℝ V) := by
  intro V
  rw [← (balls (ι := Fin n)).2, ← (balls (ι := Fin n)).1]; simp [PiLp.norm_single]

private abbrev X := PiLp 1 (fun _ : Fin 3 => ℝ)
private noncomputable abbrev v (i : Fin 3) (s : ℝ) : X := PiLp.single 1 i s
private noncomputable abbrev pr (i : Fin 3) : X →L[ℝ] ℝ := PiLp.proj 1 _ i
private noncomputable def L : X →L[ℝ] ℝ := (2 : ℝ) • pr 0 - (2 : ℝ) • pr 1 + pr 2

-- Two coefficients tie in magnitude and have opposite signs. On the octahedron the maximizer
-- set is the edge from the positive first vertex to the negative second vertex, not a facet.
example : L.toExposed (closedBall (0 : X) 1) = segment ℝ (v 0 1) (v 1 (-1)) := by
  rw [support_face, ← convexHull_pair]; congr 1; ext x
  have hL (i : Fin 3) : L (v i 1) = (![2, -2, 1] : Fin 3 → ℝ) i := by
    fin_cases i <;> norm_num [L, pr, v, PiLp.proj_apply, PiLp.single_apply]
  constructor
  · rintro ⟨i, s, rfl | rfl, rfl, h⟩ <;> have hb := h 0 <;> change |L (v 0 1)| ≤ _ at hb
    all_goals rw [hL, hL] at hb; fin_cases i <;> norm_num at hb; norm_num
  · rintro (rfl | hx)
    · refine ⟨0, 1, Or.inl rfl, rfl, ?_⟩; intro j
      change |L (v j 1)| ≤ 1 * L (v 0 1); rw [hL, hL]; fin_cases j <;> norm_num
    · obtain rfl := mem_singleton_iff.mp hx
      refine ⟨1, -1, Or.inr rfl, rfl, ?_⟩; intro j
      change |L (v j 1)| ≤ -1 * L (v 1 1); rw [hL, hL]; fin_cases j <;> norm_num

-- The maximizer identity does not require a closed or finite generating set. The identity
-- functional has no maximum on (0,1), hence none on its convex hull either.
example : (ContinuousLinearMap.id ℝ ℝ).toExposed (convexHull ℝ (Ioo (0 : ℝ) 1)) = ∅ := by
  rw [exposed_hull, ← convexHull_empty (𝕜 := ℝ)]; congr 1
  apply eq_empty_iff_forall_notMem.mpr; rintro x ⟨hx, hm⟩
  obtain ⟨y, hxy, hy⟩ := exists_between hx.2
  exact hxy.not_ge (hm y ⟨hx.1.trans hxy, hy⟩)
