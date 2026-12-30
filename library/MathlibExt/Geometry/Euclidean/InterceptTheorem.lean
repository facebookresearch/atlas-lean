/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

@[expose] public section

namespace MetaMathlibExt

private lemma betweenness_ratio {P Q R : EuclideanSpace ℝ (Fin 2)}
    (h : dist P Q + dist Q R = dist P R)
    (h1 : 0 < dist P Q) (h2 : 0 < dist Q R) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ Q - P = s • (R - P) ∧
      dist P Q = s * dist P R ∧ dist Q R = (1 - s) * dist P R := by
  have hQ : Sbtw ℝ P Q R := ⟨dist_add_dist_eq_iff.mp h, (dist_pos.mp h1).symm, dist_pos.mp h2⟩
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hQ.mem_image_Ioo
  refine ⟨s, hs0, hs1, AffineMap.lineMap_vsub_left P R s, ?_, ?_⟩
  · rw [dist_left_lineMap, Real.norm_of_nonneg hs0.le]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr hs1.le)]

/-- **Intercept theorem.** Let $A, B, C, D, E$ be points of the Euclidean plane $\mathbb{R}^2$,
and write $XY$ for the distance between points $X$ and $Y$. Suppose that $C - A$ is not a real
multiple of $B - A$; that $AD + DB = AB$ with $AD > 0$ and $DB > 0$, so $D$ lies strictly
between $A$ and $B$; that $AE + EC = AC$ with $AE > 0$ and $EC > 0$, so $E$ lies strictly
between $A$ and $C$; and that $E - D = r(C - B)$ for some real $r \ne 0$, so $DE$ is parallel
to $BC$. Then $AD / DB = AE / EC$.

Proves `Wanted` entry `intercept_theorem`.

Source: https://en.wikipedia.org/wiki/Intercept_theorem (statement intercept-s1).
-/
theorem intercept_theorem : ∀ (A B C D E : EuclideanSpace ℝ (Fin 2)),
  dist A D + dist D B = dist A B →
  0 < dist A D →
  0 < dist D B →
  dist A E + dist E C = dist A C →
  0 < dist A E →
  0 < dist E C →
  (¬ ∃ t : ℝ, C - A = t • (B - A)) →
  (∃ r : ℝ, r ≠ 0 ∧ E - D = r • (C - B)) →
  dist A D / dist D B = dist A E / dist E C := by
  intro A B C D E hD hAD hDB hE hAE hEC hnoncoll hpar_ex
  obtain ⟨s, hs0, hs1, hDs, hADs, hDBs⟩ := betweenness_ratio hD hAD hDB
  obtain ⟨t, ht0, ht1, hEt, hAEs, hECs⟩ := betweenness_ratio hE hAE hEC
  obtain ⟨r, hr0, hpar⟩ := hpar_ex
  have hABpos : 0 < dist A B := by linarith
  have hABne : dist A B ≠ 0 := ne_of_gt hABpos
  have hACpos : 0 < dist A C := by linarith
  have hACne : dist A C ≠ 0 := ne_of_gt hACpos
  have hBA : B - A ≠ 0 := by
    intro hcon
    apply hABne
    have h1 : dist A B = ‖A - B‖ := dist_eq_norm _ _
    have h2 : A - B = -(B - A) := by abel
    rw [h1, h2, hcon, neg_zero, norm_zero]
  have hED : E - D = t • (C - A) - s • (B - A) := by
    have e : (E - A) - (D - A) = E - D := by abel
    rw [← e, hEt, hDs]
  have hCB : C - B = (C - A) - (B - A) := by abel
  rw [hED, hCB] at hpar
  -- hpar : t • (C - A) - s • (B - A) = r • ((C - A) - (B - A))
  have key : (t - r) • (C - A) + (r - s) • (B - A) = 0 := by
    have e : (t - r) • (C - A) + (r - s) • (B - A)
        = (t • (C - A) - s • (B - A)) - r • ((C - A) - (B - A)) := by
      module
    rw [e, hpar, sub_self]
  have htr : t = r := by
    by_contra hne
    apply hnoncoll
    have hne' : (t - r : ℝ) ≠ 0 := sub_ne_zero.mpr hne
    have h2 : (t - r) • (C - A) = -((r - s) • (B - A)) :=
      eq_neg_of_add_eq_zero_left key
    refine ⟨-((r - s) / (t - r)), ?_⟩
    have h1 : C - A = (t - r)⁻¹ • ((t - r) • (C - A)) := by
      rw [← mul_smul, inv_mul_cancel₀ hne', one_smul]
    rw [h1, h2, smul_neg, ← mul_smul, div_eq_mul_inv]
    module
  have hrs : r - s = 0 := by
    rw [htr] at key
    simp only [sub_self, zero_smul, zero_add] at key
    rcases smul_eq_zero.mp key with h | h
    · exact h
    · exact absurd h hBA
  have hst : s = t := by linarith
  have h1s : (1 : ℝ) - s ≠ 0 := by
    have : (0 : ℝ) < 1 - s := by linarith
    exact ne_of_gt this
  rw [hADs, hDBs, hAEs, hECs, hst]
  rw [mul_div_mul_right _ _ hABne, mul_div_mul_right _ _ hACne]

end MetaMathlibExt
