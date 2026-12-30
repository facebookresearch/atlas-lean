/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.DensityGridOccupancy
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for density grid occupancy

The threshold case has side $\sqrt{12}$ and bound $24$. A second test uses all $144$ integer
sites in a $12$ by $12$ array and selects an off-origin cell of side $4$. The dense-set corollary
is tested on the last cell of a $12$ by $12$ subdivision with $\alpha=2$ and $n=576$.
-/

open EuclideanSpace Set

example (P : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : P.card = 108)
    (hsep : (P : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun p q => 1 ≤ dist p q) :
    (P.filter fun p => ∀ j, p j ∈ Icc 0 (Real.sqrt 12)).card ≤ 24 := by
  have hside : Real.sqrt 108 / 3 = Real.sqrt 12 := by
    rw [show (108 : ℝ) = 9 * 12 by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have h := card_densityGridCell_le P hsep (α := 1) (k := 3) (by norm_num) (by norm_num)
    (by rw [hcard]; norm_num) (fun _ => 0) (fun _ => 0)
  norm_num [hcard, hside] at h
  simp only [Fin.forall_fin_two, Set.mem_Icc]
  exact_mod_cast h

example :
    let f (v : Fin 2 → Fin 12) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j => (v j : ℕ))
    ((Finset.univ.image f).filter fun p => p 0 ∈ Icc 4 8 ∧ p 1 ∈ Icc 8 12).card ≤ 32 := by
  intro f
  let sites := Finset.univ.image f
  have hinj : Function.Injective f := by
    intro u v heq
    funext j
    apply Fin.ext
    have hj : ((u j : ℕ) : ℝ) = (v j : ℕ) := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p j) heq
    exact_mod_cast hj
  have hcard : sites.card = 144 := by simp [sites, Finset.card_image_of_injective _ hinj]
  have hsep : (sites : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun p q => 1 ≤ dist p q := by
    intro p hp q hq hpq
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
      by_contra! hn
      exact hpq (congrArg f (funext hn))
    have hu : (u j : ℕ) ≠ (v j : ℕ) := fun heq => hj (Fin.ext heq)
    have hdist : (1 : ℝ) ≤ dist (f u j) (f v j) := by
      change 1 ≤ |((u j : ℕ) : ℝ) - (v j : ℕ)|
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hlt.le))]
        have hstep : ((u j : ℕ) : ℝ) + 1 ≤ (v j : ℕ) := by exact_mod_cast hlt
        linarith
      · rw [abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hgt.le))]
        have hstep : ((v j : ℕ) : ℝ) + 1 ≤ (u j : ℕ) := by exact_mod_cast hgt
        linarith
    exact hdist.trans (PiLp.dist_apply_le _ _ j)
  change (sites.filter fun p => p 0 ∈ Icc 4 8 ∧ p 1 ∈ Icc 8 12).card ≤ 32
  clear_value sites
  have h := card_densityGridCell_le sites hsep (α := 1) (k := 3) (by norm_num) (by norm_num)
    (by rw [hcard]; norm_num) (fun _ => 0) ![1, 2]
  norm_num [hcard, Fin.forall_fin_two] at h
  exact_mod_cast h

open MathlibExt.Geometry.PointSetDensityWanted in
example (P : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : P.card = 576)
    (hdense : IsAlphaDense 2 P)
    (hgeneral : EuclideanGeometry.NonTrilinear (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hmin : (P : Set (EuclideanSpace ℝ (Fin 2))).infsep = 1)
    (henclosed : ∀ p ∈ P, ∀ j, p j ∈ Icc 0 48)
    (hoff : ∀ p ∈ P, ∀ j (r : Fin 13), p j ≠ (r : ℕ) * (4 : ℝ)) :
    (P.filter fun p => ∀ j, p j ∈ Icc 44 48).card ≤ 32 := by
  have hπ : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hs : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hα : Real.sqrt 2 * Real.sqrt (Real.sqrt 3) / Real.sqrt Real.pi ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs)
        (Real.sqrt_nonneg _)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
      _ ≤ _ := by linarith
  have hlen : 2 * Real.sqrt P.card = 48 := by rw [hcard]; norm_num
  have hside : 2 * Real.sqrt P.card / 12 = 4 := by rw [hlen]; norm_num
  have h := card_densityGridCell_le_of_isAlphaDense P (k := 12) hα hdense hgeneral hmin
    (by norm_num) (by rw [hcard]; norm_num) (fun _ => 0)
    (by simpa only [hlen, zero_add] using henclosed)
    (by simpa only [Nat.cast_ofNat, hside, zero_add] using hoff) (fun _ => 11)
  norm_num [hcard] at h
  simp only [Fin.forall_fin_two, Set.mem_Icc]
  exact_mod_cast h
