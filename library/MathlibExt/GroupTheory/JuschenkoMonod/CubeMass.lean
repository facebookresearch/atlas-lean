/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.SiteUnit
public import MathlibExt.GroupTheory.JuschenkoMonod.LayerCake
public import Mathlib.Data.Finset.SymmDiff

/-! # Variations of finitely supported product weights

The product weight is zero on sets reaching outside the site support. A finite window
containing the supports of both vectors computes their variation under a permutation of
the sites followed by a finite toggle.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open scoped symmDiff

/-- Squared, normalized product amplitude on finite integer subsets, using a finite site
support `U` for the profile `r`. -/
@[expose] noncomputable def cubeMass (U : Finset ℤ) (r : ℤ → ℝ) (E : Finset ℤ) : ℝ :=
  cubeAmp (U ∪ E) (fun i => siteUnit (r i)) E ^ 2

/-- The product mass vanishes if the finite set includes a site outside the profile support. -/
theorem cubeMass_out {U : Finset ℤ} {r : ℤ → ℝ} (support : ∀ i ∉ U, r i = 0) {E : Finset ℤ}
    (he : E ∉ U.powerset) : cubeMass U r E = 0 := by
  obtain ⟨i, hi, hout⟩ := Finset.not_subset.mp (fun h => he (Finset.mem_powerset.mpr h))
  unfold cubeMass cubeAmp
  rw [Finset.prod_eq_zero (Finset.mem_union_right U hi) (by simp [hi,support i hout,siteUnit]),
    zero_pow (by decide : 2 ≠ 0)]

private theorem mass_in_window {U J E : Finset ℤ} {r : ℤ → ℝ} (supp : ∀ i ∉ U, r i = 0)
    (hU : U ⊆ J) (hE : E ⊆ J) : cubeMass U r E = cubeAmp J (fun i => siteUnit (r i)) E ^ 2 := by
  unfold cubeMass cubeAmp
  congr 1
  apply Finset.prod_subset (Finset.union_subset hU hE)
  intro i _ h
  obtain ⟨hn, he⟩ := Finset.notMem_union.mp h
  simp [he,supp i hn,siteUnit]

/-- For any real profile `r`, summing the product mass over the powerset of `U` gives one. -/
theorem cubeMass_sum (U : Finset ℤ) (r : ℤ → ℝ) : ∑ E ∈ U.powerset, cubeMass U r E = 1 := by
  calc
    _ = ∑ E ∈ U.powerset, cubeAmp U (fun i => siteUnit (r i)) E ^ 2 := by
      apply Finset.sum_congr rfl
      intro E hE
      rw [cubeMass, Finset.union_eq_left.mpr (Finset.mem_powerset.mp hE)]
    _ = 1 := cube_unit _ _ fun i => siteUnit_norm (r i)

private noncomputable def toggled (g : Equiv.Perm ℤ) (D : Finset ℤ) (r : ℤ → ℝ)
    (i : ℤ) (b : Bool) : ℝ :=
  siteUnit (r (g i)) (if g i ∈ D then !b else b)

private theorem mass_moved {U J E : Finset ℤ} {r : ℤ → ℝ} (supp : ∀ i ∉ U, r i = 0)
    (g : Equiv.Perm ℤ) (D : Finset ℤ) (hU : U ⊆ J.map g.toEmbedding) (hD : D ⊆ J.map g.toEmbedding)
    (hE : E ⊆ J) : cubeMass U r (E.map g.toEmbedding ∆ D) = cubeAmp J (toggled g D r) E ^ 2 := by
  have sub : E.map g.toEmbedding ∆ D ⊆ J.map g.toEmbedding := by
    intro i hi
    rcases Finset.mem_symmDiff.mp hi with h | h
    · exact Finset.mem_map_equiv.mpr (hE (Finset.mem_map_equiv.mp h.1))
    · exact hD h.1
  rw [mass_in_window supp hU sub, cubeAmp, cubeAmp, Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hd : g i ∈ D <;> by_cases he : i ∈ E <;>
    simp [toggled, hd, he, Finset.mem_symmDiff]

/-- A uniform finite-window bound on the site errors controls directed loss of the product
mass under a site permutation `g` followed by a finite toggle `D`. -/
theorem cubeMass_loss_le (g : Equiv.Perm ℤ) (D U : Finset ℤ) (r : ℤ → ℝ) (pos : ∀ i, 0 ≤ r i)
    (support : ∀ i ∉ U, r i = 0) (e : ℝ) (energy : ∀ J : Finset ℤ,
      (∑ i ∈ J, if g i ∈ D then (1 - r i * r (g i))^2 else (r i-r (g i))^2) ≤ e)
    {t : ℝ} (ht : 0 < t) :
    loss (fun E => E.map g.toEmbedding ∆ D) (cubeMass U r) U.powerset ≤ e / t + 2*t := by
  let J := U ∪ (U ∪ D).map g.symm.toEmbedding
  have hU : U ⊆ J := Finset.subset_union_left
  have mapped (i : ℤ) (hi : i ∈ U ∪ D) : i ∈ J.map g.toEmbedding := by
    apply Finset.mem_map_equiv.mpr
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  let u (i : ℤ) := siteUnit (r i)
  let v := toggled g D r
  have norm (i : ℤ) : v i true ^ 2 + v i false ^ 2 = 1 := by
    by_cases h : g i ∈ D <;> simpa [v,toggled,h,add_comm] using siteUnit_norm (r (g i))
  have vpos (i : ℤ) (b : Bool) : 0 ≤ v i b := siteUnit_nonneg (pos _) _
  have hdef (i : ℤ) : 1 - (u i true * v i true + u i false * v i false) ≤
      if g i ∈ D then (1-r i*r (g i))^2 else (r i-r (g i))^2 := by
    by_cases h : g i ∈ D
    · simpa [u,v,toggled,h] using siteUnit_deficit (pos i) (pos (g i)) true
    · simpa [u,v,toggled,h] using siteUnit_deficit (pos i) (pos (g i)) false
  let err (E : Finset ℤ) := |cubeAmp J u E ^ 2 - cubeAmp J v E ^ 2|
  calc
    _ ≤ ∑ E ∈ U.powerset, err E := Finset.sum_le_sum fun E hE => by
      have hs := Finset.mem_powerset.mp hE |>.trans hU
      dsimp only [err]
      rw [mass_in_window support hU hs, mass_moved support g D
        (fun i hi => mapped i (Finset.mem_union_left _ hi))
        (fun i hi => mapped i (Finset.mem_union_right _ hi)) hs]
      exact max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ ∑ E ∈ J.powerset, err E := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.powerset_mono.mpr hU) (fun _ _ _ => abs_nonneg _)
    _ ≤ _ := (cube_square_variation J u v (fun i => siteUnit_norm (r i)) norm
      (fun i => siteUnit_nonneg (pos i)) vpos ht).trans (by
        gcongr
        exact (Finset.sum_le_sum (fun i _ => hdef i)).trans (energy J))

end MathlibExt.GroupTheory.JuschenkoMonod
