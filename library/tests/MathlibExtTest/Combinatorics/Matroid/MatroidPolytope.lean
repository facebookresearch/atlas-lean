/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Matroid.MatroidPolytope

/-! Tests for the matroid independence and base polytopes. On `Fin 2`, the free matroid, in which
every set is independent, has the unit square `[0, 1]²` as its independence polytope. The uniform
matroid `U_{1,2}`, whose bases are the two singletons, has the segment from `(1, 0)` to `(0, 1)`
as its base polytope; its rank inequality on the whole ground set keeps `(1, 1)` out of its
independence polytope, and its rank equation keeps `0` out of its base polytope while letting
`(1/2, 1/2)` in. -/

public section

open Matroid

namespace MathlibExtTest.Combinatorics.Matroid.MatroidPolytope

-- The free matroid on `Fin 2` has the unit square as its independence polytope.
example : (freeOn (Set.univ : Set (Fin 2))).independencePolytope = Set.Icc 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · simpa using (freeOn (Set.univ : Set (Fin 2))).independencePolytope_subset_Icc
  · rintro x ⟨h0, h1⟩
    have hv (I : Set (Fin 2)) :
        I.indicator 1 ∈ (freeOn (Set.univ : Set (Fin 2))).independencePolytope :=
      subset_convexHull ℝ _ ⟨I, by simp, rfl⟩
    have hconv : Convex ℝ (freeOn (Set.univ : Set (Fin 2))).independencePolytope :=
      convex_convexHull ℝ _
    -- `x` is a mix of a point on the edge `x 0 = 0` and a point on the edge `x 0 = 1`
    have hlow := hconv (hv ∅) (hv {1}) (sub_nonneg.2 (h1 1)) (h0 1) (sub_add_cancel 1 (x 1))
    have hhigh := hconv (hv {0}) (hv Set.univ) (sub_nonneg.2 (h1 1)) (h0 1)
      (sub_add_cancel 1 (x 1))
    convert hconv hlow hhigh (sub_nonneg.2 (h1 0)) (h0 0) (sub_add_cancel 1 (x 0)) using 1
    funext i
    fin_cases i <;> simp <;> ring

/- The uniform matroid `U_{1,2}` on `Fin 2`: its bases are `{0}` and `{1}`. -/
private noncomputable def u12 : _root_.Matroid (Fin 2) :=
  _root_.Matroid.ofIsBaseOfFinite Set.finite_univ (fun B ↦ B = {0} ∨ B = {1})
    ⟨{0}, Or.inl rfl⟩
    (by
      rintro B₁ B₂ (rfl | rfl) (rfl | rfl) e ⟨he₁, he₂⟩
      · exact absurd he₁ he₂
      · obtain rfl := Set.mem_singleton_iff.1 he₁
        exact ⟨1, by simp, Or.inr (by simp)⟩
      · obtain rfl := Set.mem_singleton_iff.1 he₁
        exact ⟨0, by simp, Or.inl (by simp)⟩
      · exact absurd he₁ he₂)
    (fun _ _ ↦ Set.subset_univ _)

private theorem u12_eRk_ground : (u12.eRk u12.E).toNat = 1 := by
  have hB : u12.IsBase {0} := Or.inl rfl
  rw [eRk_ground, ← hB.encard_eq_eRank, Set.encard_singleton]
  rfl

-- The base polytope of `U_{1,2}` is the segment between the incidence vectors of `{0}` and `{1}`.
example : u12.basePolytope = segment ℝ ![1, 0] ![0, 1] := by
  rw [basePolytope, ← convexHull_pair]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨B, hB | hB, rfl⟩ <;> subst hB
    · left; funext i; fin_cases i <;> simp
    · right; funext i; fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨{0}, Or.inl rfl, by funext i; fin_cases i <;> simp⟩
    · exact ⟨{1}, Or.inr rfl, by funext i; fin_cases i <;> simp⟩

-- The rank inequality for the whole ground set of `U_{1,2}` rules out `(1, 1)`.
example : (fun _ ↦ 1 : Fin 2 → ℝ) ∉ u12.independencePolytope := by
  intro h
  have hE : u12.E = Set.univ := rfl
  have := (nonneg_and_finsum_mem_le_of_mem_independencePolytope h).2 u12.E le_rfl
  rw [u12_eRk_ground, hE, finsum_mem_univ] at this
  norm_num [finsum_eq_sum_of_fintype] at this

-- The rank equation of `U_{1,2}` rules `0` out of its base polytope.
example : (0 : Fin 2 → ℝ) ∉ u12.basePolytope := by
  rw [basePolytope_eq_independencePolytope_inter, u12_eRk_ground]
  rintro ⟨-, h⟩
  have hE : u12.E = Set.univ := rfl
  rw [Set.mem_ofPred_eq, hE, finsum_mem_univ] at h
  norm_num [finsum_eq_sum_of_fintype] at h

-- The point `(1/2, 1/2)` of the independence polytope of `U_{1,2}` meets the rank equation, so it
-- lies in the base polytope.
example : (fun _ ↦ 1 / 2 : Fin 2 → ℝ) ∈ u12.basePolytope := by
  rw [basePolytope_eq_independencePolytope_inter, u12_eRk_ground]
  refine ⟨?_, ?_⟩
  · have hv (B : Set (Fin 2)) (hB : u12.IsBase B) : B.indicator 1 ∈ u12.independencePolytope :=
      subset_convexHull ℝ _ ⟨B, hB.indep, rfl⟩
    have hconv : Convex ℝ u12.independencePolytope := convex_convexHull ℝ _
    convert hconv (hv {0} (Or.inl rfl)) (hv {1} (Or.inr rfl))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) using 1
    funext i
    fin_cases i <;> simp
  · have hE : u12.E = Set.univ := rfl
    rw [Set.mem_ofPred_eq, hE, finsum_mem_univ]
    norm_num [finsum_eq_sum_of_fintype]

end MathlibExtTest.Combinatorics.Matroid.MatroidPolytope
