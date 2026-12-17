/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

/-!
# Tests for gluing locally integer polynomial functions on progressions
-/

open MetaMathlibExt Polynomial

private def progression (a d : ℕ) : Set ℤ := {x | ∃ n : ℕ, x = a + d * n}

private def quadData (x : ℤ) : ℤ := if x = 3 then 0 else x ^ 2 + x + 1

private theorem quad_lip_off_three {U : Set ℤ} (hU : 3 ∉ U) :
    U.domRestrict quadData ∈ lipSubring U := by
  refine mem_lipSubring_iff.mpr fun _ ↦ ⟨X ^ 2 + X + 1, fun x _ ↦ ?_⟩
  have hx : (x : ℤ) ≠ 3 := fun h ↦ hU (h ▸ x.property)
  simp [Set.domRestrict, quadData, hx]

private theorem three_not_mem_union : (3 : ℤ) ∉ progression 0 2 ∪ progression 1 3 := by
  rintro (⟨n, hn⟩ | ⟨n, hn⟩) <;> omega

-- The mixed sample {1, 4, 8} includes a point from each exclusive part and a common point.
-- The three values are 3, 21, 73; verify the interpolant directly by uniqueness.
example : interpolationPoly {1, 4, 8} quadData = (X ^ 2 + X + 1 : ℚ[X]) := by
  refine eq_of_degrees_lt_of_eval_index_eq {1, 4, 8} (v := fun z : ℤ ↦ (z : ℚ))
    Int.cast_injective.injOn (degree_interpolationPoly_lt _ _) ?_ ?_
  · rw [show ({1, 4, 8} : Finset ℤ).card = 3 by decide]
    compute_degree!
  · intro z hz
    rw [eval_interpolationPoly quadData hz]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num [quadData]

-- All finite samples on the overlapping union are independently witnessed by the same quadratic.
example : (progression 0 2 ∪ progression 1 3).domRestrict quadData ∈
    lipSubring (progression 0 2 ∪ progression 1 3) :=
  quad_lip_off_three three_not_mem_union

example : (progression 0 2 ∪ progression 1 3).domRestrict quadData ∈
    lipSubring (progression 0 2 ∪ progression 1 3) := by
  apply lip_union_natProgression 0 1 2 3 (by decide) (by decide) quadData
  · exact ⟨4, ⟨2, by decide⟩, ⟨1, by decide⟩⟩
  · exact quad_lip_off_three (fun h ↦ three_not_mem_union (Or.inl h))
  · exact quad_lip_off_three (fun h ↦ three_not_mem_union (Or.inr h))

private def splitData (x : ℤ) : ℤ := if x % 4 = 0 then 0 else 1

-- Without a common point the separate constant interpolants can fail to glue: at 0 and 2
-- the values are 0 and 1, which violate the necessary congruence modulo 2.
example : Disjoint (progression 0 4) (progression 2 4) ∧
    (progression 0 4).domRestrict splitData ∈ lipSubring (progression 0 4) ∧
    (progression 2 4).domRestrict splitData ∈ lipSubring (progression 2 4) ∧
    (progression 0 4 ∪ progression 2 4).domRestrict splitData ∉
      lipSubring (progression 0 4 ∪ progression 2 4) := by
  refine ⟨Set.disjoint_left.mpr ?_, mem_lipSubring_iff.mpr ?_, mem_lipSubring_iff.mpr ?_, ?_⟩
  · rintro z ⟨m, hm⟩ ⟨n, hn⟩
    omega
  · intro _
    refine ⟨0, fun z _ ↦ ?_⟩
    obtain ⟨n, hn⟩ := z.property
    have hz : (z : ℤ) % 4 = 0 := by omega
    simp [Set.domRestrict, splitData, hz]
  · intro _
    refine ⟨1, fun z _ ↦ ?_⟩
    obtain ⟨n, hn⟩ := z.property
    have hz : (z : ℤ) % 4 ≠ 0 := by omega
    simp [Set.domRestrict, splitData, hz]
  · intro h
    let U := progression 0 4 ∪ progression 2 4
    let a : U := ⟨0, Or.inl ⟨0, by decide⟩⟩
    let b : U := ⟨2, Or.inr ⟨0, by decide⟩⟩
    obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp h {a, b}
    have h₀ : p.eval 0 = 0 := by simpa [a, Set.domRestrict, splitData] using hp a (by simp)
    have h₂ : p.eval 2 = 1 := by simpa [b, Set.domRestrict, splitData] using hp b (by simp)
    have hdiv := Polynomial.sub_dvd_eval_sub (2 : ℤ) 0 p
    rw [h₀, h₂] at hdiv
    norm_num at hdiv
