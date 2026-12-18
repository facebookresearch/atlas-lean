/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.RelativeCubeDisk

/-!
# Tests of the relative cube quotient
-/

open Metric Set Topology
open scoped unitInterval

namespace MathlibExtTest.RelativeCubeDisk

-- With no horizontal coordinates only the upper endpoint is collapsed. The lower endpoint
-- maps to a different point of the zero-sphere.
example (s : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ∃ q : C((I^(Fin 0)) × I, closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1), IsQuotientMap q ∧
      (q (0, 1)).val = s.val ∧ (q (0, 0)).val ≠ s.val ∧ (q (0, 0)).val ∈ sphere 0 1 := by
  obtain ⟨q, hq, hs, _, hb⟩ := Cube.exists_relativeDiskQuotient 0 s
  refine ⟨q, hq, (hs _).mpr (.inr rfl), ?_, (hb _).mpr (.inr (.inr rfl))⟩
  intro h; rcases (hs _).mp h with ⟨j, _⟩ | h
  · exact j.elim0
  · exact zero_ne_one h

-- On a square, the two vertical sides and the top coincide in the quotient. The bottom
-- midpoint is a different boundary point, and the square center maps into the open disk.
example (s : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
    ∃ q : C((I^(Fin 1)) × I, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      q (0, m) = q (1, m) ∧ q (1, m) = q (fun _ ↦ m, 1) ∧
      (q (fun _ ↦ m, 0)).val ≠ s.val ∧ (q (fun _ ↦ m, 0)).val ∈ sphere 0 1 ∧
      (q (fun _ ↦ m, m)).val ∈ ball 0 1 := by
  intro m
  have hm₀ : m ≠ 0 := by intro he; have := congrArg Subtype.val he; norm_num [m] at this
  have hm₁ : m ≠ 1 := by intro he; have := congrArg Subtype.val he; norm_num [m] at this
  have hn : (fun _ : Fin 1 ↦ m) ∉ Cube.boundary _ := fun ⟨_, h⟩ ↦ h.elim hm₀ hm₁
  obtain ⟨q, _, hs, hk, hb⟩ := Cube.exists_relativeDiskQuotient 1 s
  have hz : (0 : I^(Fin 1)) ∈ Cube.boundary _ := ⟨0, .inl rfl⟩
  have ho : (1 : I^(Fin 1)) ∈ Cube.boundary _ := ⟨0, .inr rfl⟩
  refine ⟨q, (hk _ _).mpr (.inr ⟨.inl hz, .inl ho⟩), (hk _ _).mpr (.inr ⟨.inl ho, .inr rfl⟩),
    fun h ↦ ((hs _).mp h).elim hn zero_ne_one, (hb _).mpr (.inr (.inr rfl)), ?_⟩
  apply mem_ball_zero_iff.mpr
  apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp (q (fun _ ↦ m, m)).2)
  exact fun he ↦ ((hb _).mp (mem_sphere_zero_iff_norm.mpr he)).elim hn (fun h ↦ h.elim hm₁ hm₀)

end MathlibExtTest.RelativeCubeDisk
