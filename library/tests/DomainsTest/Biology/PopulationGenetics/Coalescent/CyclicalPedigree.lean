/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.CyclicalPedigree

/-! # Tests for the law, arrows and ancestral walk of a cyclical pedigree -/

open Domains.Biology.PopulationGenetics.Coalescent.CyclicalPedigree
open scoped ENNReal

-- Four independent binary slots, including assignments with repeated parents.
example (p : Parents 2) : law 2 {p} = (16 : ℝ≥0∞)⁻¹ := by
  rw [law_singleton]
  norm_num

-- Both slots can point to the child itself. The arrows are distinct, but the next state
-- is deterministic.
example : Nontrivial ((quiver (N := 2) (fun v _ => v)).Hom 0 0) := by
  refine ⟨⟨⟨0, rfl⟩, ⟨1, rfl⟩, ?_⟩⟩
  exact fun h => zero_ne_one (congrArg Subtype.val h)

example : (walk (n := 1) (fun v _ => v)).prob 0 0 = 1 := by
  norm_num [walk, Fin.sum_univ_two]

example : (walk (n := 1) (fun v _ => v)).prob 0 1 = 0 := by
  norm_num [walk, Fin.sum_univ_two]

-- With both individuals listed as parents of each child, the two vertices communicate.
example (v w : Fin 2) : (walk (n := 1) (fun _ i => i)).prob v w = 1 / 2 := by
  simp [walk]

example (v w : Fin 2) :
    letI := quiver (N := 2) (fun _ i => i)
    Quiver.StronglyConnectedComponent.mk v = Quiver.StronglyConnectedComponent.mk w := by
  let _ := quiver (N := 2) (fun _ i => i)
  apply Quiver.StronglyConnectedComponent.mk_eq_mk.mpr
  exact ⟨⟨Quiver.Hom.toPath ⟨w, rfl⟩⟩, ⟨Quiver.Hom.toPath ⟨v, rfl⟩⟩⟩
