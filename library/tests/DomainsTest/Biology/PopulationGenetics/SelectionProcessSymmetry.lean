/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.SelectionProcessSymmetry
import Mathlib.Tactic

/-!
# Tests for symmetries of selection processes

Two selection processes on two sites without mutation. In the Moran process of a well-mixed
haploid population, a uniformly chosen site is replaced by a copy of a uniformly chosen site
(possibly itself): the parentage map is the identity with probability `1/2` and each constant map
with probability `1/4`. Swapping the two sites is a symmetry, so every permutation is one, the two
sites are equivalent, and single mutants at either site have the same totalized all-one occupation
limit. In
the second process every site copies site `0` at every step; swapping the sites is not a
symmetry, so the definition is not vacuous, and the two sites are not equivalent.
-/

namespace Domains.Biology.PopulationGenetics.SelectionProcessSymmetry

open SelectionProcess

/-- The swap of the two sites. -/
private abbrev sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = sw := by
  revert σ
  decide

private theorem conj_sw (α : Fin 2 → Fin 2) :
    (⇑sw.symm ∘ α ∘ ⇑sw = id ↔ α = id) ∧
      (⇑sw.symm ∘ α ∘ ⇑sw = (fun _ => 0) ↔ α = (fun _ => 1)) ∧
      (⇑sw.symm ∘ α ∘ ⇑sw = (fun _ => 1) ↔ α = (fun _ => 0)) := by
  revert α
  decide

/-- The Moran process on two sites without mutation. -/
private noncomputable def moran : SelectionProcess (Fin 2) where
  prob _ α U := if U = ∅ then
      ((if α = id then 1 / 2 else 0) + (if α = (fun _ => 0) then 1 / 4 else 0) +
        (if α = (fun _ => 1) then 1 / 4 else 0)) else 0
  prob_nonneg _ α U := by
    split_ifs <;> norm_num
  sum_prob _ := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_add_distrib]
    norm_num
  fixation := ⟨0, [fun _ => 0], by
    refine ⟨fun β hβ x => ?_, fun h => rfl⟩
    rw [List.mem_singleton] at hβ
    subst hβ
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 : (fun _ : Fin 2 => (0 : Fin 2)) ≠ id := fun h => by
      simpa using congrFun h 1
    have h2 : (fun _ : Fin 2 => (0 : Fin 2)) ≠ fun _ => 1 := fun h => by
      simpa using congrFun h 0
    simp [h1, h2]⟩

private theorem moran_isSymmetry_sw : moran.IsSymmetry sw := by
  intro x α U
  obtain ⟨hid, h0, h1⟩ := conj_sw α
  simp only [moran, Finset.map_eq_empty, hid, h0, h1]
  split_ifs <;> ring

/-- Every permutation of the two sites is a symmetry of the Moran process. -/
example : moran.symmetryGroup = ⊤ := by
  refine eq_top_iff.2 fun σ _ => ?_
  rcases perm_fin_two σ with rfl | rfl
  · exact moran.symmetryGroup.one_mem
  · exact moran_isSymmetry_sw

/-- Swapping the sites preserves the transition probabilities of the Moran process. -/
example (x y : Fin 2 → Fin 2) : moran.transition x y = moran.transition (x ∘ sw) (y ∘ sw) :=
  moran.transition_comp_perm moran_isSymmetry_sw x y

/-- The two sites of the Moran process are equivalent. -/
example : moran.Equivalent 0 1 :=
  ⟨sw, moran_isSymmetry_sw, rfl⟩

/-- Single mutants at the two sites of the Moran process have the same totalized all-one occupation
limit. -/
example : moran.allOneOccupancyLim (fun l => if l = 0 then 1 else 0) =
    moran.allOneOccupancyLim (fun l => if l = 1 then 1 else 0) :=
  moran.allOneOccupancyLim_single_eq_of_equivalent ⟨sw, moran_isSymmetry_sw, rfl⟩

/-- Every site copies site `0` at every step, without mutation. -/
private noncomputable def copyZero : SelectionProcess (Fin 2) where
  prob _ α U := if U = ∅ ∧ α = (fun _ => 0) then 1 else 0
  prob_nonneg _ α U := by
    split_ifs <;> norm_num
  sum_prob _ := by
    simp only [ite_and]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fixation := ⟨0, [fun _ => 0], by
    refine ⟨fun β hβ x => ?_, fun h => rfl⟩
    rw [List.mem_singleton] at hβ
    subst hβ
    simp only [ite_and]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num⟩

private theorem copyZero_not_isSymmetry_sw : ¬ copyZero.IsSymmetry sw := by
  intro h
  have hs := h (fun _ => 0) (fun _ => 0) ∅
  have h1 : copyZero.prob (fun _ => 0) (fun _ => 0) ∅ = 1 := by
    simp [copyZero]
  have h0 : copyZero.prob ((fun _ => 0) ∘ ⇑sw) (⇑sw.symm ∘ (fun _ => 0) ∘ ⇑sw)
      (Finset.map sw.symm.toEmbedding ∅) = 0 := by
    simp only [copyZero]
    refine ite_eq_right_iff.2 fun hc => ?_
    exact absurd (congrFun hc.2 0) (by decide)
  rw [h1, h0] at hs
  exact one_ne_zero hs

/-- Swapping the sites is not a symmetry of `copyZero`. -/
example : ¬ copyZero.IsSymmetry sw :=
  copyZero_not_isSymmetry_sw

/-- The two sites of `copyZero` are not equivalent. -/
example : ¬ copyZero.Equivalent 0 1 := by
  rintro ⟨σ, hσ, hσ01⟩
  rcases perm_fin_two σ with rfl | rfl
  · simp at hσ01
  · exact copyZero_not_isSymmetry_sw hσ

end Domains.Biology.PopulationGenetics.SelectionProcessSymmetry
