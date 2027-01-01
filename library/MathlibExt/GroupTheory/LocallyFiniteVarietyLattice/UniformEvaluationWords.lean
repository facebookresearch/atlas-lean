/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.EvaluationGroup
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Words with a common coefficient

For each index, take a product of conjugate brackets over the distinct
selected labels. Each factor evaluates into the additive array subgroup,
so its order in the product does not matter for these evaluations.
The resulting coordinates are all zero at other block counts. At the same
block count only the matching coordinate can survive, with a multiplier
depending on the assignment but independent of the chosen index.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open SemidirectProduct
open scoped commutatorElement

variable {n m : ℕ}

private noncomputable def term (t : Label (Space n)) (ρ : Word →* TestGroup m) : Arrays m :=
  Extension.cross (ρ seedWord).left.m (Profile.cell (pull t (substMap n (rightHom.comp ρ))), 1)

private theorem term_word {t : Label (Space n)} (ht : Reach t) :
    ∃ w : Word, ∀ (m : ℕ) (ρ : Word →* TestGroup m), ρ w = Extension.embed (term t ρ) := by
  obtain ⟨v, hv⟩ := profile_word ht
  refine ⟨⁅seedWord, v * seedWord * v⁻¹⁆, fun m ρ => ?_⟩
  have he : (ρ v).right = _ := hv m (rightHom.comp ρ)
  rw [map_commutatorElement, map_mul, map_mul, map_inv, ← seed_kernel ρ, Extension.conjugate, he]
  rfl

private theorem sum_word (s : Finset (Label (Space n))) (hs : ∀ t ∈ s, Reach t) :
    ∃ w : Word, ∀ (m : ℕ) (ρ : Word →* TestGroup m),
      ρ w = Extension.embed (∑ t ∈ s, term t ρ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ ρ => by rw [Finset.sum_empty, Extension.embed_zero, map_one]⟩
  | @insert t s ht ih =>
      obtain ⟨x, hx⟩ := term_word (hs t (Finset.mem_insert_self _ _))
      obtain ⟨y, hy⟩ := ih fun u hu => hs u (Finset.mem_insert_of_mem hu)
      exact ⟨x * y, fun m ρ => by
        rw [map_mul, hx, hy, Finset.sum_insert ht, Extension.embed_add]⟩

open Classical in
/-- The common multiplier in block count `n` is the slice sum of the seed
when the coordinate substitution is bijective, and zero otherwise. -/
noncomputable def weight (n : ℕ) (ρ : Word →* TestGroup m) : K :=
  if Function.Bijective (substMap n (rightHom.comp ρ)) then mass (ρ seedWord).left.m else 0

/-- Different block counts force the multiplier to vanish. -/
theorem weight_zero (hne : m ≠ n) (ρ : Word →* TestGroup m) : weight n ρ = 0 :=
  ite_eq_right fun h => hne (blocks_eq h)

/-- In any block count one assignment gives common multiplier one. -/
theorem weight_one (n : ℕ) : ∃ ρ : Word →* TestGroup n, weight n ρ = 1 := by
  obtain ⟨ρ, he, hm⟩ := calibration n
  exact ⟨ρ, by simp [weight, he, hm]⟩

private theorem read_sum (i : Fin n) (ρ : Word →* TestGroup m) (j : Fin m) :
    readAt j (∑ t ∈ selected i, term t ρ) = if i.val = j.val then weight n ρ else 0 := by
  classical
  let L := substMap n (rightHom.comp ρ)
  let c := mass (ρ seedWord).left.m
  rw [map_sum]
  calc
    _ = (∑ t ∈ selected i, if pull t L = tag j then (1 : K) else 0) * c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [term, read_cross]
      simp only [L, c, ite_mul, one_mul, zero_mul]
    _ = _ := by
      rw [selected_coefficient]
      unfold weight L c
      split_ifs <;> simp

/-- Each coordinate has a word evaluating into the array subgroup under
all assignments to the test groups. Its readout at any index is zero
except at the matching numerical index, where it equals the common
multiplier for this assignment and source block count. -/
theorem coordinate_word (i : Fin n) :
    ∃ w : Word, ∀ (m : ℕ) (ρ : Word →* TestGroup m), ∃ a : Arrays m,
      ρ w = Extension.embed a ∧ ∀ j : Fin m,
        readAt j a = if i.val = j.val then weight n ρ else 0 := by
  obtain ⟨w, hw⟩ := sum_word (selected i) fun _ ht => reach_of_selected ht
  exact ⟨w, fun m ρ => ⟨_, hw m ρ, read_sum i ρ⟩⟩

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
