/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterFIteratePreimageEqIoc

open MetaMathlibExt

private theorem f_three_twice_values :
    (hofstadterF 3)^[2] 2 = 1 ∧ (hofstadterF 3)^[2] 3 = 1 ∧
    (hofstadterF 3)^[2] 4 = 2 ∧ (hofstadterF 3)^[2] 5 = 3 ∧
    (hofstadterF 3)^[2] 6 = 3 ∧ (hofstadterF 3)^[2] 7 = 4 := by
  let entries (l : List ℕ) := (l[1]?, l[2]?, l[3]?, l[4]?, l[5]?, l[6]?, l[7]?)
  have h : entries ((List.range 11).map (hofstadterF 3)) =
      (some 1, some 1, some 2, some 3, some 4, some 4, some 5) :=
    congrArg entries hofstadterF_small_values.2
  simp (disch := decide) only [entries, List.getElem?_map, List.getElem?_range,
    Option.map_some, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  simp [Function.iterate_succ_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇]

private theorem l_three_twice_endpoints : (hofL 3)^[2] 2 = 4 ∧ (hofL 3)^[2] 3 = 6 := by
  obtain ⟨hf₂, hf₃, hf₄, _⟩ := f_three_twice_values
  have hL₂ : hofL 3 2 = 3 := by
    simpa only [show (3 : ℕ) - 1 = 2 by decide, hf₂] using
      (hofL_eq_add_hofCount (by decide : 1 ≤ 3) 2).2
  have hL₃ : hofL 3 3 = 4 := by
    simpa only [show (3 : ℕ) - 1 = 2 by decide, hf₃] using
      (hofL_eq_add_hofCount (by decide : 1 ≤ 3) 3).2
  have hL₄ : hofL 3 4 = 6 := by
    simpa only [show (3 : ℕ) - 1 = 2 by decide, hf₄] using
      (hofL_eq_add_hofCount (by decide : 1 ≤ 3) 4).2
  simp [Function.iterate_succ_apply, hL₂, hL₃, hL₄]

-- Monotonicity and the values at 4, 5, 6 and 7 determine the entire fibre.
private theorem fibre_three : (hofstadterF 3)^[2] ⁻¹' {3} = ({5, 6} : Set ℕ) := by
  obtain ⟨_, _, hf₄, hf₅, hf₆, hf₇⟩ := f_three_twice_values
  obtain ⟨_, _, _, _, _, _, hmono, _, _⟩ :=
    hofstadterF_iterate_basic (k := 3) (j := 2) (by decide) (by decide)
  ext m
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hm
    have hlo : 4 < m := by
      by_contra! h
      have hle := hmono h
      omega
    have hhi : m < 7 := by
      by_contra! h
      have hle := hmono h
      omega
    omega
  · rintro (rfl | rfl)
    · exact hf₅
    · exact hf₆

-- Compute the interval separately, including which endpoint is open.
example : (hofstadterF 3)^[2] ⁻¹' {3} = Set.Ioc ((hofL 3)^[2] (3 - 1)) ((hofL 3)^[2] 3) := by
  obtain ⟨hlo, hhi⟩ := l_three_twice_endpoints
  rw [fibre_three, show (3 : ℕ) - 1 = 2 by decide, hlo, hhi]
  ext m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ioc]
  omega

example : (hofL 3)^[2] ((hofstadterF 3)^[2] 6 - 1) < 6 ∧
    6 ≤ (hofL 3)^[2] ((hofstadterF 3)^[2] 6) := by
  obtain ⟨_, _, _, _, hf₆, _⟩ := f_three_twice_values
  obtain ⟨hlo, hhi⟩ := l_three_twice_endpoints
  rw [hf₆, show (3 : ℕ) - 1 = 2 by decide, hlo, hhi]
  decide

example : (hofstadterF 3)^[2] ⁻¹' {3} = Set.Ioc ((hofL 3)^[2] (3 - 1)) ((hofL 3)^[2] 3) :=
  (hofstadterF_iterate_preimage_eq_Ioc (k := 3) (by decide) 2).1 3 (by decide)

end MathlibExtTest.NumberTheory.GeneralizedHofstadterFIteratePreimageEqIoc
