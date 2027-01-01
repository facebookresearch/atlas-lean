/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumExactCoverSatDecPolyManyOneRedMinimumExactCover

namespace MetaMathlibExt.Complexity.NPComplete.MinimumExactCover

open Cslib.CookLevin (encodeCNF satDec)

/-- A single reduction accepts a satisfiable formula and rejects both a contradiction
and an incomplete encoding. -/
example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
    minimumExactCoverDec (reduce (encodeCNF [[(2, true)], [(2, true), (3, false)]])) = true ∧
    minimumExactCoverDec (reduce (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    minimumExactCoverDec (reduce []) = false := by
  obtain ⟨reduce, hpoly, hcorrect⟩ := satDec_polyManyOneRed_minimumExactCover
  refine ⟨reduce, hpoly, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec]
    apply ite_eq_left
    exact ⟨_, rfl, fun _ => true, by
      intro C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;> exact ⟨2, true, by simp, rfl⟩⟩
  · rw [← hcorrect, satDec]
    apply ite_eq_right
    rintro ⟨φ, hφ, v, hv⟩
    obtain rfl := Cslib.CookLevin.encodeCNF_injective hφ
    obtain ⟨x, b, hm, he⟩ := hv [(2, true)] (by simp)
    obtain ⟨y, d, hm', he'⟩ := hv [(2, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm hm'
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hm'
    simp [he] at he'
  · rw [← hcorrect, satDec]
    apply ite_eq_right
    rintro ⟨φ, hφ, _⟩
    have h := Cslib.CookLevin.encodeCNF_length φ
    rw [hφ] at h
    simp only [List.length_nil] at h
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumExactCover
