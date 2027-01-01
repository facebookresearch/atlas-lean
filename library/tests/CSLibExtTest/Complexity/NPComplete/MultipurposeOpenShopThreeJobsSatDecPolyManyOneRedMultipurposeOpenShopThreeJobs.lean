/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobsSatDecPolyManyOneRedMultipurposeOpenShopThreeJobs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT reduction tests for multipurpose open-shop scheduling with three jobs

Apply a single reduction to two formulas with nonempty clauses and to an incomplete encoding.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MultipurposeOpenShopThreeJobsSatDecPolyManyOneRedMultipurposeOpenShopThreeJobs

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopThreeJobs

private def satisfiable : CNF := [[(0, true), (1, true)], [(0, false)], [(1, true)]]

private def unsatisfiable : CNF := [[(0, true), (1, true)], [(0, false)], [(1, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multipurposeOpenShopThreeJobsDec (f (encodeCNF satisfiable)) = true ∧
    multipurposeOpenShopThreeJobsDec (f (encodeCNF unsatisfiable)) = false ∧
    multipurposeOpenShopThreeJobsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeOpenShopThreeJobs
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h]
  refine ⟨(satDec_encodeCNF _).mpr ?_, ?_, satDec_of_decodeCNF_eq_none (by decide)⟩
  · refine ⟨fun x => x == 1, ?_⟩
    intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨1, true, by simp, rfl⟩
    · exact ⟨0, false, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x₀, b₀, hm₀, h₀⟩ := hv [(0, false)] (by simp [unsatisfiable])
    obtain ⟨x₁, b₁, hm₁, h₁⟩ := hv [(1, false)] (by simp [unsatisfiable])
    obtain ⟨x, b, hm, h₂⟩ := hv [(0, true), (1, true)] (by simp [unsatisfiable])
    simp only [List.mem_singleton, Prod.mk.injEq] at hm₀ hm₁
    obtain ⟨rfl, rfl⟩ := hm₀
    obtain ⟨rfl, rfl⟩ := hm₁
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [h₀] at h₂
    · simp [h₁] at h₂

end MultipurposeOpenShopThreeJobsSatDecPolyManyOneRedMultipurposeOpenShopThreeJobs
end CSLibExtTest.Complexity.NPComplete
