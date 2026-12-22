/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KChinesePostmanSatDecPolyManyOneRedKChinesePostman

/-! # Tests for the reduction from SAT to k-CHINESE POSTMAN -/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.KChinesePostman

-- The same polynomial-time map distinguishes two compatible unit clauses from
-- contradictory ones and rejects the truncated encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    kChinesePostmanDec (f (encodeCNF [[(3, true)], [(5, false)]])) = true ∧
    kChinesePostmanDec (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    kChinesePostmanDec (f []) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_kChinesePostman
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf]
  unfold satDec
  refine ⟨ite_eq_left ?_, ite_eq_right ?_, ite_eq_right ?_⟩
  · refine ⟨_, rfl, fun x => decide (x = 3), ?_⟩
    simp
  · rintro ⟨φ, he, hs⟩
    obtain rfl := encodeCNF_injective he
    obtain ⟨v, hv⟩ := hs
    obtain ⟨x, b, ht, hx⟩ := hv [(3, true)] (by simp)
    obtain ⟨y, c, hn, hy⟩ := hv [(3, false)] (by simp)
    cases List.mem_singleton.mp ht
    cases List.mem_singleton.mp hn
    cases hx.symm.trans hy
  · rintro ⟨φ, he, _⟩
    have h := congrArg List.length he
    rw [encodeCNF_length, List.length_nil] at h
    omega
