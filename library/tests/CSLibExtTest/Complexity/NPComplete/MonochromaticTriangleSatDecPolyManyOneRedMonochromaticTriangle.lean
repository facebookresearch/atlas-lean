/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MonochromaticTriangleSatDecPolyManyOneRedMonochromaticTriangle
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to MONOCHROMATIC TRIANGLE
-/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MonochromaticTriangle

open Cslib.Complexity.DenseSAT.ToBinary

example : ∃ reduce : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime reduce ∧
      monochromaticTriangleDec (reduce (encodeCNF [[(0, true)]])) = true ∧
      monochromaticTriangleDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
      monochromaticTriangleDec (reduce [true]) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ := satDec_polyManyOneRed_monochromaticTriangle
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec_encodeCNF]
    refine ⟨fun _ => true, ?_⟩
    intro C hC
    have h : C = [(0, true)] := List.mem_singleton.mp hC
    subst C
    exact ⟨0, true, by simp, rfl⟩
  · rw [← hcorrect, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hm, he⟩ := hv [(0, true)] (by simp)
    obtain ⟨y, c, hm', he'⟩ := hv [(0, false)] (by simp)
    simp only [List.mem_singleton, Prod.mk.injEq] at hm hm'
    obtain ⟨rfl, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := hm'
    rw [he] at he'
    contradiction
  · rw [← hcorrect]
    exact satDec_of_decodeCNF_eq_none (by decide)
