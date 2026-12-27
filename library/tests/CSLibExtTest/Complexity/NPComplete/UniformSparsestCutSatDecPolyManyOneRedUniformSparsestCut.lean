/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.UniformSparsestCutSatDecPolyManyOneRedUniformSparsestCut

/-! # Tests for the reduction to UNIFORM SPARSEST CUT -/

namespace CSLibExtTest.Complexity.NPComplete.UniformSparsestCut

open MetaMathlibExt.Complexity.NPComplete.UniformSparsestCut
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec uniformSparsestCutDec :=
  satDec_polyManyOneRed_uniformSparsestCut

-- The ports numbered by the opposite endpoints avoid reusing an anchor link.
example : (Layout.mk 3 2 3 6).triangle (1, 2) = [(6, 12), (6, 23), (12, 22)] := by
  decide

-- With both vertices required, the two possible input graphs give opposite answers.
private def two : Layout := ⟨2, 2, 163, 500⟩

example : uniformSparsestCutDec (bitEncode (two.target [(0, 1)] 1)) = true := by
  apply (Layout.correct (p := two) (es := [(0, 1)]) (t := 1)
    (by constructor <;> decide) (by decide)).mpr
  exact ⟨{0, 1}, by decide, by decide, [(0, 1)], .refl _, le_rfl, by decide⟩

example : uniformSparsestCutDec (bitEncode (two.target [] 1)) = false := by
  rw [Bool.eq_false_iff, ne_eq, Layout.correct (p := two) (es := []) (t := 1)
    (by constructor <;> decide) (by decide)]
  rintro ⟨_, _, _, es, h, hl, _⟩
  exact Nat.not_succ_le_zero 0 (le_trans hl h.length_le)

-- Even an empty graph can supply the empty clique: the anchors form a proper cut.
example : uniformSparsestCutDec (bitEncode ((Layout.mk 0 0 1 3).target [] 0)) = true := by
  apply (Layout.correct (p := ⟨0, 0, 1, 3⟩) (es := []) (t := 0)
    (by constructor <;> decide) (by decide)).mpr
  exact ⟨∅, by simp, rfl, [], .refl _, le_rfl, by simp⟩

-- A malformed header or missing adjacency bit rejects without consulting the raw encoder.
example (F : List Bool → List Bool) : reduce F [true] = [] := rfl
example (F : List Bool → List Bool) : reduce F (encodeKG 0 2 []) = [] := rfl

end CSLibExtTest.Complexity.NPComplete.UniformSparsestCut
