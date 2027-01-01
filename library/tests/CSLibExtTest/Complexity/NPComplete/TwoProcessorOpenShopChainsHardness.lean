/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopChainsHardness

/-!
# Tests for the reduction to two-processor open shop with chains
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains

-- Removing all zero weights leaves just the chain, with distinct starts still required.
example : TwoProcessorOpenShopChainsFeasible ((2, [[0, 0], [2, 0], [0, 0]], 3), [(0, 1), (1, 2)]) :=
  (shop_correct [0, 0]).mp ⟨[], List.nil_sublist _, rfl⟩

-- Both occurrences of the repeated weight are kept, one in each window.
example : TwoProcessorOpenShopChainsFeasible
    ((2, [[0, 4], [10, 0], [0, 4], [4, 0], [4, 0]], 19), [(0, 1), (1, 2)]) :=
  (shop_correct [1, 0, 1]).mp ⟨[1], (List.nil_sublist _).cons_cons 1, rfl⟩

-- One unit of slack cannot accommodate a single item longer than either window.
example : ¬ TwoProcessorOpenShopChainsFeasible
    ((2, [[0, 2], [6, 0], [0, 2], [4, 0]], 11), [(0, 1), (1, 2)]) := by
  intro h
  obtain ⟨s, hs, he⟩ := (shop_correct [1]).mpr h
  rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
  · simp [List.sublist_nil.mp hs] at he
  · simp [List.sublist_nil.mp hr] at he

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec twoProcessorOpenShopChainsDec :=
  satDec_polyManyOneRed_twoProcessorOpenShopChains

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopChains
