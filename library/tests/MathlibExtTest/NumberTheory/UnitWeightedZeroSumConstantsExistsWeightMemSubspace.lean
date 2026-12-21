/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsExistsWeightMemSubspace

open MetaMathlibExt

-- At the threshold 2 ^ 2 = 4, the witness must use every allowed coordinate.
example :
    let s : Finset (Fin 6) := {0, 2, 3, 5}
    ∃ v ∈ Pi.spanSubset (ZMod 2) (s : Set (Fin 6)),
      (Finset.univ.filter fun j => v j = 1) = s := by
  intro s
  have hs : s.card = 4 := by decide
  have hdim : Module.finrank (ZMod 2) (Pi.spanSubset (ZMod 2) (s : Set (Fin 6))) = 4 := by
    rw [Pi.dim_spanSubset, Set.ncard_coe_finset, hs]
  obtain ⟨v, hv, hw⟩ := exists_weight_mem_subspace (a := 2) (m := 4)
    (by decide) (by decide) _ hdim
  refine ⟨v, hv, Finset.eq_of_subset_of_card_le ?_ (hs.trans hw.symm).le⟩
  intro j hj
  by_contra hjs
  have hz := Pi.mem_spanSubset_iff.mp hv j hjs
  simpa [hz] using (Finset.mem_filter.mp hj).2
