/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Straighten
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.PlanarGrid

example : Function.Injective (fun i : Fin 3 => (i.val : ℝ)) := by
  apply distinct_scores _ (fun i => ⟨i.val - 1, by omega⟩) 0
  · intro i hi
    dsimp
    exact_mod_cast (show i.val - 1 < i.val by omega)
  intro a b ha hb e
  have he := congrArg Fin.val e
  dsimp at he
  omega

example : let e : Cut corner (⊤ : SimpleGraph (Fin 3)) (0, 1/2) 0 :=
    ⟨(1,2), by decide, by norm_num [offset, det2, corner], by norm_num [offset, det2, corner]⟩
    e.atLine = 1/2 := by
  apply Cut.atLine_eq _ (z := (1/2, 1/2)) (by norm_num [offset, det2])
  exact segment_iff.mpr ⟨1/2, by norm_num, by norm_num [corner, mix, ray]⟩
