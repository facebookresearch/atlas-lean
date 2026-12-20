/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Knot.AnnularWordCurve
import Batteries.Data.Fin.Fold
import Mathlib.Tactic.NormNum

open unitInterval AnnularComplex

-- With no generators the first half of the loop ends at the sole height on the top edge.
example (t : Fin 1 ↪o Set.Ioo (0 : I) 1) :
    wordCurve (n := 0) [] t ⟨1 / 2, by constructor <;> norm_num⟩ =
      Quot.mk _ (0, (t 0).val, 1) := by
  rw [wordCurve.eq_def]
  dsimp only [List.length_nil]
  rw [Path.trans_apply, dite_eq_left le_rfl]
  exact (congrArg _ (show (⟨2 * (1 / 2), _⟩ : I) = 1 by ext; norm_num)).trans (Path.target _)

-- A quarter of the way through a single crossing, the two signs have opposite horizontal
-- coordinates and the same height. The square label selects the generator even at rank > 1.
example {n : ℕ} (a : Fin n) (b : Bool) (t : Fin 2 ↪o Set.Ioo (0 : I) 1) :
    wordCurve [(a, b)] t ⟨5 / 16, by constructor <;> norm_num⟩ =
      Quot.mk _ (a.succ, (⟨if b then 1 / 4 else 3 / 4, by split <;> constructor <;> norm_num⟩ : I),
        Set.Icc.convexComb (t 0).val (t 1).val ⟨1 / 4, by constructor <;> norm_num⟩) := by
  rw [wordCurve.eq_def]
  dsimp only [List.length_cons, List.length_nil]
  rw [Path.trans_apply, dite_eq_left (by norm_num)]
  erw [Fin.dfoldl_succ_last, Path.trans_apply, dite_eq_right (by norm_num)]
  erw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.prod_coe]
  apply congrArg (Quot.mk _)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · cases b <;> ext <;> norm_num [Path.subpath]
  · apply congrArg (Set.Icc.convexComb (t 0).val (t 1).val)
    ext
    norm_num
