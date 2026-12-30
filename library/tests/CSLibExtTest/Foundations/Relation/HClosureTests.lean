/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Relation.HClosure
import Mathlib.Data.Fintype.Pigeonhole

namespace CslibTest

open Cslib

-- With no indices there are no edges, even when the family is written using equality.
example : HWellFounded (fun x y : ℕ => ∃ _ : Fin 0, x = y) :=
  hWellFounded_iUnion (fun _ : Fin 0 => Eq) (fun c => Fin.elim0 c)

-- Each coordinate disequality admits a two-cycle. Their union is disequality on bit pairs.
example : HWellFounded (α := Bool → Bool) (· ≠ ·) := by
  let R := fun c : Bool => fun x y : Bool → Bool => x c ≠ y c
  have hR : ∀ c, HWellFounded (R c) := by
    intro c
    apply hWellFounded_iff_no_infinite_chain.mpr
    rintro ⟨f, hf⟩
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i => f i c)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hf i j h heq.symm
    · exact hf j i h heq
  simpa only [R, Ne, funext_iff, not_forall] using hWellFounded_iUnion R hR

end CslibTest
