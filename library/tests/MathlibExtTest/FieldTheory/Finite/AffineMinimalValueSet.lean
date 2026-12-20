/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.AffineMinimalValueSet
import Mathlib.FieldTheory.Finite.Basic

/-!
# A singleton value set in characteristic two

Over the two-element field, $X^2 - X$ vanishes everywhere but has degree two.
Translating by one should preserve minimality at that degree.
-/

open Polynomial

example :
    let g := (X ^ 2 - X + 1 : (ZMod 2)[X])
    (Set.range fun x => g.eval x) = {1} ∧
      (Set.range fun x => g.eval x).ncard = 2 ⌈/⌉ g.natDegree := by
  let f := (X ^ 2 - X : (ZMod 2)[X])
  have hd : f.natDegree = 2 := natDegree_X_pow_sub_X (by decide : 1 < 2)
  have hv : (Set.range fun x => f.eval x) = {0} := by
    simp only [f, eval_sub, eval_pow, eval_X, ZMod.pow_card, sub_self, Set.range_const]
  have hc : (Set.range fun x => f.eval x).ncard = Nat.card (ZMod 2) ⌈/⌉ f.natDegree := by
    rw [hv, Set.ncard_singleton, Nat.card_eq_fintype_card, ZMod.card, hd]
    decide
  have h := (affine_minimalValueSet_iff (Set.singleton_nonempty 0)
    (f := f) (by rw [hd]; decide) one_ne_zero 1).mpr ⟨hv, hc⟩
  simpa [f, Nat.card_eq_fintype_card, ZMod.card] using h
