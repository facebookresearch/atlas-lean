/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Complexity.ScalarFieldHash
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Field-sized seed families and optimality -/

open MathlibExt.Complexity.AffineHash

-- The actual extension fields with binary labels need just 2n uniform seed bits.
example (n : ℕ) (hn : n ≠ 0) :
    let F := GaloisField 2 n
    letI := Fintype.ofFinite F
    letI := Classical.decEq F
    Fintype.card (F × F) = 2^(2*n) ∧
      IsPairwiseIndependent (fun (s : F × F) x => s.1*x+s.2) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 n)
  dsimp only
  refine ⟨?_, isPairwiseIndependent_scalar⟩
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, GaloisField.card 2 n hn, two_mul, pow_add]

-- Equal observed outputs give the constant affine map, not a missing output pair.
example : (scalarPairEquiv (0 : ZMod 3) 1 (by decide)).symm (2,2) = (0,2) := by simp [scalarPairEquiv]

-- Fifteen equally likely seeds cannot realize pairwise-uniform two-bit outputs.
example (f : Fin 15 → Bool → Fin 4) : ¬IsPairwiseIndependent f := by
  intro hi
  have hs := (seed_count_multiple f hi Bool.false_ne_true).2
  simp at hs
