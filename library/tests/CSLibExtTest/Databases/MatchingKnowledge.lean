/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.MatchingKnowledge

/-! # Message budgets for one matching relation -/

open Cslib.Databases.Matching

-- A one-symbol alphabet consumes no bits.
example :
    let m : MatchingRelation 2 1 → Unit := fun _ ↦ ()
    (∑ S, ((known m (m S)).card : ℝ)) / Fintype.card (MatchingRelation 2 1) ≤ 0 := by
  dsimp only
  simpa using knowledgeBound (n := 2) (k := 1) (by decide) (by decide) (fun _ ↦ ())
    (f := 0) le_rfl (by simp)

-- Revealing the full relation determines all its rows.
example (R : MatchingRelation 2 1) : (known id R).card = 2 := by
  have eq : known id R = R.val := by
    ext t
    simp [known]
  rw [eq, R.property.card_eq]

-- A fixed number of bits gives exactly 2^b symbols, whether or not they all occur.
example {n k b : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 1 ≤ k) (m : MatchingRelation n k → Fin b → Bool)
    {f : ℝ} (hf : 0 ≤ f) (hb : b ≤ f * (k * Real.logb 2 n.factorial)) :
    (∑ S, ((known m (m S)).card : ℝ)) / Fintype.card (MatchingRelation n k) ≤ f * n := by
  apply knowledgeBound hn hk m hf
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  exact hb
