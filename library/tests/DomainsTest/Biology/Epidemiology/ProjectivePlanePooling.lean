/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ProjectivePlanePooling

/-! # Tests for exact definite-defectives decoding with projective-plane pooling matrices -/

open Finset Pointwise

namespace Domains.Biology.Epidemiology.ProjectivePlanePooling.Tests

open Domains.Biology.Epidemiology.ProjectivePlanePooling

/-! ### The DD decoder on a small pooling matrix -/

-- Pool `0` holds samples `0` and `1`, pool `1` holds samples `1` and `2`.
abbrev pathMatrix : Matrix (Fin 2) (Fin 3) Bool := fun i j => decide (j = i.castSucc ∨ j = i.succ)

-- Only sample `0` is positive: pool `1` is negative and clears samples `1` and `2`, and sample `0`
-- is then the only sample of pool `0` not cleared.
example : ∀ j : Fin 3,
    ddDecode pathMatrix (noiselessOutcome pathMatrix fun j => decide (j = 0)) j =
      if j = 0 then .positive else .negative := by
  decide

-- Samples `0` and `2` are positive: both pools are positive, nothing is cleared, and the
-- negative sample `1` is left undecoded, although no verdict is wrong.
example : ddDecode pathMatrix (noiselessOutcome pathMatrix fun j => decide (j ≠ 1)) 1 =
    .undecoded := by
  decide

example : ddDecode pathMatrix (noiselessOutcome pathMatrix fun j => decide (j ≠ 1)) 0 =
    .undecoded := by
  decide

-- Incorrect outcomes can mislead the decoder: if pool `0` is reported negative although sample
-- `0` is positive, sample `0` is declared negative.
example : ddDecode pathMatrix (fun i => decide (i = 1)) 0 = .negative := by
  decide

/-! ### The pool–sample graph -/

-- Two pools that both hold two samples.
abbrev fullMatrix : Matrix (Fin 2) (Fin 2) Bool := fun _ _ => true

-- Two samples sharing two pools make a four-cycle, so the girth is less than `6`.
example : ¬ 6 ≤ (poolSampleGraph fullMatrix).egirth := by
  rw [six_le_egirth_poolSampleGraph_iff_cols]
  decide

-- In the path matrix two distinct samples share at most one pool, so the girth is at least `6`.
example : 6 ≤ (poolSampleGraph pathMatrix).egirth := by
  rw [six_le_egirth_poolSampleGraph_iff_rows]
  decide

/-! ### The projective-plane pooling matrices of the Fano plane

The perfect difference set `{0, 1, 3}` modulo `7 = 2 ^ 2 + 2 + 1`. The lines through `0` are the
shifts `0`, `6` and `4`, so the samples are the shifts `1`, `2`, `3` and `5`. -/

-- The perfect difference set `{0, 1, 3}` modulo `7`.
abbrev fanoD : Finset (ZMod (2 ^ 2 + 2 + 1)) := {0, 1, 3}

-- Every nonzero residue modulo `7` is a difference of `{0, 1, 3}` in exactly one way.
theorem fanoD_perfect : ∀ x : ZMod (2 ^ 2 + 2 + 1), x ≠ 0 →
    ∃! ab : fanoD × fanoD, (ab.1 : ZMod (2 ^ 2 + 2 + 1)) - (ab.2 : ZMod (2 ^ 2 + 2 + 1)) = x := by
  intro x hx
  rw [Fintype.existsUnique_iff_card_one]
  revert x
  decide

example : ppolSamples fanoD = {1, 2, 3, 5} := by
  decide

-- With `d₁ = 1` and the line through `0` of shift `0`, Example 1 of version 2 of the source (Lin,
-- Yu, Liu and Chang, arXiv:2010.00060): the pools are the points `1` and `3`; pool `1` holds the
-- samples `1` and `5`, pool `3` the samples `2` and `3`.
example : ppolPools fanoD {0} = {1, 3} := by
  decide

example : (univ.filter fun ℓ : ppolSamples fanoD =>
    ppolMatrix fanoD {0} ⟨1, by decide⟩ ℓ = true).image Subtype.val = {1, 5} := by
  decide

example : (univ.filter fun ℓ : ppolSamples fanoD =>
    ppolMatrix fanoD {0} ⟨3, by decide⟩ ℓ = true).image Subtype.val = {2, 3} := by
  decide

-- With `d₁ = 2` (the lines of shifts `0` and `6`) there are four pools, and a single positive
-- sample is found exactly.
example : ppolPools fanoD {0, 6} = {1, 3, 2, 6} := by
  decide

example : ∀ ℓ : ppolSamples fanoD,
    ddDecode (ppolMatrix fanoD {0, 6})
        (noiselessOutcome (ppolMatrix fanoD {0, 6})
          fun ℓ => decide ((ℓ : ZMod (2 ^ 2 + 2 + 1)) = 2)) ℓ =
      if (ℓ : ZMod (2 ^ 2 + 2 + 1)) = 2 then .positive else .negative := by
  decide

-- Two positive samples exceed `d₁ - 1 = 1`: with the samples `1` and `3` positive, every pool is
-- positive and the negative sample `2` is left undecoded.
example : ddDecode (ppolMatrix fanoD {0, 6})
    (noiselessOutcome (ppolMatrix fanoD {0, 6}) fun ℓ =>
      decide ((ℓ : ZMod (2 ^ 2 + 2 + 1)) = 1 ∨ (ℓ : ZMod (2 ^ 2 + 2 + 1)) = 3))
    ⟨2, by decide⟩ = .undecoded := by
  decide

-- With all three lines through `0` (`d₁ = 3 = m + 1`), two positive samples are found exactly.
example : ∀ ℓ : ppolSamples fanoD,
    ddDecode (ppolMatrix fanoD {0, 6, 4})
        (noiselessOutcome (ppolMatrix fanoD {0, 6, 4}) fun ℓ =>
          decide ((ℓ : ZMod (2 ^ 2 + 2 + 1)) = 1 ∨ (ℓ : ZMod (2 ^ 2 + 2 + 1)) = 3)) ℓ =
      if (ℓ : ZMod (2 ^ 2 + 2 + 1)) = 1 ∨ (ℓ : ZMod (2 ^ 2 + 2 + 1)) = 3 then .positive
      else .negative := by
  decide

-- The stating theorem applies to the Fano data with `d₁ = 2`: there are `2 * 2` pools, every
-- sample is in two pools and every pool holds two samples.
example : (ppolPools fanoD {0, 6}).card = 2 * 2 ∧
    (∀ ℓ : ppolSamples fanoD,
      (univ.filter fun B => ppolMatrix fanoD {0, 6} B ℓ = true).card = 2) ∧
    (∀ B : ppolPools fanoD {0, 6},
      (univ.filter fun ℓ => ppolMatrix fanoD {0, 6} B ℓ = true).card = 2) := by
  obtain ⟨-, -, -, ⟨-, -, hpools⟩, ⟨hdeg, hpool, -⟩, -⟩ :=
    exact_dd_decoding_ppolMatrix (S := {0, 6}) rfl fanoD_perfect (by decide) rfl (by decide)
  exact ⟨hpools, hdeg, hpool⟩

-- By the stating theorem, with the single positive sample `5` and `d₁ = 2`, no sample is left
-- undecoded.
example : (univ.filter fun ℓ : ppolSamples fanoD => ddDecode (ppolMatrix fanoD {0, 6})
    (noiselessOutcome (ppolMatrix fanoD {0, 6}) fun ℓ => decide ((ℓ : ZMod (2 ^ 2 + 2 + 1)) = 5))
      ℓ = .undecoded) = ∅ := by
  obtain ⟨-, -, -, -, -, hexact⟩ :=
    exact_dd_decoding_ppolMatrix (S := {0, 6}) rfl fanoD_perfect (by decide) rfl (by decide)
  exact (hexact _ (by decide)).2

end Domains.Biology.Epidemiology.ProjectivePlanePooling.Tests
