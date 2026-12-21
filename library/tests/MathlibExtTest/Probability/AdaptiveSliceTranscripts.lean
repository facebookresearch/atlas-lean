/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AdaptiveSliceTranscripts
import Mathlib.Tactic

/-! # Arrival-order information is not extra evidence on a uniform slice

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §2.3.1, Proposition 2.25, pp. 24–25, permits adaptive queries. The two-slice tests here use an exact finite distribution rather than the adversarial completions of that proof. -/

open Finset ProbabilityTheory.AdaptiveSliceTranscripts

namespace AdaptiveSliceTranscriptsTest

-- Probe index zero, then either the first remaining site or the last one, depending on
-- the observed bit. Thus a fixed transcript identifies the queried sites, but the plan
-- does not fix both sites before reading the first answer.
private def branch : Plan 3 2 :=
  .ask 0 fun result ↦ .ask (if result then 3 else 0) fun _ ↦ .stop

example : (split branch (![true,false,false,false,true] : Word 5)).1 = ![true,true] ∧
    (split branch (![false,false,false,false,true] : Word 5)).1 = ![false,false] := by
  decide +kernel

-- Five tables on each slice, priors one half. Just the transcripts 01 and 10 overlap,
-- with one completion from each side. The optimal two-probe error is exactly one fifth.
example (P : Plan 3 2) :
    (∀ d, (∀ z, 0 ≤ d z ∧ d z ≤ 1) → (1:ℝ)/5 ≤ risk P 1 4 (1/10) (1/10) d) ∧
      ∃ d : Word 2 → ℝ, risk P 1 4 (1/10) (1/10) d = 1/5 := by
  have H := optimal P 1 4 (1/10) (1/10)
  dsimp only at H
  have V : (∑ j ∈ range (2+1), ((2:ℕ).choose j : ℝ)*
      min (1/10 * (ways 3 1 j : ℝ)) (1/10 * (ways 3 4 j : ℝ))) = 1/5 := by
    norm_num [Finset.sum_range_succ,ways,Nat.choose]
  rw [V] at H; exact ⟨H.1,_,H.2⟩

-- At the boundary two queries cannot separate the slices, whereas three always can.
example (P : Plan 3 2) : ∃ x y : Word 5, weight x = 1 ∧ weight y = 4 ∧
    (split P x).1 = (split P y).1 := by
  by_contra! h
  apply (by decide : ¬1 + 3 < 4); apply (separated P (by decide) (by decide)).mp
  rintro ⟨x,y,X,Y,S⟩; exact h x y X Y S

example (P : Plan 2 3) : ¬∃ x y : Word 5, weight x = 1 ∧ weight y = 4 ∧
    (split P x).1 = (split P y).1 := (separated P (by decide) (by decide)).mpr (by decide)

end AdaptiveSliceTranscriptsTest
