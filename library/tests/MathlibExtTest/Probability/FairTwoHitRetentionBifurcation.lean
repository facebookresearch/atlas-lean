/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FairTwoHitRetentionBifurcation
import Mathlib.Tactic

/-! # Fair thinning of a two-hit source with two heavy labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), §6.1.2, Definition 6.9, p. 173. Vadhan bounds source atom masses. The selective retention problem with equal single-label marginals and the two support transitions are local. -/

namespace FairTwoHitRetentionBifurcationTest
open MathlibExt.Probability.FairTwoHitRetentionBifurcation

example : ∃ L x y h, fair (n := 4) 1 3 6 L x y h ∧ ∀ i, x i = 0 ∨ y i = 0 := by
  have b := (regimes 2 (by decide) 1 3 (by norm_num) (by norm_num)).2.2
  norm_num at b
  obtain ⟨L,x,y,⟨h,ok⟩,off⟩ := b
  exact ⟨L,x,y,h,ok,off⟩

end FairTwoHitRetentionBifurcationTest
