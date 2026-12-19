/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.CommunicationComplexity.NonnegativeRankCover

open Cslib.CommunicationComplexity

open MathlibExt.Computability.CommunicationComplexity Cslib.MachineLearning.NMF

-- Rank zero leaves no rectangle to cover a one-entry.
example {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool)
    (h : nonnegRank (Protocol.commMatrix ℝ f) = 0) (x : X) (y : Y) : f x y = false := by
  obtain ⟨R, hr⟩ := exists_rectangle_cover_nonnegRank f
  cases e : f x y with
  | false => rfl
  | true =>
    obtain ⟨i, _⟩ := (hr x y).mp e
    have := i.isLt
    omega
