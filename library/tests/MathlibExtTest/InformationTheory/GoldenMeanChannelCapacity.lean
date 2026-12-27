/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GoldenMeanChannelCapacity

open InformationTheory Finset

-- There are five legal three-symbol words, with neither endpoint constrained.
example : (univ.filter fun w : Fin 3 → Bool =>
    (List.ofFn w).IsChain (fun a b => ¬(a = true ∧ b = true))).card = 5 :=
  (golden_mean_channel_capacity.1 3).trans (by decide)
