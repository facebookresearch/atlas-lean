/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StoppedCoinTranscripts
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MathlibExt.Computability.CommunicationComplexity

example (p q : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :=
  stopped_coin_transcripts (.alice (fun _ => true) (.output false)
    (.bob (fun _ => true) (.output true) (.output false))) p q hp hq
