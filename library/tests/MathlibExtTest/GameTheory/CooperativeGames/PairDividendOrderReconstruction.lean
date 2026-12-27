/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.PairDividendOrderReconstruction
import Mathlib.Tactic

open MathlibExt.GameTheory.PairDividendOrderReconstruction

example : credit (fun _ : Unit => false) (fun _ => true) (fun _ => 3) (fun _ => 0) true=3 := by
  simp [credit]
