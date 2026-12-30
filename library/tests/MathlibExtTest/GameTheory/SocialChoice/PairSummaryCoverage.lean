/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PairSummaryCoverage
import Mathlib.Tactic

open MathlibExt.GameTheory.PairSummaryCoverage

example (p : Fin 64 → ℕ) : tally p (fun _ => false)=0 := by simp [tally]
