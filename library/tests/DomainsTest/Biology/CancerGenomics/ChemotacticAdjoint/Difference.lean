/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Difference

/-!
# Equal fields cancel

Subtract a field solution from itself and check the time-tested combination
in the resulting homogeneous equation.
-/

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ChemotacticAdjoint

example {Ω : Set (E 3)} {D : Data Ω 1} {w : Fields Ω 1} (h : Equations D w) :
    ZeroTerminal 0 D.b (w.dq - w.dq) (D.reaction (w.difference w)) := by
  have he := (h.difference h).q
  have hz : D.combination (w.difference w) = 0 := by simp [Data.combination, Fields.difference]
  rw [hz] at he
  exact he
