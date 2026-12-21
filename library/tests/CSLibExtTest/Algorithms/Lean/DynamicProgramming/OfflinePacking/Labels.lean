/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking.Labels

/-! The original multiplicity is preserved even with duplicate-size and empty bins. -/

namespace Cslib.Algorithms.Lean.OfflinePacking.TestsLabels

open Cslib.Algorithms.Lean.Online.BinPacking in
example {ds : List (List ℕ)} (h : IsPacking [2,2,1] 4 ds) :
    ∃ bs : Bins (Fin 3), Packs ([2,2,1] : List ℕ).get 4 Finset.univ bs ∧ bs.length ≤ ds.length :=
  lift_packing _ _ _ h

end Cslib.Algorithms.Lean.OfflinePacking.TestsLabels
