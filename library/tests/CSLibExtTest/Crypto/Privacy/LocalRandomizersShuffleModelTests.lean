/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Privacy.LocalRandomizersShuffleModel

/-! # Tests for local randomizers and the shuffle model -/

namespace Cslib.Crypto.Privacy

-- One user who reports their input as a single message gets that message back unchanged.
example [MeasurableSpace (List Bool)] (x : Fin 1 → Bool) :
    (shuffleModel (fun b => PMF.pure ⟨[b], by simp⟩) 1).val.1 x = PMF.pure [x 0] := by
  let batch (i : Fin 1) : {messages : List Bool // messages ≠ []} := ⟨[x i], by simp⟩
  change (List.ofFnM (m := PMF) (fun i => pure (batch i))).bind _ = _
  rw [List.ofFnM_pure]
  change (PMF.pure [batch 0]).bind _ = _
  rw [PMF.pure_bind]
  change shuffleMessages [x 0] = _
  simp [shuffleMessages, List.ofFn_succ, Fin.eq_zero]
  exact PMF.map_const _ _

end Cslib.Crypto.Privacy
