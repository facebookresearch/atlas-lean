/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.ImperfectRecallMixture

open MathlibExt.GameTheory MathlibExt.GameTheory.ExtensiveFormGame

-- Non-repetition along every play does not suffice for perfect recall.
example : ∃ t : ExtensiveFormGame Unit (fun _ => Bool) (fun _ _ => Bool),
    (∀ l : t.Leaf, ((t.trace () l).map Sigma.fst).Nodup) ∧ ¬ t.PerfectRecall () := by
  obtain ⟨t, _, hn, hd, _⟩ := exists_mixed_not_behavior_without_recall
  exact ⟨t, hd, hn⟩
