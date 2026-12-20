/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FDivergenceChannelProcessing

open InformationTheory

-- A deterministic channel is admissible even when its transition rows have zero entries.
example (p q : PMF Bool) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (h : ∀ x, q x = 0 → p x = 0) :=
  (fDiv_channel_processing p q (fun x => PMF.pure (!x)) hf h).2
