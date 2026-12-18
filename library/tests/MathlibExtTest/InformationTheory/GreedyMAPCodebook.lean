/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GreedyMAPCodebook

open InformationTheory Finset

-- Binary channels may have likelihood ties; a greedy policy still admits every competitor.
example (W : Bool → PMF Bool) (C : ℕ → Finset Bool) (x : ℕ → Bool) (h0 : C 0 = ∅)
    (h : ∀ i, C (i+1) = insert (x i) (C i)) := greedy_map_codebook W C x h0 h
