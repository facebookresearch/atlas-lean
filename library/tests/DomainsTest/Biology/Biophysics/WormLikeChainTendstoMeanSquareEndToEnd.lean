/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.WormLikeChainTendstoMeanSquareEndToEnd
import Mathlib.Tactic.NormNum

/-!
# Tests of the worm-like chain rod and coil limits

The examples specialize
`Domains.Biology.Biophysics.WormLikeChainTendstoMeanSquareEndToEnd.tendsto_meanSquareEndToEnd` to persistence
length `2`, expanding the mean-square distance and checking both normalizations.

Sources: O. Kratky and G. Porod, "Röntgenuntersuchung gelöster Fadenmoleküle", Recl. Trav.
Chim. Pays-Bas 68 (1949) 1106–1122; the derivation as stated in A. Tokmakoff, *Concepts in
Biophysical Chemistry* (open textbook, University of Chicago), Section 9.2.
-/

namespace DomainsTest.Biology.Biophysics.WormLikeChainTendstoMeanSquareEndToEnd

open Filter Topology
open WantedExt.Biology.Biophysics.WormLikeChainWanted
open Domains.Biology.Biophysics.WormLikeChainTendstoMeanSquareEndToEnd

example : Tendsto (fun L : ℝ => (4 * L - 8 * (1 - Real.exp (-L / 2))) / L ^ 2)
    (𝓝[>] 0) (𝓝 1) := by
  convert (tendsto_meanSquareEndToEnd 2 (by norm_num)).1 using 1
  norm_num [meanSquareEndToEnd]

example : Tendsto (fun L : ℝ => (4 * L - 8 * (1 - Real.exp (-L / 2))) / (4 * L))
    atTop (𝓝 1) := by
  convert (tendsto_meanSquareEndToEnd 2 (by norm_num)).2 using 1
  norm_num [meanSquareEndToEnd]

end DomainsTest.Biology.Biophysics.WormLikeChainTendstoMeanSquareEndToEnd
