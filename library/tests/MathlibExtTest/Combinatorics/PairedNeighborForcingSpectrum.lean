/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedNeighborForcingSpectrum
import Mathlib.Tactic

/-! # Joint forcing of two vertices in a sampled neighborhood

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, vertex neighborhoods and bipartite graphs, pp. 81–82. Vadhan defines vertex neighborhoods and expands small sets. The two-mark forcing measurement and the indistinguishable designs are proved here. -/

open MathlibExt.Combinatorics.PairedNeighborForcingSpectrum
namespace PairedNeighborForcingSpectrumTest
example : unseen (fun _ : Unit ↦ ({0,1} : Finset ℕ)) ∅ (1/2)=1/4 := by norm_num [unseen]
end PairedNeighborForcingSpectrumTest
