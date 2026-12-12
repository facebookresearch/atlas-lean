/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PeelableSourceBundleAbstention
import Mathlib.Tactic

/-! # Fair retention on peelable bundles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan describes uniform laws on finite supports. The simultaneous balance and retention criterion for an incidence family is proved here. -/

namespace PeelableSourceBundleAbstentionTest
open MathlibExt.InformationTheory.PeelableSourceBundleAbstention
example : balanced (fun _ : Unit ↦ (Finset.univ : Finset Bool))
    (fun i ↦ if i then 1 else 0) (fun i ↦ if i then 0 else 1) := by
  intro v; cases v; decide
end PeelableSourceBundleAbstentionTest
