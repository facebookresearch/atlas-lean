/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DelayedKuramoto.LinearStability

/-!
# Checks for the linear stability of the delayed Kuramoto network

The hypotheses are satisfiable: two oscillators coupled to each other without self-coupling,
with zero delays, gain $1$ and natural frequency $1$, have the synchronized state
$\theta_i(t) = t$, and $\cos(1 \cdot 0) = 1 > 0$ on both connections.
-/

namespace DomainsTest.Biology.Neuroscience.DelayedKuramoto.LinearStability

open Domains.Biology.Neuroscience.DelayedKuramoto

/-- Two oscillators, each coupled to the other, with zero delays. -/
private noncomputable def pair : Network 2 :=
  ⟨1, 1, one_pos, fun i => Finset.univ.erase i, fun _ _ => 0⟩

example : ∀ z : ℂ, (pair.characteristicMatrix 1 z).det = 0 → z ≠ 0 → z.re < 0 :=
  pair.re_neg_of_det_characteristicMatrix_eq_zero le_rfl (fun i => Finset.notMem_erase i _)
    ((pair.isSolution_inPhase_iff 1 0).2 fun i => by simp [Network.rowFrequency, pair])
    (fun i j _ => by simp [pair])

end DomainsTest.Biology.Neuroscience.DelayedKuramoto.LinearStability
