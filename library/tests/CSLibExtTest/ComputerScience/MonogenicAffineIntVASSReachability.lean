/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MonogenicAffineIntVASSReachability

/-!
# Undecidable monogenic reachability tests

The fixed witness has a counter and a nonnegative matrix whose monoid contains every
transition matrix. It rules out decidability for all systems satisfying those restrictions.
-/

namespace CSLibExtTest.ComputerScience.MonogenicAffineIntVASSReachability

open Cslib.AffineIntVASS

example : ∃ (d q : ℕ) (T : Finset (Transition d q)), Nonempty (Fin d) ∧
    (∃ A : Matrix (Fin d) (Fin d) ℤ, (∀ i j, 0 ≤ A i j) ∧
      ∀ t ∈ T, t.matrix ∈ Submonoid.closure {A}) ∧
    ¬ Cslib.Decidability.TM2Decidable
      (fun c : Configuration d q × Configuration d q => Reachable T c.1 c.2) := by
  obtain ⟨d, q, T, hd, ⟨A, hA, hT⟩, h⟩ := monogenic_reachability_undecidable
  exact ⟨d, q, T, ⟨⟨0, hd⟩⟩, ⟨A, hA, fun t ht =>
    hT (Submonoid.subset_closure ⟨t, ht, rfl⟩)⟩, h⟩

example : ¬ ∀ {d q : ℕ} (T : Finset (Transition d q)), 0 < d → IsMonogenic T →
    Cslib.Decidability.TM2Decidable
      (fun c : Configuration d q × Configuration d q => Reachable T c.1 c.2) := by
  intro h
  obtain ⟨_, _, T, hd, hT, hundecidable⟩ := monogenic_reachability_undecidable
  exact hundecidable (h T hd hT)

end CSLibExtTest.ComputerScience.MonogenicAffineIntVASSReachability
