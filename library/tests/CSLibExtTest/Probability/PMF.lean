/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.PMF

namespace CSLibExtTest.Probability.PMF

open Cslib.Probability.PMF

-- With no coordinates the empty family is the unique outcome, with probability one.
example : ∃ μ : PMF (Fin 0 → ℕ), ∀ x, μ x = 1 := by
  obtain ⟨μ, mass, _⟩ := uniformPiFinset (fun _ : Fin 0 ↦ ({0} : Finset ℕ)) (by simp)
  exact ⟨μ, fun x ↦ by simpa using mass x⟩

-- The outcomes need not live in a common alphabet: use a different finite type for
-- each coordinate and exclude its last element. Support is exactly the product set.
example : ∃ μ : PMF ((i : Fin 4) → Fin (i.val + 2)),
    ∀ a, a ∈ μ.support ↔ ∀ i, a i ≠ Fin.last (i.val + 1) := by
  classical
  let s := fun i : Fin 4 ↦ Finset.univ.erase (Fin.last (i.val + 1))
  have ne (i) : (s i).Nonempty := by
    refine ⟨0, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro eq; have bad := congrArg Fin.val eq; change 0 = i.val + 1 at bad; omega
  obtain ⟨μ, _, supp⟩ := uniformPiFinset s ne
  exact ⟨μ, fun a ↦ by simpa [s] using supp a⟩

end CSLibExtTest.Probability.PMF
