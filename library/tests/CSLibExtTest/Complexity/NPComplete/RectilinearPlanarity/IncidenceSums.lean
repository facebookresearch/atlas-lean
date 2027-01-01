/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.IncidenceSums

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) :
    ∑ e ∈ sides F, (e.src : ℤ) = ∑ l ∈ F.toFinset, ((bases l).map Nat.cast : List ℤ).sum := by
  simpa [bases, Function.comp_def] using h.sum_faces (fun _ e => (e.src : ℤ))

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) {e : Dart}
    (he : e ∈ sides F) : owner F e ≠ owner F e.rev := by
  obtain ⟨hl, a, ha, eq⟩ := owner_spec he
  obtain ⟨_, b, hb, eq'⟩ := owner_spec (h.reverse he)
  intro hn
  rw [← hn] at hb
  exact (h.face _ hl).no_reverse ha hb (by rw [eq, eq'])

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
