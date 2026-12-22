/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FaultDetectionDirectedGraphsMemNP

/-! # Fault detection: membership and the isolated-vertex budget -/

namespace CSLibExtTest.Complexity.NPComplete.FaultDetectionDirectedGraphsMemNP

open MetaMathlibExt.Complexity.NPComplete.FaultDetectionDirectedGraphs

example : faultDetectionDirectedGraphsDec ∈ Cslib.Complexity.NP :=
  faultDetectionDirectedGraphs_mem_NP

-- On an empty arc list the sparse certificate omits every vertex. Each vertex still costs
-- exactly one test, even though the vertex count is given in binary.
example (n K : ℕ) : FaultDetectionDirectedGraphsFeasible (n, [], K) ↔ n ≤ K := by
  let D := (Finset.univ : Finset (Fin n)).image (fun v => (v, v))
  have size : D.card = n := by
    unfold D
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  constructor
  · rintro ⟨T, ht, -, hc⟩
    have sub : D ⊆ T := by
      intro p hp
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := hc v
      rcases ha.cases_tail with h | ⟨_, -, bad⟩
      · rcases hb.cases_head with h' | ⟨_, bad, -⟩
        · change v = a at h
          change v = b at h'
          rwa [← h, ← h'] at hab
        · exact (List.not_mem_nil bad).elim
      · exact (List.not_mem_nil bad).elim
    exact size ▸ (Finset.card_le_card sub).trans ht
  · intro h
    refine ⟨D, size.le.trans h, fun p _ => ⟨fun _ => List.not_mem_nil, fun _ => List.not_mem_nil⟩,
      fun v => ⟨(v, v), Finset.mem_image_of_mem _ (Finset.mem_univ v), .refl, .refl⟩⟩

end CSLibExtTest.Complexity.NPComplete.FaultDetectionDirectedGraphsMemNP
