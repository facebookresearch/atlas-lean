/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.CellSampling

/-!
# Cell-sampling tests
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

-- A write followed by a read of another cell probes both addresses once each.
example :
    let program : Program 3 2 (BitVec 2) := .write 0 1 (.read 2 fun word => .pure word)
    program.probedAddresses (fun _ => 0) = {0, 2} := by
  decide +kernel

-- Repeated probes of one cell count once as addresses but twice as probes.
example :
    let program : Program 2 1 (BitVec 1) := .read 1 fun _ => .read 1 fun word => .pure word
    (program.probedAddresses (fun _ => 0)).card = 1 ∧ (program.run (fun _ => 0)).probes = 2 := by
  decide +kernel

-- The read branch depends on the memory, so the probed set does too.
example :
    let program : Program 3 1 Bool :=
      .read 0 fun word => if word = 0 then .pure true else .read 1 fun _ => .pure false
    program.probedAddresses (fun _ => 0) = {0} ∧ program.probedAddresses (fun _ => 1) = {0, 1} := by
  decide +kernel

-- Of the six 2-element subsets of 4 addresses, three contain address 0.
example : (((Finset.univ : Finset (Fin 4)).powersetCard 2).filter fun C => {0} ⊆ C).card = 3 := by
  rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by decide)]
  rfl

-- With query time zero and an empty sample, every query is captured.
example {D Q A : Type} [Fintype Q] (f : D × Q → A) (S w : Nat)
    (dataStructure : staticCellProbeStructure D Q A f S w 0) (d : D) :
    ∃ C : Finset (Fin S), C.card = 0 ∧
      (Fintype.card Q : ℝ) ≤
        ((capturedQueries dataStructure.val.2 (dataStructure.val.1 d) C).card : ℝ) := by
  obtain ⟨-, -, C, hC, hbound, -⟩ := cellSampling f S w 0 0 dataStructure d le_rfl (Nat.zero_le S)
  exact ⟨C, hC, by simpa using hbound⟩

-- A captured query answers correctly from any memory that agrees on the sample.
example {D Q A : Type} [Fintype Q] (f : D × Q → A) (S w t Δ : Nat)
    (dataStructure : staticCellProbeStructure D Q A f S w t) (d : D)
    (hΔ_lower : 2 * t ≤ Δ) (hΔ_upper : Δ ≤ S) :
    ∃ C : Finset (Fin S), C.card = Δ ∧ ∀ q ∈ capturedQueries dataStructure.val.2
        (dataStructure.val.1 d) C, ∀ memory : Memory S w,
          (∀ address ∈ C, memory address = dataStructure.val.1 d address) →
            ((dataStructure.val.2 q).run memory).result = f (d, q) := by
  obtain ⟨-, -, C, hC, -, hcorrect⟩ := cellSampling f S w t Δ dataStructure d hΔ_lower hΔ_upper
  exact ⟨C, hC, hcorrect⟩

/-- info: 'Cslib.Algorithms.Lean.CellProbe.cellSampling' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cellSampling

end Cslib.Algorithms.Lean.CellProbe
