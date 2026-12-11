/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FairCondenserAllocation

/-!
# Separating exact-size expansion from quota feasibility

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.3.3, Proposition 6.33, p. 193, tests expansion on sets of exactly
$K$ rows for lossless condensing. The examples here concern allocation on existing edges,
without moving any endpoint; they do not contradict the condenser equivalence.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace FairCondenserAllocationTest

open Finset MathlibExt.InformationTheory.FairCondenserAllocation

/-- **Three rows pass the aggregate and singleton tests, but not Hall's test.** With one slot
per row, the first two rows share their only neighbor, while the last has two other neighbors.
Three distinct outputs exist in total and every row has at least one. The pair of restricted
rows forces exactly one lost slot; an explicit allocation of two slots is feasible.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.33, p. 193, counts a flat source's total neighborhood.
This small quota obstruction concerns subfamilies within a single active set. -/
theorem shared_neighbor :
    let S : Finset (Fin 3) := univ
    let b := fun _ : Fin 3 ↦ 1
    let N := fun i : Fin 3 ↦ if i = 2 then ({1,2} : Finset (Fin 3)) else {0}
    let A := fun i : Fin 3 ↦ if i = 2 then ({1} : Finset (Fin 3)) else if i = 0 then {0} else ∅
    (S.biUnion N).card = (∑ i ∈ S, b i) ∧ (∀ i, b i ≤ (N i).card) ∧ deficit S b N = 1 ∧
      Legal S b N A ∧ (∑ i ∈ S, (A i).card) = 2 ∧
        (∀ B : Fin 3 → Finset (Fin 3), Legal S b N B → (∑ i ∈ S, (B i).card) ≤ 2) ∧
          ¬(∃ B : Fin 3 → Finset (Fin 3), Legal S b N B ∧ ∀ i ∈ S, (B i).card = b i) := by
  intro S b N A
  have hd : deficit S b N = 1 := by decide
  refine ⟨by decide, by decide, hd, ?_, by decide, ?_, ?_⟩
  · constructor
    · decide
    · intro i _ j _ h; revert h; decide +revert
  · simpa only [hd, show (∑ i ∈ S, b i) = 3 by decide] using (maximum S b N).2
  · rw [full_iff]; intro h; have bad := h {0,1} (subset_univ _)
    revert bad; decide

/-- **Discarded labels need not equal unfilled slots.** Each of two rows has two labels.
Both labels of the first row go to zero; the second row reaches one and two. Quotas are two
and one, respectively. The deficit is one slot, but attaining the optimum discards two of the
four original labels. In particular repeated labels cannot fill two distinct slots.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Proposition 6.33, p. 193, uses a bipartite multigraph. This diagnostic
counts original labeled edges retained under nonuniform row quotas and no redirection. -/
theorem parallel_labels :
    let edge (i l : Bool) : Fin 3 := if i then (if l then 2 else 1) else 0
    let N i := univ.image (edge i)
    let b := fun i : Bool ↦ if i then 1 else 2
    deficit univ b N = 1 ∧ ∃ keep : Bool → Finset Bool,
      (∀ i, (keep i).card ≤ b i) ∧
      (∀ i j, ∀ u ∈ keep i, ∀ v ∈ keep j, edge i u = edge j v → i = j ∧ u = v) ∧
      (∑ i, (keep i).card) = 2 ∧ (∑ i, (2 - (keep i).card)) = 2 := by
  intro edge N b; have hd : deficit univ b N = 1 := by decide
  refine ⟨hd, ?_⟩
  change deficit univ b (fun i ↦ univ.image (edge i)) = 1 at hd
  simpa only [hd, mem_univ, true_imp_iff,
    show (∑ i, b i) = 3 by decide, card_univ, Fintype.card_bool] using labeled univ b edge

end FairCondenserAllocationTest
