/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DCJMedian.Canonicality

/-!
# Tests for four-block DCJ canonicality

Focused tests covering the degenerate `m = 0` case and concrete `m = 1` instances for
`CSLibExt.Complexity.NPComplete.DCJMedian.Canonicality`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal

-- Degenerate case `m = 0`: zero genes, zero blocks, budget zero.
example : dcjPot (pi1Graph 0) (canonGraph (m := 0) Fin.elim0) +
    dcjPot (pi2Graph 0) (canonGraph (m := 0) Fin.elim0) = 0 :=
  dcjPot_pi1_add_pi2_canonGraph (m := 0) Fin.elim0

example : DCJMedianFeasible ([], [], [], [], 0) := by
  have hiff := dcjMedianFeasible_iff_cycles (m := 0) (k := 0) (by decide)
    (inst := ([], [], [], [], 0)) rfl
    (by ext u; exact u.elim0)
    (by ext u; exact u.elim0)
    (isPerfectGenome_pi1Graph 0)
    (by ext u; exact u.elim0)
    rfl
  exact hiff.2 ⟨Fin.elim0, Nat.zero_le _⟩

-- Concrete `m = 1` case: `canonGraph` reproduces `pi1Graph 1` and `pi2Graph 1`.
example : canonGraph (m := 1) (fun _ => false) = pi1Graph 1 := by
  ext u v
  change (u.val / 4 = v.val / 4 ∧ (u.val / 2 = v.val / 2 ∧ u ≠ v)) ↔
    (u.val / 2 = v.val / 2 ∧ u ≠ v)
  constructor
  · exact And.right
  · intro h; exact ⟨by omega, h⟩

example : canonGraph (m := 1) (fun _ => true) = pi2Graph 1 := by
  ext u v
  rfl

example : dcjPot (pi1Graph 1) (canonGraph (m := 1) (fun _ => false)) +
    dcjPot (pi2Graph 1) (canonGraph (m := 1) (fun _ => false)) = 6 :=
  dcjPot_pi1_add_pi2_canonGraph (m := 1) (fun _ => false)

-- Concrete `m = 1` instance with `P₃ = pi1Graph 1`: feasible for `k = 2` (budget `1`),
-- infeasible for `k = 3` (budget `0`).
private abbrev oneBlockInst (K : ℕ) : DCJMedianInstance :=
  ([true, true], [(0, 1), (2, 3)], [(0, 3), (1, 2)], [(0, 1), (2, 3)], K)

private theorem oneBlock_pi1 (K : ℕ) :
    genome (oneBlockInst K) (oneBlockInst K).2.1 = pi1Graph 1 := by
  ext u v
  have hu : u.val < 4 := u.isLt
  have hv : v.val < 4 := v.isLt
  change (u ≠ v ∧ (((u.val, v.val) ∈ [(0, 1), (2, 3)]) ∨ ((v.val, u.val) ∈ [(0, 1), (2, 3)]))) ↔
    (u.val / 2 = v.val / 2 ∧ u ≠ v)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, ne_eq, Fin.ext_iff]
  omega

private theorem oneBlock_pi2 (K : ℕ) :
    genome (oneBlockInst K) (oneBlockInst K).2.2.1 = pi2Graph 1 := by
  ext u v
  have hu : u.val < 4 := u.isLt
  have hv : v.val < 4 := v.isLt
  change (u ≠ v ∧ (((u.val, v.val) ∈ [(0, 3), (1, 2)]) ∨ ((v.val, u.val) ∈ [(0, 3), (1, 2)]))) ↔
    (u.val / 4 = v.val / 4 ∧ u.val % 4 + v.val % 4 = 3)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, ne_eq, Fin.ext_iff]
  omega

example : DCJMedianFeasible (oneBlockInst 1) := by
  classical
  have hiff := dcjMedianFeasible_iff_cycles (m := 1) (k := 2) (by decide)
    (inst := oneBlockInst 1) rfl (oneBlock_pi1 1) (oneBlock_pi2 1)
    (isPerfectGenome_pi1Graph 1) (oneBlock_pi1 1) rfl
  refine hiff.2 ⟨fun _ => false, ?_⟩
  have hcanon : canonGraph (m := 1) (fun _ => false) = pi1Graph 1 := by
    ext u v
    change (u.val / 4 = v.val / 4 ∧ (u.val / 2 = v.val / 2 ∧ u ≠ v)) ↔
      (u.val / 2 = v.val / 2 ∧ u ≠ v)
    exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
  rw [hcanon, sup_idem]
  have hne : (pi1Graph 1).connectedComponentMk ⟨0, by decide⟩ ≠
      (pi1Graph 1).connectedComponentMk ⟨2, by decide⟩ := by
    intro heq
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.1 heq
    have hinv : ∀ {u v : Fin 4}, (pi1Graph 1).Walk u v → u.val / 2 = v.val / 2 := by
      intro u v w
      induction w with
      | nil => rfl
      | cons h _ ih => exact h.1.trans ih
    have := hinv w
    dsimp only at this
    omega
  let : Fintype (pi1Graph 1).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hsub : ({(pi1Graph 1).connectedComponentMk ⟨0, by decide⟩,
      (pi1Graph 1).connectedComponentMk ⟨2, by decide⟩} :
      Finset (pi1Graph 1).ConnectedComponent) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, Finset.card_univ] at hcard
  exact hcard

example : ¬ DCJMedianFeasible (oneBlockInst 0) := by
  have hiff := dcjMedianFeasible_iff_cycles (m := 1) (k := 3) (by decide)
    (inst := oneBlockInst 0) rfl (oneBlock_pi1 0) (oneBlock_pi2 0)
    (isPerfectGenome_pi1Graph 1) (oneBlock_pi1 0) rfl
  rw [hiff]
  rintro ⟨x, hx⟩
  have hpot := dcjPot_of_perfect (isPerfectGenome_pi1Graph 1) (isPerfectGenome_canonGraph x)
  obtain ⟨d, hd, -, -⟩ :=
    WantedExt.Biology.ComputationalBiology.DCJDistanceWanted.dcj_distance
      (pi1Graph 1) (canonGraph x) (isPerfectGenome_pi1Graph 1).1 (isPerfectGenome_canonGraph x).1
  unfold dcjPot at hpot
  omega

-- Canonicalization from the all-telomere genome `⊥` on `m = 1`.
example : ∃ x : Fin 1 → Bool,
    dcjPot (⊥ : SimpleGraph (Fin (2 * (2 * 1)))) (pi1Graph 1) +
      dcjPot ⊥ (pi2Graph 1) + dcjPot ⊥ (pi1Graph 1) ≤
    dcjPot (canonGraph x) (pi1Graph 1) + dcjPot (canonGraph x) (pi2Graph 1) +
      dcjPot (canonGraph x) (pi1Graph 1) :=
  exists_canonGraph_pot_ge (fun _ _ _ h => h.elim) (isPerfectGenome_pi1Graph 1).1

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal
