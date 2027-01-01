/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.TranslationInvariantNearestNeighbourHamiltonians

/-! # Boundary bonds and multiplicities for finite lattice Hamiltonians -/

open WantedExt.Physics.LatticeHamiltonian

namespace DomainsTest.Physics.TranslationInvariantNearestNeighbourHamiltonians

-- At the minimum chain length there is no self-interaction, even for a nonzero bond matrix.
example {d : ℕ} (A : OnSiteMatrix d) (B : TwoSiteMatrix d) (s t : Configuration d 1 1) :
    chainHamiltonian 1 A B s t = A (s 0) (t 0) := by
  classical
  have empty (a : Fin 1) : bonds (L := 1) a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    rintro ⟨k, l⟩ h
    have e := (Finset.mem_filter.mp h).2.2.1
    have := (k a).isLt
    have := (l a).isLt
    omega
  simp [chainHamiltonian, hamiltonian, empty, onSite, Finset.univ_unique]
  rfl

-- On a 2 × 2 square the edge across the top row points in direction 0, not direction 1;
-- reversing it does not count a second bond.
example :
    let k : FiniteSite 2 2 := ![0, 1]
    let l : FiniteSite 2 2 := ![1, 1]
    (k, l) ∈ bonds 0 ∧ (k, l) ∉ bonds 1 ∧ (l, k) ∉ bonds 0 := by
  simp [bonds, StatMech.Lattice.hypercubicLattice_adj, position, Fin.sum_univ_two,
    Fin.forall_fin_two]

-- A mismatch at even one spectator site kills the matrix entry, independently of the interaction.
example {d r L : ℕ} (A : TwoSiteMatrix d) (j k l : FiniteSite r L) (s t : Configuration d r L)
    (hk : j ≠ k) (hl : j ≠ l) (hj : s j ≠ t j) : onBond A k l s t = 0 := by
  classical
  simp only [onBond, Finset.prod_boole]
  rw [ite_eq_right (fun h => hj (h j (by simp [hk, hl]))), mul_zero]

-- Repeated negative ground levels come before the positive level and give zero gap.
example :
    let H : OnSiteMatrix 3 := Matrix.diagonal ![2, -1, -1]
    energyLevels H = [-1, -1, 2] ∧ groundEnergy H = -1 ∧ spectralGap H = 0 := by
  let H : OnSiteMatrix 3 := Matrix.diagonal ![2, -1, -1]
  have roots : H.charpoly.roots = Finset.univ.val.map (![2, -1, -1] : Fin 3 → ℂ) := by
    dsimp only [H]
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
  have levels : energyLevels H = [-1, -1, 2] := by
    refine List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE ?_ ?_
    · norm_num [List.sortedLE_iff_pairwise]
    · apply Multiset.coe_eq_coe.mp
      rw [energyLevels, Multiset.sort_eq, roots, Fin.univ_val_map, Multiset.map_coe]
      norm_num [List.ofFn_succ]
      exact List.perm_append_comm (l₁ := [2]) (l₂ := [-1, -1])
  change energyLevels H = _ ∧ groundEnergy H = _ ∧ spectralGap H = _
  simp [spectralGap, groundEnergy, levels]

end DomainsTest.Physics.TranslationInvariantNearestNeighbourHamiltonians
