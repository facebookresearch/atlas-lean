/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestDummy
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Closest Cycle Computation -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm MetaMathlibExt

-- A bounded pointer walk suffices even when the order of the entire
-- permutation greatly exceeds the number of symbols.
def orbitPrefix {n : ℕ} (p : Perm (Fin n)) (i : Fin n) : List (Fin n) :=
  (List.range n).map fun j => (p ^ j) i

lemma mem_orbitPrefix {n : ℕ} (p : Perm (Fin n)) (i j : Fin n) :
    j ∈ orbitPrefix p i ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨t, _, ht⟩ := List.mem_map.mp h
    exact ⟨(t : ℤ), by simpa only [zpow_natCast] using ht⟩
  · intro h
    obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
    have hper : i ∈ Function.periodicPts (p : Fin n → Fin n) := by
      rw [Function.injective_iff_periodicPts_eq_univ.mp p.injective]
      exact Set.mem_univ i
    have hm := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hn : Function.minimalPeriod (p : Fin n → Fin n) i ≤ n := by
      simpa only [Fintype.card_fin] using
        (Function.minimalPeriod_le_card (f := (p : Fin n → Fin n)) (x := i))
    refine List.mem_map.mpr ⟨t % Function.minimalPeriod (p : Fin n → Fin n) i,
      List.mem_range.mpr ((Nat.mod_lt _ hm).trans_le hn), ?_⟩
    simp only [Equiv.Perm.coe_pow] at ht ⊢
    exact (Function.iterate_mod_minimalPeriod_eq (n := t)).trans ht

-- Count the least label of each orbit rather than constructing equivalence
-- classes or a noncomputable quotient enumeration in the executable code.
def cycleHeads {n : ℕ} (p : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (orbitPrefix p i).all (fun j => decide (i ≤ j))

lemma mem_cycleHeads {n : ℕ} (p : Perm (Fin n)) (i : Fin n) :
    i ∈ cycleHeads p ↔ ∀ j, p.SameCycle i j → i ≤ j := by
  simp only [cycleHeads, Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true,
    mem_orbitPrefix, decide_eq_true_eq]

lemma card_cycleHeads {n : ℕ} (p : Perm (Fin n)) :
    (cycleHeads p).card = cycleQuotientCount p := by
  classical
  let target := Quotient (SameCycle.setoid p)
  let f : (cycleHeads p) → target := fun i => Quotient.mk _ i.val
  have hi : Function.Injective f := by
    intro i j h
    have hs : p.SameCycle i.val j.val := Quotient.exact h
    have h₁ := (mem_cycleHeads p i.val).mp i.property j.val hs
    have h₂ := (mem_cycleHeads p j.val).mp j.property i.val hs.symm
    exact Subtype.ext (le_antisymm h₁ h₂)
  have hs : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn q ?_
    intro i
    let orbit := (orbitPrefix p i).toFinset
    have hne : orbit.Nonempty := ⟨i, List.mem_toFinset.mpr ((mem_orbitPrefix p i i).mpr
      (SameCycle.refl p i))⟩
    let j := orbit.min' hne
    have hjm : j ∈ orbit := Finset.min'_mem _ _
    have hj : p.SameCycle i j := (mem_orbitPrefix p i j).mp (List.mem_toFinset.mp hjm)
    have hg : j ∈ cycleHeads p := (mem_cycleHeads p j).mpr fun t ht =>
      Finset.min'_le _ _ (List.mem_toFinset.mpr ((mem_orbitPrefix p i t).mpr (hj.trans ht)))
    exact ⟨⟨j,hg⟩, Quotient.sound hj.symm⟩
  have h := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  change (cycleHeads p).card = Nat.card target
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h

def executableMoveCount {n : ℕ} (p : Perm (Fin n)) : ℕ := n - (cycleHeads p).card

lemma executableMoveCount_eq {n : ℕ} (p : Perm (Fin n)) : executableMoveCount p = moveCount p := by
  unfold executableMoveCount moveCount
  rw [card_cycleHeads,Fintype.card_fin]

end Cslib.Complexity.PermutationConsensus.ClosestSearch
