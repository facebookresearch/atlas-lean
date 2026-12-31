/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Fin
public import MathlibExt.GroupTheory.PermutationCentralizer

open Equiv Equiv.Perm

private theorem card_cycleWreathProd (μ : Multiset ℕ) (hpos : ∀ j ∈ μ, 0 < j) :
    Nat.card ((j : μ.toFinset) →
      (Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
        Perm (Fin (μ.count j.val))) =
      ∏ j ∈ μ.toFinset, j ^ μ.count j * (μ.count j).factorial := by
  have : ∀ j : μ.toFinset, NeZero j.val :=
    fun j => ⟨(hpos j.val (Multiset.mem_toFinset.mp j.2)).ne'⟩
  rw [Nat.card_pi]
  have hfac : ∀ j : μ.toFinset,
      Nat.card ((Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
        Perm (Fin (μ.count j.val))) = j.val ^ μ.count j.val * (μ.count j.val).factorial := by
    intro j
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    simp [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm, ZMod.card]
  simp_rw [hfac]
  exact Finset.prod_coe_sort μ.toFinset fun j => j ^ μ.count j * (μ.count j).factorial

-- Empty type: centralizer is trivial (order 1).
example :
    let g : Perm (Fin 0) := 1
    Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin 0)))) = 1 := by
  dsimp only
  obtain ⟨e⟩ := centralizer_mulEquiv_cycleWreathProducts (1 : Perm (Fin 0))
  rw [Nat.card_congr e.toEquiv,
    card_cycleWreathProd _ (fun _ h => (1 : Perm (Fin 0)).partition.parts_pos h)]
  have hpart : (1 : Perm (Fin 0)).partition.parts = 0 := by simp [partition]
  simp [hpart]

-- Identity on `Fin 3`: centralizer is isomorphic to `S_3` (order 6).
example :
    let g : Perm (Fin 3) := 1
    let μ := g.partition.parts
    Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin 3)))) = 6 ∧
    μ = Multiset.replicate 3 1 := by
  dsimp only
  have hpart : (1 : Perm (Fin 3)).partition.parts = Multiset.replicate 3 1 := by
    simp [partition]
  refine ⟨?_, hpart⟩
  obtain ⟨e⟩ := centralizer_mulEquiv_cycleWreathProducts (1 : Perm (Fin 3))
  rw [Nat.card_congr e.toEquiv,
    card_cycleWreathProd _ (fun _ h => (1 : Perm (Fin 3)).partition.parts_pos h),
    hpart]
  decide

-- Product of two disjoint transpositions in `S_4`: centralizer is `(Z/2Z)^2 ⋊ S_2` (order 8).
example :
    let g : Perm (Fin 4) := swap 0 1 * swap 2 3
    Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin 4)))) = 8 := by
  dsimp only
  set g : Perm (Fin 4) := swap 0 1 * swap 2 3
  obtain ⟨e⟩ := centralizer_mulEquiv_cycleWreathProducts g
  rw [Nat.card_congr e.toEquiv, card_cycleWreathProd _ (fun _ h => g.partition.parts_pos h)]
  have hpart : g.partition.parts = {2, 2} := by
    have hd : Disjoint (swap (0 : Fin 4) 1) (swap 2 3) := by
      rw [disjoint_iff_disjoint_support]
      decide
    have hct : g.cycleType = {2, 2} := by
      rw [show g = swap 0 1 * swap 2 3 from rfl, hd.cycleType_mul,
        IsCycle.cycleType (isCycle_swap (by decide)),
        IsCycle.cycleType (isCycle_swap (by decide))]
      decide
    have hsupp : g.support.card = 4 := by decide
    simp [partition, hct, hsupp]
  rw [hpart]
  decide

-- Mixed cycle type `(3, 1)` in `S_4`: centralizer is `(Z/3Z) × (Z/1Z)` (order 3).
example :
    let g : Perm (Fin 4) := swap 0 1 * swap 1 2
    Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin 4)))) = 3 := by
  dsimp only
  set g : Perm (Fin 4) := swap 0 1 * swap 1 2
  obtain ⟨e⟩ := centralizer_mulEquiv_cycleWreathProducts g
  rw [Nat.card_congr e.toEquiv, card_cycleWreathProd _ (fun _ h => g.partition.parts_pos h)]
  have hct : g.cycleType = {3} := by
    have h3 : g.IsThreeCycle := by
      have : g = swap (1 : Fin 4) 0 * swap 1 2 := by rw [swap_comm (1 : Fin 4) 0]
      rw [this]
      exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    exact h3.cycleType
  have hsupp : g.support.card = 3 := by decide
  have hpart : g.partition.parts = {3, 1} := by
    simp [partition, hct, hsupp]
  rw [hpart]
  decide

-- Non-abelian check on `D_4` (centralizer of `(0 1)(2 3)` in `S_4` is non-commutative).
example :
    let g : Perm (Fin 4) := swap 0 1 * swap 2 3
    ∃ x y : Subgroup.centralizer ({g} : Set (Perm (Fin 4))), x * y ≠ y * x := by
  dsimp only
  set g : Perm (Fin 4) := swap 0 1 * swap 2 3
  refine ⟨⟨swap 0 1, ?_⟩, ⟨swap 0 2 * swap 1 3, ?_⟩, ?_⟩
  · rw [Subgroup.mem_centralizer_singleton_iff]
    change swap 0 1 * g = g * swap 0 1
    decide
  · rw [Subgroup.mem_centralizer_singleton_iff]
    change (swap 0 2 * swap 1 3) * g = g * (swap 0 2 * swap 1 3)
    decide
  · intro h
    have := congrArg (fun p : Subgroup.centralizer ({g} : Set (Perm (Fin 4))) => p.1 0) h
    revert this
    decide
