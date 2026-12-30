/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.TranspositionOddCycles
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Tactic.Linarith

/-!
# Splitting a cycle with a dummy point

Joining a fixed point to a cycle and then cutting a triple out of that cycle preserves the sum
of odd-cycle weights. The same weights are also invariant under relabeling.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

/-- A fixed point has a singleton orbit. -/
theorem cls_fixed {α : Type*} [Fintype α] {σ : Perm α} {a : α} (h : σ a = a) :
    cls (SameCycle.setoid σ) a = {a} := by
  ext x
  rw [mem_cls, Finset.mem_singleton]
  exact ⟨fun hx => (SameCycle.eq_of_left hx h).symm, fun hx => hx ▸ SameCycle.refl _ _⟩

/-- Three successive points returning to the first form the whole orbit. -/
theorem cls_three {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {x a b : α}
    (hxa : σ x = a) (hab : σ a = b) (hbx : σ b = x) :
    cls (SameCycle.setoid σ) x = {x, a, b} := by
  ext z
  rw [mem_cls]
  change σ.SameCycle x z ↔ _
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ', Perm.mul_apply]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ih ⊢
      rcases ih with he | he | he <;> simp [he, hxa, hab, hbx]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact SameCycle.refl _ _
    · exact ⟨1, by simpa using hxa⟩
    · exact ⟨2, by simpa [pow_two, Perm.mul_apply, hxa] using hab⟩

private theorem join_card_mass {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {u a : α}
    (hd : ¬ σ.SameCycle u a) :
    let τ := swap u a * σ
    let U := (cls (SameCycle.setoid σ) u).card
    let A := (cls (SameCycle.setoid σ) a).card
    let C := (cls (SameCycle.setoid τ) u).card
    C = U + A ∧ oddMass (SameCycle.setoid τ) + oddInd U + oddInd A =
        oddMass (SameCycle.setoid σ) + oddInd C := by
  dsimp only
  have hh := oddMass_sup_swap (s := SameCycle.setoid σ) hd
  rw [← MetaMathlibExt.sameCycle_setoid_swap_mul_of_not_sameCycle hd] at hh
  have clsJoin := cls_sup_swap_of_rel (s := SameCycle.setoid σ) hd (.inl (SameCycle.refl σ u))
  rw [← MetaMathlibExt.sameCycle_setoid_swap_mul_of_not_sameCycle hd] at clsJoin
  have hdisj : Disjoint (cls (SameCycle.setoid σ) u) (cls (SameCycle.setoid σ) a) := by
    rw [Finset.disjoint_left]
    exact fun z hz1 hz2 => hd ((mem_cls.1 hz1 : σ.SameCycle u z).trans (mem_cls.1 hz2).symm)
  rw [clsJoin, Finset.card_union_of_disjoint hdisj]
  exact ⟨rfl, hh⟩

/-- A split using an extra fixed point preserves odd mass relative to the extended permutation. -/
theorem safe_split_mass {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    {u a b y : α} (hn : [u, a, b, y].Nodup) (hfix : σ u = u) (ha : σ a = b) (hb : σ b = y) :
    oddMass (SameCycle.setoid (swap u y * (swap u a * σ))) = oddMass (SameCycle.setoid σ) := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hn
  let ρ := swap u a * σ
  let τ := swap u y * ρ
  have hd : ¬ σ.SameCycle u a := fun h => hn.1.1 ((SameCycle.eq_of_left h hfix))
  obtain ⟨hcard, hmass⟩ := join_card_mass hd
  have hu : ρ u = a := by simp [ρ, Perm.mul_apply, hfix]
  have hρa : ρ a = b := by
    simp [ρ, Perm.mul_apply, ha, swap_apply_def, Ne.symm hn.1.2.1, Ne.symm hn.2.1.1]
  have hρb : ρ b = y := by
    simp [ρ, Perm.mul_apply, hb, swap_apply_def, Ne.symm hn.1.2.2, Ne.symm hn.2.1.2]
  have hτu : τ u = a := by simp [τ, Perm.mul_apply, hu, swap_apply_def, Ne.symm hn.1.1, hn.2.1.2]
  have hτa : τ a = b := by simp [τ, Perm.mul_apply, hρa, swap_apply_def, Ne.symm hn.1.2.1, hn.2.2]
  have hτb : τ b = u := by simp [τ, Perm.mul_apply, hρb]
  have hρuy : ρ.SameCycle u y := ⟨3, by simp [pow_succ', Perm.mul_apply, hu, hρa, hρb]⟩
  have hsep : ¬ τ.SameCycle u y :=
    fun H => (MetaMathlibExt.sameCycle_swap_mul_iff hn.1.2.2).1 H hρuy
  obtain ⟨hcard', hmass'⟩ := join_card_mass hsep
  have hback : swap u y * τ = ρ := swap_mul_self_mul _ _ _
  rw [hback] at hcard' hmass'
  have hthree : (cls (SameCycle.setoid τ) u).card = 3 := by
    rw [cls_three hτu hτa hτb]
    simp [hn.1.1, hn.1.2.1, hn.2.1.1]
  rw [cls_fixed hfix, Finset.card_singleton] at hcard hmass
  rw [hthree] at hcard' hmass'
  change (cls (SameCycle.setoid ρ) u).card = _ at hcard
  have sizes : (cls (SameCycle.setoid σ) a).card = 2 + (cls (SameCycle.setoid τ) y).card := by omega
  have weights : oddInd (cls (SameCycle.setoid σ) a).card =
      oddInd (cls (SameCycle.setoid τ) y).card := by
    simp only [sizes, oddInd, Nat.odd_iff]
    congr 2
    omega
  change oddMass (SameCycle.setoid τ) = _
  change oddMass (SameCycle.setoid ρ) + oddInd 1 + _ =
      _ + oddInd (cls (SameCycle.setoid ρ) u).card at hmass
  rw [show oddInd 1 = 1 by decide, weights] at hmass
  rw [show oddInd 3 = 1 by decide] at hmass'
  linarith

/-- An equivariant injection preserves and reflects membership in a common cycle. -/
theorem sameCycle_iff_of_embed {α β : Type*} [Finite α] [Finite β]
    {σ : Perm α} {τ : Perm β} (e : α ↪ β) (h : ∀ a, τ (e a) = e (σ a)) {x y : α} :
    τ.SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  have iter (k : ℕ) : (τ ^ k) (e x) = e ((σ ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', Perm.mul_apply, ih, h]
  constructor
  · intro hxy
    obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
    exact ⟨k, by simpa only [zpow_natCast] using e.injective ((iter k).symm.trans hk)⟩
  · intro hxy
    obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
    exact ⟨k, by simpa only [zpow_natCast] using (iter k).trans (congrArg e hk)⟩

/-- An equivalence intertwining two permutations preserves their odd mass. -/
theorem oddMass_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {σ : Perm α} {τ : Perm β} (h : ∀ a, τ (e a) = e (σ a)) :
    oddMass (SameCycle.setoid τ) = oddMass (SameCycle.setoid σ) := by
  classical
  have cl (x : α) : cls (SameCycle.setoid τ) (e x) =
      (cls (SameCycle.setoid σ) x).map e.toEmbedding := by
    ext z
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [mem_cls, Finset.mem_map]
    constructor
    · intro hxy
      exact ⟨y, mem_cls.2 ((sameCycle_iff_of_embed e.toEmbedding h).1 hxy), rfl⟩
    · rintro ⟨y', hy', he⟩
      have he' : y' = y := e.injective he
      subst y'
      exact (sameCycle_iff_of_embed e.toEmbedding h).2 (mem_cls.1 hy')
  unfold oddMass
  rw [← e.sum_comp (fun z => oddWeight (cls (SameCycle.setoid τ) z).card)]
  simp only [cl, Finset.card_map]

/-- Adding a fixed point increases odd mass by one. -/
theorem oddMass_option {α : Type*} [Fintype α] (σ : Perm α) :
    oddMass (SameCycle.setoid σ.optionCongr) = oddMass (SameCycle.setoid σ) + 1 := by
  classical
  let e : α ↪ Option α := ⟨some, Option.some_injective _⟩
  have embed (x : α) : σ.optionCongr (e x) = e (σ x) := rfl
  have cl (x : α) : cls (SameCycle.setoid σ.optionCongr) (some x) =
      (cls (SameCycle.setoid σ) x).map e := by
    ext z
    rw [mem_cls, Finset.mem_map]
    cases z with
    | none =>
      constructor
      · intro h
        have hx : some x = none := SameCycle.eq_of_right h (show σ.optionCongr none = none by rfl)
        contradiction
      · rintro ⟨y, _, he⟩
        cases he
    | some y =>
      constructor
      · intro hxy
        exact ⟨y, mem_cls.2 ((sameCycle_iff_of_embed e embed).1 hxy), rfl⟩
      · rintro ⟨y', hy', he⟩
        have he' : y' = y := Option.some.inj he
        subst y'
        exact (sameCycle_iff_of_embed e embed).2 (mem_cls.1 hy')
  unfold oddMass
  rw [Fintype.sum_option, cls_fixed (show σ.optionCongr none = none by rfl)]
  simp [cl, oddWeight, add_comm]

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
