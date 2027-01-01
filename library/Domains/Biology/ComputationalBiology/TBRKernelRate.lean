/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelShadowTest
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Distributing three units per outside edge

All rates are doubled. A pair facing a pair receives three half-units. A triple takes
all six. At a singleton part the two trees share eight half-units, favouring the tree
opposite an end pair. Thus a singleton does not need to borrow from any other part.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {S D E C A B : Finset X} {x a b : X}

def Gate (T T' : UnrootedBinaryTree X) (S : Finset X) : Prop := ∃ a b, PairGate T' T S a b

def EndAt (T T' : UnrootedBinaryTree X) (x : X) : Prop := ∃ a b, EndPair T T' x a b

open Classical in
noncomputable def singleRate (T T' : UnrootedBinaryTree X) (x : X) : ℕ :=
  if EndAt T T' x then 2 else if EndAt T' T x then 6 else 4

open Classical in
noncomputable def interiorRate (T T' : UnrootedBinaryTree X) (S : Finset X) : ℕ :=
  if Heavy T T' S then 6 else if Heavy T T' Sᶜ then 0 else
    if Gate T T' S then (if Gate T T' Sᶜ then 3 else 4)
    else if Gate T T' Sᶜ then 2 else 3

open Classical in
noncomputable def rate (T T' : UnrootedBinaryTree X) (S : Finset X) : ℕ :=
  if Sᶜ.card = 1 then ∑ x ∈ Sᶜ, singleRate T T' x
  else if S.card = 1 then 6 - ∑ x ∈ S, singleRate T T' x
  else interiorRate T T' S

theorem singleRate_le (T T' : UnrootedBinaryTree X) (x : X) : singleRate T T' x ≤ 6 := by
  unfold singleRate
  split_ifs <;> decide

theorem Reduced.singleRate_sum (h : Reduced T T') (hX : 5 < Fintype.card X) (x : X) :
    singleRate T T' x + singleRate T' T x = 8 := by
  have hn : EndAt T T' x → ¬ EndAt T' T x := by
    rintro ⟨a, b, g⟩ ⟨c, d, g'⟩
    exact h.double x a b c d ⟨g, g', g.disjoint hX h.cherry g'⟩
  unfold singleRate
  split_ifs <;> first | decide | exact (hn (by assumption) (by assumption)).elim

theorem rate_at_leaf (hX : 3 < Fintype.card X) (T T' : UnrootedBinaryTree X) (x : X) :
    rate T T' {x} = 6 - singleRate T T' x := by
  have h : ({x} : Finset X)ᶜ.card ≠ 1 := by rw [Finset.card_compl, Finset.card_singleton]; omega
  simp [rate, h]

theorem rate_at_singleton (T T' : UnrootedBinaryTree X) (x : X) :
    rate T T' {x}ᶜ = singleRate T T' x := by simp [rate]

theorem Heavy.rate_eq (h : Heavy T T' S) (hn : BasicReduced T T') : rate T T' S = 6 := by
  have hc : S.card ≠ 1 := by
    intro he
    have h₁ := h.other hn
    simp [demand, he] at h₁
  have hd : 3 ≤ Sᶜ.card := by obtain ⟨_, _, _, hh⟩ := h; exact hh.many
  simp [rate, hc, show Sᶜ.card ≠ 1 by omega, interiorRate, h]

theorem rate_pair (hX : 3 < Fintype.card X) (hn : BasicReduced T T') (S : Finset X) :
    rate T T' S + rate T T' Sᶜ = 6 := by
  by_cases hs : S.card = 1
  · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hs
    rw [rate_at_leaf hX, rate_at_singleton, Nat.sub_add_cancel (singleRate_le _ _ _)]
  by_cases hs' : Sᶜ.card = 1
  · obtain ⟨z, he⟩ := Finset.card_eq_one.mp hs'
    have he' : S = {z}ᶜ := by rw [← he, compl_compl]
    rw [he, he', rate_at_leaf hX, rate_at_singleton, Nat.add_sub_of_le (singleRate_le _ _ _)]
  have bad : Heavy T T' S → Heavy T T' Sᶜ → False := by
    rintro h ⟨a, b, c, h'⟩
    exact h.no_pair hn.guard' ⟨a, b, h'.gate⟩
  simp only [rate, hs, hs', compl_compl, ↓reduceIte]
  unfold interiorRate
  by_cases h : Heavy T T' S
  · have hh : ¬ Heavy T T' Sᶜ := bad h
    simp [h, hh]
  by_cases h' : Heavy T T' Sᶜ
  · simp [h, h']
  by_cases g : Gate T T' S <;> by_cases g' : Gate T T' Sᶜ <;> simp [h, h', g, g']

theorem rate_le (hX : 3 < Fintype.card X) (hn : BasicReduced T T') (S : Finset X) :
    rate T T' S ≤ 6 := by have := rate_pair hX hn S; omega

theorem PairGate.payment (h : PairGate T' T S a b) (hn : BasicReduced T T')
    (hX : 3 < Fintype.card X) :
    4 ≤ rate T T' S ∨ (rate T T' S = 3 ∧ Gate T T' Sᶜ) := by
  have hg : Gate T T' S := ⟨a, b, h⟩
  have hrev : ¬ Heavy T T' Sᶜ := by
    intro he
    apply he.no_pair hn.guard'
    simpa only [compl_compl] using (show ∃ a b, PairGate T' T S a b from hg)
  have hne : Sᶜ.card ≠ 1 := by
    have ha := Finset.mem_compl.mpr h.ha
    have hb := Finset.mem_compl.mpr (show b ∉ S from fun e => h.hb (Finset.mem_insert_of_mem e))
    have hab : a ≠ b := fun e => h.hb (by simp [e])
    have := Finset.one_lt_card_iff.mpr ⟨a, b, ha, hb, hab⟩
    omega
  by_cases he : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp he
    have he' : EndAt T T' x := ⟨a, b, h.endPair hX⟩
    left
    rw [rate_at_leaf hX]
    simp [singleRate, he']
  simp only [rate, hne, he, ↓reduceIte, interiorRate, hrev, hg]
  split_ifs <;> first | exact .inl (by decide) | exact .inr ⟨rfl, by assumption⟩

theorem rate_short (hX : 3 < Fintype.card X)
    (h : rate T T' S < 2) (hc : 2 < Sᶜ.card) :
    Heavy T T' Sᶜ ∨ ∃ x, S = {x} ∧ EndAt T' T x := by
  by_cases he : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp he
    right
    refine ⟨x, rfl, ?_⟩
    rw [rate_at_leaf hX] at h
    by_contra hno
    unfold singleRate at h
    split_ifs at h <;> omega
  by_contra hn'
  have hr : ¬ Heavy T T' Sᶜ := fun hh => hn' (.inl hh)
  simp only [rate, he, show Sᶜ.card ≠ 1 by omega, ↓reduceIte, interiorRate, hr] at h
  split_ifs at h <;> omega

end WantedExt.Biology.TBRKernelWanted.Kernel
