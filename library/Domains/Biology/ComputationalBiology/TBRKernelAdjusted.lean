/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelStump

/-!
# The corrected value of an arm

Move one half-unit from a terminal three-leaf side to its opposite end. This cannot
change the value on either side of a common leaf. At the receiving end it covers the
deficit of two facing singleton breaks. At the paying end it costs at most as much as
a single exposed leaf.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N S F G : Finset X} {x : X}

open Classical in
noncomputable def adjusted (T T' : UnrootedBinaryTree X) (D E : Finset X) : ℤ :=
  if Stump T T' D E then -1 else if Stump T T' Dᶜ Eᶜ then 1 else value T T' D E

theorem adjusted_reverse (hX : 9 < Fintype.card X) (T T' : UnrootedBinaryTree X) (D E : Finset X) :
    adjusted T T' Dᶜ Eᶜ = -adjusted T T' D E := by
  have hn : Stump T T' D E → ¬ Stump T T' Dᶜ Eᶜ := by
    intro h₁ h₂
    have := h₁.left
    have hc := h₂.left
    rw [Finset.card_compl] at hc
    omega
  unfold adjusted
  rw [compl_compl,compl_compl,value_reverse]
  split_ifs <;> first | omega | exact (hn (by assumption) (by assumption)).elim

theorem adjusted_flip (ha : Aligned T T' D E) (hn : BasicReduced T T') :
    adjusted T' T E D = adjusted T T' D E := by
  have h : Stump T' T E D ↔ Stump T T' D E := ⟨Stump.flip,Stump.flip⟩
  have h' : Stump T' T Eᶜ Dᶜ ↔ Stump T T' Dᶜ Eᶜ := ⟨Stump.flip,Stump.flip⟩
  unfold adjusted
  rw [value_flip ha hn]
  split_ifs <;> first | rfl | tauto

theorem adjusted_tip (ht : Tip T T' D E x) : adjusted T T' D E = value T T' D E := by
  have h₁ : ¬ Stump T T' D E := fun hh => hh.inside x ht
  have h₂ : ¬ Stump T T' Dᶜ Eᶜ := fun hh => hh.outside x (by simpa using ht)
  simp [adjusted,h₁,h₂]

theorem adjusted_single (hn : BasicReduced T T') (hX : 9 < Fintype.card X) (x : X) :
    adjusted T T' {x} {x} = -11 := by
  rw [adjusted_tip (x := x) (by simp [Tip,ChainCond]), value_single hn.cherry (by omega)]

theorem adjusted_cases (ha : Aligned T T' D E) (hn : BasicReduced T T') :
    adjusted T T' D E = value T T' D E ∨
      value T T' D E = 0 ∧ -1 ≤ adjusted T T' D E ∧ adjusted T T' D E ≤ 1 := by
  unfold adjusted
  split_ifs with h₁ h₂
  · exact .inr ⟨h₁.zero ha hn,le_rfl,by decide⟩
  · have he := h₂.zero ha.compl hn
    rw [value_reverse] at he
    exact .inr ⟨by omega,by decide,le_rfl⟩
  · exact .inl rfl

theorem adjusted_low (ha : Aligned T T' D E) (hn : BasicReduced T T') (hX : 9 < Fintype.card X)
    (hc : ¬ CommonLeaf D E) : -5 ≤ adjusted T T' D E := by
  have := adjusted_cases ha hn
  by_cases hl : value T T' D E < -3
  · have := (value_low (by omega) hn ha hc hl).1; omega
  · omega

theorem adjusted_zero (ha : Aligned T T' D E) (hn : BasicReduced T T')
    (h : ¬ Stump T T' D E) : value T T' D E ≤ adjusted T T' D E := by
  unfold adjusted
  rw [ite_eq_right h]
  split_ifs with h'
  · have he := h'.zero ha.compl hn
    rw [value_reverse] at he
    omega
  · exact le_rfl

theorem Bridge.adjusted_start (h : Bridge T T' S D F G) (hX : 9 < Fintype.card X)
    (hn : BasicReduced T T') (hc : CommonLeaf D F) :
    -6 ≤ adjusted T T' D F + adjusted T T' G Fᶜ + rate T T' S := by
  obtain ⟨x,rfl,rfl⟩ := hc
  have he : Gᶜ = insert x S := by
    ext z
    rw [h.arms.mem, Finset.mem_singleton, Finset.mem_insert, or_comm]
  have ht : Tip T T' Gᶜ {x} x := by
    rw [he]
    have hxs := Finset.disjoint_singleton_right.mp h.arms.du
    exact ⟨by simp, by simp, by rw [Finset.erase_insert hxs]; exact fun _ _ => h.side,
      by simp [ChainCond]⟩
  have heq := adjusted_tip ht
  rw [← compl_compl G, adjusted_reverse hX, heq, adjusted_single hn hX]
  have hh := h.start (by omega) hn ⟨x,rfl,rfl⟩
  rw [← compl_compl G, value_reverse, value_single hn.cherry (by omega)] at hh
  exact hh

theorem Bridge.adjusted_bound (h : Bridge T T' S D F G) (hX : 9 < Fintype.card X)
    (hn : BasicReduced T T') (hb : BridgeOK T T') :
    -6 ≤ adjusted T T' D F + adjusted T T' G Fᶜ + rate T T' S := by
  by_cases hc : CommonLeaf D F
  · exact h.adjusted_start hX hn hc
  by_cases hc' : CommonLeaf G Fᶜ
  · have := h.swap.adjusted_start hX hn hc'
    rw [compl_compl] at this
    omega
  have := adjusted_low h.first hn hX hc
  have := adjusted_low h.second hn hX hc'
  have := adjusted_cases h.first hn
  have := adjusted_cases h.second hn
  have := h.bound (by omega) hn hb
  omega

theorem slope_adjusted (hX : 9 < Fintype.card X) (hn : BasicReduced T T') (hb : BridgeOK T T') :
    Slope T T' (adjusted T T') := by
  intro D E F hd he hde hs
  have ha : Arms (E \ D) D Eᶜ := by
    refine ⟨Finset.sdiff_disjoint, Finset.disjoint_left.mpr fun _ h h' =>
      Finset.mem_compl.mp h' (Finset.mem_sdiff.mp h).1,
      Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h' (hde.1 h), ?_⟩
    ext z
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    tauto
  have h : Bridge T T' (E \ D) D F Eᶜ := ⟨hs,ha,hd,he.compl⟩
  have hh := h.adjusted_bound hX hn hb
  rw [adjusted_reverse hX] at hh
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
