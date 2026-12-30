/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelLongPair

/-!
# Distributing the correction at junctions

The two singleton breaks use the transferred unit to pay for their two short
ends. The remaining condition at a junction concerns one singleton break and
one pair.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N : Finset X}

def Mixed (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ D E U M V N, Junction T T' D E U M V N → SingleArm T T' D E →
    (PairArm T T' U M ∨ PairArm T' T M U) → 0 ≤ adjusted T T' V N

theorem Junction.arm_cost (h : Junction T T' D E U M V N) (hn : NoPockets T T')
    (hX : 9 < Fintype.card X) (hm : Mixed T T')
    (hl : Light T T' D E) (hb : Burden T T' U M ∨ Burden T' T M U)
    (hd : -5 ≤ adjusted T T' D E) (hu : -5 ≤ adjusted T T' U M) :
    -9 ≤ adjusted T T' D E + adjusted T T' U M + adjusted T T' V N := by
  have hpair : PairArm T T' U M ∨ PairArm T' T M U → -4 ≤ adjusted T T' U M := by
    intro hp
    have he := adjusted_cases h.first hn.toBasicReduced
    rcases hp with hp | hp
    · have := hp.bound (by omega) hn.toBasicReduced h.first; omega
    · have := hp.bound (by omega) hn.toBasicReduced.flip h.first.flip
      rw [value_flip h.first hn.toBasicReduced] at this; omega
  rcases hl.cases with hc | hf
  · rcases hb with hb | hb
    · rcases hb.cases with hp | hp | hp
      · exact (h.capped_same hn.toReduced hc hp).elim
      · exact (h.rotate.swap.single_cap hn.toNoPartners hp hc).elim
      · exact (h.capped_pair hn.toNoShadows hc hp).elim
    · rcases hb.cases with hp | hp | hp
      · exact (h.capped_opposite hn.toReduced hc hp).elim
      · exact (h.flip.rotate.swap.single_cap_flip hn.flip.toNoPartners (by omega) hp hc).elim
      · have hh := h.flip.cap_pair_value hn.flip.toNoShadows hX hc hp
        rw [adjusted_flip h.second hn.toBasicReduced] at hh
        have := hpair (.inr hp)
        omega
  · rcases hb with hb | hb
    · rcases hb.cases with hp | hp | hp
      · exact (h.single_cap hn.toNoPartners hf hp).elim
      · exact (h.single_same hn (by omega) hf hp).elim
      · have := hm _ _ _ _ _ _ h hf (.inl hp)
        have := hpair (.inl hp)
        omega
    · rcases hb.cases with hp | hp | hp
      · exact (h.single_cap_flip hn.toNoPartners (by omega) hf hp).elim
      · have hs := h.facing hn.toTight (by omega) hf hp
        have he : adjusted T T' Vᶜ Nᶜ = -1 := by simp [adjusted,hs]
        rw [adjusted_reverse hX] at he
        omega
      · have := hm _ _ _ _ _ _ h hf (.inr hp)
        have := hpair (.inr hp)
        omega

theorem Junction.arm_relief (h : Junction T T' D E U M V N) (hn : NoPockets T T')
    (hX : 9 < Fintype.card X) (hc : ¬ CommonLeaf D E) (hl : adjusted T T' D E < -3) :
    -1 ≤ adjusted T T' U M ∨ -1 ≤ adjusted T T' V N := by
  have := adjusted_cases h.centre hn.toBasicReduced
  have := h.low_relief hn.toTight (by omega) hc (by omega)
  have := adjusted_cases h.first hn.toBasicReduced
  have := adjusted_cases h.second hn.toBasicReduced
  omega

theorem Junction.arm_two (h : Junction T T' D E U M V N) (hn : NoPockets T T')
    (hX : 9 < Fintype.card X) (hm : Mixed T T') (hm' : Mixed T' T)
    (hc : ¬ CommonLeaf D E) (hc' : ¬ CommonLeaf U M) (hl : adjusted T T' D E < -4)
    (hu : adjusted T T' U M < -3) :
    -9 ≤ adjusted T T' D E + adjusted T T' U M + adjusted T T' V N := by
  have hd := adjusted_low h.centre hn.toBasicReduced hX hc
  have he := adjusted_low h.first hn.toBasicReduced hX hc'
  have := adjusted_cases h.centre hn.toBasicReduced
  have := adjusted_cases h.first hn.toBasicReduced
  have hb := (value_low (by omega) hn.toBasicReduced h.first hc' (by omega)).2.1
  rcases (value_low (by omega) hn.toBasicReduced h.centre hc (by omega)).2.2 (by omega) with hf | hf
  · exact h.arm_cost hn hX hm hf hb hd he
  · have hi := adjusted_flip h.centre hn.toBasicReduced
    have hj := adjusted_flip h.first hn.toBasicReduced
    have hh := h.flip.arm_cost hn.flip hX hm' hf hb.symm (by omega) (by omega)
    rwa [hi,hj,adjusted_flip h.second hn.toBasicReduced] at hh

theorem Junction.adjusted_join (h : Junction T T' D E U M V N) (hn : NoPockets T T')
    (hX : 9 < Fintype.card X) (hm : Mixed T T') (hm' : Mixed T' T) :
    -9 ≤ adjusted T T' D E + adjusted T T' U M + adjusted T T' V N := by
  by_cases hd : CommonLeaf D E
  · exact (h.adjusted_leaf hn.toBasicReduced hX hd).ge
  by_cases hu : CommonLeaf U M
  · have := h.rotate.adjusted_leaf hn.toBasicReduced hX hu; omega
  by_cases hv : CommonLeaf V N
  · have := h.rotate.rotate.adjusted_leaf hn.toBasicReduced hX hv; omega
  have h₁ := h.arm_relief hn hX hd
  have h₂ := h.rotate.arm_relief hn hX hu
  have h₃ := h.rotate.rotate.arm_relief hn hX hv
  have h₄ := adjusted_low h.centre hn.toBasicReduced hX hd
  have h₅ := adjusted_low h.first hn.toBasicReduced hX hu
  have h₆ := adjusted_low h.second hn.toBasicReduced hX hv
  have he₁ := h.arm_two hn hX hm hm' hd hu
  have he₂ := h.swap.arm_two hn hX hm hm' hd hv
  have he₃ := h.rotate.arm_two hn hX hm hm' hu hv
  have he₄ := h.rotate.swap.arm_two hn hX hm hm' hu hd
  have he₅ := h.rotate.rotate.arm_two hn hX hm hm' hv hd
  have he₆ := h.rotate.rotate.swap.arm_two hn hX hm hm' hv hu
  omega

theorem adjusted_flow (hn : NoPockets T T') (hX : 9 < Fintype.card X)
    (hm : Mixed T T') (hm' : Mixed T' T) (hb : BridgeOK T T') (hb' : BridgeOK T' T) :
    Flow T T' (adjusted T T') := by
  refine ⟨?_, ?_, slope_adjusted hX hn.toBasicReduced hb, ?_, ?_⟩
  · intro x
    rw [adjusted_reverse hX, adjusted_single hn.toBasicReduced hX]
    decide
  · intro D E _
    rw [adjusted_reverse hX]; omega
  · intro D E F hd he hde hS
    change adjusted T T' F E ≤ adjusted T T' F D + 6 + rate T' T (E \ D)
    rw [adjusted_flip he hn.toBasicReduced.flip, adjusted_flip hd hn.toBasicReduced.flip]
    exact slope_adjusted hX hn.toBasicReduced.flip hb' D E F hd he hde hS
  · intro D E U M V N hd hu hv h₁ h₂
    exact (show Junction T T' D E U M V N from ⟨hd,hu,hv,h₁,h₂⟩).adjusted_join hn hX hm hm'

end WantedExt.Biology.TBRKernelWanted.Kernel
