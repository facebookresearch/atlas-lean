/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelLow

/-!
# The potential inequality at a fork

If all three arms are ordinary, each gets at least minus three. A lower value forces
one of the other arms to contribute at least minus one. Thus a strict deficit requires
two costly ends, one of which has only one leaf on its short side.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E U M V N : Finset X}

theorem Arms.rotate (h : Arms D U V) : Arms U V D := by
  refine ⟨h.uv, h.du.symm, h.dv.symm, ?_⟩
  ext z
  rw [Finset.mem_union, h.swap.mem, or_comm]

structure Junction (T T' : UnrootedBinaryTree X) (D E U M V N : Finset X) : Prop where
  centre : Aligned T T' D E
  first : Aligned T T' U M
  second : Aligned T T' V N
  left : Arms D U V
  right : Arms E M N

theorem Junction.rotate (h : Junction T T' D E U M V N) : Junction T T' U M V N D E :=
  ⟨h.first, h.second, h.centre, h.left.rotate, h.right.rotate⟩

theorem Junction.swap (h : Junction T T' D E U M V N) : Junction T T' D E V N U M :=
  ⟨h.centre, h.second, h.first, h.left.swap, h.right.swap⟩

theorem Junction.flip (h : Junction T T' D E U M V N) : Junction T' T E D M U N V :=
  ⟨h.centre.flip, h.first.flip, h.second.flip, h.right, h.left⟩

theorem Junction.leaf (h : Junction T T' D E U M V N) (hn : BasicReduced T T')
    (hX : 5 < Fintype.card X) (hc : CommonLeaf D E) :
    value T T' D E + value T T' U M + value T T' V N = -9 := by
  obtain ⟨x, rfl, rfl⟩ := hc
  exact value_leaf_join hn.cherry (by omega) h.left h.right h.first h.second

theorem Junction.relief (h : Junction T T' D E U M V N) (hn : Tight T T')
    (hX : 5 < Fintype.card X) (hb : Burden T T' D E) :
    -1 ≤ value T T' U M ∨ -1 ≤ value T T' V N := by
  obtain ⟨L, L', m, hu⟩ := h.first.strip
  obtain ⟨R, R', n, hv⟩ := h.second.strip
  cases m with
  | zero => exact .inl (le_trans (by decide) (value_no_run hn.toBasicReduced h.first hu))
  | succ m =>
    cases n with
    | zero => exact .inr (le_trans (by decide) (value_no_run hn.toBasicReduced h.second hv))
    | succ n =>
      exact (hb.thin hn hX h.left h.right hu.run hv.run).imp
        (value_thin hn.toBasicReduced h.first hu) (value_thin hn.toBasicReduced h.second hv)

theorem Junction.low_relief (h : Junction T T' D E U M V N) (hn : Tight T T')
    (hX : 5 < Fintype.card X) (hc : ¬ CommonLeaf D E) (hl : value T T' D E < -3) :
    -1 ≤ value T T' U M ∨ -1 ≤ value T T' V N := by
  rcases (value_low hX hn.toBasicReduced h.centre hc hl).2.1 with hb | hb
  · exact h.relief hn hX hb
  · have hh := h.flip.relief hn.flip hX hb
    rwa [value_flip h.first hn.toBasicReduced, value_flip h.second hn.toBasicReduced] at hh

def NoDoubleCost (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ D E U M V N, Junction T T' D E U M V N →
    Light T T' D E → (Burden T T' U M ∨ Burden T' T M U) →
    -9 ≤ value T T' D E + value T T' U M + value T T' V N

theorem Junction.two (h : Junction T T' D E U M V N) (hn : Tight T T')
    (hX : 5 < Fintype.card X) (hp : NoDoubleCost T T') (hp' : NoDoubleCost T' T)
    (hc : ¬ CommonLeaf D E) (hc' : ¬ CommonLeaf U M) (hl : value T T' D E < -4)
    (hu : value T T' U M < -3) :
    -9 ≤ value T T' D E + value T T' U M + value T T' V N := by
  have hf := (value_low hX hn.toBasicReduced h.first hc' hu).2.1
  rcases (value_low hX hn.toBasicReduced h.centre hc (by omega)).2.2 hl with hh | hh
  · exact hp _ _ _ _ _ _ h hh hf
  · have ht := hp' _ _ _ _ _ _ h.flip hh hf.symm
    rwa [value_flip h.centre hn.toBasicReduced, value_flip h.first hn.toBasicReduced,
      value_flip h.second hn.toBasicReduced] at ht

theorem Junction.join (h : Junction T T' D E U M V N) (hn : Tight T T')
    (hX : 5 < Fintype.card X) (hp : NoDoubleCost T T') (hp' : NoDoubleCost T' T) :
    -9 ≤ value T T' D E + value T T' U M + value T T' V N := by
  by_cases hd : CommonLeaf D E
  · exact (h.leaf hn.toBasicReduced hX hd).ge
  by_cases hu : CommonLeaf U M
  · have := h.rotate.leaf hn.toBasicReduced hX hu; omega
  by_cases hv : CommonLeaf V N
  · have := h.rotate.rotate.leaf hn.toBasicReduced hX hv; omega
  have h₁ := h.low_relief hn hX hd
  have h₂ := h.rotate.low_relief hn hX hu
  have h₃ := h.rotate.rotate.low_relief hn hX hv
  have h₄ : -5 ≤ value T T' D E := by
    by_cases h₀ : value T T' D E < -3
    · exact (value_low hX hn.toBasicReduced h.centre hd h₀).1
    · omega
  have h₅ : -5 ≤ value T T' U M := by
    by_cases h₀ : value T T' U M < -3
    · exact (value_low hX hn.toBasicReduced h.first hu h₀).1
    · omega
  have h₆ : -5 ≤ value T T' V N := by
    by_cases h₀ : value T T' V N < -3
    · exact (value_low hX hn.toBasicReduced h.second hv h₀).1
    · omega
  by_contra! hbad
  have he₁ := h.two hn hX hp hp' hd hu
  have he₂ := h.swap.two hn hX hp hp' hd hv
  have he₃ := h.rotate.two hn hX hp hp' hu hv
  have he₄ := h.rotate.swap.two hn hX hp hp' hu hd
  have he₅ := h.rotate.rotate.two hn hX hp hp' hv hd
  have he₆ := h.rotate.rotate.swap.two hn hX hp hp' hv hu
  omega

theorem value_flow (hn : Tight T T') (hX : 5 < Fintype.card X)
    (hp : NoDoubleCost T T') (hp' : NoDoubleCost T' T)
    (hs : Slope T T' (value T T')) (hs' : Slope T' T (value T' T)) : Flow T T' (value T T') := by
  refine ⟨?_, ?_, hs, ?_, ?_⟩
  · intro x
    rw [value_reverse, value_single hn.cherry (by omega)]
    decide
  · intro D E _
    rw [value_reverse]; omega
  · intro D E F hd he hde hS
    change value T T' F E ≤ value T T' F D + 6 + rate T' T (E \ D)
    rw [value_flip he hn.toBasicReduced.flip, value_flip hd hn.toBasicReduced.flip]
    exact hs' D E F hd he hde hS
  · intro D E U M V N hd hu hv h₁ h₂
    exact (show Junction T T' D E U M V N from ⟨hd,hu,hv,h₁,h₂⟩).join hn hX hp hp'

end WantedExt.Biology.TBRKernelWanted.Kernel
