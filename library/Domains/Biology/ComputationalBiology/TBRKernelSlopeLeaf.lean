/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelJunction
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Change in the potential at a leaf

An exposed leaf next to a new attachment receives the full rate of that attachment.
The correction from the opposite end vanishes, including when the whole common run
is a triple with a cherry at each end.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x : X} {D E U V S : Finset X} {n : ℕ}

theorem Strip.diff {L M : Finset X} (h : Strip T T' L M D E n) : E \ D = M \ L := by
  induction h with
  | base => rfl
  | @step A B m y h hy hy' _ _ ih =>
    rw [← ih]
    ext z
    by_cases hz : z = y <;> simp [hz, hy, hy']

theorem opposite_adjustment (hn : BasicReduced T T') (hX : 5 < Fintype.card X)
    (he : insert x S ∈ edgeSplits T) (hs : S ∈ edgeSplits T) (hx : x ∉ S)
    (h : Strip T T' U V (insert x S)ᶜ {x}ᶜ n) (hm : n + 1 ≤ 3) :
    adjustment T T' U V (1 + n) = 0 := by
  have hV : V ≠ ∅ := by
    intro e
    have ht := h.card.2
    rw [Finset.card_compl, Finset.card_singleton, e, Finset.card_empty] at ht
    omega
  by_cases hu : U = ∅
  · subst U
    have hS : V = S := by
      have ht := h.diff
      rw [Finset.sdiff_empty] at ht
      rw [← ht]
      ext z
      by_cases hz : z = x <;> simp [hz, hx]
    subst V
    have hcard := h.card.1
    rw [Finset.card_empty, zero_add] at hcard
    have hpos := (compl_nonempty_of_mem_edgeSplits he).card_pos
    have htr : Strip T T' ∅ S (insert x S)ᶜ {x}ᶜ n := h
    generalize hD : (insert x S)ᶜ = D at htr
    generalize hE : ({x} : Finset X)ᶜ = E at htr
    have eq : Sᶜ = insert x D := by rw [← hD, ← flip_step hx]
    have hxE : x ∉ E := by simp [← hE]
    have hxD : x ∉ D := by simp [← hD]
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · cases htr with | step y h₀ hy hy' _ _ =>
      cases h₀ with | base _ h₁ _ =>
      have hxy : x ≠ y := fun e => hxD (by simp [e])
      obtain ⟨z, hz⟩ := nonempty_of_mem_edgeSplits hs
      have hyS : Sᶜ ∈ edgeSplits T' := h₁.flip.mem (Finset.mem_compl.mpr hx)
        (by simp [hz] : z ∉ Sᶜ)
      exact (hn.cherry x y hxy (eq ▸ compl_mem_edgeSplits hs) (eq ▸ hyS)).elim
    · cases htr with | step z h₀ hz hz' hz₁ hz₂ =>
      cases h₀ with | step y h₀ hy hy' hy₁ hy₂ =>
      cases h₀ with | base _ h₁ _ =>
      have hx₀ : insert x (insert z (insert y S)) = Finset.univ := by
        rw [← hE]
        ext p; simp
      have h₁' : Sᶜ ∈ edgeSplits T := compl_mem_edgeSplits hs
      have hh : Heavy T' T S := ⟨y,z,x,hy',hz',hxE,hz₁,eq ▸ h₁',
        h₁ (nonempty_of_mem_edgeSplits hs) ⟨x, Finset.mem_compl.mpr hx⟩,hy₂,hz₂,
        by simp [hx₀, ChainCond]⟩
      simp [adjustment, hV, hh.rate_eq hn.flip]
  · simp [adjustment, hu, hV]

theorem value_attachment (hn : BasicReduced T T') (hX : 5 < Fintype.card X)
    (he : insert x S ∈ edgeSplits T) (hs : S ∈ edgeSplits T) (hx : x ∉ S) :
    value T T' (insert x S) {x} ≤ value T T' {x} {x} + 6 + rate T T' S := by
  have hh : Aligned T T' (insert x S) {x} := by
    obtain ⟨z, hz⟩ := compl_nonempty_of_mem_edgeSplits he
    exact ⟨he, singleton_mem_edgeSplits T' x, ⟨x, by simp⟩, z,
      Finset.mem_inter.mpr ⟨hz, Finset.mem_compl.mpr fun e => Finset.mem_compl.mp hz
        (by simp [Finset.mem_singleton.mp e])⟩⟩
  have ht : Strip T T' S ∅ (insert x S) {x} 1 :=
    .step x (.base (fun _ _ => hs) (by simp [ChainCond]) (by simp [Tip])) hx (by simp)
      he (singleton_mem_edgeSplits _ _)
  obtain ⟨U,V,n,h⟩ := hh.compl.strip
  have h₁ := ht.pair_bound h hn.chain
  have h₂ := opposite_adjustment hn hX he hs hx h h₁
  have h₃ : adjustment T T' S ∅ (1 + n) = 1 + n + 3 - rate T T' S := by
    simp [adjustment, (nonempty_of_mem_edgeSplits hs).ne_empty]
  rw [value_strip hn.cherry ht h, h₂, h₃, value_single hn.cherry (by omega)]
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
