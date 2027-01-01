/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelShort
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# A potential from the maximal exposed runs

The signed difference of the lengths in opposite directions changes by two across a
common leaf. We correct each end by a function of the total length of the run and the
remaining two sides at that end. These corrections are unchanged across a common leaf.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E L M U V U' V' : Finset X} {x : X} {m n : ℕ}

structure Segment (X : Type) where
  left : Finset X
  right : Finset X
  len : ℕ

noncomputable def segment (T T' : UnrootedBinaryTree X) (D E : Finset X) : Segment X := by
  classical
  exact if h : ∃ p : Segment X, Strip T T' p.left p.right D E p.len then h.choose else ⟨D, E, 0⟩

theorem segment_eq (hn : NoCherry T T') (h : Strip T T' L M D E n) :
    segment T T' D E = ⟨L, M, n⟩ := by
  classical
  have hex : ∃ p : Segment X, Strip T T' p.left p.right D E p.len := ⟨⟨L, M, n⟩, h⟩
  rw [segment, dite_eq_left hex]
  obtain ⟨hl, hm, he⟩ := hex.choose_spec.unique h hn
  rw [← hl, ← hm, ← he]

theorem Aligned.segment_spec (h : Aligned T T' D E) (hn : NoCherry T T') :
    let p := segment T T' D E
    Strip T T' p.left p.right D E p.len := by
  obtain ⟨L, M, n, hs⟩ := h.strip
  rw [segment_eq hn hs]
  exact hs

noncomputable def adjustment (T T' : UnrootedBinaryTree X) (L M : Finset X) (k : ℕ) : ℕ :=
  if L = ∅ then (if M = ∅ then 10 else k + 3 - rate T' T M)
  else if M = ∅ then k + 3 - rate T T' L else 0

noncomputable def load (T T' : UnrootedBinaryTree X) (D E : Finset X) : ℕ :=
  let p := segment T T' D E
  let r := segment T T' Dᶜ Eᶜ
  p.len + adjustment T T' p.left p.right (p.len + r.len)

noncomputable def value (T T' : UnrootedBinaryTree X) (D E : Finset X) : ℤ :=
  (load T T' Dᶜ Eᶜ : ℤ) - load T T' D E

theorem value_reverse (T T' : UnrootedBinaryTree X) (D E : Finset X) :
    value T T' Dᶜ Eᶜ = -value T T' D E := by simp [value]

theorem adjustment_flip (T T' : UnrootedBinaryTree X) (L M : Finset X) (k : ℕ) :
    adjustment T' T M L k = adjustment T T' L M k := by
  unfold adjustment
  split_ifs <;> rfl

theorem load_flip (h : Aligned T T' D E) (hn : BasicReduced T T') :
    load T' T E D = load T T' D E := by
  obtain ⟨L, M, n, h₁⟩ := h.strip
  obtain ⟨U, V, m, h₂⟩ := h.compl.strip
  unfold load
  rw [segment_eq hn.flip.cherry h₁.flip, segment_eq hn.flip.cherry h₂.flip,
    segment_eq hn.cherry h₁, segment_eq hn.cherry h₂]
  exact congrArg (n + ·) (adjustment_flip T T' L M (n + m))

theorem value_flip (h : Aligned T T' D E) (hn : BasicReduced T T') :
    value T' T E D = value T T' D E := by
  unfold value
  rw [load_flip h hn, load_flip h.compl hn]

theorem value_strip (hn : NoCherry T T') (h : Strip T T' L M D E n)
    (h' : Strip T T' U V Dᶜ Eᶜ m) :
    value T T' D E = (m : ℤ) + adjustment T T' U V (n + m) -
      ((n : ℤ) + adjustment T T' L M (n + m)) := by
  simp only [value, load, compl_compl, segment_eq hn h, segment_eq hn h', Nat.cast_add,
    Nat.add_comm m n]

theorem value_step (hn : NoCherry T T') (h : Aligned T T' D E) (hx : x ∉ D) (hx' : x ∉ E)
    (hd : insert x D ∈ edgeSplits T) (he : insert x E ∈ edgeSplits T') :
    value T T' D E = value T T' (insert x D) (insert x E) + 2 := by
  obtain ⟨L, M, n, h₁⟩ := h.strip
  obtain ⟨U, V, m, h₂⟩ := exists_strip (show ChainCond T (insert x D) from fun _ _ => hd).flip
    (show ChainCond T' (insert x E) from fun _ _ => he).flip
    ⟨x, by simp⟩ ⟨x, by simp⟩
  have h₃ := Strip.step x h₁ hx hx' hd he
  have hd' := compl_mem_edgeSplits h.left
  have he' := compl_mem_edgeSplits h.right
  rw [flip_step hx] at hd'
  rw [flip_step hx'] at he'
  have h₄ := Strip.step x h₂ (by simp) (by simp) hd' he'
  rw [← flip_step hx, ← flip_step hx'] at h₄
  rw [value_strip hn h₁ h₄, value_strip hn h₃ h₂, show n + (m + 1) = n + 1 + m by omega]
  omega

theorem strip_single (T T' : UnrootedBinaryTree X) (x : X) :
    Strip T T' ∅ ∅ {x} {x} 1 := by
  have h₁ := singleton_mem_edgeSplits T x
  have h₂ := singleton_mem_edgeSplits T' x
  exact .step x (.base (by simp [ChainCond]) (by simp [ChainCond]) (by simp [Tip]))
    (by simp) (by simp) h₁ h₂

theorem no_tip_single_compl (hn : NoCherry T T') (hX : 3 < Fintype.card X) (x : X) :
    Strip T T' {x}ᶜ {x}ᶜ {x}ᶜ {x}ᶜ 0 := by
  refine .base (fun _ _ => compl_mem_edgeSplits (singleton_mem_edgeSplits T x))
    (fun _ _ => compl_mem_edgeSplits (singleton_mem_edgeSplits T' x)) ?_
  rintro y ⟨hy, -, h₁, h₂⟩
  have hyx : y ≠ x := by simpa using hy
  have heq : (({x} : Finset X)ᶜ.erase y)ᶜ = {y, x} := by ext z; simp
  have aux : ∀ {W : UnrootedBinaryTree X}, ChainCond W (({x} : Finset X)ᶜ.erase y) →
      {y, x} ∈ edgeSplits W := by
    intro W hh
    have h := hh.flip
    rw [heq] at h
    exact split_of_small hX h (by simp) (Finset.card_le_two.trans (by decide))
  exact hn y x hyx (aux h₁) (aux h₂)

theorem value_single (hn : NoCherry T T') (hX : 3 < Fintype.card X) (x : X) :
    value T T' {x} {x} = -11 := by
  have hs : ({x} : Finset X)ᶜ ≠ ∅ := (compl_nonempty_of_mem_edgeSplits
    (singleton_mem_edgeSplits T x)).ne_empty
  rw [value_strip hn (strip_single T T' x) (no_tip_single_compl hn hX x)]
  simp [adjustment, hs]

theorem value_leaf_join (hn : NoCherry T T') (hX : 3 < Fintype.card X)
    (hu : Arms {x} U V) (hu' : Arms {x} U' V') (h : Aligned T T' U U')
    (h' : Aligned T T' V V') :
    value T T' {x} {x} + value T T' U U' + value T T' V V' = -9 := by
  have heq : Vᶜ = insert x U := by ext z; rw [hu.mem, Finset.mem_singleton, Finset.mem_insert]
  have heq' : V'ᶜ = insert x U' := by ext z; rw [hu'.mem, Finset.mem_singleton, Finset.mem_insert]
  have hh := value_step hn h (Finset.disjoint_singleton_left.mp hu.du)
    (Finset.disjoint_singleton_left.mp hu'.du) (by rw [← heq]; exact h'.compl.left)
    (by rw [← heq']; exact h'.compl.right)
  rw [← heq, ← heq', value_reverse] at hh
  rw [value_single hn hX]; omega

end WantedExt.Biology.TBRKernelWanted.Kernel
