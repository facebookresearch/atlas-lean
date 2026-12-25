/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelTransport
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# A local certificate on pairs of splits

A pair of edge sides pointing in the same direction carries a signed value. It can
increase by six plus the rate of an attachment when one of the sides is enlarged by
that attachment. This suffices to turn local constraints on split pairs into an
allocation on any agreement component.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C A B D E G H : Finset X} {r : X} {q : Finset X → Finset X → ℤ}

structure Aligned (T T' : UnrootedBinaryTree X) (D E : Finset X) : Prop where
  left : D ∈ edgeSplits T
  right : E ∈ edgeSplits T'
  inside : (D ∩ E).Nonempty
  outside : (Dᶜ ∩ Eᶜ).Nonempty

theorem Aligned.flip (h : Aligned T T' D E) : Aligned T' T E D :=
  ⟨h.right, h.left, by rw [Finset.inter_comm]; exact h.inside,
    by rw [Finset.inter_comm]; exact h.outside⟩

theorem Aligned.compl (h : Aligned T T' D E) : Aligned T T' Dᶜ Eᶜ :=
  ⟨compl_mem_edgeSplits h.left, compl_mem_edgeSplits h.right, h.outside,
    by simpa using h.inside⟩

theorem aligned_lifts (hr : r ∈ C) (ha : A ∈ traces T r C)
    (hd : D ∈ lifts T C A) (he : E ∈ lifts T' C A) : Aligned T T' D E := by
  obtain ⟨hn, _, hnr, _⟩ := (mem_traces hr).mp ha
  obtain ⟨a, hm⟩ := hn
  obtain ⟨h₁, h₂⟩ := mem_lifts.mp hd
  obtain ⟨h₃, h₄⟩ := mem_lifts.mp he
  exact ⟨h₁, h₃, ⟨a, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp (h₂.symm ▸ hm : a ∈ D ∩ C)).1,
     (Finset.mem_inter.mp (h₄.symm ▸ hm : a ∈ E ∩ C)).1⟩⟩,
    ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr fun h => hnr (h₂ ▸ Finset.mem_inter.mpr ⟨h, hr⟩),
      Finset.mem_compl.mpr fun h => hnr (h₄ ▸ Finset.mem_inter.mpr ⟨h, hr⟩)⟩⟩⟩

def Slope (T T' : UnrootedBinaryTree X) (q : Finset X → Finset X → ℤ) : Prop :=
  ∀ D E F, Aligned T T' D F → Aligned T T' E F → D ⊂ E → E \ D ∈ edgeSplits T →
    q E F ≤ q D F + 6 + rate T T' (E \ D)

structure Flow (T T' : UnrootedBinaryTree X) (q : Finset X → Finset X → ℤ) : Prop where
  leaf : ∀ x : X, 11 ≤ q {x}ᶜ {x}ᶜ
  cancel : ∀ D E, Aligned T T' D E → q D E + q Dᶜ Eᶜ ≤ 0
  first : Slope T T' q
  second : Slope T' T (Function.swap q)
  join : ∀ D D' U U' V V', Aligned T T' D D' → Aligned T T' U U' → Aligned T T' V V' →
    Arms D U V → Arms D' U' V' → -9 ≤ q D D' + q U U' + q V V'

theorem Flow.lifts (h : Flow T T' q) (hr : r ∈ C) (hag : PairsAgree T T' C)
    (ha : A ∈ traces T r C) (hd : D ∈ Kernel.lifts T C A) (he : E ∈ Kernel.lifts T' C A)
    (hg : G ∈ Kernel.lifts T C A) (hh : H ∈ Kernel.lifts T' C A) (hdg : D ⊆ G) (heh : E ⊆ H) :
    q Dᶜ Eᶜ + q G H ≤ (edgeBudget T T' C A : ℤ) := by
  have h₁ := transport_lifts T' hr ha (fun L => q L E)
    (fun M hm N hn => h.first M N E (aligned_lifts hr ha hm he) (aligned_lifts hr ha hn he))
    hd hg hdg
  have ha' : A ∈ traces T' r C := hag.traces_eq hr ▸ ha
  have h₂ := transport_lifts T hr ha' (fun L => q G L)
    (fun M hm N hn => h.second M N G (aligned_lifts hr ha' hm hg) (aligned_lifts hr ha' hn hg))
    he hh heh
  have h₃ := h.cancel D E (aligned_lifts hr ha hd he)
  unfold edgeBudget marks
  omega

open Classical in
noncomputable def lowEnd (T : UnrootedBinaryTree X) (C A : Finset X) : Finset X :=
  if h : ∃ D, LowLift T C A D then h.choose else ∅

theorem lowEnd_eq (h : LowLift T C A D) : lowEnd T C A = D := by
  classical
  have hh : ∃ D, LowLift T C A D := ⟨_, h⟩
  rw [lowEnd, dite_eq_left hh]
  exact Finset.Subset.antisymm (hh.choose_spec.2 D h.1) (h.2 _ hh.choose_spec.1)

theorem lowEnd_singleton (T : UnrootedBinaryTree X) (hr : r ∈ C) : lowEnd T C {r} = {r} := by
  refine lowEnd_eq ⟨singleton_lift T hr, ?_⟩
  intro D hd
  exact (mem_lifts.mp hd).2 ▸ Finset.inter_subset_left

theorem high_complement (ha : A ⊆ C) (h : HighLift T C A D) :
    LowLift T C (C \ A) Dᶜ := by
  refine ⟨(complement_lift ha).mp h.1, ?_⟩
  intro E he
  have hh := h.2 Eᶜ ((complement_lift (D := Eᶜ) ha).mpr (by simpa using he))
  intro z hz
  exact by_contra fun hn => Finset.mem_compl.mp hz (hh (Finset.mem_compl.mpr hn))

theorem low_complement (ha : A ⊆ C) (h : LowLift T C (C \ A) D) :
    HighLift T C A Dᶜ := by
  refine ⟨(complement_lift ha).mpr (by simpa using h.1), ?_⟩
  intro E he z hz
  exact Finset.mem_compl.mpr fun hn => Finset.mem_compl.mp
    (h.2 Eᶜ ((complement_lift ha).mp he) hn) hz

theorem lowEnd_exists (T : UnrootedBinaryTree X) (hr : r ∈ C) (ha : A ∈ traces T r C) :
    LowLift T C A (lowEnd T C A) := by
  obtain ⟨D, hd⟩ := low_lift hr ha
  rwa [lowEnd_eq hd]

theorem highEnd_exists (T : UnrootedBinaryTree X) (hr : r ∈ C) (ha : A ∈ traces T r C) :
    HighLift T C A (lowEnd T C (C \ A))ᶜ := by
  obtain ⟨hn, hsub, hnr, hs⟩ := (mem_traces hr).mp ha
  obtain ⟨a, ha'⟩ := hn
  have haC := hsub ha'
  have hc : C \ A ∈ traces T a C := by
    apply (mem_traces haC).mpr
    exact ⟨⟨r, Finset.mem_sdiff.mpr ⟨hr, hnr⟩⟩, Finset.sdiff_subset,
      fun he => (Finset.mem_sdiff.mp he).2 ha',
      by rw [Finset.sdiff_sdiff_eq_self hsub]; exact hs.symm⟩
  exact low_complement hsub (lowEnd_exists T haC hc)

theorem arms_of_union (h : Disjoint A B) (hu : A ∪ B = D) : Arms Dᶜ A B := by
  subst D
  exact ⟨Finset.disjoint_left.mpr fun _ hz he =>
      Finset.mem_compl.mp hz (Finset.mem_union_left _ he),
    Finset.disjoint_left.mpr fun _ hz he => Finset.mem_compl.mp hz (Finset.mem_union_right _ he),
    h, (compl_compl _).symm⟩

noncomputable def Flow.potential (T T' : UnrootedBinaryTree X) (C : Finset X)
    (q : Finset X → Finset X → ℤ) (A : Finset X) := q (lowEnd T C A)ᶜ (lowEnd T' C A)ᶜ

theorem allocation_of_local (hr : r ∈ C) (hc : 1 < C.card) (hag : PairsAgree T T' C)
    (hl : ∀ x, 11 ≤ q {x}ᶜ {x}ᶜ)
    (hj : ∀ D D' U U' V V', Aligned T T' D D' → Aligned T T' U U' → Aligned T T' V V' →
      Arms D U V → Arms D' U' V' → -9 ≤ q D D' + q U U' + q V V')
    (hedge : ∀ A ∈ traces T r C, Flow.potential T T' C q A + Flow.potential T T' C q (C \ A) ≤
      (edgeBudget T T' C A : ℤ)) : Allocation T T' C r (Flow.potential T T' C q) := by
  refine ⟨?_,hedge,?_⟩
  · intro x hx
    rw [Flow.potential, lowEnd_singleton T hx, lowEnd_singleton T' hx]
    exact hl x
  · intro A ha B hb D hd hbd hu
    have he := hag.traces_eq hr
    have h₁ := lowEnd_exists T hr ha
    have h₂ := lowEnd_exists T' hr (he ▸ ha)
    obtain ⟨U, V, hU, hV, hdis, hjoin⟩ := split_low hr hc ha hb hd hbd hu h₁
    obtain ⟨U', V', hU', hV', hdis', hjoin'⟩ := split_low hr hc (he ▸ ha)
      (he ▸ hb) (he ▸ hd) hbd hu h₂
    have hB := ((mem_traces hr).mp hb).2.1
    have hD := ((mem_traces hr).mp hd).2.1
    unfold Flow.potential
    rw [lowEnd_eq (high_complement hB hU), lowEnd_eq (high_complement hB hU'),
      lowEnd_eq (high_complement hD hV), lowEnd_eq (high_complement hD hV'),
      compl_compl, compl_compl, compl_compl, compl_compl]
    exact hj _ _ _ _ _ _ (aligned_lifts hr ha h₁.1 h₂.1).compl
      (aligned_lifts hr hb hU.1 hU'.1) (aligned_lifts hr hd hV.1 hV'.1)
      (arms_of_union hdis hjoin) (arms_of_union hdis' hjoin')

theorem Flow.allocation (h : Flow T T' q) (hr : r ∈ C) (hc : 1 < C.card)
    (hag : PairsAgree T T' C) : Allocation T T' C r (potential T T' C q) := by
  refine allocation_of_local hr hc hag h.leaf h.join ?_
  intro A ha
  have ha' : A ∈ traces T' r C := hag.traces_eq hr ▸ ha
  have hd := lowEnd_exists T hr ha
  have he := lowEnd_exists T' hr ha'
  have hg := highEnd_exists T hr ha
  have hh := highEnd_exists T' hr ha'
  exact h.lifts hr hag ha hd.1 he.1 hg.1 hh.1 (hd.2 _ hg.1) (he.2 _ hh.1)

theorem Flow.balanced (h : Flow T T' q) (hc : 1 < C.card) (hag : PairsAgree T T' C) :
    Balanced T T' C := by
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  exact (h.allocation hr hc hag).balanced hr hc hag

end WantedExt.Biology.TBRKernelWanted.Kernel
