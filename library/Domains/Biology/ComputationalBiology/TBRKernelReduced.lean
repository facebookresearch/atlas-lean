/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelExcess

/-!
# Neighbourhood conditions on edges of excess cost

The two trees cannot both have a costly singleton edge at the same leaf. The possible
pairs adjacent to that leaf are disjoint, so otherwise the double deletion applies.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {S L : Finset X} {x a b c d : X} {P : Finset (Finset X)}

def NoFork (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ (L : Finset X) (d x a b : X), ChainCond T' L → IsChain T' L [d, x, a, b] →
    (({x, d} ∈ edgeSplits T ∧ {a, b} ∈ edgeSplits T) ∨
      ({a, x} ∈ edgeSplits T ∧ {b, a, x} ∈ edgeSplits T)) →
    ¬ HasFrame T T' x a b (insert x (insert d L))

structure Reduced (T T' : UnrootedBinaryTree X) : Prop extends BasicReduced T T' where
  double : ∀ x a b c d, ¬ DoubleLink T T' x a b c d
  fork : NoFork T T'
  fork' : NoFork T' T
  near : ∀ x y, ¬ Neighbours T T' x y
  near' : ∀ x y, ¬ Neighbours T' T x y
  isolated : ∀ x y z L, ¬ ThreeBehind T T' x y z L
  isolated' : ∀ x y z L, ¬ ThreeBehind T' T x y z L

theorem Reduced.flip (h : Reduced T T') : Reduced T' T :=
  ⟨h.toBasicReduced.flip, fun x a b c d g => h.double x c d a b ⟨g.right, g.left, g.disj.symm⟩,
    h.fork', h.fork, h.near', h.near, h.isolated', h.isolated⟩

theorem PairGate.endPair (hX : 3 < Fintype.card X) (g : PairGate T' T {x} a b) :
    EndPair T T' x a b := by
  have ha := g.ha
  have hb := g.hb
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  exact ⟨Ne.symm ha, Ne.symm hb.2, Ne.symm hb.1, g.one,
    split_of_small hX g.two (by simp) Finset.card_le_three, g.pair⟩

theorem EndPair.disjoint (hX : 5 < Fintype.card X) (hn : NoCherry T T')
    (h : EndPair T T' x a b) (h' : EndPair T' T x c d) :
    Disjoint ({a, b} : Finset X) {c, d} := by
  by_contra he
  obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.mp he
  have hpt : p ∈ ({b, a, x} : Finset X) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    tauto
  have hx : x ∉ ({c, d} : Finset X) := by simp [h'.xa, h'.xb]
  have hu : ¬ Finset.univ ⊆ ({b, a, x} ∪ {c, d} : Finset X) := by
    intro hh
    have h₀ := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    have h₁ : ({b, a, x} : Finset X).card ≤ 3 := Finset.card_le_three
    have h₂ : ({c, d} : Finset X).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at h₀
    omega
  obtain ⟨z, -, hz⟩ := Finset.not_subset.mp hu
  rw [Finset.mem_union, not_or] at hz
  have hsub : ({c, d} : Finset X) ⊆ {a, b} := by
    intro y hy
    have hyx : y ≠ x := fun e => hx (e ▸ hy)
    have hym : y ∈ ({b, a, x} : Finset X) := by
      by_contra hh
      exact not_four h.triple h'.pair hpt hp' (by simp : x ∈ ({b, a, x} : Finset X)) hx
        hh hy hz.1 hz.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym ⊢
    tauto
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair h.ab, Finset.card_pair h'.ab])
  exact hn a b h.ab (heq ▸ h'.pair) h.pair

theorem Reduced.no_double_end (hn : Reduced T T') (hX : 5 < Fintype.card X)
    (h : Shape21 T T' {x}) (h' : Shape21 T' T {x}) : False := by
  obtain ⟨_, a, b, -, g⟩ := h
  obtain ⟨_, c, d, -, g'⟩ := h'
  have h₁ := g.endPair (by omega)
  have h₂ := g'.endPair (by omega)
  exact hn.double x a b c d ⟨h₁, h₂, h₁.disjoint hX hn.cherry h₂⟩

theorem expensive_singleton (hn : BasicReduced T T') (hX : 3 < Fintype.card X)
    (h : {x} ∈ expensive T T' P) : Shape21 T T' {x} := by
  have h₀ : ¬ Heavy T T' {x} := by
    intro hh
    have he := hh.other hn
    simp [demand] at he
  have h₁ : ¬ Heavy T T' {x}ᶜ := by
    rintro ⟨a, b, c, hh⟩
    have := hh.many
    simp at this
  have h₂ : ¬ ∃ a b, PairGate T' T {x}ᶜ a b := by
    rintro ⟨a, b, g⟩
    have ha := g.ha
    have hb := g.hb
    simp only [Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton, not_not, not_or] at ha hb
    exact hb.1 (hb.2.trans ha.symm)
  rcases costly_classification hX hn h with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ |
      ⟨_, _, c, d, -, g⟩ | he | ⟨_, a, b, -, g⟩
  · exact (h₀ he).elim
  · exact (h₁ he).elim
  · exact (h₂ ⟨c, d, g⟩).elim
  · exact he
  · exact (h₂ ⟨a, b, g⟩).elim

theorem Reduced.expensive_singletons (hn : Reduced T T') (hX : 5 < Fintype.card X) :
    Disjoint (Finset.univ.filter fun x => {x} ∈ expensive T T' P)
      (Finset.univ.filter fun x => {x} ∈ expensive T' T P) := by
  refine Finset.disjoint_left.mpr fun x h h' => hn.no_double_end (x := x) hX ?_ ?_
  · exact expensive_singleton hn.toBasicReduced (by omega) (Finset.mem_filter.mp h).2
  · exact expensive_singleton hn.toBasicReduced.flip (by omega) (Finset.mem_filter.mp h').2

end WantedExt.Biology.TBRKernelWanted.Kernel
