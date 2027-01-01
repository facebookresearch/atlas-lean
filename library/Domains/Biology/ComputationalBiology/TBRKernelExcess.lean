/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelDemand
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Edges with excess charge

After the first four reductions, every outside edge has cost at most four. A cost above
three requires either a pendant triple, a pair at both ends, or a pair opposite a singleton.
The two orientations of an edge contribute equal total costs.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {C D E S : Finset X} {x a b c : X} {P : Finset (Finset X)}

theorem BasicReduced.flip (h : BasicReduced T T') : BasicReduced T' T :=
  ⟨fun x y hx ht ht' => h.cherry x y hx ht' ht, noChain_flip h.chain,
    h.guard', h.guard, h.pendant', h.pendant⟩

theorem Barrier.gate (h : Barrier T T' S a b c) : PairGate T T' S a b :=
  ⟨h.na, h.nb, by rw [Finset.pair_comm]; exact h.pair, h.side, h.one, fun _ _ => h.two⟩

theorem Barrier.many (h : Barrier T T' S a b c) : 3 ≤ Sᶜ.card := by
  have hb : b ≠ a := fun e => h.nb (by simp [e])
  have hc : c ∉ ({b, a} : Finset X) := by
    intro he
    exact h.nc (by simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; tauto)
  have hsub : ({c, b, a} : Finset X) ⊆ Sᶜ :=
    fun _ he => Finset.mem_compl.mpr (Finset.disjoint_right.mp h.disjoint he)
  have := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hc, Finset.card_pair hb] at this

theorem Heavy.no_pair (hh : Heavy T T' S) (hn : NoGuard T' T) :
    ¬ ∃ u v, PairGate T' T Sᶜ u v := by
  obtain ⟨a, b, c, h⟩ := hh
  rintro ⟨u, v, g⟩
  let L := (insert v (insert u Sᶜ))ᶜ
  have hl : insert v L = (insert u Sᶜ)ᶜ := (flip_step g.hb).symm
  have hl' : insert u (insert v L) = S := by rw [hl, ← flip_step g.ha, compl_compl]
  exact hn L v u a b c ⟨by simp [L], by rw [hl]; simp, g.pair, g.two.flip,
    by rw [hl]; exact fun _ _ => compl_mem_edgeSplits g.one, by rwa [hl']⟩

theorem Heavy.other (hh : Heavy T T' S) (hn : BasicReduced T T') : demand T T' Sᶜ = 1 := by
  have h0 : S.card ≠ 1 := by
    intro he
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp he
    have hc := credit_singleton hn.pendant' z
    have ht : Heavy T T' {z} := hz ▸ hh
    simp [credit, ht] at hc
  have h1 := hh.no_pair hn.guard'
  have h2 : ¬ Heavy T T' Sᶜ := fun ⟨a, b, _, h⟩ => h1 ⟨a, b, h.gate⟩
  simp [demand, h0, h1, h2]

theorem demand_le_three (T T' : UnrootedBinaryTree X) (S : Finset X) : demand T T' S ≤ 3 := by
  unfold demand
  split_ifs <;> decide

theorem demand_le_two (hh : ¬ Heavy T T' S) : demand T T' S ≤ 2 := by
  simp only [demand, hh, ↓reduceIte]
  split_ifs <;> decide

theorem cost_le (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) (S : Finset X) :
    cost T T' P S ≤ demand T T' S := by
  unfold cost; split <;> omega

theorem cost_pair_bound (hn : BasicReduced T T') (P : Finset (Finset X)) (S : Finset X) :
    cost T T' P S + cost T T' P Sᶜ ≤ 4 := by
  refine (Nat.add_le_add (cost_le T T' P S) (cost_le T T' P Sᶜ)).trans ?_
  by_cases h : Heavy T T' S
  · rw [h.other hn]; have := demand_le_three T T' S; omega
  by_cases h' : Heavy T T' Sᶜ
  · have he := h'.other hn
    rw [compl_compl] at he
    have := demand_le_three T T' Sᶜ
    omega
  have := demand_le_two h
  have := demand_le_two h'
  omega

open Classical in
noncomputable def expensive (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) :=
  (outside T P).filter (fun S => 3 < cost T T' P S + cost T T' P Sᶜ)

open Classical in
noncomputable def spare (T T' : UnrootedBinaryTree X) (P : Finset (Finset X)) :=
  ∑ S ∈ outside T P, (3 - (cost T T' P S + cost T T' P Sᶜ))

theorem bill_identity (hn : BasicReduced T T') (P : Finset (Finset X)) :
    bill T T' P + spare T T' P = 3 * (outside T P).card + (expensive T T' P).card := by
  classical
  unfold bill spare expensive
  rw [← Finset.sum_add_distrib, Finset.card_filter, Nat.mul_comm, ← smul_eq_mul,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have := cost_pair_bound hn P S
  split_ifs <;> omega

theorem expensive_compl (h : S ∈ expensive T T' P) : Sᶜ ∈ expensive T T' P := by
  classical
  obtain ⟨ho, he⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨outside_compl ho, by rw [compl_compl, Nat.add_comm]; exact he⟩

theorem expensive_payer (h : S ∈ expensive T T' P) :
    ∃ x, S ∈ payers T P x := by
  have hle := (cost_le T T' P Sᶜ).trans (demand_le_three T T' Sᶜ)
  have hh := (Finset.mem_filter.mp h).2
  have hpos : 0 < cost T T' P S := by omega
  unfold cost at hpos
  split_ifs at hpos with hm
  · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hm
    exact ⟨x, hx⟩
  · omega

def Shape22 (T T' : UnrootedBinaryTree X) (S : Finset X) : Prop :=
  ∃ a b c d, PairGate T' T S a b ∧ PairGate T' T Sᶜ c d

def Shape31 (T T' : UnrootedBinaryTree X) (S : Finset X) : Prop :=
  ∃ x, x ∈ S ∧ insert x Sᶜ ∈ edgeSplits T ∧ Heavy T T' S

def Shape21 (T T' : UnrootedBinaryTree X) (S : Finset X) : Prop :=
  ∃ x a b, S = {x} ∧ PairGate T' T S a b

theorem costly_triple (hn : BasicReduced T T') (h : S ∈ expensive T T' P)
    (hh : Heavy T T' S) : Shape31 T T' S := by
  classical
  obtain ⟨x, hx⟩ := expensive_payer (expensive_compl h)
  obtain ⟨-, hx, h₁ | h₁⟩ := Finset.mem_filter.mp hx
  · have h₀ := hh.other hn
    simp [demand, h₁] at h₀
  · exact ⟨x, by simpa using hx, h₁.2, hh⟩

theorem costly_classification (hX : 3 < Fintype.card X) (hn : BasicReduced T T')
    (h : S ∈ expensive T T' P) : Shape31 T T' S ∨ Shape31 T T' Sᶜ ∨ Shape22 T T' S ∨
      Shape21 T T' S ∨ Shape21 T T' Sᶜ := by
  by_cases h₁ : Heavy T T' S
  · exact .inl (costly_triple hn h h₁)
  by_cases h₂ : Heavy T T' Sᶜ
  · exact .inr (.inl (costly_triple hn (expensive_compl h) h₂))
  have hhigh := (Finset.mem_filter.mp h).2
  have hx := cost_le T T' P S
  have hy := cost_le T T' P Sᶜ
  have := demand_le_two h₁
  have := demand_le_two h₂
  have aux : ∀ A, 2 ≤ demand T T' A → Aᶜ.card = 1 ∨ ∃ a b, PairGate T' T A a b := by
    intro A hA
    by_cases h : Heavy T T' A
    · obtain ⟨a, b, c, hb⟩ := h
      exact .inr ⟨a, b, hb.gate⟩
    by_contra! he
    have hn : ¬ ∃ a b, PairGate T' T A a b := by simpa using he.2
    simp [demand, he.1, hn, h] at hA
  have h₃ := aux S (by omega)
  have h₄ := aux Sᶜ (by omega)
  rw [compl_compl] at h₄
  refine .inr (.inr ?_)
  rcases h₃ with h₃ | ⟨a, b, g⟩ <;> rcases h₄ with h₄ | ⟨c, d, g'⟩
  · rw [Finset.card_compl] at h₃; omega
  · obtain ⟨x, he⟩ := Finset.card_eq_one.mp h₃
    exact .inr (.inr ⟨x, c, d, he, g'⟩)
  · obtain ⟨x, he⟩ := Finset.card_eq_one.mp h₄
    exact .inr (.inl ⟨x, a, b, he, g⟩)
  · exact .inl ⟨a, b, c, d, g, g'⟩

theorem excess_gap {F : Finpartition (Finset.univ : Finset X)} (hX : 3 < Fintype.card X)
    (hn : BasicReduced T T') (hf : IsAgreementForest T T' F)
    (he : F.parts.card = mafNumber T T' + 1) (hbig : 9 * mafNumber T T' - 8 < Fintype.card X) :
    spare T T' F.parts + spare T' T F.parts + 4 ≤
      (expensive T T' F.parts).card + (expensive T' T F.parts).card := by
  have := bill_identity hn F.parts
  have := bill_identity hn.flip F.parts
  have := bound_with_bill hX hn.cherry hn.chain hf he
  omega

end WantedExt.Biology.TBRKernelWanted.Kernel
