/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelStrip
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# A short neighbouring arm at a fork

At a fork next to a costly end with two nonempty runs, the run towards the far pair
has length one and ends at a nonsingleton split in both trees. This holds also for
a broken side with a singleton in the middle.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x d a b u : X} {U V M N P Q D E : Finset X} {m n : ℕ}

theorem SingleFront.no_terminal (h : SingleFront T T' x d a b) (hn : Tight T T')
    (hu : Arms {d} U V) (hu' : Arms {d, x} M N) (ha : a ∈ M) (hb : b ∈ M)
    (hX : 5 < Fintype.card X) (hv : ChainCond T V) (hr : Run T T' U M 1) (he : U.card = 1) :
    False := by
  cases hr with | @step D E _ v h₀ hv₀ hv₁ hv₂ hv₃ =>
  have hvU := Finset.mem_insert_self v D
  have hvM := Finset.mem_insert_self v E
  have hdU := Finset.disjoint_left.mp hu.du (Finset.mem_singleton_self d)
  have hdv : d ≠ v := fun e => hdU (e.symm ▸ hvU)
  have hU : insert v D = ({v} : Finset X) := Finset.Subset.antisymm
    (fun _ hz => Finset.mem_singleton.mpr (Finset.card_le_one.mp he.le _ hz _ hvU))
    (Finset.singleton_subset_iff.mpr hvU)
  have heq : Vᶜ = ({d, v} : Finset X) := by
    ext z
    rw [hu.mem, hU, Finset.mem_singleton, Finset.mem_insert]
  have hxM : x ∉ insert v E := Finset.disjoint_left.mp hu'.du (by simp)
  have hdx : d ≠ x := fun e => h.other (by simp [e])
  have hxV : x ∈ V := by
    have hh : x ∉ Vᶜ := by rw [heq]; simp [hdx.symm, show x ≠ v from fun e => hxM (e.symm ▸ hvM)]
    simpa using hh
  have hdc : {d, v} ∈ edgeSplits T := by
    rw [← heq]
    exact hv.flip.mem (by rw [heq]; simp : d ∈ Vᶜ) (by simp [hxV] : x ∉ Vᶜ)
  have hvK : v ∉ ({b, a, x} : Finset X) := by
    intro hvk
    have hsize : ({b, a, x} : Finset X).card = 3 := by
      simp [h.pair.ab.symm, h.pair.xb.symm, h.pair.xa.symm]
    have hi : ¬ ({b, a, x} : Finset X) ⊆ {d, v} := fun h => by
      have := (Finset.card_le_card h).trans Finset.card_le_two
      omega
    obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp hi
    have hnot : ¬ Finset.univ ⊆ ({d,v} ∪ {b,a,x} : Finset X) := by
      intro hh
      have := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, Finset.card_pair hdv] at this
      omega
    obtain ⟨z, -, hz⟩ := Finset.not_subset.mp hnot
    rw [Finset.mem_union, not_or] at hz
    exact not_four hdc h.pair.triple (by simp) hvk (by simp) h.other hw' hw hz.1 hz.2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvK
  have haE := (Finset.mem_insert.mp ha).resolve_left (Ne.symm hvK.2.1)
  have hbE := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hvK.1)
  have hvroute := OnRoute.of_tail h₀.conds.2 hv₃ hv₁ hxM haE hbE
  refine hn.route x a b {d, v} V ∅ ⟨h.pair, .inr ⟨Finset.card_pair hdv, rfl⟩, ?_, hv,
    by simp [ChainCond], ?_, by simp, by simp, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | he
    · exact h.route
    · exact Finset.mem_singleton.mp he ▸ hvroute
  · rw [← heq]; exact Finset.disjoint_left.mpr fun _ h₁ h₂ => Finset.mem_compl.mp h₂ h₁
  · intro z hz
    rw [← heq] at hz
    exact .inl (by simpa using hz)

def Thin (U M : Finset X) (n : ℕ) : Prop := n = 1 ∧ 1 < U.card ∧ 1 < M.card

theorem Front.thin (h : Front T T' d x a b D E) (hn : DeepReduced T T')
    (hu : Arms D U V) (hu' : Arms E M N) (ha : a ∈ U)
    (hr : Run T T' U M (m + 1)) (hr' : Run T T' V N (n + 1)) : Thin U M (m + 1) := by
  cases m with
  | succ m => exact (h.no_long hn.fork hu hu' ha hr hr').elim
  | zero =>
    have hM : M.card ≠ 1 := fun he => h.no_terminal hn.reversed hu hu' ha hr he hr'
    cases hr with | @step _ M₀ _ u _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, haL, _⟩ := chain_facts h.chain
    have hne : u ≠ a := fun e => haL (e ▸ hu'.left (Finset.mem_insert_self _ _))
    exact ⟨rfl, Finset.one_lt_card_iff.mpr ⟨u, a, Finset.mem_insert_self _ _, ha, hne⟩,
      by have := (Finset.insert_nonempty u M₀).card_pos; omega⟩

theorem SingleFront.thin (h : SingleFront T T' x d a b) (hn : Tight T T') (hX : 5 < Fintype.card X)
    (hu : Arms {d} U V) (hu' : Arms {d, x} M N) (ha : a ∈ M) (hb : b ∈ M)
    (hr : Run T T' U M (m + 1)) (hr' : Run T T' V N (n + 1)) : Thin U M (m + 1) := by
  have hv : V.Nonempty := by cases hr'; exact Finset.insert_nonempty _ _
  cases m with
  | succ m => exact (h.no_two hn hu hu' ha hb hr'.conds.1 hr'.conds.2 hv hr).elim
  | zero =>
    have hh : U.card ≠ 1 := fun he => h.no_terminal hn hu hu' ha hb hX hr'.conds.1 hr he
    have h₀ : U.Nonempty := by cases hr; exact Finset.insert_nonempty _ _
    exact ⟨rfl, by have := h₀.card_pos; omega, Finset.one_lt_card_iff.mpr ⟨a, b, ha, hb, h.pair.ab⟩⟩

theorem SingleFront.coherent (h : SingleFront T T' x d a b) (hX : 5 < Fintype.card X)
    (hu' : Arms {d, x} M N) (hm : M ∈ edgeSplits T') (hn : N ∈ edgeSplits T') (ha : a ∈ M) :
    b ∈ M := by
  by_contra hb
  have hnd := h.other
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnd
  have hbN : b ∈ N := by
    have hb' : b ∈ ({d, x} : Finset X)ᶜ := by simp [Ne.symm hnd.1, h.pair.xb.symm]
    rw [← hu'.union] at hb'
    exact (Finset.mem_union.mp hb').resolve_left hb
  have hnot : ¬ Finset.univ ⊆ ({a, b, d, x} : Finset X) := by
    intro hs
    have := Finset.card_le_card hs
    rw [Finset.card_univ] at this
    have := Finset.card_insert_le a ({b, d, x} : Finset X)
    have : ({b, d, x} : Finset X).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨z, -, hz⟩ := Finset.not_subset.mp hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hm' : z ∈ M ∪ N := by rw [hu'.union]; simp [hz.2.2]
  have hd : d ∉ ({a,b} : Finset X) := by simp [hnd.1, hnd.2.1]
  have hz' : z ∉ ({a,b} : Finset X) := by simp [hz.1, hz.2.1]
  rcases Finset.mem_union.mp hm' with hzM | hzN
  · exact not_four hm h.pair.pair ha (by simp) hzM hz' hb (by simp)
      (Finset.disjoint_left.mp hu'.du (by simp : d ∈ ({d,x} : Finset X))) hd
  · exact not_four hn h.pair.pair hbN (by simp) hzN hz' (Finset.disjoint_left.mp hu'.uv ha)
      (by simp) (Finset.disjoint_left.mp hu'.dv (by simp : d ∈ ({d,x} : Finset X))) hd

def Burden (T T' : UnrootedBinaryTree X) (D E : Finset X) : Prop :=
  (∃ d x a b, Front T T' d x a b D E) ∨
  (∃ d x a b, D = {d} ∧ E = {d,x} ∧ SingleFront T T' x d a b)

theorem Burden.thin (h : Burden T T' D E) (hn : Tight T T') (hX : 5 < Fintype.card X)
    (hu : Arms D U V) (hu' : Arms E M N) (hr : Run T T' U M (m + 1))
    (hr' : Run T T' V N (n + 1)) : Thin U M (m + 1) ∨ Thin V N (n + 1) := by
  rcases h with ⟨d, x, a, b, h⟩ | ⟨d, x, a, b, rfl, rfl, h⟩
  · obtain ⟨_, hda, _, hxa, _⟩ := chain_facts h.chain
    have ha : a ∈ U ∪ V := by
      rw [hu.union]
      rcases h.ends with ⟨he, -⟩ | ⟨he, -⟩ <;> simp [he, Ne.symm hda, Ne.symm hxa]
    rcases Finset.mem_union.mp ha with ha | ha
    · exact .inl (h.thin hn.toDeepReduced hu hu' ha hr hr')
    · exact .inr (h.thin hn.toDeepReduced hu.swap hu'.swap ha hr' hr)
  · have hda : d ≠ a := fun e => h.other (by simp [e])
    have ha : a ∈ M ∪ N := by rw [hu'.union]; simp [hda.symm, h.pair.xa.symm]
    have hm : M.Nonempty := by cases hr; exact Finset.insert_nonempty _ _
    have hn' : N.Nonempty := by cases hr'; exact Finset.insert_nonempty _ _
    have hm₀ := hr.conds.2 hm ⟨d, Finset.mem_compl.mpr (Finset.disjoint_left.mp hu'.du (by simp))⟩
    have hn₀ := hr'.conds.2 hn' ⟨d, Finset.mem_compl.mpr (Finset.disjoint_left.mp hu'.dv (by simp))⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact .inl (h.thin hn hX hu hu' ha (h.coherent hX hu' hm₀ hn₀ ha) hr hr')
    · exact .inr (h.thin hn hX hu.swap hu'.swap ha (h.coherent hX hu'.swap hn₀ hm₀ ha) hr' hr)

end WantedExt.Biology.TBRKernelWanted.Kernel
