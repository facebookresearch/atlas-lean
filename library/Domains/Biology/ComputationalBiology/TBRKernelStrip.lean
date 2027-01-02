/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelFlow
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Maximal common runs at an aligned edge

Peel the common leaves from a pair of edge sides. At a proper split this operation is
unambiguous unless the two trees have a common cherry. The runs on opposite sides of a
split concatenate, so their combined length is at most three after chain reduction.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {D E G H L M : Finset X} {x y : X} {m n : ℕ}

def Tip (T T' : UnrootedBinaryTree X) (D E : Finset X) (x : X) : Prop :=
  x ∈ D ∧ x ∈ E ∧ ChainCond T (D.erase x) ∧ ChainCond T' (E.erase x)

theorem pair_of_tips (hd : D ∈ edgeSplits T) (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y)
    (h₁ : ChainCond T (D.erase x)) (h₂ : ChainCond T (D.erase y)) : D = {x, y} := by
  obtain ⟨z, hz⟩ := compl_nonempty_of_mem_edgeSplits hd
  have hzx : z ∉ D.erase x := fun e => Finset.mem_compl.mp hz (Finset.mem_of_mem_erase e)
  have hzy : z ∉ D.erase y := fun e => Finset.mem_compl.mp hz (Finset.mem_of_mem_erase e)
  have hxy : x ∈ D.erase y := Finset.mem_erase.mpr ⟨hne, hx⟩
  have hyx : y ∈ D.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
  refine Finset.Subset.antisymm ?_ (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  intro w hw
  by_contra he
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  exact not_four (h₁.mem hyx hzx) (h₂.mem hxy hzy) (Finset.mem_erase.mpr ⟨he.1, hw⟩)
    (Finset.mem_erase.mpr ⟨he.2, hw⟩) hyx (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
    hxy hzx hzy

theorem Tip.unique (h : Tip T T' D E x) (h' : Tip T T' D E y) (hn : NoCherry T T')
    (hd : D ∈ edgeSplits T) (he : E ∈ edgeSplits T') : x = y := by
  by_contra hne
  have h₁ := pair_of_tips hd h.1 h'.1 hne h.2.2.1 h'.2.2.1
  have h₂ := pair_of_tips he h.2.1 h'.2.1 hne h.2.2.2 h'.2.2.2
  exact hn x y hne (h₁ ▸ hd) (h₂ ▸ he)

/- The exposed common segment starts at `L,M` and ends at `D,E`. -/
inductive Strip (T T' : UnrootedBinaryTree X) (L M : Finset X) : Finset X → Finset X → ℕ → Prop
  | base : ChainCond T L → ChainCond T' M → (∀ x, ¬ Tip T T' L M x) → Strip T T' L M L M 0
  | step {D E : Finset X} {n : ℕ} (x : X) : Strip T T' L M D E n → x ∉ D → x ∉ E →
      insert x D ∈ edgeSplits T → insert x E ∈ edgeSplits T' →
        Strip T T' L M (insert x D) (insert x E) (n + 1)

theorem Strip.run (h : Strip T T' L M D E n) : Run T T' D E n := by
  induction h with
  | base h₁ h₂ _ => exact .nil h₁ h₂
  | step z _ hz hz' hd he ih => exact .step z ih hz hz' (fun _ _ => hd) (fun _ _ => he)

theorem Strip.flip (h : Strip T T' L M D E n) : Strip T' T M L E D n := by
  induction h with
  | base h₁ h₂ hn => exact .base h₂ h₁ fun z h => hn z ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  | step z _ hz hz' hd he ih => exact .step z ih hz' hz he hd

theorem Strip.card (h : Strip T T' L M D E n) : D.card = L.card + n ∧ E.card = M.card + n := by
  induction h with
  | base => simp
  | step z _ hz hz' _ _ ih =>
    rw [Finset.card_insert_of_notMem hz, Finset.card_insert_of_notMem hz']
    omega

theorem Strip.sub (h : Strip T T' L M D E n) : L ⊆ D ∧ M ⊆ E := by
  induction h with
  | base => exact ⟨le_rfl, le_rfl⟩
  | step z _ _ _ _ _ ih => exact ⟨ih.1.trans (Finset.subset_insert _ _),
      ih.2.trans (Finset.subset_insert _ _)⟩

theorem Strip.tip (h : Strip T T' L M D E (n + 1)) : ∃ x, Tip T T' D E x := by
  cases h with
  | step z h hz hz' _ _ =>
    exact ⟨z, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
      by rw [Finset.erase_insert hz]; exact h.run.conds.1,
      by rw [Finset.erase_insert hz']; exact h.run.conds.2⟩

theorem Strip.peel (h : Strip T T' L M D E (n + 1)) (hn : NoCherry T T')
    (hx : Tip T T' D E x) : Strip T T' L M (D.erase x) (E.erase x) n := by
  cases h with
  | step z h hz hz' hd he =>
    have ht : Tip T T' _ _ z := ⟨Finset.mem_insert_self z _, Finset.mem_insert_self z _,
      by rw [Finset.erase_insert hz]; exact h.run.conds.1,
      by rw [Finset.erase_insert hz']; exact h.run.conds.2⟩
    rw [hx.unique ht hn hd he, Finset.erase_insert hz, Finset.erase_insert hz']
    exact h

theorem Strip.unique (h : Strip T T' L M D E n) (h' : Strip T T' G H D E m)
    (hn : NoCherry T T') : L = G ∧ M = H ∧ n = m := by
  induction n generalizing D E m with
  | zero =>
    cases h with | base _ _ hh =>
    cases m with
    | zero => cases h'; exact ⟨rfl, rfl, rfl⟩
    | succ m => obtain ⟨x, hx⟩ := h'.tip; exact (hh x hx).elim
  | succ n ih =>
    obtain ⟨x, hx⟩ := h.tip
    cases m with
    | zero => cases h' with | base _ _ hh => exact (hh x hx).elim
    | succ m =>
      obtain ⟨hl, hm, hnm⟩ := ih (h.peel hn hx) (h'.peel hn hx)
      exact ⟨hl, hm, congrArg Nat.succ hnm⟩

theorem exists_strip (hd : ChainCond T D) (he : ChainCond T' E) (hd' : Dᶜ.Nonempty)
    (he' : Eᶜ.Nonempty) : ∃ L M n, Strip T T' L M D E n := by
  induction D using Finset.strongInductionOn generalizing E with
  | _ D ih =>
    by_cases ht : ∃ x, Tip T T' D E x
    · obtain ⟨x, hx, hx', ha, hb⟩ := ht
      obtain ⟨L, M, n, h⟩ := ih (D.erase x) (Finset.erase_ssubset hx) ha hb
        ⟨x, by simp⟩ ⟨x, by simp⟩
      have h₁ : insert x (D.erase x) ∈ edgeSplits T := by
        rw [Finset.insert_erase hx]; exact hd ⟨x, hx⟩ hd'
      have h₂ : insert x (E.erase x) ∈ edgeSplits T' := by
        rw [Finset.insert_erase hx']; exact he ⟨x, hx'⟩ he'
      have hh := Strip.step x h (Finset.notMem_erase _ _) (Finset.notMem_erase _ _) h₁ h₂
      rw [Finset.insert_erase hx, Finset.insert_erase hx'] at hh
      exact ⟨_, _, _, hh⟩
    · exact ⟨D, E, 0, .base hd he fun x hx => ht ⟨x, hx⟩⟩

theorem Aligned.strip (h : Aligned T T' D E) : ∃ L M n, Strip T T' L M D E n :=
  exists_strip (fun _ _ => h.left) (fun _ _ => h.right) (compl_nonempty_of_mem_edgeSplits h.left)
    (compl_nonempty_of_mem_edgeSplits h.right)

theorem Strip.through (h : Strip T T' L M D E n) (g : Run T T' Dᶜ Eᶜ m) :
    Run T T' Lᶜ Mᶜ (m + n) := by
  induction h generalizing m with
  | base => exact g
  | step z h hz hz' _ _ ih =>
    have h₁ := h.run.conds.1.flip
    have h₂ := h.run.conds.2.flip
    rw [flip_step hz] at h₁
    rw [flip_step hz'] at h₂
    have h₃ := Run.step z g (by simp) (by simp) h₁ h₂
    rw [← flip_step hz, ← flip_step hz'] at h₃
    have h₄ := ih h₃
    rwa [Nat.add_right_comm m 1, Nat.add_assoc] at h₄

theorem Strip.pair_bound (h : Strip T T' L M D E n) (h' : Strip T T' G H Dᶜ Eᶜ m)
    (hn : NoChain T T') : m + n ≤ 3 := (h.through h'.run).le_three hn

end WantedExt.Biology.TBRKernelWanted.Kernel
