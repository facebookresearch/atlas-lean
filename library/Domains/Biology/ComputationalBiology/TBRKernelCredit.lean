/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelRuns
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# The two orientations of an edge outside the spans

An orientation facing the end of a pendant triple gets two units of credit. In exchange,
the reverse orientation gets none: a second taxon there would activate a guarded link.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {A B C D E S L : Finset X} {r x : X}

def NoPendant (T T' : UnrootedBinaryTree X) : Prop := ∀ a b c x, ¬ Pendant31 T T' a b c x

def NoGuard (T T' : UnrootedBinaryTree X) : Prop :=
  ∀ L d x a b c, ¬ GuardedLink T T' L d x a b c

def Heavy (T T' : UnrootedBinaryTree X) (S : Finset X) : Prop :=
  ∃ a b c, Barrier T' T S a b c

open Classical in
noncomputable def credit (T T' : UnrootedBinaryTree X) (S : Finset X) : ℕ :=
  if Heavy T T' Sᶜ then 0 else if Heavy T T' S then 2 else 1

theorem credit_pair (T T' : UnrootedBinaryTree X) (S : Finset X) :
    credit T T' S + credit T T' Sᶜ ≤ 2 := by
  classical
  simp only [credit, compl_compl]
  split_ifs <;> omega

theorem credit_singleton (hp : NoPendant T' T) (x : X) : 1 ≤ credit T T' {x}ᶜ := by
  have hn : ¬ Heavy T T' {x} := by
    rintro ⟨a, b, c, h⟩
    have hn₁ := h.na
    have hn₂ := h.nb
    have hn₃ := h.nc
    refine hp a b c x ⟨?_, h.pair, h.triple, h.one, h.two, h.three⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, List.nodup_cons, List.nodup_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hn₁ hn₂ hn₃ ⊢
    grind
  simp only [credit, compl_compl, hn, ↓reduceIte]
  split <;> omega

theorem ChainCond.flip (h : ChainCond T S) : ChainCond T Sᶜ := by
  intro hn hn'
  rw [compl_compl] at hn'
  exact compl_mem_edgeSplits (h hn' hn)

theorem credit_two {a b : X} (hg : NoGuard T' T) (hab : {b, a} ∈ edgeSplits T')
    (ha : a ∉ S) (hb : b ∉ insert a S) (h₁ : ChainCond T (insert a S))
    (h₂ : ChainCond T (insert b (insert a S))) : 1 ≤ credit T T' S := by
  have hrev : ¬ Heavy T T' Sᶜ := by
    rintro ⟨u, v, w, h⟩
    let L := (insert b (insert a S))ᶜ
    have hL : insert b L = (insert a S)ᶜ := by
      ext y
      by_cases he : y = b
      · subst y; exact iff_of_true (Finset.mem_insert_self _ _) (Finset.mem_compl.mpr hb)
      · simp [he, L]
    have hL' : insert a (insert b L) = Sᶜ := by
      rw [hL]
      ext y
      by_cases he : y = a <;> simp [he, ha]
    apply hg L b a u v w
    refine ⟨by simp [L], by rw [hL]; simp, by rwa [Finset.pair_comm], h₂.flip,
      by rw [hL]; exact h₁.flip, by rwa [hL']⟩
  simp only [credit, hrev, ↓reduceIte]
  split <;> omega

theorem credit_three {a b c : X} (hg : NoGuard T' T) (hs : S ∈ edgeSplits T)
    (ha : a ∉ S) (hb : b ∉ insert a S) (hc : c ∉ insert b (insert a S))
    (h₁ : ChainCond T (insert a S)) (h₂ : ChainCond T (insert b (insert a S)))
    (h₃ : ChainCond T (insert c (insert b (insert a S))))
    (hab : {b, a} ∈ edgeSplits T') (habc : {c, b, a} ∈ edgeSplits T') : 2 ≤ credit T T' S := by
  have hh : Heavy T T' S := ⟨a, b, c, ha, hb, hc, hab, habc, hs,
    h₁.mem (Finset.mem_insert_self _ _) hb, h₂.mem (Finset.mem_insert_self _ _) hc, h₃⟩
  have h := credit_two hg hab ha hb h₁ h₂
  simp only [credit, hh, ↓reduceIte] at h ⊢
  split_ifs at h ⊢ <;> omega

/- A credit bound on any continuation of an exposed run. -/
def Extends (T T' : UnrootedBinaryTree X) (D E : Finset X) (n : ℕ) : Prop :=
  n ≤ 3 ∧ (∀ z, z ∉ D → z ∉ E → ChainCond T (insert z D) → ChainCond T' (insert z E) →
    n + 1 ≤ 3 ∧ (∀ y, y ∉ insert z D → y ∉ insert z E →
      ChainCond T (insert y (insert z D)) → ChainCond T' (insert y (insert z E)) →
      n + 2 ≤ 3 ∧ ∀ x, x ∉ insert y (insert z D) → x ∉ insert y (insert z E) →
        ChainCond T (insert x (insert y (insert z D))) →
        ChainCond T' (insert x (insert y (insert z E))) → False))

theorem Run.extends {n} (h : Run T T' D E n) (hn : NoChain T T') (hp : 0 < n) :
    Extends T T' D E n := by
  refine ⟨h.le_three hn, fun z hz hz' h₁ h₂ => ?_⟩
  have h' := Run.step z h hz hz' h₁ h₂
  refine ⟨h'.le_three hn, fun y hy hy' h₃ h₄ => ?_⟩
  have h'' := Run.step y h' hy hy' h₃ h₄
  refine ⟨h''.le_three hn, fun x hx hx' h₅ h₆ => ?_⟩
  have := (Run.step x h'' hx hx' h₅ h₆).le_three hn
  omega

theorem Extends.step {n} (h : Extends T T' D E n) {z : X} (hz : z ∉ D) (hz' : z ∉ E)
    (h₁ : ChainCond T (insert z D)) (h₂ : ChainCond T' (insert z E)) :
    Extends T T' (insert z D) (insert z E) (n + 1) := by
  obtain ⟨hn, h⟩ := h.2 z hz hz' h₁ h₂
  exact ⟨hn, fun y hy hy' hu hv => ⟨(h y hy hy' hu hv).1, fun x hx hx' hw hw' =>
    ((h y hy hy' hu hv).2 x hx hx' hw hw').elim⟩⟩

theorem Extends.flip {n} (h : Extends T T' D E n) : Extends T' T E D n := by
  refine ⟨h.1, fun z h₁ h₂ k₁ k₂ => ?_⟩
  obtain ⟨h₀, h⟩ := h.2 z h₂ h₁ k₂ k₁
  refine ⟨h₀, fun y h₃ h₄ k₃ k₄ => ?_⟩
  obtain ⟨h₀, h⟩ := h y h₄ h₃ k₄ k₃
  exact ⟨h₀, fun x h₅ h₆ k₅ k₆ => h x h₆ h₅ k₆ k₅⟩

theorem split_of_small (hX : 3 < Fintype.card X) (h : ChainCond T A) (hn : A.Nonempty)
    (hc : A.card ≤ 3) : A ∈ edgeSplits T := by
  exact h hn (by rw [← Finset.card_pos, Finset.card_compl]; omega)

theorem credit_extends (hX : 3 < Fintype.card X) (hg : NoGuard T' T) (hn : NoChain T T')
    (hs : S ∈ edgeSplits T) (hx : x ∉ S) (h₁ : insert x S ∈ edgeSplits T) :
    Extends T T' (insert x S) {x} (3 - credit T T' S) := by
  have hr : Run T T' (insert x S) {x} 1 := Run.step x
    (Run.nil (D := S) (D' := ∅) (T := T) (T' := T') (fun _ _ => hs) (by simp [ChainCond]))
    hx (by simp) (fun _ _ => h₁) (fun _ _ => singleton_mem_edgeSplits T' x)
  refine ⟨Nat.sub_le _ _, fun y hy hy' h₂ h₂' => ?_⟩
  have hb := split_of_small hX h₂' (by simp) (Finset.card_le_two.trans (by decide))
  have he := credit_two hg hb hx hy (fun _ _ => h₁) h₂
  refine ⟨by omega, fun z hz hz' h₃ h₃' => ?_⟩
  have hc := split_of_small hX h₃' (by simp) Finset.card_le_three
  have he' := credit_three hg hs hx hy hz (fun _ _ => h₁) h₂ h₃ hb hc
  exact ⟨by omega, ((hr.extends hn (by decide)).2 y hy hy' h₂ h₂' |>.2 z hz hz' h₃ h₃').2⟩

theorem Run.flip {n} (h : Run T T' D E n) : Run T' T E D n := by
  induction h with
  | nil h₁ h₂ => exact .nil h₂ h₁
  | step x _ h₁ h₂ k₁ k₂ ih => exact .step x ih h₂ h₁ k₂ k₁

theorem flip_step {y : X} (h : y ∉ A) : Aᶜ = insert y (insert y A)ᶜ := by
  ext z
  by_cases he : z = y <;> simp [he, h]

theorem credit_root_pos {n : ℕ} (hX : 3 < Fintype.card X) (hg : NoGuard T' T)
    (h : Run T T' D E (n + 1)) (hx : x ∉ S) (hd : Dᶜ = insert x S) (he : Eᶜ = {x}) :
    1 ≤ credit T T' S := by
  cases h with
  | @step A B _ y h hy hy' h₁ _ =>
    have ha := (flip_step hy).trans (congrArg (insert y) hd)
    have hb := (flip_step hy').trans (congrArg (insert y) he)
    have hxy : y ∉ insert x S := by rw [← hd]; simp
    have hs := h₁.flip
    have hu := h.conds.1.flip
    have hv := h.conds.2.flip
    rw [hd] at hs
    rw [ha] at hu
    rw [hb] at hv
    exact credit_two hg (split_of_small hX hv (by simp) (Finset.card_le_two.trans (by decide)))
      hx hxy hs hu

theorem credit_root_two {n : ℕ} (hX : 3 < Fintype.card X) (hg : NoGuard T' T)
    (h : Run T T' D E (n + 2)) (hx : x ∉ S) (hs : S ∈ edgeSplits T)
    (hd : Dᶜ = insert x S) (he : Eᶜ = {x}) : 2 ≤ credit T T' S := by
  cases h with
  | @step A B _ y h hy hy' h₁ _ =>
    have ha := (flip_step hy).trans (congrArg (insert y) hd)
    have hb := (flip_step hy').trans (congrArg (insert y) he)
    have hxy : y ∉ insert x S := by rw [← hd]; simp
    have h₁' := h₁.flip
    rw [hd] at h₁'
    cases h with
    | @step F G _ z h hz hz' h₂ h₂' =>
      have hf := (flip_step hz).trans (congrArg (insert z) ha)
      have hG := (flip_step hz').trans (congrArg (insert z) hb)
      have hz₀ : z ∉ insert y (insert x S) := by rw [← ha]; simp
      have hu := h.conds.1.flip
      have hv := h.conds.2.flip
      have hk := h₂.flip
      have hk' := h₂'.flip
      rw [hf] at hu
      rw [hG] at hv
      rw [ha] at hk
      rw [hb] at hk'
      exact credit_three hg hs hx hxy hz₀ h₁' hk hu
        (split_of_small hX hk' (by simp) (Finset.card_le_two.trans (by decide)))
        (split_of_small hX hv (by simp) Finset.card_le_three)

end WantedExt.Biology.TBRKernelWanted.Kernel
