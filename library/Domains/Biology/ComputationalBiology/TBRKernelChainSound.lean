/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelSplits
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import Domains.Biology.ComputationalBiology.TBRAgreementForest

/-!
# The chain reduction keeps the maximum agreement forest number

The proof uses the edge splits along a common chain to regroup agreement forest parts.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

/-! ### Chains of four taxa -/

theorem forall_le_four {P : ℕ → Prop} : (∀ i ≤ 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    match i, hi with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4

/- The condition on one prefix of a chain. -/
def ChainCond {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X) (S : Finset X) :
    Prop :=
  S.Nonempty → Sᶜ.Nonempty → S ∈ edgeSplits T

theorem isChain_four_iff {X : Type} [Fintype X] [DecidableEq X] (T : UnrootedBinaryTree X)
    (L : Finset X) (x₁ x₂ x₃ x₄ : X) :
    IsChain T L [x₁, x₂, x₃, x₄] ↔ [x₁, x₂, x₃, x₄].Nodup ∧ x₁ ∉ L ∧ x₂ ∉ L ∧ x₃ ∉ L ∧
      x₄ ∉ L ∧ ChainCond T L ∧ ChainCond T (insert x₁ L) ∧
      ChainCond T (insert x₂ (insert x₁ L)) ∧ ChainCond T (insert x₃ (insert x₂ (insert x₁ L))) ∧
      ChainCond T (insert x₄ (insert x₃ (insert x₂ (insert x₁ L)))) := by
  have e : ∀ i ≤ 4, L ∪ ([x₁, x₂, x₃, x₄].take i).toFinset =
      [L, insert x₁ L, insert x₂ (insert x₁ L), insert x₃ (insert x₂ (insert x₁ L)),
        insert x₄ (insert x₃ (insert x₂ (insert x₁ L)))].getD i ∅ := by
    intro i hi
    match i, hi with
    | 0, _ => simp
    | 1, _ =>
      ext z
      simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, List.getD_cons_succ,
        List.getD_cons_zero]
      tauto
    | 2, _ =>
      ext z
      simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, List.getD_cons_succ,
        List.getD_cons_zero]
      tauto
    | 3, _ =>
      ext z
      simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, List.getD_cons_succ,
        List.getD_cons_zero]
      tauto
    | 4, _ =>
      ext z
      simp only [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, List.getD_cons_succ,
        List.getD_cons_zero]
      tauto
  unfold IsChain
  have hlen : [x₁, x₂, x₃, x₄].length = 4 := rfl
  rw [hlen]
  have hall : (∀ i ≤ 4, (L ∪ ([x₁, x₂, x₃, x₄].take i).toFinset).Nonempty →
      (L ∪ ([x₁, x₂, x₃, x₄].take i).toFinset)ᶜ.Nonempty →
      L ∪ ([x₁, x₂, x₃, x₄].take i).toFinset ∈ edgeSplits T) ↔
      ∀ i ≤ 4, ChainCond T ([L, insert x₁ L, insert x₂ (insert x₁ L),
        insert x₃ (insert x₂ (insert x₁ L)),
        insert x₄ (insert x₃ (insert x₂ (insert x₁ L)))].getD i ∅) := by
    refine forall₂_congr fun i hi => ?_
    rw [e i hi]
    rfl
  rw [hall, forall_le_four]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.getD_cons_zero, List.getD_cons_succ]
  tauto

variable {X : Type} [Fintype X] [DecidableEq X] {T : UnrootedBinaryTree X}

/-! ### Tools on edge splits -/

/- Two edge splits cannot have taxa in all four of their intersections. -/
theorem not_four {C D : Finset X} (hC : C ∈ edgeSplits T) (hD : D ∈ edgeSplits T) {p q r s : X}
    (hp : p ∈ C) (hp' : p ∈ D) (hq : q ∈ C) (hq' : q ∉ D) (hr : r ∉ C) (hr' : r ∈ D)
    (hs : s ∉ C) (hs' : s ∉ D) : False := by
  rcases compatible_of_mem_edgeSplits hC hD with h | h | h | h
  · exact Finset.disjoint_left.mp h hp hp'
  · exact Finset.disjoint_left.mp h hq (Finset.mem_compl.mpr hq')
  · exact Finset.disjoint_left.mp h (Finset.mem_compl.mpr hr) hr'
  · exact Finset.disjoint_left.mp h (Finset.mem_compl.mpr hs) (Finset.mem_compl.mpr hs')

/- A set satisfying the chain condition and nonempty with nonempty complement is a split. -/
theorem ChainCond.mem {P : Finset X} (h : ChainCond T P) {p q : X} (hp : p ∈ P) (hq : q ∉ P) :
    P ∈ edgeSplits T :=
  h ⟨p, hp⟩ ⟨q, Finset.mem_compl.mpr hq⟩

/- **Between.** An edge split containing `c` but not `y` (before `c`) nor `y'` (after `c`) holds
no other taxon. -/
theorem subset_of_between {P Q C : Finset X} {c y y' : X} (hP : ChainCond T P)
    (hQ : ChainCond T Q) (hC : C ∈ edgeSplits T) (hPQ : P ⊆ Q) (hQP : ∀ z ∈ Q, z ∉ P → z = c)
    (hcP : c ∉ P) (hcQ : c ∈ Q) (hcC : c ∈ C) (hyP : y ∈ P) (hyC : y ∉ C) (hy'Q : y' ∉ Q)
    (hy'C : y' ∉ C) : C ⊆ {c} := by
  have hPs := hP.mem hyP hcP
  have hQs := hQ.mem hcQ hy'Q
  intro z hz
  rw [Finset.mem_singleton]
  by_cases hzP : z ∈ P
  · exact (not_four hC hPs hz hzP hcC hcP hyC hyP hy'C (fun h => hy'Q (hPQ h))).elim
  by_cases hzQ : z ∈ Q
  · exact hQP z hzQ hzP
  · exact (not_four hC hQs hcC hcQ hz hzQ hyC (hPQ hyP) hy'C hy'Q).elim

/- **Quartets along a chain.** With nested chain splits `P₀ ⊆ P₁ ⊆ P₂`, `c ∈ P₁ \ P₀` and
`d ∈ P₂ \ P₁`, the quartet of `c`, `d` and two taxa outside `P₂ \ P₀` is given by their sides. -/
theorem sep_pos {P₀ P₁ P₂ : Finset X} {c d z y : X} (h₀ : ChainCond T P₀)
    (h₁ : ChainCond T P₁) (h₂ : ChainCond T P₂) (h₀₁ : P₀ ⊆ P₁) (h₁₂ : P₁ ⊆ P₂) (hc₀ : c ∉ P₀)
    (hc₁ : c ∈ P₁) (hd₁ : d ∉ P₁) (hd₂ : d ∈ P₂) (hz : z ∈ P₀ ∨ z ∉ P₂) (hy : y ∈ P₀ ∨ y ∉ P₂) :
    (Separates T {z, c} {d, y} ↔ z ∈ P₀ ∧ y ∉ P₂) ∧
      (Separates T {c, d} {z, y} ↔ (z ∈ P₀ ↔ y ∈ P₀)) := by
  have hd₀ : d ∉ P₀ := fun h => hd₁ (h₀₁ h)
  have sep1 : ∀ {u v}, u ∈ P₀ → v ∉ P₂ → Separates T {u, c} {d, v} := fun hu hv =>
    ⟨P₁, h₁.mem hc₁ hd₁, by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h₀₁ hu, hc₁⟩,
      by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
        exact ⟨hd₁, fun h => hv (h₁₂ h)⟩⟩
  have sep0 : ∀ {u v}, u ∈ P₀ → v ∈ P₀ → Separates T {u, v} {c, d} := fun hu hv =>
    ⟨P₀, h₀.mem hu hc₀, by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hu, hv⟩,
      by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
        exact ⟨hc₀, hd₀⟩⟩
  have sep2 : ∀ {u v}, u ∉ P₂ → v ∉ P₂ → Separates T {c, d} {u, v} := fun hu hv =>
    ⟨P₂, h₂.mem hd₂ hu, by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨h₁₂ hc₁, hd₂⟩,
      by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
        exact ⟨hu, hv⟩⟩
  constructor
  · constructor
    · intro h
      rcases hz with hz | hz <;> rcases hy with hy | hy
      · exact absurd (by rw [Finset.pair_comm d y] at h; exact h)
          (not_separates_of_separates (sep0 hz hy))
      · exact ⟨hz, hy⟩
      · have h' := (sep1 hy hz)
        exact absurd (by rw [Finset.pair_comm y d, Finset.pair_comm c z]; exact h.symm)
          (not_separates_of_separates h')
      · exact absurd (by rw [Finset.pair_comm d y] at h; exact h)
          (not_separates_of_separates (sep2 hz hy).symm)
    · rintro ⟨hz, hy⟩
      exact sep1 hz hy
  · constructor
    · intro h
      rcases hz with hz | hz <;> rcases hy with hy | hy
      · exact iff_of_true hz hy
      · have h1 := sep1 hz hy
        rw [Finset.pair_comm z c] at h1
        exact absurd h1 (not_separates_of_separates h)
      · have h1 := sep1 hy hz
        rw [Finset.pair_comm y c] at h1
        rw [Finset.pair_comm z y] at h
        exact absurd h1 (not_separates_of_separates h)
      · exact iff_of_false (fun h' => hz (h₀₁.trans h₁₂ h')) (fun h' => hy (h₀₁.trans h₁₂ h'))
    · intro h
      by_cases hz0 : z ∈ P₀
      · exact (sep0 hz0 (h.mp hz0)).symm
      · have hz2 := hz.resolve_left hz0
        have hy2 := hy.resolve_left (fun h' => hz0 (h.mpr h'))
        exact sep2 hz2 hy2

/- **Splits around a link of a chain.** With chain splits `P₀ ⊆ P₁ = P₀ ∪ {c}` and
`P₂ = P₁ ∪ {d}`, an edge split containing `c` but not `d` is `P₁`, `{c}` or all but `d`. -/
theorem classify {P₀ P₁ P₂ C : Finset X} {c d : X} (h₀ : ChainCond T P₀) (h₁ : ChainCond T P₁)
    (h₂ : ChainCond T P₂) (hc₀ : c ∉ P₀) (hP₁ : P₁ = insert c P₀) (hd₁ : d ∉ P₁)
    (hP₂ : P₂ = insert d P₁) (hC : C ∈ edgeSplits T) (hcC : c ∈ C) (hdC : d ∉ C) :
    C = P₁ ∨ C = {c} ∨ C = {d}ᶜ := by
  have hc₁ : c ∈ P₁ := hP₁ ▸ Finset.mem_insert_self c P₀
  have hP₁s := h₁.mem hc₁ hd₁
  have hcomp : C ⊆ P₁ ∨ P₁ ⊆ C := by
    rcases compatible_of_mem_edgeSplits hC hP₁s with h | h | h | h
    · exact absurd hc₁ (Finset.disjoint_left.mp h hcC)
    · exact Or.inl fun z hz => by
        by_contra hn; exact Finset.disjoint_left.mp h hz (Finset.mem_compl.mpr hn)
    · exact Or.inr fun z hz => by
        by_contra hn; exact Finset.disjoint_left.mp h (Finset.mem_compl.mpr hn) hz
    · exact absurd (Finset.mem_compl.mpr hd₁)
        (Finset.disjoint_left.mp h (Finset.mem_compl.mpr hdC))
  rcases hcomp with hCP | hPC
  · by_cases h0 : P₀ ⊆ C
    · left
      refine le_antisymm hCP ?_
      rw [hP₁]
      exact Finset.insert_subset hcC h0
    · right; left
      obtain ⟨p, hp, hpC⟩ := Finset.not_subset.mp h0
      have hP₀s := h₀.mem hp hc₀
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hcC, fun z hz => ?_⟩
      have hz1 := hCP hz
      rw [hP₁, Finset.mem_insert] at hz1
      rcases hz1 with h | h
      · exact h
      · exact (not_four hC hP₀s hz h hcC hc₀ hpC hp hdC (fun h' => hd₁ (hP₁ ▸
          Finset.mem_insert_of_mem h'))).elim
  · by_cases hall : ∀ z, z ≠ d → z ∈ C
    · right; right
      ext z
      simp only [Finset.mem_compl, Finset.mem_singleton]
      exact ⟨fun hz h => hdC (h ▸ hz), hall z⟩
    · left
      push Not at hall
      obtain ⟨z, hzd, hzC⟩ := hall
      have hz2 : z ∉ P₂ := by
        rw [hP₂, Finset.mem_insert]
        rintro (h | h)
        · exact hzd h
        · exact hzC (hPC h)
      have hd₂ : d ∈ P₂ := hP₂ ▸ Finset.mem_insert_self d P₁
      have hP₂s := h₂.mem hd₂ hz2
      refine le_antisymm (fun w hw => ?_) hPC
      by_contra hw1
      have hw2 : w ∉ P₂ := by
        rw [hP₂, Finset.mem_insert]
        rintro (h | h)
        · exact hdC (h ▸ hw)
        · exact hw1 h
      exact not_four hC hP₂s hcC (hP₂ ▸ Finset.mem_insert_of_mem hc₁) hw hw2 hdC hd₂ hzC hz2

/- **Twins.** With chain splits around the link `c`, `d`, quartets avoiding both see `d` as `c`. -/
theorem sep_twin {P₀ P₁ P₂ : Finset X} {c d z₁ z₂ z₃ : X} (h₀ : ChainCond T P₀)
    (h₁ : ChainCond T P₁) (h₂ : ChainCond T P₂) (hc₀ : c ∉ P₀) (hP₁ : P₁ = insert c P₀)
    (hd₁ : d ∉ P₁) (hP₂ : P₂ = insert d P₁) (h₁c : z₁ ≠ c) (h₂c : z₂ ≠ c) (h₃c : z₃ ≠ c)
    (h₁d : z₁ ≠ d) (h₂d : z₂ ≠ d) (h₃d : z₃ ≠ d) :
    Separates T {d, z₁} {z₂, z₃} ↔ Separates T {c, z₁} {z₂, z₃} := by
  have hc₁ : c ∈ P₁ := hP₁ ▸ Finset.mem_insert_self c P₀
  have hd₂ : d ∈ P₂ := hP₂ ▸ Finset.mem_insert_self d P₁
  constructor
  · rintro ⟨C, hC, hdz, hzz⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl] at hdz hzz
    by_cases hcC : c ∈ C
    · exact ⟨C, hC, by simp [Finset.insert_subset_iff, hcC, hdz.2],
        by simp [Finset.insert_subset_iff, hzz.1, hzz.2]⟩
    · have hCc := compl_mem_edgeSplits hC
      rcases classify h₀ h₁ h₂ hc₀ hP₁ hd₁ hP₂ hCc (Finset.mem_compl.mpr hcC)
          (by rw [Finset.mem_compl, not_not]; exact hdz.1) with h | h | h
      · -- `C` is the complement of `P₁`
        have hz2 : z₂ ∈ P₀ := by
          have : z₂ ∈ Cᶜ := Finset.mem_compl.mpr hzz.1
          rw [h, hP₁, Finset.mem_insert] at this
          exact this.resolve_left h₂c
        have hz3 : z₃ ∈ P₀ := by
          have : z₃ ∈ Cᶜ := Finset.mem_compl.mpr hzz.2
          rw [h, hP₁, Finset.mem_insert] at this
          exact this.resolve_left h₃c
        have hz1 : z₁ ∉ P₀ := by
          intro h'
          have : z₁ ∈ Cᶜ := by rw [h, hP₁]; exact Finset.mem_insert_of_mem h'
          exact Finset.mem_compl.mp this hdz.2
        refine ⟨P₀ᶜ, compl_mem_edgeSplits (h₀.mem hz2 hc₀), ?_, ?_⟩
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
          exact ⟨hc₀, hz1⟩
        · simp only [compl_compl, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hz2, hz3⟩
      · exact absurd (by rw [← h]; exact Finset.mem_compl.mpr hzz.1 :
          z₂ ∈ ({c} : Finset X)) (by simpa using h₂c)
      · have : z₁ ∈ ({d} : Finset X) := by
          rw [← compl_compl ({d} : Finset X), ← h, compl_compl]; exact hdz.2
        exact (h₁d (Finset.mem_singleton.mp this)).elim
  · rintro ⟨C, hC, hcz, hzz⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl] at hcz hzz
    by_cases hdC : d ∈ C
    · exact ⟨C, hC, by simp [Finset.insert_subset_iff, hdC, hcz.2],
        by simp [Finset.insert_subset_iff, hzz.1, hzz.2]⟩
    · rcases classify h₀ h₁ h₂ hc₀ hP₁ hd₁ hP₂ hC hcz.1 hdC with h | h | h
      · have hz2 : z₂ ∉ P₂ := by
          rw [hP₂, Finset.mem_insert]
          rintro (h' | h')
          · exact h₂d h'
          · exact hzz.1 (h ▸ h')
        have hz3 : z₃ ∉ P₂ := by
          rw [hP₂, Finset.mem_insert]
          rintro (h' | h')
          · exact h₃d h'
          · exact hzz.2 (h ▸ h')
        refine ⟨P₂, h₂.mem hd₂ hz2, ?_, ?_⟩
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hd₂, hP₂ ▸ Finset.mem_insert_of_mem (h ▸ hcz.2)⟩
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
          exact ⟨hz2, hz3⟩
      · exact (h₁c (Finset.mem_singleton.mp (h ▸ hcz.2))).elim
      · exact (hzz.1 (by rw [h, Finset.mem_compl, Finset.mem_singleton]; exact h₂d)).elim

/- Separation of two sets follows from separation of all their pairs. -/
theorem separates_of_pairs {A B : Finset X} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, Separates T {a₁, a₂} {b₁, b₂}) :
    Separates T A B := by
  rw [Separates, ← disjoint_spanVerts_iff_exists_split hA hB, Set.disjoint_left]
  rintro z ⟨a₁, ha₁, a₂, ha₂, q, hq, hz⟩ ⟨b₁, hb₁, b₂, hb₂, q', hq', hz'⟩
  have hd := (disjoint_spanVerts_iff_exists_split (T := T) (A := {a₁, a₂}) (B := {b₁, b₂})
    ⟨a₁, by simp⟩ ⟨b₁, by simp⟩).mpr (h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂)
  exact Set.disjoint_left.mp hd ⟨a₁, by simp, a₂, by simp, q, hq, hz⟩
    ⟨b₁, by simp, b₂, by simp, q', hq', hz'⟩

/- Separation of two disjoint sets follows from separation of their disjoint pairs. -/
theorem separates_of_quartets {A B : Finset X} (hAB : Disjoint A B) (hA : A.Nonempty)
    (hB : B.Nonempty) (h : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, a₁ ≠ a₂ → b₁ ≠ b₂ →
      Separates T {a₁, a₂} {b₁, b₂}) : Separates T A B := by
  refine separates_of_pairs hA hB fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ => ?_
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.pair_eq_singleton]
    refine separates_singleton T ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp hAB ha₁ (h ▸ hb₁),
      fun h => Finset.disjoint_left.mp hAB ha₁ (h ▸ hb₂)⟩
  by_cases hb : b₁ = b₂
  · subst hb
    rw [Finset.pair_eq_singleton (a := b₁)]
    refine (separates_singleton T ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp hAB ha₁ (h ▸ hb₁),
      fun h => Finset.disjoint_left.mp hAB ha₂ (h ▸ hb₁)⟩
  exact h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ ha hb

theorem PairsAgree.mono {T T' : UnrootedBinaryTree X} {A B : Finset X} (h : PairsAgree T T' A)
    (hBA : B ⊆ A) : PairsAgree T T' B :=
  fun U hU V hV hUc hVc hUV => h U (hU.trans hBA) V (hV.trans hBA) hUc hVc hUV

/-! ### Adding a taxon next to its chain neighbour -/

section Link

variable {T' : UnrootedBinaryTree X} {P₀ P₁ P₂ Q₀ Q₁ Q₂ A : Finset X} {c d : X}

/- Where a taxon other than `c` and `d` lies around the link `c`, `d`. -/
omit [Fintype X] in
theorem side_of_link (hP₁ : P₁ = insert c P₀) (hP₂ : P₂ = insert d P₁) {z : X} (hzc : z ≠ c)
    (hzd : z ≠ d) : z ∈ P₀ ∨ z ∉ P₂ := by
  by_cases hz : z ∈ P₀
  · exact Or.inl hz
  · right
    rw [hP₂, hP₁, Finset.mem_insert, Finset.mem_insert]
    tauto

/- **Adding a taxon next to its chain neighbour keeps agreement** when every other taxon of
the set lies on the same side of the link in both trees. -/
theorem pairsAgree_insert_link (h₀ : ChainCond T P₀) (h₁ : ChainCond T P₁)
    (h₂ : ChainCond T P₂) (hc₀ : c ∉ P₀) (hP₁ : P₁ = insert c P₀) (hd₁ : d ∉ P₁)
    (hP₂ : P₂ = insert d P₁) (k₀ : ChainCond T' Q₀) (k₁ : ChainCond T' Q₁)
    (k₂ : ChainCond T' Q₂) (kc₀ : c ∉ Q₀) (hQ₁ : Q₁ = insert c Q₀) (kd₁ : d ∉ Q₁)
    (hQ₂ : Q₂ = insert d Q₁) (hcA : c ∈ A) (hdA : d ∉ A) (hA : PairsAgree T T' A)
    (hside : ∀ z ∈ A, z ≠ c → (z ∈ P₀ ↔ z ∈ Q₀)) : PairsAgree T T' (insert d A) := by
  have hc₁ : c ∈ P₁ := hP₁ ▸ Finset.mem_insert_self c P₀
  have hd₂ : d ∈ P₂ := hP₂ ▸ Finset.mem_insert_self d P₁
  have kc₁ : c ∈ Q₁ := hQ₁ ▸ Finset.mem_insert_self c Q₀
  have kd₂ : d ∈ Q₂ := hQ₂ ▸ Finset.mem_insert_self d Q₁
  have h₀₁ : P₀ ⊆ P₁ := hP₁ ▸ Finset.subset_insert c P₀
  have h₁₂ : P₁ ⊆ P₂ := hP₂ ▸ Finset.subset_insert d P₁
  have k₀₁ : Q₀ ⊆ Q₁ := hQ₁ ▸ Finset.subset_insert c Q₀
  have k₁₂ : Q₁ ⊆ Q₂ := hQ₂ ▸ Finset.subset_insert d Q₁
  have hcd : c ≠ d := fun h => hdA (h ▸ hcA)
  -- the case where `d` is in the first pair
  have key : ∀ U ⊆ insert d A, ∀ V ⊆ insert d A, U.card = 2 → V.card = 2 → Disjoint U V →
      d ∈ U → (Separates T U V ↔ Separates T' U V) := by
    intro U hU V hV hUc hVc hUV hdU
    obtain ⟨p, hpd, rfl⟩ := exists_eq_pair_of_mem hUc hdU
    have hpA : p ∈ A := by
      have := hU (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
      rcases Finset.mem_insert.mp this with h | h
      · exact absurd h hpd
      · exact h
    have hdV : d ∉ V := fun h => Finset.disjoint_left.mp hUV (Finset.mem_insert_self d _) h
    have hpV : p ∉ V := fun h =>
      Finset.disjoint_left.mp hUV (Finset.mem_insert_of_mem (Finset.mem_singleton_self p)) h
    have hVA : V ⊆ A := fun z hz => by
      rcases Finset.mem_insert.mp (hV hz) with h | h
      · exact absurd (h ▸ hz) hdV
      · exact h
    obtain ⟨q, s, hqs, rfl⟩ := Finset.card_eq_two.mp hVc
    have hqA : q ∈ A := hVA (by simp)
    have hsA : s ∈ A := hVA (by simp)
    have hqd : q ≠ d := fun h => hdV (by simp [h])
    have hsd : s ≠ d := fun h => hdV (by simp [h])
    by_cases hpc : p = c
    · subst hpc
      have hqc : q ≠ p := fun h => hpV (by simp [h])
      have hsc : s ≠ p := fun h => hpV (by simp [h])
      rw [Finset.pair_comm d p]
      rw [(sep_pos h₀ h₁ h₂ h₀₁ h₁₂ hc₀ hc₁ hd₁ hd₂ (side_of_link hP₁ hP₂ hqc hqd)
          (side_of_link hP₁ hP₂ hsc hsd)).2,
        (sep_pos k₀ k₁ k₂ k₀₁ k₁₂ kc₀ kc₁ kd₁ kd₂ (side_of_link hQ₁ hQ₂ hqc hqd)
          (side_of_link hQ₁ hQ₂ hsc hsd)).2, hside q hqA hqc, hside s hsA hsc]
    · by_cases hcV : c ∈ ({q, s} : Finset X)
      · -- `V = {c, t}`
        obtain ⟨t, htc, hV'⟩ := exists_eq_pair_of_mem (Finset.card_pair hqs) hcV
        rw [hV']
        have htV : t ∈ ({q, s} : Finset X) := by rw [hV']; simp
        have htA : t ∈ A := hVA htV
        have htd : t ≠ d := fun h => hdV (h ▸ htV)
        have htp : t ≠ p := fun h => hpV (h ▸ htV)
        have e1 : ∀ {W : UnrootedBinaryTree X}, Separates W {d, p} {c, t} ↔
            Separates W {t, c} {d, p} := fun {W} =>
          ⟨fun h => by rw [Finset.pair_comm t c]; exact h.symm,
            fun h => by rw [Finset.pair_comm t c] at h; exact h.symm⟩
        rw [e1, e1, (sep_pos h₀ h₁ h₂ h₀₁ h₁₂ hc₀ hc₁ hd₁ hd₂ (side_of_link hP₁ hP₂ htc htd)
          (side_of_link hP₁ hP₂ hpc hpd)).1, (sep_pos k₀ k₁ k₂ k₀₁ k₁₂ kc₀ kc₁ kd₁ kd₂
          (side_of_link hQ₁ hQ₂ htc htd) (side_of_link hQ₁ hQ₂ hpc hpd)).1]
        have hp2 : p ∉ P₂ ↔ p ∉ P₀ := by
          rw [hP₂, hP₁, Finset.mem_insert, Finset.mem_insert]; tauto
        have kp2 : p ∉ Q₂ ↔ p ∉ Q₀ := by
          rw [hQ₂, hQ₁, Finset.mem_insert, Finset.mem_insert]; tauto
        rw [hp2, kp2, hside t htA htc, hside p hpA hpc]
      · have hqc : q ≠ c := fun h => hcV (by simp [h])
        have hsc : s ≠ c := fun h => hcV (by simp [h])
        rw [sep_twin h₀ h₁ h₂ hc₀ hP₁ hd₁ hP₂ hpc hqc hsc hpd hqd hsd,
          sep_twin k₀ k₁ k₂ kc₀ hQ₁ kd₁ hQ₂ hpc hqc hsc hpd hqd hsd]
        refine hA {c, p} ?_ {q, s} hVA (Finset.card_pair (Ne.symm hpc)) (Finset.card_pair hqs) ?_
        · simp [Finset.insert_subset_iff, hcA, hpA]
        · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
          exact ⟨hcV, hpV⟩
  intro U hU V hV hUc hVc hUV
  by_cases hdU : d ∈ U
  · exact key U hU V hV hUc hVc hUV hdU
  by_cases hdV : d ∈ V
  · have := key V hV U hU hVc hUc hUV.symm hdV
    exact ⟨fun h => (this.mp h.symm).symm, fun h => (this.mpr h.symm).symm⟩
  have hUA : U ⊆ A := fun z hz => by
    rcases Finset.mem_insert.mp (hU hz) with h | h
    · exact absurd (h ▸ hz) hdU
    · exact h
  have hVA : V ⊆ A := fun z hz => by
    rcases Finset.mem_insert.mp (hV hz) with h | h
    · exact absurd (h ▸ hz) hdV
    · exact h
  exact hA U hUA V hVA hUc hVc hUV

/- **Adding a taxon next to its chain neighbour keeps separation** from any nonempty set
avoiding it, when the set it joins has another taxon. -/
theorem separates_insert_link {D : Finset X} (h₀ : ChainCond T P₀) (h₁ : ChainCond T P₁)
    (h₂ : ChainCond T P₂) (hc₀ : c ∉ P₀) (hP₁ : P₁ = insert c P₀) (hd₁ : d ∉ P₁)
    (hP₂ : P₂ = insert d P₁) (hcA : c ∈ A) {a : X} (haA : a ∈ A) (hac : a ≠ c) (hdD : d ∉ D)
    (hD : D.Nonempty) (h : Separates T A D) : Separates T (insert d A) D := by
  obtain ⟨C, hC, hAC, hDC⟩ := h
  by_cases hdC : d ∈ C
  · exact ⟨C, hC, Finset.insert_subset hdC hAC, hDC⟩
  have hd₂ : d ∈ P₂ := hP₂ ▸ Finset.mem_insert_self d P₁
  rcases classify h₀ h₁ h₂ hc₀ hP₁ hd₁ hP₂ hC (hAC hcA) hdC with hCe | hCe | hCe
  · subst hCe
    obtain ⟨w, hw⟩ := hD
    have hnot : ∀ z ∈ D, z ∉ P₂ := fun z hz h' => by
      rw [hP₂, Finset.mem_insert] at h'
      rcases h' with h' | h'
      · exact hdD (h' ▸ hz)
      · exact Finset.mem_compl.mp (hDC hz) h'
    refine ⟨P₂, h₂.mem hd₂ (hnot w hw), Finset.insert_subset hd₂ ?_, ?_⟩
    · exact hAC.trans (hP₂ ▸ Finset.subset_insert d C)
    · exact fun z hz => Finset.mem_compl.mpr (hnot z hz)
  · exact absurd (Finset.mem_singleton.mp (hCe ▸ hAC haA)) hac
  · obtain ⟨w, hw⟩ := hD
    have : w ∈ ({d} : Finset X) := by
      have := hDC hw
      rwa [hCe, compl_compl] at this
    exact (hdD (Finset.mem_singleton.mp this ▸ hw)).elim

/- Agreement on a set of at most three taxa. -/
theorem pairsAgree_of_card_le_three {A : Finset X} (h : A.card ≤ 3) : PairsAgree T T' A := by
  intro U hU V hV hUc hVc hUV
  have := Finset.card_le_card (Finset.union_subset hU hV)
  rw [Finset.card_union_of_disjoint hUV, hUc, hVc] at this
  omega

end Link

/-! ### Families of parts -/

/- A family of pairwise disjoint sets covering all taxa, each agreed on, any two distinct
nonempty ones separated in both trees. -/
structure IsForestFamily (T T' : UnrootedBinaryTree X) (Q : Finset (Finset X)) : Prop where
  disj : (Q : Set (Finset X)).PairwiseDisjoint id
  cover : ∀ y, ∃ A ∈ Q, y ∈ A
  agree : ∀ A ∈ Q, PairsAgree T T' A
  sep : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → A.Nonempty → B.Nonempty → Separates T A B ∧ Separates T' A B

/- The parts of an agreement forest of the trees with `x` deleted, as sets of taxa. -/
structure IsForestFamilyOff (T T' : UnrootedBinaryTree X) (x : X) (P : Finset (Finset X)) :
    Prop where
  disj : (P : Set (Finset X)).PairwiseDisjoint id
  cover : ∀ y, y ≠ x → ∃ A ∈ P, y ∈ A
  notMem : ∀ A ∈ P, x ∉ A
  ne : ∀ A ∈ P, A.Nonempty
  agree : ∀ A ∈ P, PairsAgree T T' A
  sep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Separates T A B ∧ Separates T' A B

variable {T' : UnrootedBinaryTree X}

theorem IsForestFamily.mafNumber_succ_le {Q : Finset (Finset X)} (h : IsForestFamily T T' Q) :
    mafNumber T T' + 1 ≤ Q.card := by
  have hF : IsAgreementForest T T' (partitionOf Q h.disj h.cover) := by
    rw [isAgreementForest_iff]
    refine ⟨fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
    · exact quartetsAgree_iff_pairsAgree.mpr (h.agree L (mem_parts_partitionOf.mp hL).1)
    · obtain ⟨hLQ, hL0⟩ := mem_parts_partitionOf.mp hL
      obtain ⟨hLQ', hL0'⟩ := mem_parts_partitionOf.mp hL'
      exact h.sep L hLQ L' hLQ' hne (Finset.nonempty_iff_ne_empty.mpr hL0)
        (Finset.nonempty_iff_ne_empty.mpr hL0')
  exact (_root_.WantedExt.Biology.TBRKernelWanted.Kernel.mafNumber_succ_le hF).trans
    card_parts_partitionOf_le

theorem IsForestFamilyOff.eq_of_mem {x : X} {P : Finset (Finset X)}
    (hP : IsForestFamilyOff T T' x P) {A B : Finset X} (hA : A ∈ P) (hB : B ∈ P) {y : X}
    (hyA : y ∈ A) (hyB : y ∈ B) : A = B := by
  by_contra h
  have := hP.disj hA hB h
  simp only [Function.onFun, id] at this
  exact Finset.disjoint_left.mp this hyA hyB

/- A part holding a chain taxon `c` and separated from a part with taxa before and after `c`
is `{c}`. -/
theorem between_part {W : UnrootedBinaryTree X} {A B P₀ Q₀ : Finset X} {c y y' : X}
    (hsep : Separates W A B) (hPc : ChainCond W P₀) (hQc : ChainCond W Q₀) (hPQ : P₀ ⊆ Q₀)
    (hQP : ∀ z ∈ Q₀, z ∉ P₀ → z = c) (hcP : c ∉ P₀) (hcQ : c ∈ Q₀) (hcA : c ∈ A) (hyB : y ∈ B)
    (hyP : y ∈ P₀) (hy'B : y' ∈ B) (hy'Q : y' ∉ Q₀) : A ⊆ {c} := by
  obtain ⟨C, hC, hAC, hBC⟩ := hsep
  exact hAC.trans (subset_of_between hPc hQc hC hPQ hQP hcP hcQ (hAC hcA) hyP
    (Finset.mem_compl.mp (hBC hyB)) hy'Q (Finset.mem_compl.mp (hBC hy'B)))

/- **Replacing parts by one larger set** holding `x`: the parts it meets must lie inside it. -/
theorem IsForestFamilyOff.replace {x : X} {P : Finset (Finset X)}
    (hP : IsForestFamilyOff T T' x P) {A' : Finset X} (hx : x ∈ A') (hag : PairsAgree T T' A')
    (hmeet : ∀ D ∈ P, ¬ Disjoint D A' → D ⊆ A') (hsub : ∃ D ∈ P, D ⊆ A')
    (hsep : ∀ D ∈ P, Disjoint D A' → Separates T A' D ∧ Separates T' A' D) :
    ∃ Q, IsForestFamily T T' Q ∧ Q.card ≤ P.card := by
  classical
  refine ⟨insert A' (P.filter fun D => Disjoint D A'), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro U hU V hV hUV
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_filter,
      Set.mem_ofPred_eq] at hU hV
    simp only [Function.onFun, id]
    rcases hU with rfl | ⟨hU, hUd⟩ <;> rcases hV with rfl | ⟨hV, hVd⟩
    · exact absurd rfl hUV
    · exact hVd.symm
    · exact hUd
    · have := hP.disj hU hV hUV
      simpa [Function.onFun] using this
  · intro y
    by_cases hy : y = x
    · exact ⟨A', Finset.mem_insert_self _ _, hy ▸ hx⟩
    · obtain ⟨D, hD, hyD⟩ := hP.cover y hy
      by_cases hDd : Disjoint D A'
      · exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hD, hDd⟩), hyD⟩
      · exact ⟨A', Finset.mem_insert_self _ _, hmeet D hD hDd hyD⟩
  · intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hag
    · exact hP.agree U (Finset.mem_filter.mp hU).1
  · intro U hU V hV hUV hUn hVn
    rcases Finset.mem_insert.mp hU with rfl | hU <;> rcases Finset.mem_insert.mp hV with rfl | hV
    · exact absurd rfl hUV
    · exact hsep V (Finset.mem_filter.mp hV).1 (Finset.mem_filter.mp hV).2
    · have := hsep U (Finset.mem_filter.mp hU).1 (Finset.mem_filter.mp hU).2
      exact ⟨this.1.symm, this.2.symm⟩
    · exact hP.sep U (Finset.mem_filter.mp hU).1 V (Finset.mem_filter.mp hV).1 hUV
  · obtain ⟨D₀, hD₀, hD₀A⟩ := hsub
    have hfil : P.filter (fun D => Disjoint D A') ⊆ P.erase D₀ := by
      intro D hD
      obtain ⟨hDP, hDd⟩ := Finset.mem_filter.mp hD
      refine Finset.mem_erase.mpr ⟨fun e => ?_, hDP⟩
      subst e
      obtain ⟨w, hw⟩ := hP.ne D hDP
      exact Finset.disjoint_left.mp hDd hw (hD₀A hw)
    have h1 := Finset.card_le_card hfil
    rw [Finset.card_erase_of_mem hD₀] at h1
    have h2 := Finset.card_insert_le A' (P.filter fun D => Disjoint D A')
    have h3 : 0 < P.card := Finset.card_pos.mpr ⟨D₀, hD₀⟩
    omega

/- **Sides in a part holding two chain taxa and crossing the chain** agree in both trees. -/
theorem side_eq_of_cross {W W' : UnrootedBinaryTree X} {P₀ P₁ P₂ Q₀ Q₁ Q₂ B : Finset X}
    {c d l r : X} (h₀ : ChainCond W P₀) (h₁ : ChainCond W P₁) (h₂ : ChainCond W P₂)
    (h₀₁ : P₀ ⊆ P₁) (h₁₂ : P₁ ⊆ P₂) (hc₀ : c ∉ P₀) (hc₁ : c ∈ P₁) (hd₁ : d ∉ P₁) (hd₂ : d ∈ P₂)
    (k₀ : ChainCond W' Q₀) (k₁ : ChainCond W' Q₁) (k₂ : ChainCond W' Q₂) (k₀₁ : Q₀ ⊆ Q₁)
    (k₁₂ : Q₁ ⊆ Q₂) (kc₀ : c ∉ Q₀) (kc₁ : c ∈ Q₁) (kd₁ : d ∉ Q₁) (kd₂ : d ∈ Q₂)
    (hB : PairsAgree W W' B) (hcB : c ∈ B) (hdB : d ∈ B)
    (hpos : ∀ z ∈ B, z ≠ c → z ≠ d → (z ∈ P₀ ∨ z ∉ P₂) ∧ (z ∈ Q₀ ∨ z ∉ Q₂))
    (hl : l ∈ B) (hlc : l ≠ c) (hld : l ≠ d) (hl₀ : l ∈ P₀) (hr : r ∈ B) (hrc : r ≠ c)
    (hrd : r ≠ d) (hr₂ : r ∉ P₂) : ∀ z ∈ B, z ≠ c → z ≠ d → (z ∈ P₀ ↔ z ∈ Q₀) := by
  have hcd : c ≠ d := fun h => hd₁ (h ▸ hc₁)
  have transfer : ∀ {u v : X}, u ∈ B → v ∈ B → u ≠ c → u ≠ d → v ≠ c → v ≠ d → u ≠ v →
      u ∈ P₀ → v ∉ P₂ → u ∈ Q₀ ∧ v ∉ Q₂ := by
    intro u v hu hv huc hud hvc hvd huv hu₀ hv₂
    have hW := (sep_pos h₀ h₁ h₂ h₀₁ h₁₂ hc₀ hc₁ hd₁ hd₂ (hpos u hu huc hud).1
      (hpos v hv hvc hvd).1).1.mpr ⟨hu₀, hv₂⟩
    have hW' := (hB {u, c} (by simp [Finset.insert_subset_iff, hu, hcB]) {d, v}
      (by simp [Finset.insert_subset_iff, hv, hdB]) (Finset.card_pair huc)
      (Finset.card_pair (Ne.symm hvd)) (by
        simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨⟨hud, huv⟩, hcd, Ne.symm hvc⟩)).mp hW
    exact (sep_pos k₀ k₁ k₂ k₀₁ k₁₂ kc₀ kc₁ kd₁ kd₂ (hpos u hu huc hud).2
      (hpos v hv hvc hvd).2).1.mp hW'
  have hlr : l ≠ r := fun h => hr₂ (h ▸ h₀₁.trans h₁₂ hl₀)
  obtain ⟨hl', hr'⟩ := transfer hl hr hlc hld hrc hrd hlr hl₀ hr₂
  intro z hz hzc hzd
  constructor
  · intro hz₀
    by_cases hzl : z = l
    · exact hzl ▸ hl'
    · have hzr : z ≠ r := fun h => hr₂ (h ▸ h₀₁.trans h₁₂ hz₀)
      exact (transfer hz hr hzc hzd hrc hrd hzr hz₀ hr₂).1
  · intro hz₀
    by_contra hn
    have hz₂ : z ∉ P₂ := (hpos z hz hzc hzd).1.resolve_left hn
    by_cases hzr : z = r
    · exact hr' (hzr ▸ k₀₁.trans k₁₂ hz₀)
    · have hlz : l ≠ z := fun h => hn (h ▸ hl₀)
      exact (transfer hl hz hlc hld hzc hzd hlz hl₀ hz₂).2 (k₀₁.trans k₁₂ hz₀)

/-! ### Cutting parts by the sides of the chain -/

section Zones

variable {L R L' R' : Finset X}

/- The zone of a side in `T` (`true` for `L`) and a side in `T'` (`true` for `L'`). -/
def zone (L R L' R' : Finset X) (p : Bool × Bool) : Finset X :=
  (if p.1 then L else R) ∩ (if p.2 then L' else R')

/- The nonempty pieces of `A` in the four zones. -/
def zonePieces (L R L' R' A : Finset X) : Finset (Finset X) :=
  (Finset.univ.filter fun p : Bool × Bool => (A ∩ zone L R L' R' p).Nonempty).image
    fun p => A ∩ zone L R L' R' p

/- Separation transfers from `T'` to `T` inside an agreed set. -/
theorem separates_of_agree {A S₁ S₂ : Finset X} (hA : PairsAgree T T' A) (h₁ : S₁ ⊆ A)
    (h₂ : S₂ ⊆ A) (hd : Disjoint S₁ S₂) (hn₁ : S₁.Nonempty) (hn₂ : S₂.Nonempty)
    (h : Separates T' S₁ S₂) : Separates T S₁ S₂ := by
  refine separates_of_quartets hd hn₁ hn₂ fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hab hb => ?_
  refine (hA {a₁, a₂} ?_ {b₁, b₂} ?_ (Finset.card_pair hab) (Finset.card_pair hb) ?_).mpr
    (h.mono ?_ ?_)
  · simp [Finset.insert_subset_iff, h₁ ha₁, h₁ ha₂]
  · simp [Finset.insert_subset_iff, h₂ hb₁, h₂ hb₂]
  · simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨⟨fun e => Finset.disjoint_left.mp hd ha₁ (e ▸ hb₁),
        fun e => Finset.disjoint_left.mp hd ha₁ (e ▸ hb₂)⟩,
      fun e => Finset.disjoint_left.mp hd ha₂ (e ▸ hb₁),
        fun e => Finset.disjoint_left.mp hd ha₂ (e ▸ hb₂)⟩
  · simp [Finset.insert_subset_iff, ha₁, ha₂]
  · simp [Finset.insert_subset_iff, hb₁, hb₂]

theorem PairsAgree.symm {A : Finset X} (h : PairsAgree T T' A) : PairsAgree T' T A :=
  fun U hU V hV hUc hVc hUV => (h U hU V hV hUc hVc hUV).symm

/- Sets inside two different sides of a tree are separated. -/
theorem sep_sides {W : UnrootedBinaryTree X} {M N : Finset X}
    (hM : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ M → V ⊆ Mᶜ → Separates W U V)
    (hN : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ N → V ⊆ Nᶜ → Separates W U V)
    (hMN : Disjoint M N) {b c : Bool} (hbc : b ≠ c) {U V : Finset X} (hU : U.Nonempty)
    (hV : V.Nonempty) (hUs : U ⊆ if b then M else N) (hVs : V ⊆ if c then M else N) :
    Separates W U V := by
  cases b <;> cases c
  · exact absurd rfl hbc
  · exact hN U V hU hV hUs fun z hz => Finset.mem_compl.mpr fun h' =>
      Finset.disjoint_left.mp hMN (hVs hz) h'
  · exact hM U V hU hV hUs fun z hz => Finset.mem_compl.mpr fun h' =>
      Finset.disjoint_left.mp hMN h' (hVs hz)
  · exact absurd rfl hbc

/- **The zone family**: the pieces of all parts, with the chain and `x` as one more part. -/
theorem isForestFamily_zones {x : X} {P : Finset (Finset X)} (hP : IsForestFamilyOff T T' x P)
    {K : Finset X} (hxK : x ∈ K) (hK : PairsAgree T T' K)
    (hLR : Disjoint L R) (hLR' : Disjoint L' R') (hKL : Disjoint K L) (hKR : Disjoint K R)
    (hKL' : Disjoint K L') (hKR' : Disjoint K R')
    (hcov : ∀ y, y ∉ K → (y ∈ L ∨ y ∈ R) ∧ (y ∈ L' ∨ y ∈ R'))
    (hT : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ L → V ⊆ Lᶜ → Separates T U V)
    (hT₂ : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ R → V ⊆ Rᶜ → Separates T U V)
    (hT' : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ L' → V ⊆ L'ᶜ → Separates T' U V)
    (hT₂' : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ R' → V ⊆ R'ᶜ →
      Separates T' U V) :
    IsForestFamily T T' (insert K (P.biUnion (zonePieces L R L' R'))) := by
  classical
  have hmem : ∀ {S}, S ∈ P.biUnion (zonePieces L R L' R') ↔
      ∃ A ∈ P, ∃ p : Bool × Bool, (A ∩ zone L R L' R' p).Nonempty ∧ A ∩ zone L R L' R' p = S := by
    intro S
    simp only [Finset.mem_biUnion, zonePieces, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hzT : ∀ p : Bool × Bool, zone L R L' R' p ⊆ if p.1 then L else R :=
    fun p => Finset.inter_subset_left
  have hzT' : ∀ p : Bool × Bool, zone L R L' R' p ⊆ if p.2 then L' else R' :=
    fun p => Finset.inter_subset_right
  have hKz : ∀ p, Disjoint K (zone L R L' R' p) := fun p => by
    refine Finset.disjoint_of_subset_right (hzT p) ?_
    cases p.1 <;> simp [hKL, hKR]
  have hKside : ∀ (b : Bool), K ⊆ (if b then L else R)ᶜ := fun b z hz => by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_compl] <;> intro h
    · exact Finset.disjoint_left.mp hKR hz h
    · exact Finset.disjoint_left.mp hKL hz h
  have hKside' : ∀ (b : Bool), K ⊆ (if b then L' else R')ᶜ := fun b z hz => by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_compl] <;> intro h
    · exact Finset.disjoint_left.mp hKR' hz h
    · exact Finset.disjoint_left.mp hKL' hz h
  have sepK : ∀ (b : Bool) {U : Finset X}, U.Nonempty → U ⊆ (if b then L else R) →
      Separates T U K := fun b {U} hU hUs => by
    cases b
    · exact hT₂ U K hU ⟨x, hxK⟩ hUs (hKside false)
    · exact hT U K hU ⟨x, hxK⟩ hUs (hKside true)
  have sepK' : ∀ (b : Bool) {U : Finset X}, U.Nonempty → U ⊆ (if b then L' else R') →
      Separates T' U K := fun b {U} hU hUs => by
    cases b
    · exact hT₂' U K hU ⟨x, hxK⟩ hUs (hKside' false)
    · exact hT' U K hU ⟨x, hxK⟩ hUs (hKside' true)
  have hzdis : ∀ p q : Bool × Bool, p ≠ q → Disjoint (zone L R L' R' p) (zone L R L' R' q) := by
    intro p q hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      refine Finset.disjoint_of_subset_left (hzT' p) (Finset.disjoint_of_subset_right (hzT' q) ?_)
      revert h2; cases p.2 <;> cases q.2 <;> simp [hLR', hLR'.symm]
    · refine Finset.disjoint_of_subset_left (hzT p) (Finset.disjoint_of_subset_right (hzT q) ?_)
      revert h1; cases p.1 <;> cases q.1 <;> simp [hLR, hLR.symm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU V hV hUV
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hU hV
    simp only [Function.onFun, id]
    rcases hU with rfl | hU <;> rcases hV with rfl | hV
    · exact absurd rfl hUV
    · obtain ⟨A, -, q, -, rfl⟩ := hmem.mp hV
      exact Finset.disjoint_of_subset_right Finset.inter_subset_right (hKz q)
    · obtain ⟨A, -, p, -, rfl⟩ := hmem.mp hU
      exact (Finset.disjoint_of_subset_right Finset.inter_subset_right (hKz p)).symm
    · obtain ⟨A, hA, p, -, rfl⟩ := hmem.mp hU
      obtain ⟨B, hB, q, -, rfl⟩ := hmem.mp hV
      by_cases hAB : A = B
      · subst hAB
        have hpq : p ≠ q := fun e => hUV (e ▸ rfl)
        exact Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right (hzdis p q hpq))
      · have := hP.disj hA hB hAB
        simp only [Function.onFun, id] at this
        exact Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left this)
  · intro y
    by_cases hyK : y ∈ K
    · exact ⟨K, Finset.mem_insert_self _ _, hyK⟩
    · have hyx : y ≠ x := fun h => hyK (h ▸ hxK)
      obtain ⟨A, hA, hyA⟩ := hP.cover y hyx
      obtain ⟨h1, h2⟩ := hcov y hyK
      let p : Bool × Bool := (decide (y ∈ L), decide (y ∈ L'))
      have hyz : y ∈ zone L R L' R' p := by
        simp only [zone, p, Finset.mem_inter]
        constructor
        · by_cases h : y ∈ L <;> simp [h, h1.resolve_left]
        · by_cases h : y ∈ L' <;> simp [h, h2.resolve_left]
      exact ⟨A ∩ zone L R L' R' p, Finset.mem_insert_of_mem (hmem.mpr ⟨A, hA, p,
        ⟨y, Finset.mem_inter.mpr ⟨hyA, hyz⟩⟩, rfl⟩), Finset.mem_inter.mpr ⟨hyA, hyz⟩⟩
  · intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hU
    · exact hK
    · obtain ⟨A, hA, p, -, rfl⟩ := hmem.mp hU
      exact (hP.agree A hA).mono Finset.inter_subset_left
  · intro U hU₀ V hV₀ hUV hUn hVn
    rcases Finset.mem_insert.mp hU₀ with rfl | hU <;> rcases Finset.mem_insert.mp hV₀ with rfl | hV
    · exact absurd rfl hUV
    · obtain ⟨A, -, q, -, rfl⟩ := hmem.mp hV
      exact ⟨(sepK q.1 hVn (Finset.inter_subset_right.trans (hzT q))).symm,
        (sepK' q.2 hVn (Finset.inter_subset_right.trans (hzT' q))).symm⟩
    · obtain ⟨A, -, p, -, rfl⟩ := hmem.mp hU
      exact ⟨sepK p.1 hUn (Finset.inter_subset_right.trans (hzT p)),
        sepK' p.2 hUn (Finset.inter_subset_right.trans (hzT' p))⟩
    · obtain ⟨A, hA, p, -, rfl⟩ := hmem.mp hU
      obtain ⟨B, hB, q, -, rfl⟩ := hmem.mp hV
      by_cases hAB : A = B
      · subst hAB
        have hpq : p ≠ q := fun e => hUV (e ▸ rfl)
        have hd : Disjoint (A ∩ zone L R L' R' p) (A ∩ zone L R L' R' q) :=
          Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right (hzdis p q hpq))
        have sT : p.1 ≠ q.1 → Separates T (A ∩ zone L R L' R' p) (A ∩ zone L R L' R' q) :=
          fun h => sep_sides hT hT₂ hLR h hUn hVn (Finset.inter_subset_right.trans (hzT p))
            (Finset.inter_subset_right.trans (hzT q))
        have sT' : p.2 ≠ q.2 → Separates T' (A ∩ zone L R L' R' p) (A ∩ zone L R L' R' q) :=
          fun h => sep_sides hT' hT₂' hLR' h hUn hVn (Finset.inter_subset_right.trans (hzT' p))
            (Finset.inter_subset_right.trans (hzT' q))
        have hag := hP.agree A hA
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
          exact ⟨separates_of_agree hag Finset.inter_subset_left Finset.inter_subset_left hd hUn
            hVn (sT' h2), sT' h2⟩
        · by_cases h2 : p.2 = q.2
          · exact ⟨sT h1, separates_of_agree hag.symm Finset.inter_subset_left
              Finset.inter_subset_left hd hUn hVn (sT h1)⟩
          · exact ⟨sT h1, sT' h2⟩
      · have := hP.sep A hA B hB hAB
        exact ⟨this.1.mono Finset.inter_subset_left Finset.inter_subset_left,
          this.2.mono Finset.inter_subset_left Finset.inter_subset_left⟩

end Zones

/-! ### Counting the pieces -/

section Count

variable {L R L' R' : Finset X}

/- The number of zones a set meets. -/
def zoneCount (L R L' R' A : Finset X) : ℕ :=
  (Finset.univ.filter fun p : Bool × Bool => (A ∩ zone L R L' R' p).Nonempty).card

omit [Fintype X] in
theorem card_zonePieces_le (A : Finset X) :
    (zonePieces L R L' R' A).card ≤ zoneCount L R L' R' A :=
  Finset.card_image_le

omit [Fintype X] in
theorem card_zones_le (K : Finset X) (P : Finset (Finset X)) :
    (insert K (P.biUnion (zonePieces L R L' R'))).card ≤
      P.sum (zoneCount L R L' R') + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun A _ => card_zonePieces_le A)

omit [Fintype X] in
theorem zoneCount_eq_zero {A : Finset X} (hL : Disjoint A L) (hR : Disjoint A R) :
    zoneCount L R L' R' A = 0 := by
  rw [zoneCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨b, b'⟩ - ⟨z, hz⟩
  simp only [zone, Finset.mem_inter] at hz
  cases b
  · exact Finset.disjoint_left.mp hR hz.1 (by simpa using hz.2.1)
  · exact Finset.disjoint_left.mp hL hz.1 (by simpa using hz.2.1)

omit [Fintype X] in
theorem mem_side_of_meet {A : Finset X} {p : Bool × Bool}
    (h : (A ∩ zone L R L' R' p).Nonempty) :
    (A ∩ if p.1 then L else R).Nonempty ∧ (A ∩ if p.2 then L' else R').Nonempty := by
  obtain ⟨z, hz⟩ := h
  simp only [zone, Finset.mem_inter] at hz
  exact ⟨⟨z, Finset.mem_inter.mpr ⟨hz.1, hz.2.1⟩⟩, ⟨z, Finset.mem_inter.mpr ⟨hz.1, hz.2.2⟩⟩⟩

omit [Fintype X] in
theorem zoneCount_le_two_left {A : Finset X}
    (h : ¬ ((A ∩ L).Nonempty ∧ (A ∩ R).Nonempty)) : zoneCount L R L' R' A ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (fun p : Bool × Bool => p.2) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans (by simp)
  intro p hp q hq hpq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
  refine Prod.ext ?_ hpq
  have h1 := (mem_side_of_meet hp).1
  have h2 := (mem_side_of_meet hq).1
  revert h1 h2
  cases p.1 <;> cases q.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro h1 h2 <;>
    first | trivial | exact (h ⟨h1, h2⟩).elim | exact (h ⟨h2, h1⟩).elim

omit [Fintype X] in
theorem zoneCount_le_two_right {A : Finset X}
    (h : ¬ ((A ∩ L').Nonempty ∧ (A ∩ R').Nonempty)) : zoneCount L R L' R' A ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (fun p : Bool × Bool => p.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans (by simp)
  intro p hp q hq hpq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
  refine Prod.ext hpq ?_
  have h1 := (mem_side_of_meet hp).2
  have h2 := (mem_side_of_meet hq).2
  revert h1 h2
  cases p.2 <;> cases q.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro h1 h2 <;>
    first | trivial | exact (h ⟨h1, h2⟩).elim | exact (h ⟨h2, h1⟩).elim

omit [Fintype X] in
theorem zoneCount_le_one {A : Finset X} (h : ¬ ((A ∩ L).Nonempty ∧ (A ∩ R).Nonempty))
    (h' : ¬ ((A ∩ L').Nonempty ∧ (A ∩ R').Nonempty)) : zoneCount L R L' R' A ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have hp1 := mem_side_of_meet hp
  have hq1 := mem_side_of_meet hq
  refine Prod.ext ?_ ?_
  · have h1 := hp1.1
    have h2 := hq1.1
    revert h1 h2
    cases p.1 <;> cases q.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro h1 h2 <;>
      first | trivial | exact (h ⟨h1, h2⟩).elim | exact (h ⟨h2, h1⟩).elim
  · have h1 := hp1.2
    have h2 := hq1.2
    revert h1 h2
    cases p.2 <;> cases q.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro h1 h2 <;>
      first | trivial | exact (h' ⟨h1, h2⟩).elim | exact (h' ⟨h2, h1⟩).elim

theorem corner_of_three : ∀ M : Finset (Bool × Bool), 3 ≤ M.card →
    ∃ p ∈ M, (p.1, !p.2) ∈ M ∧ (!p.1, p.2) ∈ M := by decide

theorem all_of_four : ∀ M : Finset (Bool × Bool), 4 ≤ M.card →
    (true, true) ∈ M ∧ (true, false) ∈ M ∧ (false, true) ∈ M ∧ (false, false) ∈ M := by
  decide

variable {T' : UnrootedBinaryTree X}

/- An agreed set meets at most three zones. -/
theorem zoneCount_le_three {A : Finset X} (hA : PairsAgree T T' A) (hLR : Disjoint L R)
    (hLR' : Disjoint L' R')
    (hT : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ L → V ⊆ Lᶜ → Separates T U V)
    (hT' : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ L' → V ⊆ L'ᶜ → Separates T' U V) :
    zoneCount L R L' R' A ≤ 3 := by
  by_contra hn
  obtain ⟨h1, h2, h3, h4⟩ := all_of_four
    (Finset.univ.filter fun p : Bool × Bool => (A ∩ zone L R L' R' p).Nonempty)
    (by unfold zoneCount at hn; omega)
  obtain ⟨u₁, hu₁⟩ := (Finset.mem_filter.mp h1).2
  obtain ⟨u₂, hu₂⟩ := (Finset.mem_filter.mp h2).2
  obtain ⟨u₃, hu₃⟩ := (Finset.mem_filter.mp h3).2
  obtain ⟨u₄, hu₄⟩ := (Finset.mem_filter.mp h4).2
  simp only [zone, Finset.mem_inter, ↓reduceIte, Bool.false_eq_true] at hu₁ hu₂ hu₃ hu₄
  have nL : ∀ {z}, z ∈ R → z ∉ L := fun hz h => Finset.disjoint_left.mp hLR h hz
  have nL' : ∀ {z}, z ∈ R' → z ∉ L' := fun hz h => Finset.disjoint_left.mp hLR' h hz
  have hsT : Separates T {u₁, u₂} {u₃, u₄} := hT _ _ (by simp) (by simp)
    (by simp [Finset.insert_subset_iff, hu₁.2.1, hu₂.2.1])
    (by simp [Finset.insert_subset_iff, nL hu₃.2.1, nL hu₄.2.1])
  have hsT' : Separates T' {u₁, u₃} {u₂, u₄} := hT' _ _ (by simp) (by simp)
    (by simp [Finset.insert_subset_iff, hu₁.2.2, hu₃.2.2])
    (by simp [Finset.insert_subset_iff, nL' hu₂.2.2, nL' hu₄.2.2])
  have d12 : u₁ ≠ u₂ := fun h => nL' hu₂.2.2 (h ▸ hu₁.2.2)
  have d34 : u₃ ≠ u₄ := fun h => nL' hu₄.2.2 (h ▸ hu₃.2.2)
  have d13 : u₁ ≠ u₃ := fun h => nL hu₃.2.1 (h ▸ hu₁.2.1)
  have d14 : u₁ ≠ u₄ := fun h => nL hu₄.2.1 (h ▸ hu₁.2.1)
  have d23 : u₂ ≠ u₃ := fun h => nL hu₃.2.1 (h ▸ hu₂.2.1)
  have d24 : u₂ ≠ u₄ := fun h => nL hu₄.2.1 (h ▸ hu₂.2.1)
  have hag := (hA {u₁, u₂} (by simp [Finset.insert_subset_iff, hu₁.1, hu₂.1]) {u₃, u₄}
    (by simp [Finset.insert_subset_iff, hu₃.1, hu₄.1]) (Finset.card_pair d12)
    (Finset.card_pair d34) (by
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨⟨d13, d14⟩, d23, d24⟩)).mp hsT
  exact not_separates_of_separates hag hsT'

/- An agreed set holding a taxon outside both sides of both trees meets at most two zones. -/
theorem zoneCount_le_two_of_mem {A : Finset X} {a : X} (hA : PairsAgree T T' A) (ha : a ∈ A)
    (haL : a ∉ L) (haR : a ∉ R) (haL' : a ∉ L') (haR' : a ∉ R') (hLR : Disjoint L R)
    (hLR' : Disjoint L' R')
    (hT : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ L → V ⊆ Lᶜ → Separates T U V)
    (hT₂ : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ R → V ⊆ Rᶜ → Separates T U V)
    (hT' : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ L' → V ⊆ L'ᶜ → Separates T' U V)
    (hT₂' : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ R' → V ⊆ R'ᶜ →
      Separates T' U V) : zoneCount L R L' R' A ≤ 2 := by
  by_contra hn
  obtain ⟨p, hp, hq, hs⟩ := corner_of_three
    (Finset.univ.filter fun p : Bool × Bool => (A ∩ zone L R L' R' p).Nonempty)
    (by unfold zoneCount at hn; omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq hs
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  obtain ⟨w, hw⟩ := hs
  simp only [zone, Finset.mem_inter] at hu hv hw
  -- sides as sets with complements
  have side : ∀ (b : Bool), ∀ U V : Finset X, U.Nonempty → V.Nonempty →
      U ⊆ (if b then L else R) → V ⊆ (if b then L else R)ᶜ → Separates T U V := by
    intro b; cases b
    · exact hT₂
    · exact hT
  have side' : ∀ (b : Bool), ∀ U V : Finset X, U.Nonempty → V.Nonempty →
      U ⊆ (if b then L' else R') → V ⊆ (if b then L' else R')ᶜ → Separates T' U V := by
    intro b; cases b
    · exact hT₂'
    · exact hT'
  have other : ∀ (b : Bool) {z}, z ∈ (if !b then L else R) → z ∉ (if b then L else R) := by
    intro b z hz h
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz h
    · exact Finset.disjoint_left.mp hLR hz h
    · exact Finset.disjoint_left.mp hLR h hz
  have other' : ∀ (b : Bool) {z}, z ∈ (if !b then L' else R') → z ∉ (if b then L' else R') := by
    intro b z hz h
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz h
    · exact Finset.disjoint_left.mp hLR' hz h
    · exact Finset.disjoint_left.mp hLR' h hz
  have haS : ∀ b : Bool, a ∉ (if b then L else R) := fun b => by cases b <;> simpa
  have haS' : ∀ b : Bool, a ∉ (if b then L' else R') := fun b => by cases b <;> simpa
  have hsT : Separates T {u, v} {w, a} := side p.1 _ _ ⟨u, by simp⟩ ⟨w, by simp⟩
    (Finset.insert_subset_iff.mpr ⟨hu.2.1, Finset.singleton_subset_iff.mpr hv.2.1⟩)
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_compl.mpr (other p.1 hw.2.1),
      Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr (haS p.1))⟩)
  have hsT' : Separates T' {u, w} {v, a} := side' p.2 _ _ ⟨u, by simp⟩ ⟨v, by simp⟩
    (Finset.insert_subset_iff.mpr ⟨hu.2.2, Finset.singleton_subset_iff.mpr hw.2.2⟩)
    (Finset.insert_subset_iff.mpr ⟨Finset.mem_compl.mpr (other' p.2 hv.2.2),
      Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr (haS' p.2))⟩)
  have duv : u ≠ v := fun h => other' p.2 hv.2.2 (h ▸ hu.2.2)
  have dwa : w ≠ a := fun h => haS (!p.1) (h ▸ hw.2.1)
  have duw : u ≠ w := fun h => other p.1 hw.2.1 (h ▸ hu.2.1)
  have dua : u ≠ a := fun h => haS p.1 (h ▸ hu.2.1)
  have dvw : v ≠ w := fun h => other p.1 hw.2.1 (h ▸ hv.2.1)
  have dva : v ≠ a := fun h => haS p.1 (h ▸ hv.2.1)
  have hag := (hA {u, v} (by simp [Finset.insert_subset_iff, hu.1, hv.1]) {w, a}
    (by simp [Finset.insert_subset_iff, hw.1, ha]) (Finset.card_pair duv)
    (Finset.card_pair dwa) (by
      simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨⟨duw, dua⟩, dvw, dva⟩)).mp hsT
  exact not_separates_of_separates hag hsT'

omit [Fintype X] [DecidableEq X] in
/- **The count.** Parts inside the chain contribute nothing, parts crossing neither tree's
sides at most one, at most one part crosses each tree's sides, and the crossing parts are paid
for by the parts inside the chain. -/
theorem sum_add_one_le_card {P : Finset (Finset X)} (f : Finset X → ℕ)
    (cT cT' sub : Finset X → Prop) [DecidablePred sub]
    (h0 : ∀ A ∈ P, sub A → f A = 0) (h1 : ∀ A ∈ P, ¬ cT A → ¬ cT' A → f A ≤ 1)
    (hsub : ∀ A ∈ P, sub A → ¬ cT A ∧ ¬ cT' A)
    (huT : ∀ A ∈ P, ∀ B ∈ P, cT A → cT B → A = B)
    (huT' : ∀ A ∈ P, ∀ B ∈ P, cT' A → cT' B → A = B)
    (hB : ∀ B ∈ P, (cT B ∨ cT' B) → (∀ D ∈ P, (cT D ∨ cT' D) → D = B) →
      f B ≤ (P.filter sub).card)
    (hBD : ∀ B ∈ P, ∀ D ∈ P, B ≠ D → cT B → cT' D → f B + f D + 1 ≤ (P.filter sub).card + 2)
    (he : (P.filter sub).Nonempty) : P.sum f + 1 ≤ P.card := by
  classical
  set Cr := P.filter fun A => cT A ∨ cT' A with hCr
  set N := P.filter fun A => ¬ (cT A ∨ cT' A) with hN
  have hsum : P.sum f = Cr.sum f + N.sum f := (Finset.sum_filter_add_sum_filter_not P _ f).symm
  have hcard : P.card = Cr.card + N.card := (Finset.card_filter_add_card_filter_not _).symm
  have hNsub : N.filter sub = P.filter sub := by
    ext A
    simp only [hN, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hA, -⟩, hs⟩; exact ⟨hA, hs⟩
    · rintro ⟨hA, hs⟩
      have := hsub A hA hs
      exact ⟨⟨hA, by tauto⟩, hs⟩
  have hNsum : N.sum f ≤ (N.filter fun A => ¬ sub A).card := by
    rw [← Finset.sum_filter_add_sum_filter_not N sub f]
    have e0 : (N.filter sub).sum f = 0 := Finset.sum_eq_zero fun A hA => by
      rw [Finset.mem_filter] at hA
      exact h0 A (Finset.mem_filter.mp hA.1).1 hA.2
    rw [e0, zero_add, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun A hA => ?_
    rw [Finset.mem_filter, hN, Finset.mem_filter, not_or] at hA
    exact h1 A hA.1.1 hA.1.2.1 hA.1.2.2
  have hNcard : N.card = (P.filter sub).card + (N.filter fun A => ¬ sub A).card := by
    rw [← hNsub]; exact (Finset.card_filter_add_card_filter_not _).symm
  suffices Cr.sum f + 1 ≤ Cr.card + (P.filter sub).card by omega
  rcases Cr.eq_empty_or_nonempty with h | ⟨B, hB'⟩
  · rw [h, Finset.sum_empty, Finset.card_empty]
    have := he.card_pos
    omega
  · have hBP : B ∈ P := (Finset.mem_filter.mp hB').1
    have hBc : cT B ∨ cT' B := (Finset.mem_filter.mp hB').2
    by_cases hall : ∀ D ∈ Cr, D = B
    · have hCrB : Cr = {B} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hB', hall⟩
      rw [hCrB, Finset.sum_singleton, Finset.card_singleton]
      have := hB B hBP hBc fun D hD hDc => hall D (Finset.mem_filter.mpr ⟨hD, hDc⟩)
      omega
    · push Not at hall
      obtain ⟨D, hD', hDB⟩ := hall
      have hDP : D ∈ P := (Finset.mem_filter.mp hD').1
      have hDc : cT D ∨ cT' D := (Finset.mem_filter.mp hD').2
      have hCr2 : Cr = {B, D} := by
        refine le_antisymm (fun E hE => ?_) ?_
        · have hEP : E ∈ P := (Finset.mem_filter.mp hE).1
          have hEc : cT E ∨ cT' E := (Finset.mem_filter.mp hE).2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hBc with hb | hb <;> rcases hDc with hd | hd <;> rcases hEc with he' | he'
          all_goals first
            | exact Or.inl (huT E hEP B hBP he' hb)
            | exact Or.inl (huT' E hEP B hBP he' hb)
            | exact Or.inr (huT E hEP D hDP he' hd)
            | exact Or.inr (huT' E hEP D hDP he' hd)
            | exact absurd (huT D hDP B hBP hd hb) hDB
            | exact absurd (huT' D hDP B hBP hd hb) hDB
        · intro E hE
          simp only [Finset.mem_insert, Finset.mem_singleton] at hE
          rcases hE with rfl | rfl
          · exact hB'
          · exact hD'
      rw [hCr2, Finset.sum_pair (Ne.symm hDB), Finset.card_pair (Ne.symm hDB)]
      rcases hBc with hb | hb <;> rcases hDc with hd | hd
      · exact absurd (huT D hDP B hBP hd hb) hDB
      · have := hBD B hBP D hDP (Ne.symm hDB) hb hd
        omega
      · have := hBD D hDP B hBP hDB hd hb
        omega
      · exact absurd (huT' D hDP B hBP hd hb) hDB

end Count

/-! ### The chain lemma -/

section Core

variable {T' : UnrootedBinaryTree X} {L L' : Finset X} {a₁ a₂ a₃ x : X}

/- The chain facts used below. -/
theorem chain_facts {W : UnrootedBinaryTree X} {M : Finset X} (hc : IsChain W M [a₁, a₂, a₃, x]) :
    a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ x ∧ a₂ ≠ a₃ ∧ a₂ ≠ x ∧ a₃ ≠ x ∧ a₁ ∉ M ∧ a₂ ∉ M ∧ a₃ ∉ M ∧
      x ∉ M ∧ ChainCond W M ∧ ChainCond W (insert a₁ M) ∧
      ChainCond W (insert a₂ (insert a₁ M)) ∧ ChainCond W (insert a₃ (insert a₂ (insert a₁ M))) ∧
      ChainCond W (insert x (insert a₃ (insert a₂ (insert a₁ M)))) := by
  obtain ⟨hnd, hl1, hl2, hl3, hlx, c0, c1, c2, c3, c4⟩ := (isChain_four_iff W M a₁ a₂ a₃ x).mp hc
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h12, h13, h1x⟩, ⟨h23, h2x⟩, h3x, -⟩ := hnd
  exact ⟨h12, h13, h1x, h23, h2x, h3x, hl1, hl2, hl3, hlx, c0, c1, c2, c3, c4⟩

omit [Fintype X] in
theorem insert_mem_iff {M : Finset X} {c z : X} (hz : z ≠ c) : z ∈ insert c M ↔ z ∈ M := by
  rw [Finset.mem_insert]; exact or_iff_right hz

theorem case2_notMem {W : UnrootedBinaryTree X} {M : Finset X} {P : Finset (Finset X)}
    {A₁ A₂ A₃ : Finset X} (hc : IsChain W M [a₁, a₂, a₃, x])
    (hsep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Separates W A B) (hno : ∀ A ∈ P, ¬ A ⊆ {a₁, a₂, a₃})
    (hA₁ : A₁ ∈ P) (hA₂ : A₂ ∈ P) (hA₃ : A₃ ∈ P) (ha₁ : a₁ ∈ A₁) (ha₂ : a₂ ∈ A₂)
    (ha₃ : a₃ ∈ A₃) (h1 : a₁ ∉ A₃) {z : X} (hz : z ∈ A₃) (hzM : z ∈ M) : False := by
  obtain ⟨h12, h13, -, h23, -, -, hl1, hl2, hl3, -, c0, c1, c2, -, -⟩ := chain_facts hc
  have hQP : ∀ {Q : Finset X} {c : X}, ∀ z ∈ insert c Q, z ∉ Q → z = c :=
    fun z hz hz' => (Finset.mem_insert.mp hz).resolve_right hz'
  by_cases h2 : a₂ ∈ A₃
  · have hne : A₁ ≠ A₃ := fun e => h1 (e ▸ ha₁)
    have := between_part (hsep A₁ hA₁ A₃ hA₃ hne) c0 c1 (Finset.subset_insert _ _) hQP hl1
      (Finset.mem_insert_self _ _) ha₁ hz hzM h2 (by
        rw [insert_mem_iff (Ne.symm h12)]; exact hl2)
    exact hno A₁ hA₁ (this.trans (by simp))
  · have hne : A₂ ≠ A₃ := fun e => h2 (e ▸ ha₂)
    have := between_part (hsep A₂ hA₂ A₃ hA₃ hne) c1 c2 (Finset.subset_insert _ _) hQP
      (by rw [insert_mem_iff (Ne.symm h12)]; exact hl2) (Finset.mem_insert_self _ _) ha₂ hz
      (Finset.mem_insert_of_mem hzM) ha₃ (by
        rw [insert_mem_iff (Ne.symm h23), insert_mem_iff (Ne.symm h13)]; exact hl3)
    exact hno A₂ hA₂ (this.trans (by simp))

/- In a part holding two chain taxa and crossing the sides of `W`, the sides agree. -/
theorem side_eq_of_pair {W W' : UnrootedBinaryTree X} {M M' B : Finset X} {l r : X}
    (hc : IsChain W M [a₁, a₂, a₃, x]) (hc' : IsChain W' M' [a₁, a₂, a₃, x])
    (hB : PairsAgree W W' B) (hxB : x ∉ B)
    (hpair : (a₁ ∈ B ∧ a₂ ∈ B) ∨ (a₁ ∈ B ∧ a₃ ∈ B) ∨ (a₂ ∈ B ∧ a₃ ∈ B))
    (hnot3 : ¬ (a₁ ∈ B ∧ a₂ ∈ B ∧ a₃ ∈ B)) (hl : l ∈ B) (hlM : l ∈ M) (hr : r ∈ B)
    (hrM : r ∉ insert x (insert a₃ (insert a₂ (insert a₁ M)))) :
    ∀ z ∈ B, z ≠ a₁ → z ≠ a₂ → z ≠ a₃ → (z ∈ M ↔ z ∈ M') := by
  obtain ⟨h12, h13, h1x, h23, h2x, h3x, hl1, hl2, hl3, hlx, c0, c1, c2, c3, c4⟩ := chain_facts hc
  obtain ⟨-, -, -, -, -, -, kl1, kl2, kl3, klx, k0, k1, k2, k3, k4⟩ := chain_facts hc'
  have hl1' : l ≠ a₁ := fun h => hl1 (h ▸ hlM)
  have hl2' : l ≠ a₂ := fun h => hl2 (h ▸ hlM)
  have hl3' : l ≠ a₃ := fun h => hl3 (h ▸ hlM)
  have hr1 : r ≠ a₁ := fun h => hrM (by simp [h])
  have hr2 : r ≠ a₂ := fun h => hrM (by simp [h])
  have hr3 : r ≠ a₃ := fun h => hrM (by simp [h])
  have hrx : r ≠ x := fun h => hrM (by simp [h])
  have hrM' : r ∉ M := fun h => hrM (by simp [h])
  have mem4 : ∀ {N : Finset X} {z : X}, z ≠ a₁ → z ≠ a₂ → z ≠ a₃ → z ≠ x →
      (z ∈ insert x (insert a₃ (insert a₂ (insert a₁ N))) ↔ z ∈ N) := by
    intro N z h1 h2 h3 hx
    rw [insert_mem_iff hx, insert_mem_iff h3, insert_mem_iff h2, insert_mem_iff h1]
  intro z hz hz1 hz2 hz3
  have hzx : z ≠ x := fun h => hxB (h ▸ hz)
  rcases hpair with ⟨hb1, hb2⟩ | ⟨hb1, hb3⟩ | ⟨hb2, hb3⟩
  · have hb3 : a₃ ∉ B := fun h => hnot3 ⟨hb1, hb2, h⟩
    refine side_eq_of_cross c0 c1 c2 (Finset.subset_insert _ _) (Finset.subset_insert _ _) hl1
      (Finset.mem_insert_self _ _) (by rw [insert_mem_iff (Ne.symm h12)]; exact hl2)
      (Finset.mem_insert_self _ _) k0 k1 k2 (Finset.subset_insert _ _) (Finset.subset_insert _ _)
      kl1 (Finset.mem_insert_self _ _) (by rw [insert_mem_iff (Ne.symm h12)]; exact kl2)
      (Finset.mem_insert_self _ _) hB hb1 hb2 (fun w hw hw1 hw2 => ?_) hl hl1' hl2' hlM hr hr1
      hr2 (fun h => hrM' ((insert_mem_iff hr1).mp ((insert_mem_iff hr2).mp h))) z hz hz1 hz2
    have hw3 : w ≠ a₃ := fun h => hb3 (h ▸ hw)
    have hwx : w ≠ x := fun h => hxB (h ▸ hw)
    rw [insert_mem_iff hw2, insert_mem_iff hw1, insert_mem_iff hw2, insert_mem_iff hw1]
    exact ⟨em' _ |>.symm.imp id id, em' _ |>.symm.imp id id⟩
  · have hb2 : a₂ ∉ B := fun h => hnot3 ⟨hb1, h, hb3⟩
    refine side_eq_of_cross c0 c1 c3 (Finset.subset_insert _ _)
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) hl1
      (Finset.mem_insert_self _ _) (by rw [insert_mem_iff (Ne.symm h13)]; exact hl3)
      (Finset.mem_insert_self _ _) k0 k1 k3 (Finset.subset_insert _ _)
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      kl1 (Finset.mem_insert_self _ _) (by rw [insert_mem_iff (Ne.symm h13)]; exact kl3)
      (Finset.mem_insert_self _ _) hB hb1 hb3 (fun w hw hw1 hw3 => ?_) hl hl1' hl3' hlM hr hr1
      hr3 (fun h => hrM' ((insert_mem_iff hr1).mp ((insert_mem_iff hr2).mp
        ((insert_mem_iff hr3).mp h)))) z hz hz1 hz3
    have hw2 : w ≠ a₂ := fun h => hb2 (h ▸ hw)
    rw [insert_mem_iff hw3, insert_mem_iff hw2, insert_mem_iff hw1, insert_mem_iff hw3,
      insert_mem_iff hw2, insert_mem_iff hw1]
    exact ⟨em' _ |>.symm.imp id id, em' _ |>.symm.imp id id⟩
  · have hb1 : a₁ ∉ B := fun h => hnot3 ⟨h, hb2, hb3⟩
    have := side_eq_of_cross c1 c2 c3 (Finset.subset_insert _ _) (Finset.subset_insert _ _)
      (by rw [insert_mem_iff (Ne.symm h12)]; exact hl2) (Finset.mem_insert_self _ _)
      (by rw [insert_mem_iff (Ne.symm h23), insert_mem_iff (Ne.symm h13)]; exact hl3)
      (Finset.mem_insert_self _ _) k1 k2 k3 (Finset.subset_insert _ _)
      (Finset.subset_insert _ _) (by rw [insert_mem_iff (Ne.symm h12)]; exact kl2)
      (Finset.mem_insert_self _ _)
      (by rw [insert_mem_iff (Ne.symm h23), insert_mem_iff (Ne.symm h13)]; exact kl3)
      (Finset.mem_insert_self _ _) hB hb2 hb3 (fun w hw hw2 hw3 => ?_) hl hl2' hl3'
      (Finset.mem_insert_of_mem hlM) hr hr2 hr3
      (fun h => hrM' ((insert_mem_iff hr1).mp ((insert_mem_iff hr2).mp
        ((insert_mem_iff hr3).mp h)))) z hz hz2 hz3
    · rwa [insert_mem_iff hz1, insert_mem_iff hz1] at this
    · have hw1 : w ≠ a₁ := fun h => hb1 (h ▸ hw)
      rw [insert_mem_iff hw1, insert_mem_iff hw3, insert_mem_iff hw2, insert_mem_iff hw1,
        insert_mem_iff hw1, insert_mem_iff hw3, insert_mem_iff hw2, insert_mem_iff hw1]
      exact ⟨em' _ |>.symm.imp id id, em' _ |>.symm.imp id id⟩

/- The chain taxa outside a part crossing the sides of `W` are parts on their own. -/
theorem singletons_of_cross {W : UnrootedBinaryTree X} {M : Finset X} {P : Finset (Finset X)}
    {B : Finset X} {l r : X} (hc : IsChain W M [a₁, a₂, a₃, x])
    (hcov : ∀ y, y ≠ x → ∃ A ∈ P, y ∈ A) (hsep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Separates W A B)
    (hB : B ∈ P) (hl : l ∈ B) (hlM : l ∈ M) (hr : r ∈ B)
    (hrM : r ∉ insert x (insert a₃ (insert a₂ (insert a₁ M)))) :
    (a₁ ∉ B → {a₁} ∈ P) ∧ (a₂ ∉ B → {a₂} ∈ P) ∧ (a₃ ∉ B → {a₃} ∈ P) := by
  obtain ⟨h12, h13, h1x, h23, h2x, h3x, hl1, hl2, hl3, hlx, c0, c1, c2, c3, c4⟩ := chain_facts hc
  have hQP : ∀ {Q : Finset X} {c : X}, ∀ z ∈ insert c Q, z ∉ Q → z = c :=
    fun z hz hz' => (Finset.mem_insert.mp hz).resolve_right hz'
  have key : ∀ {c : X} {Q₀ : Finset X}, c ≠ x → c ∉ B → ChainCond W Q₀ →
      ChainCond W (insert c Q₀) → c ∉ Q₀ → l ∈ Q₀ → r ∉ insert c Q₀ → {c} ∈ P := by
    intro c Q₀ hcx hcB hQ₀ hQ₁ hcQ hlQ hrQ
    obtain ⟨A, hA, hcA⟩ := hcov c hcx
    have hne : A ≠ B := fun e => hcB (e ▸ hcA)
    have := between_part (hsep A hA B hB hne) hQ₀ hQ₁ (Finset.subset_insert _ _) hQP hcQ
      (Finset.mem_insert_self _ _) hcA hl hlQ hr hrQ
    rwa [← Finset.Subset.antisymm this (Finset.singleton_subset_iff.mpr hcA)]
  have r1 : r ∉ M := fun h => hrM (by simp [h])
  have hr1 : r ≠ a₁ := fun h => hrM (by simp [h])
  have hr2 : r ≠ a₂ := fun h => hrM (by simp [h])
  have hr3 : r ≠ a₃ := fun h => hrM (by simp [h])
  refine ⟨fun h => key h1x h c0 c1 hl1 hlM ?_, fun h => key h2x h c1 c2 ?_
    (Finset.mem_insert_of_mem hlM) ?_, fun h => key h3x h c2 c3 ?_
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hlM)) ?_⟩
  · rw [insert_mem_iff hr1]; exact r1
  · rw [insert_mem_iff (Ne.symm h12)]; exact hl2
  · rw [insert_mem_iff hr2, insert_mem_iff hr1]; exact r1
  · rw [insert_mem_iff (Ne.symm h23), insert_mem_iff (Ne.symm h13)]; exact hl3
  · rw [insert_mem_iff hr3, insert_mem_iff hr2, insert_mem_iff hr1]; exact r1

/- **The chain lemma on families.** From the parts of an agreement forest of the trees with
the last taxon `x` of a common four-taxon chain deleted, an agreement forest of the trees with
no more parts. -/
theorem chain_core (hc : IsChain T L [a₁, a₂, a₃, x]) (hc' : IsChain T' L' [a₁, a₂, a₃, x])
    {P : Finset (Finset X)} (hP : IsForestFamilyOff T T' x P) :
    ∃ Q, IsForestFamily T T' Q ∧ Q.card ≤ P.card := by
  classical
  obtain ⟨h12, h13, h1x, h23, h2x, h3x, hl1, hl2, hl3, hlx, c0, c1, c2, c3, c4⟩ := chain_facts hc
  obtain ⟨-, -, -, -, -, -, kl1, kl2, kl3, klx, k0, k1, k2, k3, k4⟩ := chain_facts hc'
  -- memberships along the chains
  have n2 : a₂ ∉ insert a₁ L := by rw [insert_mem_iff (Ne.symm h12)]; exact hl2
  have n3 : a₃ ∉ insert a₂ (insert a₁ L) := by
    rw [insert_mem_iff (Ne.symm h23), insert_mem_iff (Ne.symm h13)]; exact hl3
  have nx : x ∉ insert a₃ (insert a₂ (insert a₁ L)) := by
    rw [insert_mem_iff (Ne.symm h3x), insert_mem_iff (Ne.symm h2x), insert_mem_iff (Ne.symm h1x)]
    exact hlx
  have n2' : a₂ ∉ insert a₁ L' := by rw [insert_mem_iff (Ne.symm h12)]; exact kl2
  have n3' : a₃ ∉ insert a₂ (insert a₁ L') := by
    rw [insert_mem_iff (Ne.symm h23), insert_mem_iff (Ne.symm h13)]; exact kl3
  have nx' : x ∉ insert a₃ (insert a₂ (insert a₁ L')) := by
    rw [insert_mem_iff (Ne.symm h3x), insert_mem_iff (Ne.symm h2x), insert_mem_iff (Ne.symm h1x)]
    exact klx
  have m12 : a₁ ∈ insert a₂ (insert a₁ L) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m22 : a₂ ∈ insert a₂ (insert a₁ L) := Finset.mem_insert_self _ _
  have m12' : a₁ ∈ insert a₂ (insert a₁ L') :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m22' : a₂ ∈ insert a₂ (insert a₁ L') := Finset.mem_insert_self _ _
  have mem2 : ∀ {N : Finset X} {z : X}, z ≠ a₁ → z ≠ a₂ → (z ∈ insert a₂ (insert a₁ N) ↔ z ∈ N) :=
    fun h1 h2 => by rw [insert_mem_iff h2, insert_mem_iff h1]
  have mem4 : ∀ {N : Finset X} {z : X}, z ≠ a₁ → z ≠ a₂ → z ≠ a₃ → z ≠ x →
      (z ∈ insert x (insert a₃ (insert a₂ (insert a₁ N))) ↔ z ∈ N) := fun h1 h2 h3 hx => by
    rw [insert_mem_iff hx, insert_mem_iff h3, insert_mem_iff h2, insert_mem_iff h1]
  have hQP : ∀ {Q : Finset X} {c : X}, ∀ z ∈ insert c Q, z ∉ Q → z = c :=
    fun z hz hz' => (Finset.mem_insert.mp hz).resolve_right hz'
  -- adding `x` to a part holding `a₃`, sides agreeing
  have addx : ∀ A ∈ P, a₃ ∈ A → ∀ a ∈ A, a ≠ a₃ →
      (∀ z ∈ A, z ≠ a₃ → (z ∈ insert a₂ (insert a₁ L) ↔ z ∈ insert a₂ (insert a₁ L'))) →
      ∃ Q, IsForestFamily T T' Q ∧ Q.card ≤ P.card := by
    intro A hA ha3 a ha ha3' hside
    have hxA : x ∉ A := hP.notMem A hA
    refine hP.replace (Finset.mem_insert_self x A) (pairsAgree_insert_link c2 c3 c4 n3 rfl nx rfl
      k2 k3 k4 n3' rfl nx' rfl ha3 hxA (hP.agree A hA) hside) (fun D hD hDA => ?_)
      ⟨A, hA, Finset.subset_insert _ _⟩ (fun D hD hDA => ?_)
    · obtain ⟨w, hwD, hwA⟩ := Finset.not_disjoint_iff.mp hDA
      rcases Finset.mem_insert.mp hwA with rfl | hwA
      · exact absurd hwD (hP.notMem D hD)
      · rw [hP.eq_of_mem hD hA hwD hwA]; exact Finset.subset_insert _ _
    · have hne : A ≠ D := fun e =>
        Finset.disjoint_left.mp hDA (e ▸ ha) (Finset.mem_insert_of_mem ha)
      have hs := hP.sep A hA D hD hne
      exact ⟨separates_insert_link c2 c3 c4 n3 rfl nx rfl ha3 ha ha3' (hP.notMem D hD)
        (hP.ne D hD) hs.1, separates_insert_link k2 k3 k4 n3' rfl nx' rfl ha3 ha ha3'
        (hP.notMem D hD) (hP.ne D hD) hs.2⟩
  by_cases case1 : ∃ A ∈ P, a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A
  · -- (1) a part holds the chain
    obtain ⟨A, hA, ha1, ha2, ha3⟩ := case1
    refine addx A hA ha3 a₁ ha1 h13 fun z hz hz3 => ?_
    by_cases hz1 : z = a₁
    · rw [hz1]; exact iff_of_true m12 m12'
    by_cases hz2 : z = a₂
    · rw [hz2]; exact iff_of_true m22 m22'
    have hzx : z ≠ x := fun h => hP.notMem A hA (h ▸ hz)
    rw [mem2 hz1 hz2, mem2 hz1 hz2]
    have pos : ∀ {N : Finset X}, z ∈ insert a₁ N ∨ z ∉ insert a₃ (insert a₂ (insert a₁ N)) :=
      fun {N} => by
        rw [insert_mem_iff hz1, insert_mem_iff hz3, insert_mem_iff hz2, insert_mem_iff hz1]
        exact (em _).imp id id
    have pT := (sep_pos c1 c2 c3 (Finset.subset_insert _ _) (Finset.subset_insert _ _) n2
      (Finset.mem_insert_self _ _) n3 (Finset.mem_insert_self _ _)
      (Or.inl (Finset.mem_insert_self a₁ L)) pos).1
    have pT' := (sep_pos k1 k2 k3 (Finset.subset_insert _ _) (Finset.subset_insert _ _) n2'
      (Finset.mem_insert_self _ _) n3' (Finset.mem_insert_self _ _)
      (Or.inl (Finset.mem_insert_self a₁ L')) pos).1
    have hag := hP.agree A hA {a₁, a₂} (by simp [Finset.insert_subset_iff, ha1, ha2]) {a₃, z}
      (by simp [Finset.insert_subset_iff, ha3, hz]) (Finset.card_pair h12)
      (Finset.card_pair (Ne.symm hz3)) (by
        simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨⟨h13, Ne.symm hz1⟩, h23, Ne.symm hz2⟩)
    have mem3 : ∀ {N : Finset X}, z ∈ insert a₃ (insert a₂ (insert a₁ N)) ↔ z ∈ N := fun {N} => by
      rw [insert_mem_iff hz3, insert_mem_iff hz2, insert_mem_iff hz1]
    rw [pT, pT', mem3, mem3] at hag
    have h' : z ∉ L ↔ z ∉ L' := ⟨fun h => (hag.mp ⟨Finset.mem_insert_self a₁ L, h⟩).2,
      fun h => (hag.mpr ⟨Finset.mem_insert_self a₁ L', h⟩).2⟩
    exact not_iff_not.mp h'
  by_cases case2 : ∀ A ∈ P, ¬ A ⊆ {a₁, a₂, a₃}
  · -- (2) no part inside the chain: add `x` to the part of `a₃`
    obtain ⟨A₁, hA₁, ha₁⟩ := hP.cover a₁ h1x
    obtain ⟨A₂, hA₂, ha₂⟩ := hP.cover a₂ h2x
    obtain ⟨A₃, hA₃, ha₃⟩ := hP.cover a₃ h3x
    have h1A3 : a₁ ∉ A₃ := by
      intro h
      have h2A3 : a₂ ∉ A₃ := fun h2 => case1 ⟨A₃, hA₃, h, h2, ha₃⟩
      have hne : A₂ ≠ A₃ := fun e => h2A3 (e ▸ ha₂)
      have := between_part (hP.sep A₂ hA₂ A₃ hA₃ hne).1 c1 c2 (Finset.subset_insert _ _) hQP n2
        (Finset.mem_insert_self _ _) ha₂ h (Finset.mem_insert_self _ _) ha₃ n3
      exact case2 A₂ hA₂ (this.trans (by simp))
    obtain ⟨w, hwA, hwC⟩ := Finset.not_subset.mp (case2 A₃ hA₃)
    have hw3 : w ≠ a₃ := fun h => hwC (by simp [h])
    refine addx A₃ hA₃ ha₃ w hwA hw3 fun z hz hz3 => ?_
    by_cases hz2 : z = a₂
    · rw [hz2]; exact iff_of_true m22 m22'
    have hz1 : z ≠ a₁ := fun h => h1A3 (h ▸ hz)
    rw [mem2 hz1 hz2, mem2 hz1 hz2]
    exact iff_of_false
      (fun hzL => case2_notMem hc (fun A hA B hB h => (hP.sep A hA B hB h).1) case2 hA₁ hA₂ hA₃
        ha₁ ha₂ ha₃ h1A3 hz hzL)
      (fun hzL => case2_notMem hc' (fun A hA B hB h => (hP.sep A hA B hB h).2) case2 hA₁ hA₂ hA₃
        ha₁ ha₂ ha₃ h1A3 hz hzL)
  push Not at case2
  have hS4 : ∀ {N : Finset X} {z : X}, z ∈ N → z ∈ insert x (insert a₃ (insert a₂ (insert a₁ N))) :=
    fun hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem hz)))
  have hS2 : ∀ {N : Finset X} {z : X}, z ∈ N → z ∈ insert a₂ (insert a₁ N) :=
    fun hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have hS34 : ∀ {N : Finset X} {z : X}, z ∈ insert a₃ (insert a₂ (insert a₁ N)) →
      z ∈ insert x (insert a₃ (insert a₂ (insert a₁ N))) := fun hz => Finset.mem_insert_of_mem hz
  set R := (insert x (insert a₃ (insert a₂ (insert a₁ L))))ᶜ with hR
  set R' := (insert x (insert a₃ (insert a₂ (insert a₁ L'))))ᶜ with hR'
  by_cases case3 : ∃ B ∈ P, (((B ∩ L).Nonempty ∧ (B ∩ R).Nonempty) ∨
      ((B ∩ L').Nonempty ∧ (B ∩ R').Nonempty)) ∧
      ((a₁ ∈ B ∧ a₂ ∈ B) ∨ (a₁ ∈ B ∧ a₃ ∈ B) ∨ (a₂ ∈ B ∧ a₃ ∈ B))
  · -- (3) a part crossing the sides holds two chain taxa
    obtain ⟨B, hB, hcross, hpair⟩ := case3
    have hnot3 : ¬ (a₁ ∈ B ∧ a₂ ∈ B ∧ a₃ ∈ B) := fun h => case1 ⟨B, hB, h⟩
    have hxB : x ∉ B := hP.notMem B hB
    have hsideB : ∀ z ∈ B, z ≠ a₁ → z ≠ a₂ → z ≠ a₃ → (z ∈ L ↔ z ∈ L') := by
      rcases hcross with ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ | ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
      · rw [Finset.mem_inter] at hl hr
        exact side_eq_of_pair hc hc' (hP.agree B hB) hxB hpair hnot3 hl.1 hl.2 hr.1
          (Finset.mem_compl.mp hr.2)
      · rw [Finset.mem_inter] at hl hr
        intro z hz h1 h2 h3
        exact (side_eq_of_pair hc' hc (hP.agree B hB).symm hxB hpair hnot3 hl.1 hl.2 hr.1
          (Finset.mem_compl.mp hr.2) z hz h1 h2 h3).symm
    by_cases ha3B : a₃ ∈ B
    · obtain ⟨a, haB, ha3'⟩ : ∃ a ∈ B, a ≠ a₃ := by
        rcases hpair with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h2, -⟩
        · exact ⟨a₁, h1, h13⟩
        · exact ⟨a₁, h1, h13⟩
        · exact ⟨a₂, h2, h23⟩
      refine addx B hB ha3B a haB ha3' fun z hz hz3 => ?_
      by_cases hz1 : z = a₁
      · rw [hz1]; exact iff_of_true m12 m12'
      by_cases hz2 : z = a₂
      · rw [hz2]; exact iff_of_true m22 m22'
      rw [mem2 hz1 hz2, mem2 hz1 hz2]
      exact hsideB z hz hz1 hz2 hz3
    · obtain ⟨hb1, hb2⟩ : a₁ ∈ B ∧ a₂ ∈ B := by
        rcases hpair with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact h
        · exact absurd h ha3B
        · exact absurd h ha3B
      obtain ⟨A₃, hA₃, ha₃⟩ := hP.cover a₃ h3x
      have hne3 : A₃ ≠ B := fun e => ha3B (e ▸ ha₃)
      have hA₃s : A₃ ⊆ {a₃} := by
        rcases hcross with ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ | ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
        · rw [Finset.mem_inter] at hl hr
          exact between_part (hP.sep A₃ hA₃ B hB hne3).1 c2 c3 (Finset.subset_insert _ _) hQP n3
            (Finset.mem_insert_self _ _) ha₃ hl.1 (hS2 hl.2) hr.1
            (fun h => Finset.mem_compl.mp hr.2 (hS34 h))
        · rw [Finset.mem_inter] at hl hr
          exact between_part (hP.sep A₃ hA₃ B hB hne3).2 k2 k3 (Finset.subset_insert _ _) hQP
            n3' (Finset.mem_insert_self _ _) ha₃ hl.1 (hS2 hl.2) hr.1
            (fun h => Finset.mem_compl.mp hr.2 (hS34 h))
      have hxB' : x ∉ insert a₃ B := by rw [insert_mem_iff (Ne.symm h3x)]; exact hxB
      have hagB : PairsAgree T T' (insert a₃ B) :=
        pairsAgree_insert_link c1 c2 c3 n2 rfl n3 rfl k1 k2 k3 n2' rfl n3' rfl hb2 ha3B
          (hP.agree B hB) fun z hz hz2 => by
            by_cases hz1 : z = a₁
            · rw [hz1]
              exact iff_of_true (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
            have hz3 : z ≠ a₃ := fun h => ha3B (h ▸ hz)
            rw [insert_mem_iff hz1, insert_mem_iff hz1]
            exact hsideB z hz hz1 hz2 hz3
      refine hP.replace (Finset.mem_insert_self x (insert a₃ B))
        (pairsAgree_insert_link c2 c3 c4 n3 rfl nx rfl k2 k3 k4 n3' rfl nx' rfl
          (Finset.mem_insert_self _ _) hxB' hagB fun z hz hz3 => ?_) (fun D hD hDA => ?_)
        ⟨B, hB, (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)⟩
        (fun D hD hDA => ?_)
      · have hzB : z ∈ B := (Finset.mem_insert.mp hz).resolve_left hz3
        by_cases hz1 : z = a₁
        · rw [hz1]; exact iff_of_true m12 m12'
        by_cases hz2 : z = a₂
        · rw [hz2]; exact iff_of_true m22 m22'
        rw [mem2 hz1 hz2, mem2 hz1 hz2]
        exact hsideB z hzB hz1 hz2 hz3
      · obtain ⟨w, hwD, hwA⟩ := Finset.not_disjoint_iff.mp hDA
        rcases Finset.mem_insert.mp hwA with rfl | hwA
        · exact absurd hwD (hP.notMem D hD)
        rcases Finset.mem_insert.mp hwA with rfl | hwB
        · rw [hP.eq_of_mem hD hA₃ hwD ha₃]
          exact hA₃s.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _)))
        · rw [hP.eq_of_mem hD hB hwD hwB]
          exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      · have hne : B ≠ D := fun e => Finset.disjoint_left.mp hDA (e ▸ hb1)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb1))
        have h3D : a₃ ∉ D := fun h => Finset.disjoint_left.mp hDA h
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hs := hP.sep B hB D hD hne
        have hDn := hP.ne D hD
        have hxD := hP.notMem D hD
        exact ⟨separates_insert_link c2 c3 c4 n3 rfl nx rfl (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem hb1) h13 hxD hDn
            (separates_insert_link c1 c2 c3 n2 rfl n3 rfl hb2 hb1 h12 h3D hDn hs.1),
          separates_insert_link k2 k3 k4 n3' rfl nx' rfl (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem hb1) h13 hxD hDn
            (separates_insert_link k1 k2 k3 n2' rfl n3' rfl hb2 hb1 h12 h3D hDn hs.2)⟩
  · -- (4) cut every part by the sides and add the chain with `x`
    have hpairs : ∀ B ∈ P, (((B ∩ L).Nonempty ∧ (B ∩ R).Nonempty) ∨
        ((B ∩ L').Nonempty ∧ (B ∩ R').Nonempty)) →
        ¬ ((a₁ ∈ B ∧ a₂ ∈ B) ∨ (a₁ ∈ B ∧ a₃ ∈ B) ∨ (a₂ ∈ B ∧ a₃ ∈ B)) :=
      fun B hB hcr hp => case3 ⟨B, hB, hcr, hp⟩
    have hxC : x ∉ ({a₁, a₂, a₃} : Finset X) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm h1x, Ne.symm h2x, Ne.symm h3x⟩
    have hKag : PairsAgree T T' (insert x {a₁, a₂, a₃}) :=
      pairsAgree_insert_link c2 c3 c4 n3 rfl nx rfl k2 k3 k4 n3' rfl nx' rfl (by simp) hxC
        (pairsAgree_of_card_le_three Finset.card_le_three) fun z hz hz3 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact iff_of_true m12 m12'
          · exact iff_of_true m22 m22'
          · exact absurd rfl hz3
    have hKmem : ∀ {z}, z ∈ (insert x {a₁, a₂, a₃} : Finset X) ↔
        z = x ∨ z = a₁ ∨ z = a₂ ∨ z = a₃ := by
      intro z; simp only [Finset.mem_insert, Finset.mem_singleton]
    have inS4 : ∀ {N : Finset X} {z}, z ∈ (insert x {a₁, a₂, a₃} : Finset X) →
        z ∈ insert x (insert a₃ (insert a₂ (insert a₁ N))) := by
      intro N z hz
      rcases hKmem.mp hz with rfl | rfl | rfl | rfl <;> simp
    have notL : ∀ {z}, z ∈ (insert x {a₁, a₂, a₃} : Finset X) → z ∉ L ∧ z ∉ L' := by
      intro z hz
      rcases hKmem.mp hz with rfl | rfl | rfl | rfl
      exacts [⟨hlx, klx⟩, ⟨hl1, kl1⟩, ⟨hl2, kl2⟩, ⟨hl3, kl3⟩]
    have hCK : ∀ {z}, z ∈ ({a₁, a₂, a₃} : Finset X) → z ∈ (insert x {a₁, a₂, a₃} : Finset X) :=
      fun hz => Finset.mem_insert_of_mem hz
    have hLR : Disjoint L R :=
      Finset.disjoint_left.mpr fun z hz hzR => Finset.mem_compl.mp hzR (hS4 hz)
    have hLR' : Disjoint L' R' :=
      Finset.disjoint_left.mpr fun z hz hzR => Finset.mem_compl.mp hzR (hS4 hz)
    have hKL : Disjoint (insert x {a₁, a₂, a₃} : Finset X) L :=
      Finset.disjoint_left.mpr fun z hz hzL => (notL hz).1 hzL
    have hKL' : Disjoint (insert x {a₁, a₂, a₃} : Finset X) L' :=
      Finset.disjoint_left.mpr fun z hz hzL => (notL hz).2 hzL
    have hKR : Disjoint (insert x {a₁, a₂, a₃} : Finset X) R :=
      Finset.disjoint_left.mpr fun z hz hzR => Finset.mem_compl.mp hzR (inS4 hz)
    have hKR' : Disjoint (insert x {a₁, a₂, a₃} : Finset X) R' :=
      Finset.disjoint_left.mpr fun z hz hzR => Finset.mem_compl.mp hzR (inS4 hz)
    have hcov : ∀ y, y ∉ (insert x {a₁, a₂, a₃} : Finset X) →
        (y ∈ L ∨ y ∈ R) ∧ (y ∈ L' ∨ y ∈ R') := by
      intro y hy
      have h1 : y ≠ a₁ := fun h => hy (hKmem.mpr (Or.inr (Or.inl h)))
      have h2 : y ≠ a₂ := fun h => hy (hKmem.mpr (Or.inr (Or.inr (Or.inl h))))
      have h3 : y ≠ a₃ := fun h => hy (hKmem.mpr (Or.inr (Or.inr (Or.inr h))))
      have hx : y ≠ x := fun h => hy (hKmem.mpr (Or.inl h))
      constructor
      · by_cases hyL : y ∈ L
        · exact Or.inl hyL
        · exact Or.inr (Finset.mem_compl.mpr fun h => hyL ((mem4 h1 h2 h3 hx).mp h))
      · by_cases hyL : y ∈ L'
        · exact Or.inl hyL
        · exact Or.inr (Finset.mem_compl.mpr fun h => hyL ((mem4 h1 h2 h3 hx).mp h))
    have hT : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ L → V ⊆ Lᶜ → Separates T U V :=
      fun U V ⟨u, hu⟩ _ hUL hV => ⟨L, c0.mem (hUL hu) hlx, hUL, hV⟩
    have hT' : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ L' → V ⊆ L'ᶜ →
        Separates T' U V :=
      fun U V ⟨u, hu⟩ _ hUL hV => ⟨L', k0.mem (hUL hu) klx, hUL, hV⟩
    have hT₂ : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ R → V ⊆ Rᶜ → Separates T U V :=
      fun U V ⟨u, hu⟩ _ hUR hV => ⟨R, compl_mem_edgeSplits (c4.mem (Finset.mem_insert_self _ _)
        (Finset.mem_compl.mp (hUR hu))), hUR, hV⟩
    have hT₂' : ∀ U V : Finset X, U.Nonempty → V.Nonempty → U ⊆ R' → V ⊆ R'ᶜ →
        Separates T' U V :=
      fun U V ⟨u, hu⟩ _ hUR hV => ⟨R', compl_mem_edgeSplits (k4.mem (Finset.mem_insert_self _ _)
        (Finset.mem_compl.mp (hUR hu))), hUR, hV⟩
    refine ⟨_, isForestFamily_zones hP (Finset.mem_insert_self x _) hKag hLR hLR' hKL hKR hKL'
      hKR' hcov hT hT₂ hT' hT₂', (card_zones_le _ P).trans ?_⟩
    -- the count
    have huT : ∀ A ∈ P, ∀ B ∈ P, ((A ∩ L).Nonempty ∧ (A ∩ R).Nonempty) →
        ((B ∩ L).Nonempty ∧ (B ∩ R).Nonempty) → A = B := by
      rintro A hA B hB ⟨⟨la, hla⟩, ⟨ra, hra⟩⟩ ⟨⟨lb, hlb⟩, ⟨rb, hrb⟩⟩
      by_contra hne
      obtain ⟨C, hC, hAC, hBC⟩ := (hP.sep A hA B hB hne).1
      rw [Finset.mem_inter] at hla hra hlb hrb
      exact not_four hC (c0.mem hla.2 hlx) (hAC hla.1) hla.2 (hAC hra.1)
        (fun h => Finset.disjoint_left.mp hLR h hra.2) (Finset.mem_compl.mp (hBC hlb.1)) hlb.2
        (Finset.mem_compl.mp (hBC hrb.1)) (fun h => Finset.disjoint_left.mp hLR h hrb.2)
    have huT' : ∀ A ∈ P, ∀ B ∈ P, ((A ∩ L').Nonempty ∧ (A ∩ R').Nonempty) →
        ((B ∩ L').Nonempty ∧ (B ∩ R').Nonempty) → A = B := by
      rintro A hA B hB ⟨⟨la, hla⟩, ⟨ra, hra⟩⟩ ⟨⟨lb, hlb⟩, ⟨rb, hrb⟩⟩
      by_contra hne
      obtain ⟨C, hC, hAC, hBC⟩ := (hP.sep A hA B hB hne).2
      rw [Finset.mem_inter] at hla hra hlb hrb
      exact not_four hC (k0.mem hla.2 klx) (hAC hla.1) hla.2 (hAC hra.1)
        (fun h => Finset.disjoint_left.mp hLR' h hra.2) (Finset.mem_compl.mp (hBC hlb.1)) hlb.2
        (Finset.mem_compl.mp (hBC hrb.1)) (fun h => Finset.disjoint_left.mp hLR' h hrb.2)
    have mf : ∀ {c}, {c} ∈ P → c ∈ ({a₁, a₂, a₃} : Finset X) →
        ({c} : Finset X) ∈ P.filter (· ⊆ ({a₁, a₂, a₃} : Finset X)) :=
      fun h hc => Finset.mem_filter.mpr ⟨h, Finset.singleton_subset_iff.mpr hc⟩
    have sne : ∀ {c d : X}, c ≠ d → ({c} : Finset X) ≠ {d} :=
      fun h e => h (Finset.singleton_inj.mp e)
    have hout : ∀ {c}, c ∈ ({a₁, a₂, a₃} : Finset X) → c ∉ L ∧ c ∉ R ∧ c ∉ L' ∧ c ∉ R' :=
      fun hc => ⟨(notL (hCK hc)).1, fun h => Finset.mem_compl.mp h (inS4 (hCK hc)),
        (notL (hCK hc)).2, fun h => Finset.mem_compl.mp h (inS4 (hCK hc))⟩
    obtain ⟨A₀, hA₀, hA₀s⟩ := case2
    refine sum_add_one_le_card (zoneCount L R L' R')
      (fun A => (A ∩ L).Nonempty ∧ (A ∩ R).Nonempty)
      (fun A => (A ∩ L').Nonempty ∧ (A ∩ R').Nonempty) (· ⊆ ({a₁, a₂, a₃} : Finset X))
      (fun A _ hA => zoneCount_eq_zero
        (Finset.disjoint_left.mpr fun z hz hzL => (hout (hA hz)).1 hzL)
        (Finset.disjoint_left.mpr fun z hz hzR => (hout (hA hz)).2.1 hzR))
      (fun A _ h h' => zoneCount_le_one h h')
      (fun A _ hA => ⟨fun ⟨⟨z, hz⟩, _⟩ => (hout (hA (Finset.mem_inter.mp hz).1)).1
          (Finset.mem_inter.mp hz).2,
        fun ⟨⟨z, hz⟩, _⟩ => (hout (hA (Finset.mem_inter.mp hz).1)).2.2.1
          (Finset.mem_inter.mp hz).2⟩)
      huT huT' ?_ ?_ ⟨A₀, Finset.mem_filter.mpr ⟨hA₀, hA₀s⟩⟩
    · intro B hB hcr _
      have hnp := hpairs B hB hcr
      have hsing : (a₁ ∉ B → {a₁} ∈ P) ∧ (a₂ ∉ B → {a₂} ∈ P) ∧ (a₃ ∉ B → {a₃} ∈ P) := by
        rcases hcr with ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ | ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
        · rw [Finset.mem_inter] at hl hr
          exact singletons_of_cross hc hP.cover (fun A hA B hB h => (hP.sep A hA B hB h).1) hB
            hl.1 hl.2 hr.1 (Finset.mem_compl.mp hr.2)
        · rw [Finset.mem_inter] at hl hr
          exact singletons_of_cross hc' hP.cover (fun A hA B hB h => (hP.sep A hA B hB h).2) hB
            hl.1 hl.2 hr.1 (Finset.mem_compl.mp hr.2)
      have two : ∀ {c d e : X}, c ∈ ({a₁, a₂, a₃} : Finset X) → d ∈ ({a₁, a₂, a₃} : Finset X) →
          e ∈ ({a₁, a₂, a₃} : Finset X) → e ∈ B → {c} ∈ P → {d} ∈ P → c ≠ d →
          zoneCount L R L' R' B ≤ (P.filter (· ⊆ ({a₁, a₂, a₃} : Finset X))).card := by
        intro c d e hc hd he heB hcP hdP hcd
        have := Finset.one_lt_card_iff.mpr ⟨{c}, {d}, mf hcP hc, mf hdP hd, sne hcd⟩
        have z2 := zoneCount_le_two_of_mem (hP.agree B hB) heB (hout he).1 (hout he).2.1
          (hout he).2.2.1 (hout he).2.2.2 hLR hLR' hT hT₂ hT' hT₂'
        omega
      by_cases hb1 : a₁ ∈ B
      · have hb2 : a₂ ∉ B := fun h => hnp (Or.inl ⟨hb1, h⟩)
        have hb3 : a₃ ∉ B := fun h => hnp (Or.inr (Or.inl ⟨hb1, h⟩))
        exact two (by simp) (by simp) (by simp) hb1 (hsing.2.1 hb2) (hsing.2.2 hb3) h23
      by_cases hb2 : a₂ ∈ B
      · have hb3 : a₃ ∉ B := fun h => hnp (Or.inr (Or.inr ⟨hb2, h⟩))
        exact two (by simp) (by simp) (by simp) hb2 (hsing.1 hb1) (hsing.2.2 hb3) h13
      by_cases hb3 : a₃ ∈ B
      · exact two (by simp) (by simp) (by simp) hb3 (hsing.1 hb1) (hsing.2.1 hb2) h12
      · have := Finset.two_lt_card_iff.mpr ⟨{a₁}, {a₂}, {a₃}, mf (hsing.1 hb1) (by simp),
          mf (hsing.2.1 hb2) (by simp), mf (hsing.2.2 hb3) (by simp), sne h12, sne h13, sne h23⟩
        have := zoneCount_le_three (hP.agree B hB) hLR hLR' hT hT'
        omega
    · intro B hB D hD hBD hcB hcD
      have hcB' := hcB
      have hcD' := hcD
      obtain ⟨⟨lB, hlB⟩, ⟨rB, hrB⟩⟩ := hcB
      obtain ⟨⟨lD, hlD⟩, ⟨rD, hrD⟩⟩ := hcD
      rw [Finset.mem_inter] at hlB hrB hlD hrD
      have sB := singletons_of_cross hc hP.cover (fun A hA B hB h => (hP.sep A hA B hB h).1) hB
        hlB.1 hlB.2 hrB.1 (Finset.mem_compl.mp hrB.2)
      have sD := singletons_of_cross hc' hP.cover (fun A hA B hB h => (hP.sep A hA B hB h).2) hD
        hlD.1 hlD.2 hrD.1 (Finset.mem_compl.mp hrD.2)
      have hdis : Disjoint B D := by
        have := hP.disj hB hD hBD
        simpa only [Function.onFun, id] using this
      have nB : ∀ {c}, c ∈ ({a₁, a₂, a₃} : Finset X) → c ∉ B := by
        intro c hcC hcB
        have hcD : c ∉ D := fun h => Finset.disjoint_left.mp hdis hcB h
        have hsD : {c} ∈ P := by
          rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hcC :
            c = a₁ ∨ c = a₂ ∨ c = a₃) with rfl | rfl | rfl
          exacts [sD.1 hcD, sD.2.1 hcD, sD.2.2 hcD]
        have e := hP.eq_of_mem hB hsD hcB (Finset.mem_singleton_self c)
        have : lB ∈ ({c} : Finset X) := e ▸ hlB.1
        rw [Finset.mem_singleton] at this
        exact (hout hcC).1 (this ▸ hlB.2)
      have h3 := Finset.two_lt_card_iff.mpr ⟨{a₁}, {a₂}, {a₃}, mf (sB.1 (nB (by simp))) (by simp),
        mf (sB.2.1 (nB (by simp))) (by simp), mf (sB.2.2 (nB (by simp))) (by simp), sne h12,
        sne h13, sne h23⟩
      have zB : zoneCount L R L' R' B ≤ 2 :=
        zoneCount_le_two_right fun h => hBD (huT' B hB D hD h hcD')
      have zD : zoneCount L R L' R' D ≤ 2 :=
        zoneCount_le_two_left fun h => hBD (huT B hB D hD hcB' h)
      omega

theorem exists_family_off {Y : Type} [Fintype Y] [DecidableEq Y] {e : Y ↪ X}
    {T₁ T₁' : UnrootedBinaryTree Y} (hd : DeletesTo T x e T₁) (hd' : DeletesTo T' x e T₁') :
    ∃ P, IsForestFamilyOff T T' x P ∧ P.card ≤ mafNumber T₁ T₁' + 1 := by
  classical
  obtain ⟨F₁, hF₁, hcard⟩ := optimal T₁ T₁'
  rw [isAgreementForest_iff] at hF₁
  have hxm : ∀ A : Finset Y, x ∉ A.map e := fun A h => by
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp h
    exact (hd.1 x).2 ⟨y, hy⟩ rfl
  have hP : IsForestFamilyOff T T' x (F₁.parts.image (Finset.map e)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro U hU V hV hUV
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hU hV
      obtain ⟨A, hA, rfl⟩ := hU
      obtain ⟨B, hB, rfl⟩ := hV
      have hAB : A ≠ B := fun h => hUV (by rw [h])
      simp only [Function.onFun, id]
      exact (Finset.disjoint_map e).mpr (F₁.disjoint hA hB hAB)
    · intro y hy
      obtain ⟨z, rfl⟩ := (hd.1 y).mp hy
      obtain ⟨A, hA, hzA⟩ := F₁.exists_mem (Finset.mem_univ z)
      exact ⟨A.map e, Finset.mem_image_of_mem _ hA, Finset.mem_map_of_mem e hzA⟩
    · intro U hU
      obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hU
      exact hxm A
    · intro U hU
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
      exact (F₁.nonempty_of_mem_parts hA).map
    · intro U hU
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
      exact pairsAgree_map hd hd' (quartetsAgree_iff_pairsAgree.mp (hF₁.1 A hA))
    · intro U hU V hV hUV
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hV
      have hAB : A ≠ B := fun h => hUV (by rw [h])
      have hAn := F₁.nonempty_of_mem_parts hA
      have hBn := F₁.nonempty_of_mem_parts hB
      exact ⟨(separates_deletesTo hd hAn hBn).mp (hF₁.2 A hA B hB hAB).1,
        (separates_deletesTo hd' hAn hBn).mp (hF₁.2 A hA B hB hAB).2⟩
  exact ⟨_, hP, Finset.card_image_le.trans hcard.le⟩

/- **Deleting the last taxon of a common four-taxon chain keeps the maximum agreement forest
number.** -/
theorem mafNumber_le_of_chain {Y : Type} [Fintype Y] [DecidableEq Y] {e : Y ↪ X}
    {T₁ T₁' : UnrootedBinaryTree Y} (hd : DeletesTo T x e T₁) (hd' : DeletesTo T' x e T₁')
    (hc : IsChain T L [a₁, a₂, a₃, x]) (hc' : IsChain T' L' [a₁, a₂, a₃, x]) :
    mafNumber T T' ≤ mafNumber T₁ T₁' := by
  obtain ⟨P, hP, hcard⟩ := exists_family_off hd hd'
  obtain ⟨Q, hQ, hQc⟩ := chain_core hc hc' hP
  have := hQ.mafNumber_succ_le
  omega

end Core

end WantedExt.Biology.TBRKernelWanted.Kernel
