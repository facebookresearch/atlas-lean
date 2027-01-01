/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
public import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsAddTwo
public import MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsLadder
import Mathlib.Tactic.LinearCombination

/-!
# The whole-genome duplication–random loss model

In the duplication–random loss model of genome rearrangement a genome is a permutation of its
genes. A duplication–loss step duplicates a fragment of consecutive genes in tandem and then
loses one copy of every duplicated gene; in the whole-genome duplication–random loss model the
fragment is the whole genome (`IsStep`). Following M. Bouvel and E. Pergola, *Posets and
permutations in the duplication-loss model: minimal permutations with d descents*, Theoretical
Computer Science 411 (2010), 2487–2501 (arXiv:0806.1494), Section 1, this file proves that
`⌈log₂ r(σ)⌉` steps are necessary and sufficient to obtain a permutation `σ` from the identity,
where `r(σ)` is the number of maximal increasing substrings of `σ`, and that the permutations
obtainable in at most `p` steps are those with at most `2 ^ p - 1` descents, a class of
pattern-avoiding permutations whose basis is the finite set of minimal permutations with `2 ^ p`
descents.

Genes are numbered `0, …, n - 1` (the source's `1, …, n`), and a genome is a list of genes, the
one-line notation `List.ofFn σ` of a permutation `σ` of `Fin n`; the identity is
`List.finRange n`.

## Main statement

* `minimal_permutations_with_d_descents`: the cost `⌈log₂ r(σ)⌉`, the class of permutations
  obtainable in at most `p` steps and its basis of minimal permutations with `2 ^ p` descents,
  together with the local characterization of minimal permutations with `d` descents and the
  numbers of those of sizes `2 d` and `d + 2`, proved in
  `MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsBasis` (from
  `MetaMathlibExt.descent_minimal_iff`),
  `MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsLadder` and
  `MathlibExt.Combinatorics.Enumerative.MinimalDescentPermutationsAddTwo` (from
  `MetaMathlibExt.minimal_permutations_card`).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss

open MetaMathlibExt
open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted (HasPattern)

/-- **Whole-genome duplication–random loss step.** The genome $h$ is obtained from the genome $g$
by one whole-genome duplication–random loss step: the whole of $g$ is duplicated in tandem into
$g\,g$, and then one copy of every gene is deleted. The surviving copies from the first $g$ and
those from the second keep their order, so $h$ lists the genes whose first copy survives, in their
order in $g$, followed by the other genes, in their order in $g$.

Allowing any list of genes as a genome is introduced here; the page's genomes are permutations.

Source: as defined on the repository page
`minimal-permutations-with-d-descents-in-the-whole-genome-duplication-random-loss-model.md` in the
folder `duplication-random-loss-model-of-genome-rearrangement/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`, which credits [M. Bouvel and
E. Pergola, *Posets and permutations in the duplication-loss model: minimal permutations with d
descents*][bouvel2008posets] (Section 1 (Theorems 1–3, Proposition 1), Section 2 (Proposition 2,
Theorem 4), Section 3 (Proposition 3, Theorem 5) and Section 4 (Theorem 6, Propositions 4–7))
(not read; unverified). -/
def IsStep {α : Type*} (g h : List α) : Prop :=
  ∃ keep : α → Bool, h = g.filter keep ++ g.filter fun x => !keep x

/-- **Genomes obtainable in $k$ steps.** For genes numbered $0, \dots, n - 1$, the genome $h$ is
obtainable in $k$ steps when $k$ whole-genome duplication–random loss steps lead from the identity
genome $0\,1 \cdots (n - 1)$ to $h$. The page numbers the genes $1, \dots, n$, so its identity is
$1\,2 \cdots n$.

Source: as defined on the repository page
`minimal-permutations-with-d-descents-in-the-whole-genome-duplication-random-loss-model.md` in the
folder `duplication-random-loss-model-of-genome-rearrangement/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`, which credits [M. Bouvel and
E. Pergola, *Posets and permutations in the duplication-loss model: minimal permutations with d
descents*][bouvel2008posets] (Section 1 (Theorems 1–3, Proposition 1), Section 2 (Proposition 2,
Theorem 4), Section 3 (Proposition 3, Theorem 5) and Section 4 (Theorem 6, Propositions 4–7))
(not read; unverified). -/
def Obtainable (n : ℕ) : ℕ → List (Fin n) → Prop
  | 0, h => h = List.finRange n
  | k + 1, h => ∃ g, Obtainable n k g ∧ IsStep g h

/-- **Number of increasing runs.** For a permutation $\sigma$ of $\{0, \dots, n - 1\}$, $r(\sigma)$
is the number of maximal increasing substrings of its one-line notation
$\sigma(0)\,\sigma(1) \cdots \sigma(n - 1)$.

Source: as defined on the repository page
`minimal-permutations-with-d-descents-in-the-whole-genome-duplication-random-loss-model.md` in the
folder `duplication-random-loss-model-of-genome-rearrangement/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`, which credits [M. Bouvel and
E. Pergola, *Posets and permutations in the duplication-loss model: minimal permutations with d
descents*][bouvel2008posets] (Section 1 (Theorems 1–3, Proposition 1), Section 2 (Proposition 2,
Theorem 4), Section 3 (Proposition 3, Theorem 5) and Section 4 (Theorem 6, Propositions 4–7))
(not read; unverified). -/
def increasingRuns {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((List.ofFn σ).splitBy fun a b => decide (a < b)).length

/-! ### Maximal increasing substrings -/

theorem increasingRuns_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    increasingRuns σ = if n = 0 then 0 else permDescents σ + 1 := by
  rw [increasingRuns, permDescents_eq_listDescents]
  split_ifs with hn
  · subst hn
    simp
  · exact length_splitBy_lt _ (List.nodup_ofFn.2 σ.injective) (by simpa using hn)

/-! ### Descents along a scenario -/

-- One step at most doubles the number of increasing runs.
theorem listDescents_le_of_isStep {α : Type*} [LinearOrder α] {g h : List α}
    (hs : IsStep g h) : listDescents h ≤ 2 * listDescents g + 1 := by
  obtain ⟨keep, rfl⟩ := hs
  rw [listDescents_append]
  have h1 := listDescents_le_of_sublist (List.filter_sublist (p := keep) (l := g))
  have h2 := listDescents_le_of_sublist (List.filter_sublist (p := fun x => !keep x) (l := g))
  have h3 := descentIndicator_le_one (g.filter keep).getLast? (g.filter fun x => !keep x).head?
  omega

theorem listDescents_add_one_le_of_obtainable {n k : ℕ} {h : List (Fin n)}
    (hk : Obtainable n k h) : listDescents h + 1 ≤ 2 ^ k := by
  induction k generalizing h with
  | zero =>
    rw [show h = List.finRange n from hk, listDescents_finRange]
    simp
  | succ k ih =>
    obtain ⟨g, hg, hs⟩ := hk
    have := ih hg
    have := listDescents_le_of_isStep hs
    rw [pow_succ]
    omega

/-! ### A scenario with `⌈log₂ r(σ)⌉` steps

Give every gene the number of descents of `σ` before its position, its *run index*. After `j`
steps the scenario has sorted the genes by the last `j` binary digits of their run index, and
then by value; the step from `j` to `j + 1` keeps in the first copy the genes whose digit of
weight `2 ^ j` is `0`. -/

section Construction

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

-- The number of descents of `σ` at positions before `i`.
private def descentsBefore (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin n => t < i ∧ ∃ h : t.val + 1 < n, σ ⟨t.val + 1, h⟩ < σ t).card

private theorem descentsBefore_le (i : Fin n) : descentsBefore σ i ≤ permDescents σ := by
  unfold descentsBefore permDescents
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.2)

private theorem descentsBefore_mono {i j : Fin n} (hij : i ≤ j) :
    descentsBefore σ i ≤ descentsBefore σ j := by
  unfold descentsBefore
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => ⟨h.1.trans_le hij, h.2⟩)

private theorem lt_of_descentsBefore_eq {i j : Fin n} (hij : i < j)
    (he : descentsBefore σ i = descentsBefore σ j) : σ i < σ j := by
  have hno : ∀ t : Fin n, i ≤ t → t < j → ∀ h : t.val + 1 < n, σ t < σ ⟨t.val + 1, h⟩ := by
    intro t hit htj h
    by_contra hcon
    have hdes : σ ⟨t.val + 1, h⟩ < σ t := lt_of_le_of_ne (not_lt.1 hcon) fun e => by
      have := congrArg Fin.val (σ.injective e)
      simp at this
    have hsub : (Finset.univ.filter fun t' : Fin n =>
        t' < i ∧ ∃ h : t'.val + 1 < n, σ ⟨t'.val + 1, h⟩ < σ t') ⊂
        (Finset.univ.filter fun t' : Fin n =>
          t' < j ∧ ∃ h : t'.val + 1 < n, σ ⟨t'.val + 1, h⟩ < σ t') := by
      rw [Finset.ssubset_iff_of_subset
        (Finset.monotone_filter_right _ fun _ _ h => ⟨h.1.trans hij, h.2⟩)]
      exact ⟨t, by simp [htj, h, hdes], by simp [not_lt.2 hit]⟩
    have := Finset.card_lt_card hsub
    unfold descentsBefore at he
    omega
  have key : ∀ m (hm : m < n), i.val < m → m ≤ j.val → σ i < σ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm h1 h2
      have hstep := hno ⟨m, by omega⟩ (by rw [Fin.le_def]; simp only; omega)
        (by rw [Fin.lt_def]; simp only; omega) hm
      rcases Nat.lt_or_ge i.val m with h | h
      · exact (ih (by omega) h (by omega)).trans hstep
      · have hi : i = ⟨m, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hi]
        exact hstep
  exact key j.val j.isLt hij le_rfl

-- The run index of a gene: the number of descents of `σ` before its position.
private def runIndex (x : Fin n) : ℕ := descentsBefore σ (σ.symm x)

-- The order of the genome after `j` steps: by the last `j` binary digits of the run index, then
-- by value.
private def KeyLE (j : ℕ) (x y : Fin n) : Prop :=
  runIndex σ x % 2 ^ j < runIndex σ y % 2 ^ j ∨
    (runIndex σ x % 2 ^ j = runIndex σ y % 2 ^ j ∧ x ≤ y)

private instance (j : ℕ) : DecidableRel (KeyLE σ j) := fun x y => by
  unfold KeyLE
  infer_instance

private theorem keyLE_trans (j : ℕ) {x y z : Fin n} (h₁ : KeyLE σ j x y) (h₂ : KeyLE σ j y z) :
    KeyLE σ j x z := by
  unfold KeyLE at *
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inl (h₂ ▸ h₁)
  · exact Or.inl (h₁ ▸ h₂)
  · exact Or.inr ⟨h₁.trans h₂, h₁'.trans h₂'⟩

private theorem keyLE_total (j : ℕ) (x y : Fin n) : KeyLE σ j x y ∨ KeyLE σ j y x := by
  unfold KeyLE
  rcases lt_trichotomy (runIndex σ x % 2 ^ j) (runIndex σ y % 2 ^ j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total x y with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

private theorem keyLE_antisymm (j : ℕ) {x y : Fin n} (h₁ : KeyLE σ j x y)
    (h₂ : KeyLE σ j y x) : x = y := by
  unfold KeyLE at *
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · omega
  · omega
  · omega
  · exact le_antisymm h₁' h₂'

-- The genome after `j` steps of the scenario.
private def genomeAfter (j : ℕ) : List (Fin n) :=
  (List.finRange n).mergeSort fun x y => decide (KeyLE σ j x y)

private theorem genomeAfter_perm (j : ℕ) : List.Perm (genomeAfter σ j) (List.finRange n) :=
  List.mergeSort_perm _ _

private theorem genomeAfter_pairwise (j : ℕ) : (genomeAfter σ j).Pairwise (KeyLE σ j) := by
  have := List.pairwise_mergeSort (le := fun x y => decide (KeyLE σ j x y))
    (fun a b c h₁ h₂ => by simpa using keyLE_trans σ j (by simpa using h₁) (by simpa using h₂))
    (fun a b => by simpa using keyLE_total σ j a b) (List.finRange n)
  exact this.imp fun h => by simpa using h

private theorem eq_genomeAfter {j : ℕ} {l : List (Fin n)} (hp : List.Perm l (List.finRange n))
    (hs : l.Pairwise (KeyLE σ j)) : l = genomeAfter σ j :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => keyLE_antisymm σ j h₁ h₂) hs
    (genomeAfter_pairwise σ j) (hp.trans (genomeAfter_perm σ j).symm)

private theorem genomeAfter_zero : genomeAfter σ 0 = List.finRange n := by
  refine (eq_genomeAfter σ (List.Perm.refl _) ?_).symm
  refine (List.pairwise_lt_finRange n).imp fun h => ?_
  unfold KeyLE
  simp only [pow_zero, Nat.mod_one, lt_self_iff_false, true_and, false_or]
  exact h.le

private theorem genomeAfter_eq_ofFn {k : ℕ} (hk : permDescents σ + 1 ≤ 2 ^ k) :
    genomeAfter σ k = List.ofFn σ := by
  refine (eq_genomeAfter σ ?_ ?_).symm
  · simpa [List.ofFn_id] using Equiv.Perm.ofFn_comp_perm σ id
  · rw [List.pairwise_ofFn]
    intro i j hij
    have hri : runIndex σ (σ i) = descentsBefore σ i := by simp [runIndex]
    have hrj : runIndex σ (σ j) = descentsBefore σ j := by simp [runIndex]
    have hi := descentsBefore_le σ i
    have hj := descentsBefore_le σ j
    unfold KeyLE
    rw [hri, hrj, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rcases lt_or_eq_of_le (descentsBefore_mono σ hij.le) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (lt_of_descentsBefore_eq σ hij h).le⟩

private theorem isStep_genomeAfter (j : ℕ) : IsStep (genomeAfter σ j) (genomeAfter σ (j + 1)) := by
  refine ⟨fun x => decide (runIndex σ x / 2 ^ j % 2 = 0), ?_⟩
  symm
  apply eq_genomeAfter
  · exact (List.filter_append_perm _ _).trans (genomeAfter_perm σ j)
  · have hmod : ∀ x, runIndex σ x % 2 ^ (j + 1) =
        runIndex σ x % 2 ^ j + 2 ^ j * (runIndex σ x / 2 ^ j % 2) := fun x => by
      rw [pow_succ, Nat.mod_mul]
    have hlt : ∀ x, runIndex σ x % 2 ^ j < 2 ^ j := fun x => Nat.mod_lt _ (Nat.two_pow_pos _)
    have hbit : ∀ x, runIndex σ x / 2 ^ j % 2 = 0 ∨ runIndex σ x / 2 ^ j % 2 = 1 :=
      fun x => Nat.mod_two_eq_zero_or_one _
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · refine ((genomeAfter_pairwise σ j).filter _).imp_of_mem fun {x y} hx hy hxy => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hx hy
      unfold KeyLE at hxy ⊢
      rw [hmod x, hmod y, hx.2, hy.2]
      simpa using hxy
    · refine ((genomeAfter_pairwise σ j).filter _).imp_of_mem fun {x y} hx hy hxy => ?_
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx hy
      have hx2 : runIndex σ x / 2 ^ j % 2 = 1 := (hbit x).resolve_left hx.2
      have hy2 : runIndex σ y / 2 ^ j % 2 = 1 := (hbit y).resolve_left hy.2
      unfold KeyLE at hxy ⊢
      rw [hmod x, hmod y, hx2, hy2]
      rcases hxy with h | h
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, h.2⟩
    · intro x hx y hy
      simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hx hy
      have hy2 : runIndex σ y / 2 ^ j % 2 = 1 := (hbit y).resolve_left hy.2
      unfold KeyLE
      rw [hmod x, hmod y, hx.2, hy2]
      have := hlt x
      exact Or.inl (by omega)

private theorem obtainable_genomeAfter (j : ℕ) : Obtainable n j (genomeAfter σ j) := by
  induction j with
  | zero => exact genomeAfter_zero σ
  | succ j ih => exact ⟨genomeAfter σ j, ih, isStep_genomeAfter σ j⟩

theorem obtainable_of_permDescents {k : ℕ} (hk : permDescents σ + 1 ≤ 2 ^ k) :
    Obtainable n k (List.ofFn σ) :=
  genomeAfter_eq_ofFn σ hk ▸ obtainable_genomeAfter σ k

end Construction

/-! ### The cost and the class of permutations obtainable in `p` steps -/

-- A permutation is obtainable in `k` steps exactly when it has at most `2 ^ k - 1` descents.
theorem obtainable_iff {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    Obtainable n k (List.ofFn σ) ↔ permDescents σ + 1 ≤ 2 ^ k :=
  ⟨fun h => permDescents_eq_listDescents σ ▸ listDescents_add_one_le_of_obtainable h,
    obtainable_of_permDescents σ⟩

theorem isLeast_clog_increasingRuns {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsLeast {k | Obtainable n k (List.ofFn σ)} (Nat.clog 2 (increasingRuns σ)) := by
  have key : ∀ k, Obtainable n k (List.ofFn σ) ↔ increasingRuns σ ≤ 2 ^ k := by
    intro k
    rw [obtainable_iff, increasingRuns_eq]
    split_ifs with hn
    · subst hn
      have h0 : permDescents σ = 0 := by rw [permDescents_eq_listDescents]; simp
      rw [h0]
      exact iff_of_true Nat.one_le_two_pow (Nat.zero_le _)
    · rfl
  exact ⟨(key _).2 (Nat.le_pow_clog (by decide) _),
    fun k hk => (Nat.clog_le_iff_le_pow (by decide)).2 ((key k).1 hk)⟩

theorem exists_obtainable_le_iff {n : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∃ k ≤ p, Obtainable n k (List.ofFn σ)) ↔ permDescents σ ≤ 2 ^ p - 1 := by
  have hp : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  constructor
  · rintro ⟨k, hk, h⟩
    have h1 := (obtainable_iff σ).1 h
    have h2 : 2 ^ k ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hk
    omega
  · intro h
    exact ⟨p, le_rfl, (obtainable_iff σ).2 (by omega)⟩

theorem exists_obtainable_le_iff_lt {n : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∃ k ≤ p, Obtainable n k (List.ofFn σ)) ↔ permDescents σ < 2 ^ p := by
  rw [exists_obtainable_le_iff]
  have hp : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  omega

/-! ### Minimal permutations as a basis -/

theorem exists_obtainable_of_hasPattern {n m p : ℕ} {σ : Equiv.Perm (Fin n)}
    {π : Equiv.Perm (Fin m)} (hσ : ∃ k ≤ p, Obtainable n k (List.ofFn σ))
    (hπ : HasPattern σ π) : ∃ k ≤ p, Obtainable m k (List.ofFn π) := by
  rw [exists_obtainable_le_iff_lt] at hσ ⊢
  exact (permDescents_le_of_hasPattern hπ).trans_lt hσ

theorem exists_obtainable_iff_avoids {n : ℕ} (p : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∃ k ≤ p, Obtainable n k (List.ofFn σ)) ↔
      ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), IsMinimalWithDescents (2 ^ p) β →
        ¬ HasPattern σ β := by
  rw [exists_obtainable_le_iff_lt]
  constructor
  · intro h m β hβ hσβ
    have := permDescents_le_of_hasPattern hσβ
    rw [hβ.1] at this
    omega
  · intro h
    by_contra hlt
    obtain ⟨m, β, hβ, hσβ⟩ :=
      exists_isMinimalWithDescents_hasPattern Nat.one_le_two_pow σ (not_lt.1 hlt)
    exact h m β hβ hσβ

theorem isMinimalWithDescents_iff_not_obtainable {m : ℕ} (p : ℕ) (β : Equiv.Perm (Fin m)) :
    IsMinimalWithDescents (2 ^ p) β ↔ ¬ (∃ k ≤ p, Obtainable m k (List.ofFn β)) ∧
      ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < m → HasPattern β π →
        ∃ k ≤ p, Obtainable j k (List.ofFn π) := by
  simp only [isMinimalWithDescents_iff_basis Nat.one_le_two_pow, exists_obtainable_le_iff_lt,
    not_lt]

/-! ### The page's statement -/

/-- **Minimal permutations with d descents in the whole-genome duplication–random loss model.**
A genome of `n` genes is a permutation `σ` of `Fin n`, read in one-line notation
`σ 0 σ 1 ⋯ σ (n - 1)` (`List.ofFn σ`), positions and genes being numbered from `0`. A
whole-genome duplication–random loss step (`IsStep g h`) duplicates the whole genome `g` in tandem
into `g g` and deletes one copy of every gene: for a choice `keep` of the surviving copy of each
gene, `h` lists the genes `x` of `g` with `keep x` (first copy kept), in their order in `g`,
followed by the other genes of `g` (second copy kept), in their order in `g`. The genome `σ` is
obtainable in `k` steps if `k` steps lead from the identity `0 1 ⋯ (n - 1)` to `σ`
(`Obtainable`). Let `des σ` be the number of
descents of `σ`, the positions `i` with `i + 1 < n` and `σ (i + 1) < σ i` (`permDescents`), and
write `π ≺ σ`, for a permutation `π` of `Fin m`, when `σ (e 0) ⋯ σ (e (m - 1))` is
order-isomorphic to `π` for some increasing positions `e 0 < ⋯ < e (m - 1)` (`HasPattern σ π`).
Call `σ` *minimal with `d` descents* (`IsMinimalWithDescents d σ`) if `des σ = d` and no pattern
of `σ` with fewer entries has `d` descents. Then:

1. The least number of steps in which `σ` is obtainable is `Nat.clog 2 r(σ)`, the least `k` with
   `r(σ) ≤ 2 ^ k`, where `r(σ)` is the number of maximal increasing substrings of the one-line
   notation of `σ` (`increasingRuns`); for `n ≥ 1` this is `⌈log₂ r(σ)⌉`, and the empty genome
   needs no step.
2. `σ` is obtainable in at most `p` steps if and only if `des σ ≤ 2 ^ p - 1`.
3. Let `d = 2 ^ p`. The class of permutations, of all sizes, obtainable in at most `p` steps is
   closed under taking patterns; a permutation is in it if and only if it avoids every minimal
   permutation with `d` descents; the minimal permutations with `d` descents are exactly the
   permutations outside the class all of whose patterns with fewer entries are in the class; and
   there are finitely many of them.
4. (Local characterization.) For `d ≥ 1`, `σ` is minimal with `d` descents if and only if
   `des σ = d` and every ascent `σ i < σ (i + 1)` has `1 ≤ i`, `i + 2 < n` (the source's
   `2 ≤ i ≤ n - 2` for positions numbered from `1`) and `σ (i - 1) σ i σ (i + 1) σ (i + 2)` an
   occurrence of `2143`, that is `σ i < σ (i - 1) < σ (i + 2) < σ (i + 1)`, or of `3142`, that is
   `σ i < σ (i + 2) < σ (i - 1) < σ (i + 1)`. In particular every ascent `σ i < σ (i + 1)` of
   such a permutation has `1 ≤ i`, `i + 2 < n`, `σ i < σ (i - 1)` and `σ (i + 2) < σ (i + 1)`,
   and its size satisfies `d + 1 ≤ n ≤ 2 d`.
5. (Size `2 d`.) For every `d`, a permutation `σ` of `Fin (2 d)`, read as `a₁ b₁ a₂ b₂ ⋯ a_d b_d`
   with `a_j = σ (2 j - 2)` and `b_j = σ (2 j - 1)`, is minimal with `d` descents if and only if
   `b_j < a_j` for `1 ≤ j ≤ d` and `a_j < a_{j+1}`, `b_j < b_{j+1}` for `1 ≤ j < d`. Equivalently,
   `σ p ≤ σ q` whenever `p ≤ q` in the ladder poset with `d` steps on the positions: the
   reflexive and transitive closure of the relations `b_j < a_j`, `a_j < a_{j+1}` and
   `b_j < b_{j+1}`, which relate a position `p` to `p - 1` when `p` is odd and to `p + 2`. There
   are `catalan d = (2 d).choose d / (d + 1)` such permutations.
6. (Size `d + 2`.) For every `d`, there are `2 ^ (d + 2) - (d + 1) (d + 2) - 2` minimal
   permutations with `d` descents of size `d + 2` (computed in `ℤ`), twice the number
   `2 ^ (d + 1) - (d + 1) (d + 2) / 2 - 1` (computed in `ℚ`) of non-interval subsets of
   `Fin (d + 1)`, the nonempty subsets that are not of the form `Finset.Icc a b`.

Source: M. Bouvel and E. Pergola, *Posets and permutations in the duplication-loss model:
minimal permutations with d descents*, Theoretical Computer Science 411 (2010), 2487–2501
(arXiv:0806.1494), Theorems 1–6 and Propositions 1–4, numbered as in arXiv:0806.1494v1. -/
theorem minimal_permutations_with_d_descents :
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      IsLeast {k | Obtainable n k (List.ofFn σ)} (Nat.clog 2 (increasingRuns σ))) ∧
    (∀ (p n : ℕ) (σ : Equiv.Perm (Fin n)),
      (∃ k ≤ p, Obtainable n k (List.ofFn σ)) ↔ permDescents σ ≤ 2 ^ p - 1) ∧
    (∀ p : ℕ,
      (∀ (n m : ℕ) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)),
        (∃ k ≤ p, Obtainable n k (List.ofFn σ)) → HasPattern σ π →
          ∃ k ≤ p, Obtainable m k (List.ofFn π)) ∧
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), (∃ k ≤ p, Obtainable n k (List.ofFn σ)) ↔
        ∀ (m : ℕ) (β : Equiv.Perm (Fin m)), IsMinimalWithDescents (2 ^ p) β →
          ¬ HasPattern σ β) ∧
      (∀ (m : ℕ) (β : Equiv.Perm (Fin m)), IsMinimalWithDescents (2 ^ p) β ↔
        ¬ (∃ k ≤ p, Obtainable m k (List.ofFn β)) ∧
          ∀ (j : ℕ) (π : Equiv.Perm (Fin j)), j < m → HasPattern β π →
            ∃ k ≤ p, Obtainable j k (List.ofFn π)) ∧
      {β : Σ m, Equiv.Perm (Fin m) | IsMinimalWithDescents (2 ^ p) β.2}.Finite) ∧
    (∀ d : ℕ, 1 ≤ d → ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
      (IsMinimalWithDescents d σ ↔ permDescents σ = d ∧
        ∀ (i : ℕ) (hi : i + 1 < n), σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩ →
          ∃ (h₁ : 1 ≤ i) (h₂ : i + 2 < n),
            (σ ⟨i, by omega⟩ < σ ⟨i - 1, by omega⟩ ∧ σ ⟨i - 1, by omega⟩ < σ ⟨i + 2, h₂⟩ ∧
                σ ⟨i + 2, h₂⟩ < σ ⟨i + 1, hi⟩) ∨
              (σ ⟨i, by omega⟩ < σ ⟨i + 2, h₂⟩ ∧ σ ⟨i + 2, h₂⟩ < σ ⟨i - 1, by omega⟩ ∧
                σ ⟨i - 1, by omega⟩ < σ ⟨i + 1, hi⟩)) ∧
      (IsMinimalWithDescents d σ →
        (∀ (i : ℕ) (hi : i + 1 < n), σ ⟨i, by omega⟩ < σ ⟨i + 1, hi⟩ →
          ∃ (h₁ : 1 ≤ i) (h₂ : i + 2 < n),
            σ ⟨i, by omega⟩ < σ ⟨i - 1, by omega⟩ ∧ σ ⟨i + 2, h₂⟩ < σ ⟨i + 1, hi⟩) ∧
        d + 1 ≤ n ∧ n ≤ 2 * d)) ∧
    (∀ (d : ℕ) (σ : Equiv.Perm (Fin (2 * d))),
      (IsMinimalWithDescents d σ ↔
        (∀ j (h : 2 * j + 1 < 2 * d), σ ⟨2 * j + 1, h⟩ < σ ⟨2 * j, by omega⟩) ∧
          ∀ j (h : 2 * j + 3 < 2 * d), σ ⟨2 * j, by omega⟩ < σ ⟨2 * j + 2, by omega⟩ ∧
            σ ⟨2 * j + 1, by omega⟩ < σ ⟨2 * j + 3, h⟩) ∧
      (IsMinimalWithDescents d σ ↔ ∀ p q : Fin (2 * d),
        Relation.ReflTransGen
          (fun p q : Fin (2 * d) => (p.val % 2 = 1 ∧ q.val + 1 = p.val) ∨ q.val = p.val + 2) p q →
          σ p ≤ σ q)) ∧
    (∀ d : ℕ, Nat.card {σ : Equiv.Perm (Fin (2 * d)) // IsMinimalWithDescents d σ} = catalan d ∧
      (Nat.card {σ : Equiv.Perm (Fin (2 * d)) // IsMinimalWithDescents d σ} : ℚ) =
        ((2 * d).choose d : ℚ) / (d + 1)) ∧
    (∀ d : ℕ,
      (Nat.card {σ : Equiv.Perm (Fin (d + 2)) // IsMinimalWithDescents d σ} : ℤ) =
          2 ^ (d + 2) - (d + 1) * (d + 2) - 2 ∧
        Nat.card {σ : Equiv.Perm (Fin (d + 2)) // IsMinimalWithDescents d σ} =
          2 * (Finset.univ.filter fun s : Finset (Fin (d + 1)) =>
            s.Nonempty ∧ ∀ a b, s ≠ Finset.Icc a b).card ∧
        ((Finset.univ.filter fun s : Finset (Fin (d + 1)) =>
            s.Nonempty ∧ ∀ a b, s ≠ Finset.Icc a b).card : ℚ) =
          2 ^ (d + 1) - (d + 1) * (d + 2) / 2 - 1) := by
  refine ⟨fun n σ => isLeast_clog_increasingRuns σ, fun p n σ => exists_obtainable_le_iff p σ,
    fun p => ⟨fun n m σ π hσ hπ => exists_obtainable_of_hasPattern hσ hπ,
      fun n σ => exists_obtainable_iff_avoids p σ,
      fun m β => isMinimalWithDescents_iff_not_obtainable p β,
      finite_isMinimalWithDescents Nat.one_le_two_pow⟩,
    fun d hd n σ => ⟨isMinimalWithDescents_iff_ascents hd σ,
      fun h => ⟨fun i hi hlt => h.ascent_surrounded hd i hi hlt, h.bounds hd⟩⟩,
    fun d σ => ⟨isMinimalWithDescents_iff_isLadderLabelling σ,
      (isMinimalWithDescents_iff_isLadderLabelling σ).trans
        (isLadderLabelling_iff_reflTransGen σ)⟩,
    fun d => ⟨natCard_isMinimalWithDescents_two_mul d, ?_⟩, fun d => ?_⟩
  · rw [natCard_isMinimalWithDescents_two_mul, eq_div_iff (Nat.cast_add_one_ne_zero d)]
    have h := succ_mul_catalan_eq_centralBinom d
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    rw [mul_comm]
    exact_mod_cast h
  · have h1 := natCard_isMinimalWithDescents_add_two d
    have h2 := card_nonInterval (d + 1)
    have h3 : (Finset.univ.filter fun s : Finset (Fin (d + 1)) =>
        s.Nonempty ∧ ∀ a b, s ≠ Finset.Icc a b) =
        Finset.univ.filter fun s : Finset (Fin (d + 1)) => IsNonInterval s := rfl
    rw [h3]
    rw [show d + 1 + 1 = d + 2 by omega] at h2
    have h1' : (Nat.card {σ : Equiv.Perm (Fin (d + 2)) // IsMinimalWithDescents d σ} : ℤ) +
        (d + 1) * (d + 2) + 2 = 2 ^ (d + 2) := by exact_mod_cast h1
    refine ⟨by omega, by omega, ?_⟩
    have h4 : ((Finset.univ.filter fun s : Finset (Fin (d + 1)) => IsNonInterval s).card : ℚ) *
        2 + (d + 1) * (d + 2) + 2 = 2 ^ (d + 2) := by
      exact_mod_cast h2
    rw [pow_succ] at h4 ⊢
    linear_combination h4 / 2

end Domains.Biology.ComputationalBiology.WholeGenomeDuplicationRandomLoss
