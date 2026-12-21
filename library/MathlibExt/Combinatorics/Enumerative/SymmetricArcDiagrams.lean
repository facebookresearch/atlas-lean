/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Symmetric arc diagrams with crossings and base triples

Arc diagrams on the nodes of `Fin n` (the nodes `0, …, n - 1` stand for `1, …, n`) with no
arc between adjacent nodes, after Gil and Lopez.

- Diagrams with crossings are the involutions `σ` of `Fin n` with no `σ i = i + 1`
  (`crossingDiagrams`). `crossingCount n k` counts those with `k` fixed points (isolated
  nodes), and `crossingTotal n` counts all of them. A diagram is symmetric when `σ` equals its
  reverse complement (`symmetricCrossingDiagrams`, `symmetricCrossingCount`,
  `symmetricCrossingTotal`).
- Diagrams of Bell type are the set partitions of `Fin n`, given by equivalence relations,
  with no block holding two adjacent nodes (`bellDiagrams`). A partition is symmetric when it
  equals its complement (`symmetricBellDiagrams`); `symmetricBellCount n k` counts the
  symmetric ones with `k + 1` blocks and `symmetricBellTotal n` all symmetric ones.

## Main results

Write `P = crossingCount`, `Q = symmetricCrossingCount`, `Q_m = symmetricCrossingTotal m` and
`A = symmetricBellCount`.

- `crossingCount_recurrence`: for `n ≥ 3` and every integer `k`,
  `P(n,k) = (k+1) P(n-1,k+1) + P(n-1,k-1) - P(n-2,k)`.
- `symmetricCrossingTotal_odd`: for `n ≥ 1`, `Q_{2n+1} = Q_{2n} + Q_{2n-1}`.
- `symmetricCrossingCount_even`: for `n ≥ 3` and every integer `k`,
  `Q(2n,k) = (k+2) Q(2n-2,k+2) + Q(2n-2,k) + Q(2n-2,k-2) - Q(2n-4,k)`.
- `symmetricBellCount_recurrence`: for `n ≥ 3` and every integer `k`,
  `A(n,k) = k A(n-2,k) + A(n-2,k-1) + A(n-2,k-2)`.
- `symmetricBellCount_one`, `symmetricBellCount_sub_one`, `symmetricBellCount_sub_two`:
  `A(n,1) = 1` for `n ≥ 2`, `A(n,n-1) = 1` for `n ≥ 1`, and `A(n,n-2) = ⌊(n-1)/2⌋` for
  `n ≥ 2`.
- `crossingCount_eq_zero`, `symmetricCrossingCount_eq_zero`, `symmetricBellCount_eq_zero`:
  `P(n,k) = Q(n,k) = 0` for `k < 0` or `k > n`, and `A(n,k) = 0` for `n ≥ 1` and `k < 0` or
  `k ≥ n`.
- `crossingTotal_eq_sum`, `symmetricCrossingTotal_eq_sum`, `symmetricBellTotal_eq_sum`: the
  totals are the sums of `P(n,k)` and `Q(n,k)` over `0 ≤ k ≤ n`, and, for `n ≥ 1`, of `A(n,k)`
  over `0 ≤ k ≤ n - 1`.

Each recurrence is proved by deleting the first node, the two end nodes, or the nodes at the
middle, and counting the ways to put the deleted arcs back.

## References

- J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
  107-126, arXiv:2203.10589v2.
-/

@[expose] public section

namespace MetaMathlibExt
namespace ArcDiagram

open Finset

/-- **Arc diagrams with crossings.** The involutions `σ : Fin n → Fin n` (so `σ (σ i) = i`
for every `i`) with no arc between adjacent nodes, that is, with no `i` for which `σ i` has
value `i + 1`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (the set of arc diagrams with crossings). -/
def crossingDiagrams (n : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter fun σ => (∀ i, σ (σ i) = i) ∧ ∀ i, (σ i : ℕ) ≠ i + 1

/-- **Isolated nodes of an arc diagram.** The number of fixed points `σ i = i` of a map
`σ : Fin n → Fin n`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (free nodes). -/
def isolatedNodes {n : ℕ} (σ : Fin n → Fin n) : ℕ :=
  (univ.filter fun i => σ i = i).card

/-- **Arc diagrams with crossings by isolated nodes.** `crossingCount n k` is the number of
diagrams in `crossingDiagrams n` with exactly `k` isolated nodes; the index `k` is an integer.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (the numbers `P(n,k)`). -/
def crossingCount (n : ℕ) (k : ℤ) : ℕ :=
  ((crossingDiagrams n).filter fun σ => (isolatedNodes σ : ℤ) = k).card

/-- **Number of arc diagrams with crossings.** `crossingTotal n` is the number of elements of
`crossingDiagrams n`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (the numbers `P_n`). -/
def crossingTotal (n : ℕ) : ℕ := (crossingDiagrams n).card

/-- **Symmetric arc diagrams with crossings.** The diagrams `σ ∈ crossingDiagrams n` equal to
their reverse complement `i ↦ n + 1 - σ (n + 1 - i)`; on `Fin n` this is
`Fin.rev (σ (Fin.rev i)) = σ i` for every `i`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Sections 1 and 3 (symmetric diagrams with crossings). -/
def symmetricCrossingDiagrams (n : ℕ) : Finset (Fin n → Fin n) :=
  (crossingDiagrams n).filter fun σ => ∀ i, Fin.rev (σ (Fin.rev i)) = σ i

/-- **Symmetric arc diagrams with crossings by isolated nodes.** `symmetricCrossingCount n k` is
the number of diagrams in `symmetricCrossingDiagrams n` with exactly `k` isolated nodes; the
index `k` is an integer.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (the numbers `Q(n,k)`). -/
def symmetricCrossingCount (n : ℕ) (k : ℤ) : ℕ :=
  ((symmetricCrossingDiagrams n).filter fun σ => (isolatedNodes σ : ℤ) = k).card

/-- **Number of symmetric arc diagrams with crossings.** `symmetricCrossingTotal n` is the number
of elements of `symmetricCrossingDiagrams n`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (the numbers `Q_n`). -/
def symmetricCrossingTotal (n : ℕ) : ℕ := (symmetricCrossingDiagrams n).card

/-- **Arc diagrams of Bell type.** The set partitions of `Fin n`, given by their equivalence
relations `r` (`r i j = true` when `i` and `j` lie in the same block), in which no block holds
two adjacent nodes: `r i j = false` whenever `j` has value `i + 1`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (the set of arc diagrams of Bell type). -/
def bellDiagrams (n : ℕ) : Finset (Fin n → Fin n → Bool) :=
  univ.filter fun r => (∀ i, r i i = true) ∧ (∀ i j, r i j = r j i) ∧
    (∀ i j l, r i j = true → r j l = true → r i l = true) ∧
    ∀ i j : Fin n, (j : ℕ) = i + 1 → r i j = false

/-- **Blocks of a relation.** The finset of the classes `{j | r i j = true}` of the nodes `i`
of `Fin n`. For an equivalence relation `r` these are the blocks of its partition, which the
source calls the arc-connected components of the diagram.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (arc-connected components). -/
def blocks {n : ℕ} (r : Fin n → Fin n → Bool) : Finset (Finset (Fin n)) :=
  univ.image fun i => univ.filter fun j => r i j = true

/-- **Symmetric arc diagrams of Bell type.** The partitions in `bellDiagrams n` equal to their
complement, obtained by replacing every node `j` by `n + 1 - j`; on `Fin n` this is
`r (Fin.rev i) (Fin.rev j) = r i j` for all `i` and `j`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Sections 1 and 5 (the set `𝒜_n`). -/
def symmetricBellDiagrams (n : ℕ) : Finset (Fin n → Fin n → Bool) :=
  (bellDiagrams n).filter fun r => ∀ i j, r (Fin.rev i) (Fin.rev j) = r i j

/-- **Symmetric arc diagrams of Bell type by components.** `symmetricBellCount n k` is the
number of partitions in `symmetricBellDiagrams n` with exactly `k + 1` blocks; the index `k` is
an integer.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (the numbers `A(n,k)`). -/
def symmetricBellCount (n : ℕ) (k : ℤ) : ℕ :=
  ((symmetricBellDiagrams n).filter fun r => ((blocks r).card : ℤ) = k + 1).card

/-- **Number of symmetric arc diagrams of Bell type.** `symmetricBellTotal n` is the number of
elements of `symmetricBellDiagrams n`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (the numbers `A_n`). -/
def symmetricBellTotal (n : ℕ) : ℕ := (symmetricBellDiagrams n).card

/-! ### Removing the first node -/

section Head

variable {N : ℕ}

private def dropHead (σ : Fin (N + 1) → Fin (N + 1)) (i : Fin N) : Fin N :=
  if h : σ i.succ = 0 then i else (σ i.succ).pred h

private def consFree (τ : Fin N → Fin N) : Fin (N + 1) → Fin (N + 1) :=
  Fin.cons 0 fun i => (τ i).succ

private def consArc (τ : Fin N → Fin N) (m : Fin N) : Fin (N + 1) → Fin (N + 1) :=
  Fin.cons m.succ fun i => if i = m then 0 else (τ i).succ

private theorem dropHead_of_eq {σ : Fin (N + 1) → Fin (N + 1)} {i : Fin N}
    (h : σ i.succ = 0) : dropHead σ i = i := by
  simp [dropHead, h]

private theorem succ_dropHead {σ : Fin (N + 1) → Fin (N + 1)} {i : Fin N}
    (h : σ i.succ ≠ 0) : (dropHead σ i).succ = σ i.succ := by
  simp [dropHead, h]

private theorem dropHead_inv {σ : Fin (N + 1) → Fin (N + 1)} (hσ : ∀ x, σ (σ x) = x)
    (i : Fin N) : dropHead σ (dropHead σ i) = i := by
  by_cases h : σ i.succ = 0
  · rw [dropHead_of_eq h, dropHead_of_eq h]
  · have h1 := succ_dropHead h
    have h2 : σ (dropHead σ i).succ ≠ 0 := by rw [h1, hσ]; exact Fin.succ_ne_zero i
    apply Fin.succ_injective
    rw [succ_dropHead h2, h1, hσ]

private theorem dropHead_noAdj {σ : Fin (N + 1) → Fin (N + 1)}
    (hσ : ∀ x : Fin (N + 1), (σ x : ℕ) ≠ x + 1) (i : Fin N) : (dropHead σ i : ℕ) ≠ i + 1 := by
  by_cases h : σ i.succ = 0
  · rw [dropHead_of_eq h]; omega
  · have h1 := congrArg Fin.val (succ_dropHead h)
    have h2 := hσ i.succ
    simp only [Fin.val_succ] at h1 h2
    omega

private theorem iso_eq (σ : Fin N → Fin N) :
    isolatedNodes σ = ∑ i, if σ i = i then 1 else 0 := by
  rw [isolatedNodes, card_filter]

private theorem iso_succ (σ : Fin (N + 1) → Fin (N + 1)) :
    isolatedNodes σ = (if σ 0 = 0 then 1 else 0) +
      ∑ i : Fin N, if σ i.succ = i.succ then 1 else 0 := by
  rw [iso_eq, Fin.sum_univ_succ]

@[simp] private theorem consFree_zero (τ : Fin N → Fin N) : consFree τ 0 = 0 := by
  simp [consFree]

@[simp] private theorem consFree_succ (τ : Fin N → Fin N) (i : Fin N) :
    consFree τ i.succ = (τ i).succ := by
  simp [consFree]

@[simp] private theorem consArc_zero (τ : Fin N → Fin N) (m : Fin N) :
    consArc τ m 0 = m.succ := by
  simp [consArc]

@[simp] private theorem consArc_succ (τ : Fin N → Fin N) (m i : Fin N) :
    consArc τ m i.succ = if i = m then 0 else (τ i).succ := by
  simp [consArc]

private theorem mem_crossing {n : ℕ} {σ : Fin n → Fin n} :
    σ ∈ crossingDiagrams n ↔ (∀ i, σ (σ i) = i) ∧ ∀ i, (σ i : ℕ) ≠ i + 1 := by
  simp [crossingDiagrams]

private theorem consFree_mem {τ : Fin N → Fin N} (hτ : τ ∈ crossingDiagrams N) :
    consFree τ ∈ crossingDiagrams (N + 1) := by
  rw [mem_crossing] at hτ ⊢
  obtain ⟨hinv, hadj⟩ := hτ
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) x
    · simp
    · simp [hinv]
  · refine Fin.cases ?_ (fun i => ?_) x
    · simp
    · have := hadj i; simp only [consFree_succ, Fin.val_succ]; omega

private theorem iso_consFree (τ : Fin N → Fin N) :
    isolatedNodes (consFree τ) = isolatedNodes τ + 1 := by
  rw [iso_succ, iso_eq τ, add_comm]
  simp [Fin.succ_inj]

private theorem consArc_mem {τ : Fin N → Fin N} {m : Fin N} (hτ : τ ∈ crossingDiagrams N)
    (hm : τ m = m) (h0 : (m : ℕ) ≠ 0) : consArc τ m ∈ crossingDiagrams (N + 1) := by
  rw [mem_crossing] at hτ ⊢
  obtain ⟨hinv, hadj⟩ := hτ
  refine ⟨fun x => ?_, fun x => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) x
    · simp
    · by_cases hi : i = m
      · simp [hi]
      · have : τ i ≠ m := fun h => hi (by rw [← hinv i, h, hm])
        simp [hi, this, hinv]
  · refine Fin.cases ?_ (fun i => ?_) x
    · simp only [consArc_zero, Fin.val_succ, Fin.val_zero]; omega
    · by_cases hi : i = m
      · simp [hi]
      · have := hadj i
        simp only [consArc_succ, hi, ↓reduceIte, Fin.val_succ]
        omega

private theorem iso_consArc {τ : Fin N → Fin N} {m : Fin N} (hm : τ m = m) :
    isolatedNodes (consArc τ m) + 1 = isolatedNodes τ := by
  rw [iso_succ, iso_eq τ, ← add_sum_erase _ _ (mem_univ m),
    ← add_sum_erase _ _ (mem_univ m)]
  have h1 : ∑ i ∈ univ.erase m, (if consArc τ m i.succ = i.succ then 1 else 0) =
      ∑ i ∈ univ.erase m, (if τ i = i then 1 else 0) := by
    refine sum_congr rfl fun i hi => ?_
    simp [(ne_of_mem_erase hi), Fin.succ_inj]
  rw [h1]
  simp [hm, (Fin.succ_ne_zero m).symm]
  omega

/- The diagrams on `N + 1` nodes whose first node is isolated. -/
private theorem card_headFree (N : ℕ) (k : ℤ) :
    ((crossingDiagrams (N + 1)).filter fun σ => (isolatedNodes σ : ℤ) = k ∧ σ 0 = 0).card =
      crossingCount N (k - 1) := by
  rw [crossingCount]
  refine card_bij' (fun σ _ => dropHead σ) (fun τ _ => consFree τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter] at hσ ⊢
    obtain ⟨hD, hk, h0⟩ := hσ
    obtain ⟨hinv, hadj⟩ := mem_crossing.mp hD
    have hne : ∀ i : Fin N, σ i.succ ≠ 0 := fun i h =>
      Fin.succ_ne_zero i (by rw [← hinv i.succ, h, h0])
    refine ⟨mem_crossing.mpr ⟨dropHead_inv hinv, dropHead_noAdj hadj⟩, ?_⟩
    have : isolatedNodes σ = isolatedNodes (dropHead σ) + 1 := by
      rw [iso_succ, iso_eq (dropHead σ), add_comm]
      simp only [h0, ↓reduceIte]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← succ_dropHead (hne i)]; simp only [Fin.succ_inj]
    rw [← hk, this]; push_cast; ring
  · intro τ hτ
    simp only [mem_filter] at hτ ⊢
    refine ⟨consFree_mem hτ.1, ?_, consFree_zero τ⟩
    rw [iso_consFree]; push_cast; rw [hτ.2]; ring
  · intro σ hσ
    simp only [mem_filter] at hσ
    obtain ⟨hD, -, h0⟩ := hσ
    have hinv := (mem_crossing.mp hD).1
    have hne : ∀ i : Fin N, σ i.succ ≠ 0 := fun i h =>
      Fin.succ_ne_zero i (by rw [← hinv i.succ, h, h0])
    funext x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp [h0]
    · simp [succ_dropHead (hne i)]
  · intro τ _
    funext i
    have : consFree τ i.succ ≠ 0 := by simp
    apply Fin.succ_injective
    rw [succ_dropHead this, consFree_succ]

end Head

section HeadArc

variable {n : ℕ}

private def headPartner (σ : Fin (n + 2) → Fin (n + 2)) : Fin (n + 1) :=
  if h : σ 0 = 0 then 0 else (σ 0).pred h

private theorem card_headArc (n : ℕ) (k : ℤ) :
    ((crossingDiagrams (n + 2)).filter fun σ => (isolatedNodes σ : ℤ) = k ∧ ¬σ 0 = 0).card =
      (((crossingDiagrams (n + 1)) ×ˢ (univ : Finset (Fin (n + 1)))).filter
        fun p => (isolatedNodes p.1 : ℤ) = k + 1 ∧ p.1 p.2 = p.2 ∧ (p.2 : ℕ) ≠ 0).card := by
  refine card_bij' (fun σ _ => (dropHead σ, headPartner σ)) (fun p _ => consArc p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_product, mem_univ, and_true] at hσ ⊢
    obtain ⟨hD, hk, h0⟩ := hσ
    obtain ⟨hinv, hadj⟩ := mem_crossing.mp hD
    have hm : (headPartner σ).succ = σ 0 := by simp [headPartner, h0]
    have hmm : σ (headPartner σ).succ = 0 := by rw [hm, hinv]
    have hne : ∀ i, i ≠ headPartner σ → σ i.succ ≠ 0 := fun i hi h =>
      hi (Fin.succ_injective _ (by rw [hm, ← h, hinv]))
    refine ⟨mem_crossing.mpr ⟨dropHead_inv hinv, dropHead_noAdj hadj⟩, ?_,
      dropHead_of_eq hmm, ?_⟩
    · have : isolatedNodes σ + 1 = isolatedNodes (dropHead σ) := by
        rw [iso_succ, iso_eq (dropHead σ), ← add_sum_erase _ _ (mem_univ (headPartner σ)),
          ← add_sum_erase _ _ (mem_univ (headPartner σ))]
        have h1 : ∑ i ∈ univ.erase (headPartner σ),
            (if σ i.succ = i.succ then 1 else 0) =
            ∑ i ∈ univ.erase (headPartner σ), (if dropHead σ i = i then 1 else 0) := by
          refine sum_congr rfl fun i hi => ?_
          rw [← succ_dropHead (hne i (ne_of_mem_erase hi))]; simp only [Fin.succ_inj]
        rw [h1, dropHead_of_eq hmm, hmm]
        simp [h0, (Fin.succ_ne_zero (headPartner σ)).symm]
        omega
      rw [← hk, ← this]; push_cast; ring
    · have := hadj 0
      rw [← hm] at this
      simp only [Fin.val_succ, Fin.val_zero] at this
      omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true] at hp ⊢
    obtain ⟨hD, hk, hm, h0⟩ := hp
    refine ⟨consArc_mem hD hm h0, ?_, by simp [Fin.succ_ne_zero]⟩
    have := iso_consArc hm
    rw [← this] at hk; push_cast at hk; linarith
  · intro σ hσ
    simp only [mem_filter] at hσ
    obtain ⟨hD, -, h0⟩ := hσ
    have hinv := (mem_crossing.mp hD).1
    have hm : (headPartner σ).succ = σ 0 := by simp [headPartner, h0]
    have hmm : σ (headPartner σ).succ = 0 := by rw [hm, hinv]
    funext x
    refine Fin.cases ?_ (fun i => ?_) x
    · simp [hm]
    · by_cases hi : i = headPartner σ
      · simp [hi, hmm]
      · have hne : σ i.succ ≠ 0 := fun h =>
          hi (Fin.succ_injective _ (by rw [hm, ← h, hinv]))
        simp [hi, succ_dropHead hne]
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨-, -, hm, -⟩ := hp
    refine Prod.ext ?_ ?_
    · dsimp only
      funext i
      by_cases hi : i = p.2
      · subst hi
        rw [dropHead_of_eq (by simp), hm]
      · have : consArc p.1 p.2 i.succ ≠ 0 := by simp [hi]
        apply Fin.succ_injective
        rw [succ_dropHead this]
        simp [hi]
    · simp [headPartner]

private theorem card_pairs_gen {q : ℕ} (D : Finset (Fin (q + 1) → Fin (q + 1))) (c : ℤ) :
    (((D ×ˢ (univ : Finset (Fin (q + 1)))).filter
        fun p => (isolatedNodes p.1 : ℤ) = c ∧ p.1 p.2 = p.2 ∧ (p.2 : ℕ) ≠ 0).card : ℤ) =
      c * (D.filter fun τ => (isolatedNodes τ : ℤ) = c).card -
        (D.filter fun τ => (isolatedNodes τ : ℤ) = c ∧ τ 0 = 0).card := by
  rw [card_filter, card_filter, card_filter, sum_product]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun τ _ => ?_
  have hfix : (∑ m : Fin (q + 1), if τ m = m ∧ (m : ℕ) ≠ 0 then (1 : ℤ) else 0) =
      isolatedNodes τ - if τ 0 = 0 then 1 else 0 := by
    rw [iso_eq τ, ← add_sum_erase _ _ (mem_univ 0), ← add_sum_erase _ _ (mem_univ 0)]
    have h1 : ∑ m ∈ univ.erase (0 : Fin (q + 1)),
        (if τ m = m ∧ (m : ℕ) ≠ 0 then (1 : ℤ) else 0) =
        ∑ m ∈ univ.erase (0 : Fin (q + 1)), (if τ m = m then 1 else 0) := by
      refine sum_congr rfl fun m hm => ?_
      have : (m : ℕ) ≠ 0 := fun h => ne_of_mem_erase hm (Fin.ext h)
      simp [this]
    rw [h1]; push_cast; simp
  by_cases hk : (isolatedNodes τ : ℤ) = c
  · have : (∑ m : Fin (q + 1),
        if (isolatedNodes τ : ℤ) = c ∧ τ m = m ∧ (m : ℕ) ≠ 0 then (1 : ℤ) else 0) =
        ∑ m : Fin (q + 1), if τ m = m ∧ (m : ℕ) ≠ 0 then (1 : ℤ) else 0 :=
      sum_congr rfl fun m _ => by simp [hk]
    rw [this, hfix, hk]
    by_cases h0 : τ 0 = 0 <;> simp [h0]
  · simp [hk]

private theorem card_pairs (n : ℕ) (k : ℤ) :
    ((((crossingDiagrams (n + 1)) ×ˢ (univ : Finset (Fin (n + 1)))).filter
        fun p => (isolatedNodes p.1 : ℤ) = k + 1 ∧ p.1 p.2 = p.2 ∧ (p.2 : ℕ) ≠ 0).card : ℤ) =
      (k + 1) * crossingCount (n + 1) (k + 1) - crossingCount n k := by
  rw [card_pairs_gen, card_headFree, add_sub_cancel_right]
  rfl

/-- **Isolated-node recurrence for arc diagrams with crossings, shifted form.** For every
natural number `n` and every integer `k`,
`P(n+2,k) = (k+1) P(n+1,k+1) + P(n+1,k-1) - P(n,k)`, where `P = crossingCount`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Theorem 3.2. -/
theorem crossingCount_add_two (n : ℕ) (k : ℤ) :
    (crossingCount (n + 2) k : ℤ) =
      (k + 1) * crossingCount (n + 1) (k + 1) + crossingCount (n + 1) (k - 1) -
        crossingCount n k := by
  have hsplit := card_filter_add_card_filter_not (s := (crossingDiagrams (n + 2)).filter
    fun σ => (isolatedNodes σ : ℤ) = k) (fun σ => σ 0 = 0)
  rw [filter_filter, filter_filter] at hsplit
  rw [crossingCount, ← hsplit, card_headFree, card_headArc]
  push_cast
  rw [card_pairs]
  ring

end HeadArc

/-! ### Symmetric diagrams: removing both end nodes -/

private def Good {n : ℕ} (σ : Fin n → Fin n) : Prop :=
  (∀ i, σ (σ i) = i) ∧ (∀ i, (σ i : ℕ) ≠ i + 1) ∧ ∀ i, σ (Fin.rev i) = Fin.rev (σ i)

private theorem mem_symmetric {n : ℕ} {σ : Fin n → Fin n} :
    σ ∈ symmetricCrossingDiagrams n ↔ Good σ := by
  simp only [symmetricCrossingDiagrams, mem_filter, mem_crossing, Good]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have := h3 (Fin.rev i)
    rw [Fin.rev_rev] at this
    exact this.symm
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun i => by rw [h3, Fin.rev_rev]⟩

section Ends

variable {m : ℕ}

private def inn (i : Fin m) : Fin (m + 1 + 1) := i.castSucc.succ

@[simp] private theorem val_inn (i : Fin m) : (inn i : ℕ) = i + 1 := by simp [inn]

@[simp] private theorem inn_inj {i j : Fin m} : inn i = inn j ↔ i = j := by
  simp [Fin.ext_iff]

private theorem inner_iff (x : Fin (m + 1 + 1)) :
    (0 < (x : ℕ) ∧ (x : ℕ) < m + 1) ↔ x ≠ 0 ∧ x ≠ Fin.last (m + 1) := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  have := x.isLt
  omega

private theorem inner_inn (i : Fin m) : 0 < (inn i : ℕ) ∧ (inn i : ℕ) < m + 1 := by
  have := i.isLt
  simp only [val_inn]
  omega

private theorem not_inner_zero : ¬(0 < ((0 : Fin (m + 1 + 1)) : ℕ) ∧
    ((0 : Fin (m + 1 + 1)) : ℕ) < m + 1) := by
  simp

private theorem not_inner_last : ¬(0 < (Fin.last (m + 1) : ℕ) ∧
    (Fin.last (m + 1) : ℕ) < m + 1) := by
  simp

private def out (x : Fin (m + 1 + 1)) (h : 0 < (x : ℕ) ∧ (x : ℕ) < m + 1) : Fin m :=
  ⟨x - 1, by omega⟩

@[simp] private theorem inn_out (x : Fin (m + 1 + 1)) (h : 0 < (x : ℕ) ∧ (x : ℕ) < m + 1) :
    inn (out x h) = x := Fin.ext (by simp [out]; omega)

@[simp] private theorem out_inn (i : Fin m) (h : 0 < (inn i : ℕ) ∧ (inn i : ℕ) < m + 1) :
    out (inn i) h = i := Fin.ext (by simp [out])

private theorem rev_inn (i : Fin m) : Fin.rev (inn i) = inn (Fin.rev i) := by
  have := i.isLt
  exact Fin.ext (by simp only [Fin.val_rev, val_inn]; omega)

private theorem cases_ends (x : Fin (m + 1 + 1)) :
    x = 0 ∨ x = Fin.last (m + 1) ∨ ∃ i, x = inn i := by
  by_cases h0 : (x : ℕ) = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : (x : ℕ) = m + 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · have := x.isLt
      exact Or.inr (Or.inr ⟨⟨x - 1, by omega⟩, Fin.ext (by simp only [val_inn]; omega)⟩)

private theorem sum_ends {M : Type*} [AddCommMonoid M] (g : Fin (m + 1 + 1) → M) :
    ∑ x, g x = g 0 + ∑ i : Fin m, g (inn i) + g (Fin.last (m + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  exact (add_assoc _ _ _).symm

private theorem inner_rev (x : Fin (m + 1 + 1)) :
    (0 < (Fin.rev x : ℕ) ∧ (Fin.rev x : ℕ) < m + 1) ↔ (0 < (x : ℕ) ∧ (x : ℕ) < m + 1) := by
  have := x.isLt
  simp only [Fin.val_rev]
  omega

private def restrict2 (σ : Fin (m + 1 + 1) → Fin (m + 1 + 1)) (i : Fin m) : Fin m :=
  if h : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1 then out _ h else i

private theorem inn_restrict2 {σ : Fin (m + 1 + 1) → Fin (m + 1 + 1)} {i : Fin m}
    (h : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1) :
    inn (restrict2 σ i) = σ (inn i) := by
  unfold restrict2
  split_ifs; simp_all

private theorem restrict2_of_not {σ : Fin (m + 1 + 1) → Fin (m + 1 + 1)} {i : Fin m}
    (h : ¬(0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1)) : restrict2 σ i = i := by
  unfold restrict2
  split_ifs; simp_all

private theorem good_restrict2 {σ : Fin (m + 1 + 1) → Fin (m + 1 + 1)} (hσ : Good σ) :
    Good (restrict2 σ) := by
  obtain ⟨hinv, hadj, hsym⟩ := hσ
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · by_cases h : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1
    · have h1 := inn_restrict2 h
      have h2 : 0 < (σ (inn (restrict2 σ i)) : ℕ) ∧
          (σ (inn (restrict2 σ i)) : ℕ) < m + 1 := by
        rw [h1, hinv]; exact inner_inn i
      rw [← inn_inj, inn_restrict2 h2, h1, hinv]
    · rw [restrict2_of_not h, restrict2_of_not h]
  · by_cases h : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1
    · have h1 := congrArg Fin.val (inn_restrict2 h)
      have h2 := hadj (inn i)
      simp only [val_inn] at h1 h2
      omega
    · rw [restrict2_of_not h]; omega
  · by_cases h : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1
    · have hr : 0 < (σ (inn (Fin.rev i)) : ℕ) ∧ (σ (inn (Fin.rev i)) : ℕ) < m + 1 := by
        rw [← rev_inn, hsym, inner_rev]; exact h
      rw [← inn_inj, inn_restrict2 hr, ← rev_inn, hsym, ← inn_restrict2 h, rev_inn]
    · have hr : ¬(0 < (σ (inn (Fin.rev i)) : ℕ) ∧ (σ (inn (Fin.rev i)) : ℕ) < m + 1) := by
        rw [← rev_inn, hsym, inner_rev]; exact h
      rw [restrict2_of_not hr, restrict2_of_not h]

private theorem iso_ends (σ : Fin (m + 1 + 1) → Fin (m + 1 + 1)) :
    isolatedNodes σ = (if σ 0 = 0 then 1 else 0) +
      ∑ i : Fin m, (if σ (inn i) = inn i then 1 else 0) +
        (if σ (Fin.last (m + 1)) = Fin.last (m + 1) then 1 else 0) := by
  rw [iso_eq, sum_ends]

/- If `σ` maps every inner node to an inner node, its fixed inner nodes are those of the
restriction. -/
private theorem sum_inner_eq {σ : Fin (m + 1 + 1) → Fin (m + 1 + 1)}
    (hin : ∀ i, 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1) :
    (∑ i : Fin m, if σ (inn i) = inn i then 1 else 0) = isolatedNodes (restrict2 σ) := by
  rw [iso_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [← inn_restrict2 (hin i)]
  simp only [inn_inj]

private def extFree2 (τ : Fin m → Fin m) (x : Fin (m + 1 + 1)) : Fin (m + 1 + 1) :=
  if h : 0 < (x : ℕ) ∧ (x : ℕ) < m + 1 then inn (τ (out x h)) else x

private def extPair2 (τ : Fin m → Fin m) (x : Fin (m + 1 + 1)) : Fin (m + 1 + 1) :=
  if h : 0 < (x : ℕ) ∧ (x : ℕ) < m + 1 then inn (τ (out x h)) else Fin.rev x

@[simp] private theorem extFree2_inn (τ : Fin m → Fin m) (i : Fin m) :
    extFree2 τ (inn i) = inn (τ i) := by
  rw [extFree2, dite_eq_left_of_eq_true (eq_true (inner_inn i)), out_inn]

@[simp] private theorem extFree2_zero (τ : Fin m → Fin m) : extFree2 τ 0 = 0 := by
  rw [extFree2, dite_eq_right_of_eq_false (eq_false not_inner_zero)]

@[simp] private theorem extFree2_last (τ : Fin m → Fin m) :
    extFree2 τ (Fin.last (m + 1)) = Fin.last (m + 1) := by
  rw [extFree2, dite_eq_right_of_eq_false (eq_false not_inner_last)]

@[simp] private theorem extPair2_inn (τ : Fin m → Fin m) (i : Fin m) :
    extPair2 τ (inn i) = inn (τ i) := by
  rw [extPair2, dite_eq_left_of_eq_true (eq_true (inner_inn i)), out_inn]

@[simp] private theorem extPair2_zero (τ : Fin m → Fin m) :
    extPair2 τ 0 = Fin.last (m + 1) := by
  rw [extPair2, dite_eq_right_of_eq_false (eq_false not_inner_zero), Fin.rev_zero]

@[simp] private theorem extPair2_last (τ : Fin m → Fin m) :
    extPair2 τ (Fin.last (m + 1)) = 0 := by
  rw [extPair2, dite_eq_right_of_eq_false (eq_false not_inner_last), Fin.rev_last]

private theorem good_extFree2 {τ : Fin m → Fin m} (hτ : Good τ) : Good (extFree2 τ) := by
  obtain ⟨hinv, hadj, hsym⟩ := hτ
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;> simp [hinv]
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp
    · simp
    · have := hadj i; simp only [extFree2_inn, val_inn]; omega
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp
    · simp
    · simp [rev_inn, hsym]

private theorem good_extPair2 (hm : 0 < m) {τ : Fin m → Fin m} (hτ : Good τ) :
    Good (extPair2 τ) := by
  obtain ⟨hinv, hadj, hsym⟩ := hτ
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;> simp [hinv]
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp only [extPair2_zero, Fin.val_last, Fin.val_zero]; omega
    · simp
    · have := hadj i; simp only [extPair2_inn, val_inn]; omega
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp
    · simp
    · simp [rev_inn, hsym]

private theorem iso_extFree2 (τ : Fin m → Fin m) :
    isolatedNodes (extFree2 τ) = isolatedNodes τ + 2 := by
  rw [iso_ends, iso_eq τ]
  simp only [extFree2_zero, extFree2_last, extFree2_inn, inn_inj]
  simp
  omega

private theorem iso_extPair2 (τ : Fin m → Fin m) :
    isolatedNodes (extPair2 τ) = isolatedNodes τ := by
  rw [iso_ends, iso_eq τ]
  simp only [extPair2_zero, extPair2_last, extPair2_inn, inn_inj]
  have h1 : (Fin.last (m + 1) : Fin (m + 1 + 1)) ≠ 0 := by simp [Fin.ext_iff]
  simp [h1, h1.symm]

/- The symmetric diagrams whose first node is isolated. -/
private theorem card_endsFree (m : ℕ) (k : ℤ) :
    ((symmetricCrossingDiagrams (m + 1 + 1)).filter
      fun σ => (isolatedNodes σ : ℤ) = k ∧ σ 0 = 0).card =
      symmetricCrossingCount m (k - 2) := by
  rw [symmetricCrossingCount]
  refine card_bij' (fun σ _ => restrict2 σ) (fun τ _ => extFree2 τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ ⊢
    obtain ⟨hG, hk, h0⟩ := hσ
    have hl : σ (Fin.last (m + 1)) = Fin.last (m + 1) := by
      rw [← Fin.rev_zero, hG.2.2, h0]
    have hin : ∀ i, 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1 := fun i => by
      rw [inner_iff]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hG.1 (inn i); rw [h, h0] at this
        exact (inner_iff _).mp (inner_inn i) |>.1 this.symm
      · have := hG.1 (inn i); rw [h, hl] at this
        exact (inner_iff _).mp (inner_inn i) |>.2 this.symm
    refine ⟨good_restrict2 hG, ?_⟩
    have : isolatedNodes σ = isolatedNodes (restrict2 σ) + 2 := by
      rw [iso_ends, sum_inner_eq hin, h0, hl]; simp; omega
    rw [← hk, this]; push_cast; ring
  · intro τ hτ
    simp only [mem_filter, mem_symmetric] at hτ ⊢
    refine ⟨good_extFree2 hτ.1, ?_, extFree2_zero τ⟩
    rw [iso_extFree2]; push_cast; rw [hτ.2]; ring
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ
    obtain ⟨hG, -, h0⟩ := hσ
    have hl : σ (Fin.last (m + 1)) = Fin.last (m + 1) := by
      rw [← Fin.rev_zero, hG.2.2, h0]
    funext x
    rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp [h0]
    · simp [hl]
    · have hin : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1 := by
        rw [inner_iff]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := hG.1 (inn i); rw [h, h0] at this
          exact (inner_iff _).mp (inner_inn i) |>.1 this.symm
        · have := hG.1 (inn i); rw [h, hl] at this
          exact (inner_iff _).mp (inner_inn i) |>.2 this.symm
      simp only [extFree2_inn]
      exact inn_restrict2 hin
  · intro τ _
    funext i
    rw [← inn_inj, inn_restrict2 (by rw [extFree2_inn]; exact inner_inn _), extFree2_inn]

/- The symmetric diagrams whose end nodes are joined by an arc. -/
private theorem card_endsPair (m : ℕ) (hm : 0 < m) (k : ℤ) :
    ((symmetricCrossingDiagrams (m + 1 + 1)).filter
      fun σ => ((isolatedNodes σ : ℤ) = k ∧ ¬σ 0 = 0) ∧ σ 0 = Fin.last (m + 1)).card =
      symmetricCrossingCount m k := by
  rw [symmetricCrossingCount]
  have hne : (Fin.last (m + 1) : Fin (m + 1 + 1)) ≠ 0 := by simp [Fin.ext_iff]
  refine card_bij' (fun σ _ => restrict2 σ) (fun τ _ => extPair2 τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ ⊢
    obtain ⟨hG, ⟨hk, -⟩, h0⟩ := hσ
    have hl : σ (Fin.last (m + 1)) = 0 := by rw [← h0, hG.1]
    have hin : ∀ i, 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1 := fun i => by
      rw [inner_iff]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hG.1 (inn i); rw [h, h0] at this
        exact (inner_iff _).mp (inner_inn i) |>.2 this.symm
      · have := hG.1 (inn i); rw [h, hl] at this
        exact (inner_iff _).mp (inner_inn i) |>.1 this.symm
    refine ⟨good_restrict2 hG, ?_⟩
    have : isolatedNodes σ = isolatedNodes (restrict2 σ) := by
      rw [iso_ends, sum_inner_eq hin, h0, hl]; simp [hne, hne.symm]
    rw [← hk, this]
  · intro τ hτ
    simp only [mem_filter, mem_symmetric] at hτ ⊢
    refine ⟨good_extPair2 hm hτ.1, ⟨?_, by simp [hne]⟩, extPair2_zero τ⟩
    rw [iso_extPair2]; exact hτ.2
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ
    obtain ⟨hG, -, h0⟩ := hσ
    have hl : σ (Fin.last (m + 1)) = 0 := by rw [← h0, hG.1]
    funext x
    rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp [h0]
    · simp [hl]
    · have hin : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < m + 1 := by
        rw [inner_iff]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := hG.1 (inn i); rw [h, h0] at this
          exact (inner_iff _).mp (inner_inn i) |>.2 this.symm
        · have := hG.1 (inn i); rw [h, hl] at this
          exact (inner_iff _).mp (inner_inn i) |>.1 this.symm
      simp only [extPair2_inn]
      exact inn_restrict2 hin
  · intro τ _
    funext i
    rw [← inn_inj, inn_restrict2 (by rw [extPair2_inn]; exact inner_inn _), extPair2_inn]

end Ends

section EndsArc

variable {q : ℕ}

private theorem ne_rev (hq : q % 2 = 1) (j : Fin (q + 1)) : j ≠ Fin.rev j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_rev] at this
  omega

private theorem sum_two {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) {a b : Fin n}
    (hab : a ≠ b) : ∑ i, f i = f a + f b + ∑ i ∈ (univ.erase a).erase b, f i := by
  rw [← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), add_assoc]

private def partner (σ : Fin (q + 1 + 1 + 1) → Fin (q + 1 + 1 + 1)) : Fin (q + 1) :=
  if h : 0 < (σ 0 : ℕ) ∧ (σ 0 : ℕ) < q + 1 + 1 then out _ h else 0

private theorem inn_partner {σ : Fin (q + 1 + 1 + 1) → Fin (q + 1 + 1 + 1)}
    (h : 0 < (σ 0 : ℕ) ∧ (σ 0 : ℕ) < q + 1 + 1) : inn (partner σ) = σ 0 := by
  unfold partner
  split_ifs <;> simp_all

private def extArc2 (τ : Fin (q + 1) → Fin (q + 1)) (j : Fin (q + 1))
    (x : Fin (q + 1 + 1 + 1)) : Fin (q + 1 + 1 + 1) :=
  if h : 0 < (x : ℕ) ∧ (x : ℕ) < q + 1 + 1 then
    (if out x h = j then 0 else if out x h = Fin.rev j then Fin.last (q + 1 + 1)
      else inn (τ (out x h)))
  else if x = 0 then inn j else inn (Fin.rev j)

private theorem last_ne_zero' : (Fin.last (q + 1 + 1) : Fin (q + 1 + 1 + 1)) ≠ 0 := by
  simp [Fin.ext_iff]

@[simp] private theorem extArc2_zero (τ : Fin (q + 1) → Fin (q + 1)) (j : Fin (q + 1)) :
    extArc2 τ j 0 = inn j := by
  rw [extArc2, dite_eq_right_of_eq_false (eq_false not_inner_zero)]
  simp

@[simp] private theorem extArc2_last (τ : Fin (q + 1) → Fin (q + 1)) (j : Fin (q + 1)) :
    extArc2 τ j (Fin.last (q + 1 + 1)) = inn (Fin.rev j) := by
  rw [extArc2, dite_eq_right_of_eq_false (eq_false not_inner_last)]
  simp

private theorem extArc2_inn (τ : Fin (q + 1) → Fin (q + 1)) (j i : Fin (q + 1)) :
    extArc2 τ j (inn i) = if i = j then 0 else if i = Fin.rev j then Fin.last (q + 1 + 1)
      else inn (τ i) := by
  rw [extArc2, dite_eq_left_of_eq_true (eq_true (inner_inn i)), out_inn]

private theorem inn_ne_zero (i : Fin (q + 1)) : inn i ≠ (0 : Fin (q + 1 + 1 + 1)) := by
  intro h
  have := congrArg Fin.val h
  simp only [val_inn, Fin.val_zero] at this
  omega

private theorem inn_ne_last (i : Fin (q + 1)) : inn i ≠ Fin.last (q + 1 + 1) := by
  have := i.isLt
  simp only [ne_eq, Fin.ext_iff, val_inn, Fin.val_last]
  omega

private theorem good_extArc2 (hq : q % 2 = 1) {τ : Fin (q + 1) → Fin (q + 1)} {j : Fin (q + 1)}
    (hτ : Good τ) (hj : τ j = j) (hj0 : (j : ℕ) ≠ 0) : Good (extArc2 τ j) := by
  obtain ⟨hinv, hadj, hsym⟩ := hτ
  have hjr : τ (Fin.rev j) = Fin.rev j := by rw [hsym, hj]
  have hne := ne_rev hq j
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp [extArc2_inn]
    · simp [extArc2_inn, hne.symm]
    · by_cases h1 : i = j
      · subst h1; simp [extArc2_inn]
      · by_cases h2 : i = Fin.rev j
        · subst h2; simp [extArc2_inn, hne.symm]
        · have h3 : τ i ≠ j := fun h => h1 (by rw [← hinv i, h, hj])
          have h4 : τ i ≠ Fin.rev j := fun h => h2 (by rw [← hinv i, h, hjr])
          simp [extArc2_inn, h1, h2, h3, h4, hinv]
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp only [extArc2_zero, val_inn, Fin.val_zero]; omega
    · have := j.isLt
      simp only [extArc2_last, val_inn, Fin.val_rev, Fin.val_last]; omega
    · rw [extArc2_inn]
      by_cases h1 : i = j
      · simp [h1]
      · by_cases h2 : i = Fin.rev j
        · have := j.isLt
          subst h2
          simp only [h1, ↓reduceIte, Fin.val_last, val_inn, Fin.val_rev]
          omega
        · have := hadj i
          simp only [h1, h2, ↓reduceIte, val_inn]
          omega
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp [rev_inn]
    · simp [rev_inn]
    · rw [rev_inn, extArc2_inn, extArc2_inn]
      by_cases h1 : i = j
      · rw [h1]
        simp only [hne.symm, ↓reduceIte, Fin.rev_zero]
      · by_cases h2 : i = Fin.rev j
        · rw [h2, Fin.rev_rev]
          simp only [hne.symm, ↓reduceIte, Fin.rev_last]
        · have h3 : Fin.rev i ≠ j := fun h => h2 (by rw [← h, Fin.rev_rev])
          have h4 : Fin.rev i ≠ Fin.rev j := fun h => h1 (Fin.rev_injective h)
          simp [h1, h2, h3, h4, hsym, rev_inn]

private theorem iso_extArc2 (hq : q % 2 = 1) {τ : Fin (q + 1) → Fin (q + 1)} {j : Fin (q + 1)}
    (hj : τ j = j) (hjr : τ (Fin.rev j) = Fin.rev j) :
    isolatedNodes (extArc2 τ j) + 2 = isolatedNodes τ := by
  have hne := ne_rev hq j
  rw [iso_ends, iso_eq τ, sum_two _ hne, sum_two _ hne]
  have h1 : ∑ i ∈ (univ.erase j).erase (Fin.rev j),
      (if extArc2 τ j (inn i) = inn i then 1 else 0) =
      ∑ i ∈ (univ.erase j).erase (Fin.rev j), (if τ i = i then 1 else 0) := by
    refine sum_congr rfl fun i hi => ?_
    have h2 := ne_of_mem_erase hi
    have h3 := ne_of_mem_erase (mem_of_mem_erase hi)
    simp [extArc2_inn, h2, h3]
  rw [h1]
  simp [extArc2_inn, hne.symm, hj, hjr, (inn_ne_zero j).symm, (inn_ne_last _).symm,
    inn_ne_zero, inn_ne_last]
  omega

/- The symmetric diagrams whose first node is joined to an inner node. -/
private theorem card_endsArc (q : ℕ) (hq : q % 2 = 1) (k : ℤ) :
    ((symmetricCrossingDiagrams (q + 1 + 1 + 1)).filter
      fun σ => ((isolatedNodes σ : ℤ) = k ∧ ¬σ 0 = 0) ∧ ¬σ 0 = Fin.last (q + 1 + 1)).card =
      (((symmetricCrossingDiagrams (q + 1)) ×ˢ (univ : Finset (Fin (q + 1)))).filter
        fun p => (isolatedNodes p.1 : ℤ) = k + 2 ∧ p.1 p.2 = p.2 ∧ (p.2 : ℕ) ≠ 0).card := by
  refine card_bij' (fun σ _ => (restrict2 σ, partner σ)) (fun p _ => extArc2 p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_symmetric] at hσ ⊢
    obtain ⟨hG, ⟨hk, h0⟩, hl⟩ := hσ
    have h0in : 0 < (σ 0 : ℕ) ∧ (σ 0 : ℕ) < q + 1 + 1 := (inner_iff _).mpr ⟨h0, hl⟩
    set j := partner σ with hjdef
    have hj : inn j = σ 0 := inn_partner h0in
    have hσj : σ (inn j) = 0 := by rw [hj, hG.1]
    have hσl : σ (Fin.last (q + 1 + 1)) = inn (Fin.rev j) := by
      rw [← Fin.rev_zero, hG.2.2, ← hj, rev_inn]
    have hσr : σ (inn (Fin.rev j)) = Fin.last (q + 1 + 1) := by rw [← hσl, hG.1]
    have hne := ne_rev hq j
    have hτj : restrict2 σ j = j := restrict2_of_not (by rw [hσj]; exact not_inner_zero)
    have hτr : restrict2 σ (Fin.rev j) = Fin.rev j :=
      restrict2_of_not (by rw [hσr]; exact not_inner_last)
    refine ⟨good_restrict2 hG, ?_, hτj, ?_⟩
    · have hiso : isolatedNodes σ + 2 = isolatedNodes (restrict2 σ) := by
        rw [iso_ends, iso_eq (restrict2 σ), sum_two _ hne, sum_two _ hne]
        have h1 : ∑ i ∈ (univ.erase j).erase (Fin.rev j),
            (if σ (inn i) = inn i then 1 else 0) =
            ∑ i ∈ (univ.erase j).erase (Fin.rev j), (if restrict2 σ i = i then 1 else 0) := by
          refine sum_congr rfl fun i hi => ?_
          have h2 := ne_of_mem_erase hi
          have h3 := ne_of_mem_erase (mem_of_mem_erase hi)
          have hin : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < q + 1 + 1 := by
            rw [inner_iff]
            refine ⟨fun h => h3 ?_, fun h => h2 ?_⟩
            · rw [← inn_inj, hj, ← h, hG.1]
            · rw [← inn_inj, ← hG.1 (inn i), h, hσl]
          rw [← inn_restrict2 hin]
          simp only [inn_inj]
        rw [h1, hσj, hσr, hσl, hτj, hτr]
        simp [(inn_ne_zero j).symm, inn_ne_last, (inn_ne_last _).symm, h0]
        omega
      rw [← hk]; omega
    · have := hG.2.1 0
      rw [← hj] at this
      simp only [val_inn, Fin.val_zero] at this
      omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_symmetric] at hp ⊢
    obtain ⟨hG, hk, hj, hj0⟩ := hp
    have hjr : p.1 (Fin.rev p.2) = Fin.rev p.2 := by rw [hG.2.2, hj]
    refine ⟨good_extArc2 hq hG hj hj0, ⟨?_, by simp [inn_ne_zero]⟩, by simp [inn_ne_last]⟩
    have := iso_extArc2 hq hj hjr
    rw [← this] at hk; push_cast at hk; linarith
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ
    obtain ⟨hG, ⟨-, h0⟩, hl⟩ := hσ
    have h0in : 0 < (σ 0 : ℕ) ∧ (σ 0 : ℕ) < q + 1 + 1 := (inner_iff _).mpr ⟨h0, hl⟩
    have hj : inn (partner σ) = σ 0 := inn_partner h0in
    have hσj : σ (inn (partner σ)) = 0 := by rw [hj, hG.1]
    have hσl : σ (Fin.last (q + 1 + 1)) = inn (Fin.rev (partner σ)) := by
      rw [← Fin.rev_zero, hG.2.2, ← hj, rev_inn]
    have hσr : σ (inn (Fin.rev (partner σ))) = Fin.last (q + 1 + 1) := by rw [← hσl, hG.1]
    funext x
    rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩
    · simp [hj]
    · simp [hσl]
    · rw [extArc2_inn]
      by_cases h1 : i = partner σ
      · subst h1; simp [hσj]
      · by_cases h2 : i = Fin.rev (partner σ)
        · subst h2; simp [h1, hσr]
        · have hin : 0 < (σ (inn i) : ℕ) ∧ (σ (inn i) : ℕ) < q + 1 + 1 := by
            rw [inner_iff]
            refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
            · rw [← inn_inj, hj, ← h, hG.1]
            · rw [← inn_inj, ← hG.1 (inn i), h, hσl]
          simp only [h1, h2, ↓reduceIte]
          exact inn_restrict2 hin
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_symmetric] at hp
    obtain ⟨hG, -, hj, -⟩ := hp
    have hjr : p.1 (Fin.rev p.2) = Fin.rev p.2 := by rw [hG.2.2, hj]
    have hne := ne_rev hq p.2
    refine Prod.ext ?_ ?_
    · dsimp only
      funext i
      by_cases h1 : i = p.2
      · have hz : extArc2 p.1 p.2 (inn i) = 0 := by rw [extArc2_inn]; simp [h1]
        rw [restrict2_of_not (σ := extArc2 p.1 p.2) (i := i)
          (by rw [hz]; exact not_inner_zero), h1, hj]
      · by_cases h2 : i = Fin.rev p.2
        · have hz : extArc2 p.1 p.2 (inn i) = Fin.last (q + 1 + 1) := by
            rw [extArc2_inn]; simp [h2, hne.symm]
          rw [restrict2_of_not (σ := extArc2 p.1 p.2) (i := i)
            (by rw [hz]; exact not_inner_last), h2, hjr]
        · have hin : 0 < (extArc2 p.1 p.2 (inn i) : ℕ) ∧
              (extArc2 p.1 p.2 (inn i) : ℕ) < q + 1 + 1 := by
            rw [extArc2_inn]; simp only [h1, h2, ↓reduceIte]; exact inner_inn _
          rw [← inn_inj, inn_restrict2 hin, extArc2_inn]
          simp [h1, h2]
    · apply inn_inj.mp
      rw [inn_partner (σ := extArc2 p.1 p.2) (by rw [extArc2_zero]; exact inner_inn _),
        extArc2_zero]

end EndsArc

private theorem symmetricCrossingCount_rec (t : ℕ) (ht : t % 2 = 0) (k : ℤ) :
    (symmetricCrossingCount (t + 1 + 1 + 1 + 1) k : ℤ) =
      symmetricCrossingCount (t + 1 + 1) (k - 2) + symmetricCrossingCount (t + 1 + 1) k +
        ((k + 2) * symmetricCrossingCount (t + 1 + 1) (k + 2) -
          symmetricCrossingCount t k) := by
  have h1 := card_filter_add_card_filter_not
    (s := (symmetricCrossingDiagrams (t + 1 + 1 + 1 + 1)).filter
      fun σ => (isolatedNodes σ : ℤ) = k) (fun σ => σ 0 = 0)
  have h2 := card_filter_add_card_filter_not
    (s := ((symmetricCrossingDiagrams (t + 1 + 1 + 1 + 1)).filter
      fun σ => (isolatedNodes σ : ℤ) = k).filter fun σ => ¬σ 0 = 0)
    (fun σ => σ 0 = Fin.last (t + 1 + 1 + 1))
  simp only [filter_filter] at h1 h2
  have hA := card_endsFree (t + 1 + 1) k
  have hC := card_endsPair (t + 1 + 1) (by omega) k
  have hD := card_endsArc (t + 1) (by omega) k
  have hP := card_pairs_gen (symmetricCrossingDiagrams (t + 1 + 1)) (k + 2)
  have hF := card_endsFree t (k + 2)
  rw [add_sub_cancel_right] at hF
  rw [symmetricCrossingCount, ← h1, ← h2, hA, hC, hD]
  push_cast
  rw [hP, hF]
  unfold symmetricCrossingCount
  ring

/-- **Isolated-node recurrence for arc diagrams with crossings.** For every natural number
`n ≥ 3` and every integer `k`, `P(n,k) = (k+1) P(n-1,k+1) + P(n-1,k-1) - P(n-2,k)`, where
`P = crossingCount`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Theorem 3.2. -/
theorem crossingCount_recurrence (n : ℕ) (hn : 3 ≤ n) (k : ℤ) :
    (crossingCount n k : ℤ) =
      (k + 1) * crossingCount (n - 1) (k + 1) + crossingCount (n - 1) (k - 1) -
        crossingCount (n - 2) k := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  rw [show p + 2 - 1 = p + 1 by omega, show p + 2 - 2 = p by omega]
  exact crossingCount_add_two p k

/-- **Isolated-node recurrence for symmetric arc diagrams of even length.** For every natural
number `n ≥ 3` and every integer `k`,
`Q(2n,k) = (k+2) Q(2n-2,k+2) + Q(2n-2,k) + Q(2n-2,k-2) - Q(2n-4,k)`, where
`Q = symmetricCrossingCount`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Theorem 3.4. -/
theorem symmetricCrossingCount_even (n : ℕ) (hn : 3 ≤ n) (k : ℤ) :
    (symmetricCrossingCount (2 * n) k : ℤ) =
      (k + 2) * symmetricCrossingCount (2 * n - 2) (k + 2) +
        symmetricCrossingCount (2 * n - 2) k + symmetricCrossingCount (2 * n - 2) (k - 2) -
          symmetricCrossingCount (2 * n - 4) k := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 3 := ⟨n - 3, by omega⟩
  rw [show 2 * (p + 3) = 2 * p + 2 + 1 + 1 + 1 + 1 by ring,
    show 2 * p + 2 + 1 + 1 + 1 + 1 - 2 = 2 * p + 2 + 1 + 1 by omega,
    show 2 * p + 2 + 1 + 1 + 1 + 1 - 4 = 2 * p + 2 by omega,
    symmetricCrossingCount_rec (2 * p + 2) (by omega)]
  ring

/-! ### Symmetric diagrams of odd length: the middle node -/

section Middle

variable {p : ℕ}

private def emb1 (j : Fin (2 * p + 2)) : Fin (2 * p + 3) :=
  ⟨if (j : ℕ) < p + 1 then j else j + 1, by have := j.isLt; split_ifs <;> omega⟩

private def proj1 (x : Fin (2 * p + 3)) : Fin (2 * p + 2) :=
  ⟨if (x : ℕ) < p + 1 then x else x - 1, by have := x.isLt; split_ifs <;> omega⟩

private theorem val_emb1 (j : Fin (2 * p + 2)) :
    (emb1 j : ℕ) = if (j : ℕ) < p + 1 then (j : ℕ) else j + 1 := rfl

private theorem val_proj1 (x : Fin (2 * p + 3)) :
    (proj1 x : ℕ) = if (x : ℕ) < p + 1 then (x : ℕ) else x - 1 := rfl

private theorem proj1_emb1 (j : Fin (2 * p + 2)) : proj1 (emb1 j) = j := by
  apply Fin.ext; rw [val_proj1, val_emb1]; split_ifs <;> omega

private theorem emb1_proj1 {x : Fin (2 * p + 3)} (hx : (x : ℕ) ≠ p + 1) :
    emb1 (proj1 x) = x := by
  apply Fin.ext; rw [val_emb1, val_proj1]; split_ifs <;> omega

private theorem emb1_ne (j : Fin (2 * p + 2)) : (emb1 j : ℕ) ≠ p + 1 := by
  rw [val_emb1]; split_ifs <;> omega

private theorem emb1_inj {a b : Fin (2 * p + 2)} (h : emb1 a = emb1 b) : a = b := by
  rw [← proj1_emb1 a, h, proj1_emb1]

private theorem rev_emb1 (j : Fin (2 * p + 2)) : Fin.rev (emb1 j) = emb1 (Fin.rev j) := by
  have := j.isLt
  apply Fin.ext; rw [Fin.val_rev, val_emb1, val_emb1, Fin.val_rev]; split_ifs <;> omega

private theorem emb1_adj {a b : Fin (2 * p + 2)} (h : (emb1 b : ℕ) = emb1 a + 1) :
    (b : ℕ) = a + 1 := by
  rw [val_emb1, val_emb1] at h; split_ifs at h <;> omega

private theorem emb1_adj' {a b : Fin (2 * p + 2)} (h : (b : ℕ) = a + 1) (ha : (a : ℕ) ≠ p) :
    (emb1 b : ℕ) = emb1 a + 1 := by
  rw [val_emb1, val_emb1]; split_ifs <;> omega

private def midX : Fin (2 * p + 3) := ⟨p + 1, by omega⟩

private theorem rev_midX : Fin.rev (midX (p := p)) = midX :=
  Fin.ext (by simp only [midX, Fin.val_rev]; omega)

private theorem good_midX {σ : Fin (2 * p + 3) → Fin (2 * p + 3)} (hσ : Good σ) :
    σ midX = midX := by
  have h := hσ.2.2 midX
  rw [rev_midX] at h
  have h1 := congrArg Fin.val h
  rw [Fin.val_rev] at h1
  have := (σ midX).isLt
  apply Fin.ext
  change (σ midX : ℕ) = p + 1
  omega

private theorem cases_mid (x : Fin (2 * p + 3)) : x = midX ∨ ∃ j, x = emb1 j := by
  by_cases h : (x : ℕ) = p + 1
  · exact Or.inl (Fin.ext h)
  · exact Or.inr ⟨proj1 x, (emb1_proj1 h).symm⟩

private def restrictMid (σ : Fin (2 * p + 3) → Fin (2 * p + 3)) (j : Fin (2 * p + 2)) :
    Fin (2 * p + 2) :=
  proj1 (σ (emb1 j))

private def extMid (τ : Fin (2 * p + 2) → Fin (2 * p + 2)) (x : Fin (2 * p + 3)) :
    Fin (2 * p + 3) :=
  if (x : ℕ) = p + 1 then x else emb1 (τ (proj1 x))

private theorem extMid_emb1 (τ : Fin (2 * p + 2) → Fin (2 * p + 2)) (j : Fin (2 * p + 2)) :
    extMid τ (emb1 j) = emb1 (τ j) := by
  simp only [extMid, emb1_ne j, ↓reduceIte, proj1_emb1]

private theorem extMid_mid (τ : Fin (2 * p + 2) → Fin (2 * p + 2)) : extMid τ midX = midX := by
  unfold extMid
  split_ifs with h
  · rfl
  · exact absurd rfl h

private theorem emb1_restrictMid {σ : Fin (2 * p + 3) → Fin (2 * p + 3)} (hσ : Good σ)
    (j : Fin (2 * p + 2)) : emb1 (restrictMid σ j) = σ (emb1 j) := by
  refine emb1_proj1 fun h => emb1_ne j ?_
  have h1 : σ (emb1 j) = midX := Fin.ext h
  rw [← hσ.1 (emb1 j), h1, good_midX hσ]
  rfl

private theorem emb1_p : (emb1 (⟨p, by omega⟩ : Fin (2 * p + 2)) : ℕ) = p := by
  rw [val_emb1]; simp

private theorem good_restrictMid {σ : Fin (2 * p + 3) → Fin (2 * p + 3)} (hσ : Good σ)
    (hp2 : ¬(σ ⟨p, by omega⟩ : ℕ) = p + 2) : Good (restrictMid σ) := by
  have he := emb1_restrictMid hσ
  obtain ⟨hinv, hadj, hsym⟩ := hσ
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · apply emb1_inj; rw [he, he, hinv]
  · intro h
    by_cases hj : (j : ℕ) = p
    · apply hp2
      have h2 : emb1 j = ⟨p, by omega⟩ := Fin.ext (by rw [val_emb1]; split_ifs <;> omega)
      rw [← h2, ← he, val_emb1]
      split_ifs <;> omega
    · have := hadj (emb1 j)
      rw [← he] at this
      exact this (emb1_adj' h hj)
  · apply emb1_inj; rw [he, ← rev_emb1, hsym, ← he, rev_emb1]

private theorem good_extMid {τ : Fin (2 * p + 2) → Fin (2 * p + 2)} (hτ : Good τ) :
    Good (extMid τ) := by
  obtain ⟨hinv, hadj, hsym⟩ := hτ
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases cases_mid x with rfl | ⟨j, rfl⟩
    · rw [extMid_mid, extMid_mid]
    · rw [extMid_emb1, extMid_emb1, hinv]
  · rcases cases_mid x with rfl | ⟨j, rfl⟩
    · rw [extMid_mid]; omega
    · rw [extMid_emb1]; intro h; exact hadj j (emb1_adj h)
  · rcases cases_mid x with rfl | ⟨j, rfl⟩
    · rw [rev_midX, extMid_mid, rev_midX]
    · rw [rev_emb1, extMid_emb1, extMid_emb1, hsym, rev_emb1]

/- The symmetric diagrams on `2p+3` nodes without the short arc around the middle node. -/
private theorem card_midFree (p : ℕ) :
    ((symmetricCrossingDiagrams (2 * p + 3)).filter
      fun σ => ¬(σ ⟨p, by omega⟩ : ℕ) = p + 2).card = symmetricCrossingTotal (2 * p + 2) := by
  rw [symmetricCrossingTotal]
  refine card_bij' (fun σ _ => restrictMid σ) (fun τ _ => extMid τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ ⊢
    exact good_restrictMid hσ.1 hσ.2
  · intro τ hτ
    simp only [mem_filter, mem_symmetric] at hτ ⊢
    refine ⟨good_extMid hτ, ?_⟩
    have h2 : (⟨p, by omega⟩ : Fin (2 * p + 3)) = emb1 ⟨p, by omega⟩ :=
      Fin.ext (by rw [emb1_p])
    rw [h2, extMid_emb1]
    intro h
    have h3 : (τ ⟨p, by omega⟩ : ℕ) = p + 1 := by
      rw [val_emb1] at h; split_ifs at h <;> omega
    exact hτ.2.1 ⟨p, by omega⟩ (by rw [h3])
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ
    funext x
    rcases cases_mid x with rfl | ⟨j, rfl⟩
    · rw [extMid_mid, good_midX hσ.1]
    · rw [extMid_emb1, emb1_restrictMid hσ.1]
  · intro τ _
    funext j
    simp only [restrictMid, extMid_emb1, proj1_emb1]

private def emb2 (j : Fin (2 * p + 1)) : Fin (2 * p + 3) :=
  ⟨if (j : ℕ) < p then j else if (j : ℕ) = p then p + 1 else j + 2,
    by have := j.isLt; split_ifs <;> omega⟩

private def proj2 (x : Fin (2 * p + 3)) : Fin (2 * p + 1) :=
  ⟨if (x : ℕ) < p then x else if (x : ℕ) < p + 3 then p else x - 2,
    by have := x.isLt; split_ifs <;> omega⟩

private theorem val_emb2 (j : Fin (2 * p + 1)) :
    (emb2 j : ℕ) = if (j : ℕ) < p then (j : ℕ) else if (j : ℕ) = p then p + 1 else j + 2 :=
  rfl

private theorem val_proj2 (x : Fin (2 * p + 3)) :
    (proj2 x : ℕ) = if (x : ℕ) < p then (x : ℕ) else if (x : ℕ) < p + 3 then p else x - 2 :=
  rfl

private theorem proj2_emb2 (j : Fin (2 * p + 1)) : proj2 (emb2 j) = j := by
  apply Fin.ext; rw [val_proj2, val_emb2]; split_ifs <;> omega

private theorem emb2_proj2 {x : Fin (2 * p + 3)} (h1 : (x : ℕ) ≠ p) (h2 : (x : ℕ) ≠ p + 2) :
    emb2 (proj2 x) = x := by
  apply Fin.ext; rw [val_emb2, val_proj2]; split_ifs <;> omega

private theorem emb2_ne (j : Fin (2 * p + 1)) : (emb2 j : ℕ) ≠ p ∧ (emb2 j : ℕ) ≠ p + 2 := by
  rw [val_emb2]; split_ifs <;> omega

private theorem emb2_inj {a b : Fin (2 * p + 1)} (h : emb2 a = emb2 b) : a = b := by
  rw [← proj2_emb2 a, h, proj2_emb2]

private theorem rev_emb2 (j : Fin (2 * p + 1)) : Fin.rev (emb2 j) = emb2 (Fin.rev j) := by
  have := j.isLt
  apply Fin.ext; rw [Fin.val_rev, val_emb2, val_emb2, Fin.val_rev]; split_ifs <;> omega

private theorem emb2_adj {a b : Fin (2 * p + 1)} (h : (emb2 b : ℕ) = emb2 a + 1) :
    (b : ℕ) = a + 1 := by
  rw [val_emb2, val_emb2] at h; split_ifs at h <;> omega

private theorem emb2_adj' {a b : Fin (2 * p + 1)} (h : (b : ℕ) = a + 1) (ha : (a : ℕ) ≠ p)
    (ha' : (a : ℕ) + 1 ≠ p) : (emb2 b : ℕ) = emb2 a + 1 := by
  rw [val_emb2, val_emb2]; split_ifs <;> omega

private def ptA : Fin (2 * p + 3) := ⟨p, by omega⟩

private def ptB : Fin (2 * p + 3) := ⟨p + 2, by omega⟩

private theorem rev_ptA : Fin.rev (ptA (p := p)) = ptB :=
  Fin.ext (by simp only [ptA, ptB, Fin.val_rev]; omega)

private theorem rev_ptB : Fin.rev (ptB (p := p)) = ptA :=
  Fin.ext (by simp only [ptA, ptB, Fin.val_rev]; omega)

private theorem cases_arc (x : Fin (2 * p + 3)) : x = ptA ∨ x = ptB ∨ ∃ j, x = emb2 j := by
  by_cases h1 : (x : ℕ) = p
  · exact Or.inl (Fin.ext h1)
  · by_cases h2 : (x : ℕ) = p + 2
    · exact Or.inr (Or.inl (Fin.ext h2))
    · exact Or.inr (Or.inr ⟨proj2 x, (emb2_proj2 h1 h2).symm⟩)

private def restrictArc (σ : Fin (2 * p + 3) → Fin (2 * p + 3)) (j : Fin (2 * p + 1)) :
    Fin (2 * p + 1) :=
  proj2 (σ (emb2 j))

private def extArc (τ : Fin (2 * p + 1) → Fin (2 * p + 1)) (x : Fin (2 * p + 3)) :
    Fin (2 * p + 3) :=
  if (x : ℕ) = p then ptB else if (x : ℕ) = p + 2 then ptA else emb2 (τ (proj2 x))

private theorem extArc_emb2 (τ : Fin (2 * p + 1) → Fin (2 * p + 1)) (j : Fin (2 * p + 1)) :
    extArc τ (emb2 j) = emb2 (τ j) := by
  simp only [extArc, (emb2_ne j).1, (emb2_ne j).2, ↓reduceIte, proj2_emb2]

private theorem extArc_ptA (τ : Fin (2 * p + 1) → Fin (2 * p + 1)) : extArc τ ptA = ptB := by
  unfold extArc
  split_ifs with h
  · rfl
  all_goals exact absurd rfl h

private theorem extArc_ptB (τ : Fin (2 * p + 1) → Fin (2 * p + 1)) : extArc τ ptB = ptA := by
  unfold extArc
  split_ifs with h h'
  · exact absurd h (by simp [ptB])
  · rfl
  · exact absurd rfl h'

private theorem emb2_mid : emb2 (⟨p, by omega⟩ : Fin (2 * p + 1)) = midX :=
  Fin.ext (by rw [val_emb2]; simp [midX])

private theorem good_midY {τ : Fin (2 * p + 1) → Fin (2 * p + 1)} (hτ : Good τ) :
    τ ⟨p, by omega⟩ = ⟨p, by omega⟩ := by
  have h := hτ.2.2 ⟨p, by omega⟩
  have hr : Fin.rev (⟨p, by omega⟩ : Fin (2 * p + 1)) = ⟨p, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  rw [hr] at h
  have h1 := congrArg Fin.val h
  rw [Fin.val_rev] at h1
  have := (τ ⟨p, by omega⟩).isLt
  apply Fin.ext
  change (τ ⟨p, by omega⟩ : ℕ) = p
  omega

private theorem emb2_restrictArc {σ : Fin (2 * p + 3) → Fin (2 * p + 3)} (hσ : Good σ)
    (hA : σ ptA = ptB) (j : Fin (2 * p + 1)) : emb2 (restrictArc σ j) = σ (emb2 j) := by
  have hB : σ ptB = ptA := by rw [← hA, hσ.1]
  refine emb2_proj2 (fun h => (emb2_ne j).2 ?_) (fun h => (emb2_ne j).1 ?_)
  · have h1 : σ (emb2 j) = ptA := Fin.ext h
    rw [← hσ.1 (emb2 j), h1, hA]; rfl
  · have h1 : σ (emb2 j) = ptB := Fin.ext h
    rw [← hσ.1 (emb2 j), h1, hB]; rfl

private theorem good_restrictArc {σ : Fin (2 * p + 3) → Fin (2 * p + 3)} (hσ : Good σ)
    (hA : σ ptA = ptB) : Good (restrictArc σ) := by
  have he := emb2_restrictArc hσ hA
  have hmid := good_midX hσ
  obtain ⟨hinv, hadj, hsym⟩ := hσ
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · apply emb2_inj; rw [he, he, hinv]
  · intro h
    by_cases ha1 : (j : ℕ) = p
    · have hj : j = ⟨p, by omega⟩ := Fin.ext ha1
      have h1 := he j
      rw [hj, emb2_mid, hmid, ← emb2_mid] at h1
      have := congrArg Fin.val (emb2_inj h1)
      rw [hj] at h
      simp only at this h
      omega
    · by_cases ha2 : (j : ℕ) + 1 = p
      · have h1 : restrictArc σ j = ⟨p, by omega⟩ := Fin.ext (by rw [h]; exact ha2)
        have h2 := he j
        rw [h1, emb2_mid] at h2
        have h3 : emb2 j = midX := by rw [← hinv (emb2 j), ← h2, hmid]
        rw [← emb2_mid] at h3
        have := congrArg Fin.val (emb2_inj h3)
        simp only at this
        omega
      · have := hadj (emb2 j)
        rw [← he] at this
        exact this (emb2_adj' h ha1 ha2)
  · apply emb2_inj; rw [he, ← rev_emb2, hsym, ← he, rev_emb2]

private theorem good_extArc {τ : Fin (2 * p + 1) → Fin (2 * p + 1)} (hτ : Good τ) :
    Good (extArc τ) := by
  obtain ⟨hinv, hadj, hsym⟩ := hτ
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases cases_arc x with rfl | rfl | ⟨j, rfl⟩
    · rw [extArc_ptA, extArc_ptB]
    · rw [extArc_ptB, extArc_ptA]
    · rw [extArc_emb2, extArc_emb2, hinv]
  · rcases cases_arc x with rfl | rfl | ⟨j, rfl⟩
    · rw [extArc_ptA]; simp [ptA, ptB]
    · rw [extArc_ptB]; simp only [ptA, ptB, ne_eq]; omega
    · rw [extArc_emb2]; intro h; exact hadj j (emb2_adj h)
  · rcases cases_arc x with rfl | rfl | ⟨j, rfl⟩
    · rw [rev_ptA, extArc_ptA, extArc_ptB, rev_ptB]
    · rw [rev_ptB, extArc_ptB, extArc_ptA, rev_ptA]
    · rw [rev_emb2, extArc_emb2, extArc_emb2, hsym, rev_emb2]

/- The symmetric diagrams on `2p+3` nodes with the short arc around the middle node. -/
private theorem card_midArc (p : ℕ) :
    ((symmetricCrossingDiagrams (2 * p + 3)).filter
      fun σ => (σ ⟨p, by omega⟩ : ℕ) = p + 2).card = symmetricCrossingTotal (2 * p + 1) := by
  rw [symmetricCrossingTotal]
  refine card_bij' (fun σ _ => restrictArc σ) (fun τ _ => extArc τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ ⊢
    exact good_restrictArc hσ.1 (Fin.ext hσ.2)
  · intro τ hτ
    simp only [mem_filter, mem_symmetric] at hτ ⊢
    exact ⟨good_extArc hτ, congrArg Fin.val (extArc_ptA τ)⟩
  · intro σ hσ
    simp only [mem_filter, mem_symmetric] at hσ
    have hA : σ ptA = ptB := Fin.ext hσ.2
    funext x
    rcases cases_arc x with rfl | rfl | ⟨j, rfl⟩
    · rw [extArc_ptA, hA]
    · rw [extArc_ptB, ← hA, hσ.1.1]
    · rw [extArc_emb2, emb2_restrictArc hσ.1 hA]
  · intro τ _
    funext j
    simp only [restrictArc, extArc_emb2, proj2_emb2]

end Middle

/-- **Odd lengths of symmetric arc diagrams with crossings.** For every natural number `n ≥ 1`,
`Q_{2n+1} = Q_{2n} + Q_{2n-1}`, where `Q_m = symmetricCrossingTotal m`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3, equation (3.3). -/
theorem symmetricCrossingTotal_odd (n : ℕ) (hn : 1 ≤ n) :
    symmetricCrossingTotal (2 * n + 1) =
      symmetricCrossingTotal (2 * n) + symmetricCrossingTotal (2 * n - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (p + 1) + 1 = 2 * p + 3 by ring, show 2 * (p + 1) = 2 * p + 2 by ring,
    show 2 * p + 2 - 1 = 2 * p + 1 by omega, symmetricCrossingTotal,
    ← card_filter_add_card_filter_not (s := symmetricCrossingDiagrams (2 * p + 3))
      (fun σ => (σ ⟨p, by omega⟩ : ℕ) = p + 2), card_midArc, card_midFree, add_comm]

/-! ### Symmetric diagrams of Bell type: removing both end nodes -/

private def GoodR {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  (∀ i, r i i = true) ∧ (∀ i j, r i j = r j i) ∧
    (∀ i j l, r i j = true → r j l = true → r i l = true) ∧
    (∀ i j : Fin n, (j : ℕ) = i + 1 → r i j = false) ∧ ∀ i j, r (Fin.rev i) (Fin.rev j) = r i j

private theorem mem_symBell {n : ℕ} {r : Fin n → Fin n → Bool} :
    r ∈ symmetricBellDiagrams n ↔ GoodR r := by
  simp only [symmetricBellDiagrams, bellDiagrams, mem_filter, mem_univ, true_and, GoodR,
    and_assoc]

private def IsMin {n : ℕ} (r : Fin n → Fin n → Bool) (i : Fin n) : Prop :=
  ∀ j, r j i = true → i ≤ j

private instance {n : ℕ} (r : Fin n → Fin n → Bool) : DecidablePred (IsMin r) := fun i => by
  unfold IsMin; infer_instance

private theorem nonempty_of_mem_blocks {n : ℕ} {r : Fin n → Fin n → Bool}
    (hrefl : ∀ i, r i i = true) {B : Finset (Fin n)} (hB : B ∈ blocks r) : B.Nonempty := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp hB
  exact ⟨i, by simp [hrefl]⟩

private theorem card_blocks {n : ℕ} {r : Fin n → Fin n → Bool} (hrefl : ∀ i, r i i = true)
    (hsymm : ∀ i j, r i j = r j i)
    (htrans : ∀ i j l, r i j = true → r j l = true → r i l = true) :
    (blocks r).card = ∑ x, if IsMin r x then 1 else 0 := by
  rw [← card_filter]
  symm
  refine card_bij' (fun i _ => univ.filter fun j => r i j = true)
    (fun B hB => B.min' (nonempty_of_mem_blocks hrefl hB)) ?_ ?_ ?_ ?_
  · intro i _; exact mem_image_of_mem _ (mem_univ i)
  · intro B hB
    obtain ⟨y, -, rfl⟩ := mem_image.mp hB
    have hm := min'_mem (univ.filter fun j => r y j = true) (nonempty_of_mem_blocks hrefl hB)
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    intro j hj
    apply min'_le
    simp only [mem_filter, mem_univ, true_and]
    exact htrans _ _ _ hm (by rw [hsymm]; exact hj)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    apply le_antisymm
    · apply min'_le; simp [hrefl]
    · have hm := min'_mem (univ.filter fun j => r i j = true)
        (nonempty_of_mem_blocks hrefl (mem_image_of_mem _ (mem_univ i)))
      simp only [mem_filter, mem_univ, true_and] at hm
      exact hi _ (by rw [hsymm]; exact hm)
  · intro B hB
    obtain ⟨y, -, rfl⟩ := mem_image.mp hB
    have hm := min'_mem (univ.filter fun j => r y j = true) (nonempty_of_mem_blocks hrefl hB)
    simp only [mem_filter, mem_univ, true_and] at hm
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact htrans _ _ _ hm h
    · intro h; exact htrans _ _ _ (by rw [hsymm]; exact hm) h

private theorem eq_of_rep {n : ℕ} {r : Fin n → Fin n → Bool} (hsymm : ∀ i j, r i j = r j i)
    (htrans : ∀ i j l, r i j = true → r j l = true → r i l = true) {x y a b : Fin n}
    (hx : r x a = true) (hy : r y b = true) : r x y = r a b := by
  cases h : r a b
  · cases h' : r x y
    · rfl
    · exact absurd (htrans _ _ _ (htrans _ _ _ (by rw [hsymm]; exact hx) h') hy) (by simp [h])
  · exact htrans _ _ _ hx (htrans _ _ _ h (by rw [hsymm]; exact hy))

section EndsR

variable {m : ℕ}

private theorem zero_ne_innM (i : Fin m) : (0 : Fin (m + 1 + 1)) ≠ inn i := fun h => by
  have h1 := congrArg Fin.val h
  simp only [val_inn, Fin.val_zero] at h1
  omega

private theorem last_ne_innM (i : Fin m) : Fin.last (m + 1) ≠ inn i := fun h => by
  have h1 := congrArg Fin.val h
  have h2 := i.isLt
  simp only [val_inn, Fin.val_last] at h1
  omega

private theorem zero_ne_lastM : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := fun h => by
  have h1 := congrArg Fin.val h
  simp only [Fin.val_last, Fin.val_zero] at h1
  omega

private theorem inn_le_inn {i j : Fin m} : inn i ≤ inn j ↔ i ≤ j := by
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, val_inn, val_inn]; omega

private def restrictR (r : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Bool) (i j : Fin m) : Bool :=
  r (inn i) (inn j)

private def extFreeR (r : Fin m → Fin m → Bool) (x y : Fin (m + 1 + 1)) : Bool :=
  if h : (0 < (x : ℕ) ∧ (x : ℕ) < m + 1) ∧ (0 < (y : ℕ) ∧ (y : ℕ) < m + 1) then
    r (out x h.1) (out y h.2) else decide (x = y)

private def extPairR (r : Fin m → Fin m → Bool) (x y : Fin (m + 1 + 1)) : Bool :=
  if h : (0 < (x : ℕ) ∧ (x : ℕ) < m + 1) ∧ (0 < (y : ℕ) ∧ (y : ℕ) < m + 1) then
    r (out x h.1) (out y h.2)
  else decide (¬(0 < (x : ℕ) ∧ (x : ℕ) < m + 1) ∧ ¬(0 < (y : ℕ) ∧ (y : ℕ) < m + 1))

@[simp] private theorem extFreeR_inn (r : Fin m → Fin m → Bool) (i j : Fin m) :
    extFreeR r (inn i) (inn j) = r i j := by
  rw [extFreeR, dite_eq_left_of_eq_true (eq_true ⟨inner_inn i, inner_inn j⟩), out_inn, out_inn]

@[simp] private theorem extPairR_inn (r : Fin m → Fin m → Bool) (i j : Fin m) :
    extPairR r (inn i) (inn j) = r i j := by
  rw [extPairR, dite_eq_left_of_eq_true (eq_true ⟨inner_inn i, inner_inn j⟩), out_inn, out_inn]

private theorem extFreeR_of_not (r : Fin m → Fin m → Bool) {x y : Fin (m + 1 + 1)}
    (h : ¬(0 < (x : ℕ) ∧ (x : ℕ) < m + 1) ∨ ¬(0 < (y : ℕ) ∧ (y : ℕ) < m + 1)) :
    extFreeR r x y = decide (x = y) := by
  rw [extFreeR, dite_eq_right_of_eq_false (eq_false fun h' => h.elim (· h'.1) (· h'.2))]

private theorem extPairR_of_not (r : Fin m → Fin m → Bool) {x y : Fin (m + 1 + 1)}
    (h : ¬(0 < (x : ℕ) ∧ (x : ℕ) < m + 1) ∨ ¬(0 < (y : ℕ) ∧ (y : ℕ) < m + 1)) :
    extPairR r x y =
      decide (¬(0 < (x : ℕ) ∧ (x : ℕ) < m + 1) ∧ ¬(0 < (y : ℕ) ∧ (y : ℕ) < m + 1)) := by
  rw [extPairR, dite_eq_right_of_eq_false (eq_false fun h' => h.elim (· h'.1) (· h'.2))]

@[simp] private theorem extFreeR_zero_left (r : Fin m → Fin m → Bool) (y : Fin (m + 1 + 1)) :
    extFreeR r 0 y = decide (0 = y) := extFreeR_of_not r (Or.inl not_inner_zero)

@[simp] private theorem extFreeR_zero_right (r : Fin m → Fin m → Bool) (x : Fin (m + 1 + 1)) :
    extFreeR r x 0 = decide (x = 0) := extFreeR_of_not r (Or.inr not_inner_zero)

@[simp] private theorem extFreeR_last_left (r : Fin m → Fin m → Bool) (y : Fin (m + 1 + 1)) :
    extFreeR r (Fin.last (m + 1)) y = decide (Fin.last (m + 1) = y) :=
  extFreeR_of_not r (Or.inl not_inner_last)

@[simp] private theorem extFreeR_last_right (r : Fin m → Fin m → Bool) (x : Fin (m + 1 + 1)) :
    extFreeR r x (Fin.last (m + 1)) = decide (x = Fin.last (m + 1)) :=
  extFreeR_of_not r (Or.inr not_inner_last)

@[simp] private theorem extPairR_zero_inn (r : Fin m → Fin m → Bool) (j : Fin m) :
    extPairR r 0 (inn j) = false := by
  rw [extPairR_of_not r (Or.inl not_inner_zero)]; simp

@[simp] private theorem extPairR_inn_zero (r : Fin m → Fin m → Bool) (j : Fin m) :
    extPairR r (inn j) 0 = false := by
  rw [extPairR_of_not r (Or.inr not_inner_zero)]; simp

@[simp] private theorem extPairR_last_inn (r : Fin m → Fin m → Bool) (j : Fin m) :
    extPairR r (Fin.last (m + 1)) (inn j) = false := by
  rw [extPairR_of_not r (Or.inl not_inner_last)]; simp

@[simp] private theorem extPairR_inn_last (r : Fin m → Fin m → Bool) (j : Fin m) :
    extPairR r (inn j) (Fin.last (m + 1)) = false := by
  rw [extPairR_of_not r (Or.inr not_inner_last)]; simp

@[simp] private theorem extPairR_zero_zero (r : Fin m → Fin m → Bool) :
    extPairR r 0 0 = true := by
  rw [extPairR_of_not r (Or.inl not_inner_zero)]; simp

@[simp] private theorem extPairR_zero_last (r : Fin m → Fin m → Bool) :
    extPairR r 0 (Fin.last (m + 1)) = true := by
  rw [extPairR_of_not r (Or.inl not_inner_zero)]; simp

@[simp] private theorem extPairR_last_zero (r : Fin m → Fin m → Bool) :
    extPairR r (Fin.last (m + 1)) 0 = true := by
  rw [extPairR_of_not r (Or.inl not_inner_last)]; simp

@[simp] private theorem extPairR_last_last (r : Fin m → Fin m → Bool) :
    extPairR r (Fin.last (m + 1)) (Fin.last (m + 1)) = true := by
  rw [extPairR_of_not r (Or.inl not_inner_last)]; simp

private theorem goodR_restrict {r : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Bool} (hr : GoodR r) :
    GoodR (restrictR r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨fun i => h1 _, fun i j => h2 _ _, fun i j l => h3 _ _ _,
    fun i j h => h4 _ _ (by simp [h]), fun i j => ?_⟩
  change r (inn (Fin.rev i)) (inn (Fin.rev j)) = r (inn i) (inn j)
  rw [← rev_inn, ← rev_inn, h5]

private theorem goodR_extFree {r : Fin m → Fin m → Bool} (hr : GoodR r) :
    GoodR (extFreeR r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_, fun x y hxy => ?_, fun x y => ?_⟩
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;> simp [h1]
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
      first | (rw [extFreeR_inn, extFreeR_inn]; exact h2 _ _) | simp [eq_comm]
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
      rcases cases_ends z with rfl | rfl | ⟨l, rfl⟩ <;>
      first
        | (rw [extFreeR_inn, extFreeR_inn, extFreeR_inn]; exact h3 _ _ _)
        | simp [zero_ne_innM, last_ne_innM, (zero_ne_innM _).symm,
            (last_ne_innM _).symm, zero_ne_lastM.symm]
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
      simp only [val_inn, Fin.val_zero, Fin.val_last] at hxy
    all_goals first
      | omega
      | (rw [extFreeR_inn]; exact h4 _ _ (by omega))
      | simp [zero_ne_innM, (last_ne_innM _).symm]
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
      simp [rev_inn, h5, zero_ne_innM, last_ne_innM, (zero_ne_innM _).symm,
        (last_ne_innM _).symm, zero_ne_lastM.symm]

private theorem goodR_extPair (hm : 0 < m) {r : Fin m → Fin m → Bool} (hr : GoodR r) :
    GoodR (extPairR r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_, fun x y hxy => ?_, fun x y => ?_⟩
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;> simp [h1]
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
      first | (rw [extPairR_inn, extPairR_inn]; exact h2 _ _) | simp
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
      rcases cases_ends z with rfl | rfl | ⟨l, rfl⟩ <;>
      first | (rw [extPairR_inn, extPairR_inn, extPairR_inn]; exact h3 _ _ _) | simp
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
      simp only [val_inn, Fin.val_zero, Fin.val_last] at hxy
    all_goals first
      | omega
      | (rw [extPairR_inn]; exact h4 _ _ (by omega))
      | simp
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;> simp [rev_inn, h5]

private theorem isMin_inn_iff {r : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Bool} {i : Fin m}
    (h0 : r 0 (inn i) = false) :
    IsMin r (inn i) ↔ IsMin (restrictR r) i := by
  constructor
  · intro h j hj
    exact inn_le_inn.mp (h (inn j) hj)
  · intro h y hy
    rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩
    · rw [h0] at hy; exact absurd hy (by simp)
    · exact Fin.le_last _
    · exact inn_le_inn.mpr (h j hy)

private theorem blocks_ends {r : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Bool} (hr : GoodR r) :
    (blocks r).card = (if IsMin r (Fin.last (m + 1)) then 1 else 0) + 1 +
      ∑ i : Fin m, if IsMin r (inn i) then 1 else 0 := by
  rw [card_blocks hr.1 hr.2.1 hr.2.2.1, sum_ends]
  have h0 : IsMin r 0 := fun y _ => Fin.zero_le _
  simp only [h0, ↓reduceIte]
  ring

private theorem blocks_of_restrict {r : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Bool}
    (hr : GoodR r) (h0 : ∀ i, r 0 (inn i) = false) :
    (blocks r).card = (if IsMin r (Fin.last (m + 1)) then 1 else 0) + 1 +
      (blocks (restrictR r)).card := by
  have hg := goodR_restrict hr
  rw [blocks_ends hr, card_blocks hg.1 hg.2.1 hg.2.2.1]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [isMin_inn_iff (h0 i)]

private theorem extFreeR_restrict {r : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Bool}
    (hr : GoodR r) (h0 : ∀ i, r 0 (inn i) = false) (hl : ¬r 0 (Fin.last (m + 1)) = true) :
    extFreeR (restrictR r) = r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have hl' : ∀ i, r (Fin.last (m + 1)) (inn i) = false := fun i => by
    rw [← Fin.rev_zero, ← Fin.rev_rev (inn i), h5, rev_inn, h0]
  have hl0 : r 0 (Fin.last (m + 1)) = false := by simpa using hl
  have hl0' : r (Fin.last (m + 1)) 0 = false := by rw [h2]; exact hl0
  have hi0 : ∀ i, r (inn i) 0 = false := fun i => by rw [h2]; exact h0 i
  have hil : ∀ i, r (inn i) (Fin.last (m + 1)) = false := fun i => by rw [h2]; exact hl' i
  funext x y
  rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [h1, h0, hl', hl0, hl0', hi0, hil, restrictR, zero_ne_innM, last_ne_innM,
      (zero_ne_innM _).symm, (last_ne_innM _).symm, zero_ne_lastM.symm]

private theorem extPairR_restrict {r : Fin (m + 1 + 1) → Fin (m + 1 + 1) → Bool}
    (hr : GoodR r) (h0 : ∀ i, r 0 (inn i) = false) (hl : r 0 (Fin.last (m + 1)) = true) :
    extPairR (restrictR r) = r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have hl' : ∀ i, r (Fin.last (m + 1)) (inn i) = false := fun i => by
    rw [← Fin.rev_zero, ← Fin.rev_rev (inn i), h5, rev_inn, h0]
  have hl0' : r (Fin.last (m + 1)) 0 = true := by rw [h2]; exact hl
  have hi0 : ∀ i, r (inn i) 0 = false := fun i => by rw [h2]; exact h0 i
  have hil : ∀ i, r (inn i) (Fin.last (m + 1)) = false := fun i => by rw [h2]; exact hl' i
  funext x y
  rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
    simp [h1, h0, hl, hl', hl0', hi0, hil, restrictR]

/- The symmetric partitions whose first node is a singleton block. -/
private theorem card_bellFree (m : ℕ) (k : ℤ) :
    ((symmetricBellDiagrams (m + 1 + 1)).filter fun r =>
      ((((blocks r).card : ℤ) = k + 1 ∧ ∀ i, r 0 (inn i) = false) ∧
        ¬r 0 (Fin.last (m + 1)) = true)).card = symmetricBellCount m (k - 2) := by
  rw [symmetricBellCount]
  refine card_bij' (fun r _ => restrictR r) (fun r _ => extFreeR r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_symBell] at hr ⊢
    obtain ⟨hG, ⟨hk, h0⟩, hl⟩ := hr
    refine ⟨goodR_restrict hG, ?_⟩
    have hmin : IsMin r (Fin.last (m + 1)) := by
      intro y hy
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩
      · exact absurd hy hl
      · exact le_refl _
      · have := hG.2.2.2.2 0 (Fin.rev (inn j))
        rw [Fin.rev_zero, Fin.rev_rev, hG.2.1, rev_inn, h0] at this
        rw [this] at hy; exact absurd hy (by simp)
    have := blocks_of_restrict hG h0
    simp only [hmin, ↓reduceIte] at this
    rw [this] at hk; push_cast at hk; linarith
  · intro r hr
    simp only [mem_filter, mem_symBell] at hr ⊢
    have hG := goodR_extFree hr.1
    have h0 : ∀ i, extFreeR r 0 (inn i) = false := fun i => by simp [zero_ne_innM]
    refine ⟨hG, ⟨?_, h0⟩, by simp⟩
    have hmin : IsMin (extFreeR r) (Fin.last (m + 1)) := by
      intro y hy
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩
      · simp at hy
      · exact le_refl _
      · simp [(last_ne_innM _).symm] at hy
    have := blocks_of_restrict hG h0
    simp only [hmin, ↓reduceIte] at this
    rw [show restrictR (extFreeR r) = r from funext₂ fun i j => by simp [restrictR]] at this
    rw [this]; push_cast; rw [hr.2]; ring
  · intro r hr
    simp only [mem_filter, mem_symBell] at hr
    exact extFreeR_restrict hr.1 hr.2.1.2 hr.2.2
  · intro r _
    funext i j
    simp [restrictR]

/- The symmetric partitions in which the two end nodes form a block. -/
private theorem card_bellPair (m : ℕ) (hm : 0 < m) (k : ℤ) :
    ((symmetricBellDiagrams (m + 1 + 1)).filter fun r =>
      ((((blocks r).card : ℤ) = k + 1 ∧ ∀ i, r 0 (inn i) = false) ∧
        r 0 (Fin.last (m + 1)) = true)).card = symmetricBellCount m (k - 1) := by
  rw [symmetricBellCount]
  refine card_bij' (fun r _ => restrictR r) (fun r _ => extPairR r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_symBell] at hr ⊢
    obtain ⟨hG, ⟨hk, h0⟩, hl⟩ := hr
    refine ⟨goodR_restrict hG, ?_⟩
    have hmin : ¬IsMin r (Fin.last (m + 1)) := fun h => by
      have := h 0 hl
      exact absurd this (by simp)
    have := blocks_of_restrict hG h0
    simp only [hmin, ↓reduceIte] at this
    rw [this] at hk; push_cast at hk; linarith
  · intro r hr
    simp only [mem_filter, mem_symBell] at hr ⊢
    have hG := goodR_extPair hm hr.1
    refine ⟨hG, ⟨?_, fun i => by simp⟩, by simp⟩
    have hmin : ¬IsMin (extPairR r) (Fin.last (m + 1)) := fun h => by
      have := h 0 (by simp)
      exact absurd this (by simp)
    have := blocks_of_restrict hG (fun i => by simp)
    simp only [hmin, ↓reduceIte] at this
    rw [show restrictR (extPairR r) = r from funext₂ fun i j => by simp [restrictR]] at this
    rw [this]; push_cast; rw [hr.2]; ring
  · intro r hr
    simp only [mem_filter, mem_symBell] at hr
    exact extPairR_restrict hr.1 hr.2.1.2 hr.2.2
  · intro r _
    funext i j
    simp [restrictR]

end EndsR

section BellArc

variable {s : ℕ}

private def prA (μ : Fin (s + 1)) (x : Fin (s + 1 + 1 + 1)) : Fin (s + 1) :=
  if h : 0 < (x : ℕ) ∧ (x : ℕ) < s + 1 + 1 then out x h else if x = 0 then μ else Fin.rev μ

@[simp] private theorem prA_inn (μ i : Fin (s + 1)) : prA μ (inn i) = i := by
  rw [prA, dite_eq_left_of_eq_true (eq_true (inner_inn i)), out_inn]

@[simp] private theorem prA_zero (μ : Fin (s + 1)) : prA μ 0 = μ := by
  rw [prA, dite_eq_right_of_eq_false (eq_false not_inner_zero)]; simp

@[simp] private theorem prA_last (μ : Fin (s + 1)) :
    prA μ (Fin.last (s + 1 + 1)) = Fin.rev μ := by
  rw [prA, dite_eq_right_of_eq_false (eq_false not_inner_last)]; simp [zero_ne_lastM.symm]

private theorem prA_rev (μ : Fin (s + 1)) (x : Fin (s + 1 + 1 + 1)) :
    prA μ (Fin.rev x) = Fin.rev (prA μ x) := by
  rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;> simp [rev_inn]

private def extAttR (r : Fin (s + 1) → Fin (s + 1) → Bool) (μ : Fin (s + 1))
    (x y : Fin (s + 1 + 1 + 1)) : Bool :=
  r (prA μ x) (prA μ y)

private theorem not_rel_mu {r : Fin (s + 1) → Fin (s + 1) → Bool} {μ : Fin (s + 1)}
    (hμ : IsMin r μ) (hμ0 : (μ : ℕ) ≠ 0) {j : Fin (s + 1)} (hj : (j : ℕ) = 0) :
    r j μ = false := by
  cases h : r j μ
  · rfl
  · have := hμ j h
    rw [Fin.le_iff_val_le_val] at this
    omega

private theorem goodR_extAtt {r : Fin (s + 1) → Fin (s + 1) → Bool} (hr : GoodR r)
    {μ : Fin (s + 1)} (hμ : IsMin r μ) (hμ0 : (μ : ℕ) ≠ 0) : GoodR (extAttR r μ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨fun x => h1 _, fun x y => h2 _ _, fun x y z => h3 _ _ _, fun x y hxy => ?_,
    fun x y => ?_⟩
  · rcases cases_ends x with rfl | rfl | ⟨i, rfl⟩ <;>
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩ <;>
      simp only [val_inn, Fin.val_zero, Fin.val_last] at hxy
    all_goals first
      | omega
      | (simp only [extAttR, prA_zero, prA_inn]
         rw [h2]; exact not_rel_mu hμ hμ0 (by omega))
      | (simp only [extAttR, prA_inn, prA_last]
         rw [← h5, Fin.rev_rev]; exact not_rel_mu hμ hμ0 (by simp [Fin.val_rev]; omega))
      | (simp only [extAttR, prA_inn]; exact h4 _ _ (by omega))
  · simp only [extAttR, prA_rev, h5]

private theorem blocks_extAtt {r : Fin (s + 1) → Fin (s + 1) → Bool} (hr : GoodR r)
    {μ : Fin (s + 1)} (hμ : IsMin r μ) (hμ0 : (μ : ℕ) ≠ 0) :
    (blocks (extAttR r μ)).card = (blocks r).card := by
  have hg := goodR_extAtt hr hμ hμ0
  rw [blocks_ends hg, card_blocks hr.1 hr.2.1 hr.2.2.1]
  have hl : ¬IsMin (extAttR r μ) (Fin.last (s + 1 + 1)) := fun h => by
    have := h (inn (Fin.rev μ)) (by simp [extAttR, hr.1])
    exact absurd this (not_le.mpr (lt_of_le_of_ne (Fin.le_last _) (last_ne_innM _).symm))
  have hi : ∀ i, IsMin (extAttR r μ) (inn i) ↔ IsMin r i ∧ i ≠ μ := fun i => by
    constructor
    · intro h
      refine ⟨fun j hj => inn_le_inn.mp (h (inn j) (by simpa [extAttR] using hj)), ?_⟩
      rintro rfl
      have := h 0 (by simp [extAttR, hr.1])
      exact absurd (le_antisymm this (Fin.zero_le _)) (zero_ne_innM _).symm
    · rintro ⟨h, hne⟩ y hy
      rcases cases_ends y with rfl | rfl | ⟨j, rfl⟩
      · simp only [extAttR, prA_zero, prA_inn] at hy
        exact absurd (le_antisymm (h μ hy) (hμ i (by rw [hr.2.1]; exact hy))) hne
      · exact Fin.le_last _
      · simp only [extAttR, prA_inn] at hy
        exact inn_le_inn.mpr (h j hy)
  simp only [hl, hi, ↓reduceIte, zero_add]
  rw [← add_sum_erase _ _ (mem_univ μ), ← add_sum_erase _ _ (mem_univ μ)]
  have h1 : ∑ i ∈ univ.erase μ, (if IsMin r i ∧ i ≠ μ then 1 else 0) =
      ∑ i ∈ univ.erase μ, (if IsMin r i then 1 else 0) :=
    sum_congr rfl fun i hi => by simp [ne_of_mem_erase hi]
  rw [h1]
  simp [hμ]

private def minPart (r : Fin (s + 1 + 1 + 1) → Fin (s + 1 + 1 + 1) → Bool) : Fin (s + 1) :=
  if h : (univ.filter fun i => r 0 (inn i) = true).Nonempty then min' _ h else 0

private theorem minPart_spec {r : Fin (s + 1 + 1 + 1) → Fin (s + 1 + 1 + 1) → Bool}
    {i : Fin (s + 1)} (hi : r 0 (inn i) = true) :
    r 0 (inn (minPart r)) = true ∧ ∀ j, r 0 (inn j) = true → minPart r ≤ j := by
  have hne : (univ.filter fun i => r 0 (inn i) = true).Nonempty := ⟨i, by simp [hi]⟩
  unfold minPart
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine ⟨?_, fun j hj => min'_le _ _ (by simp [hj])⟩
  have := min'_mem _ hne
  simpa using this

private theorem extAttR_restrict {r : Fin (s + 1 + 1 + 1) → Fin (s + 1 + 1 + 1) → Bool}
    (hr : GoodR r) {i : Fin (s + 1)} (hi : r 0 (inn i) = true) :
    extAttR (restrictR r) (minPart r) = r := by
  have h0 := (minPart_spec hi).1
  have hrep : ∀ x, r x (inn (prA (minPart r) x)) = true := fun x => by
    rcases cases_ends x with rfl | rfl | ⟨j, rfl⟩
    · simpa using h0
    · rw [prA_last, ← rev_inn, ← Fin.rev_zero, hr.2.2.2.2]; exact h0
    · simpa using hr.1 (inn j)
  funext x y
  exact (eq_of_rep hr.2.1 hr.2.2.1 (hrep x) (hrep y)).symm

/- The symmetric partitions whose first node shares its block with an inner node. -/
private theorem card_bellArc (s : ℕ) (k : ℤ) :
    ((symmetricBellDiagrams (s + 1 + 1 + 1)).filter fun r =>
      (((blocks r).card : ℤ) = k + 1 ∧ ¬∀ i, r 0 (inn i) = false)).card =
      (((symmetricBellDiagrams (s + 1)) ×ˢ (univ : Finset (Fin (s + 1)))).filter
        fun p => ((blocks p.1).card : ℤ) = k + 1 ∧ IsMin p.1 p.2 ∧ (p.2 : ℕ) ≠ 0).card := by
  refine card_bij' (fun r _ => (restrictR r, minPart r)) (fun p _ => extAttR p.1 p.2)
    ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_symBell] at hr ⊢
    obtain ⟨hG, hk, hex⟩ := hr
    push Not at hex
    obtain ⟨i, hi⟩ := hex
    have hi' : r 0 (inn i) = true := by simpa using hi
    obtain ⟨h0, hle⟩ := minPart_spec hi'
    have hmin : IsMin (restrictR r) (minPart r) := fun j hj =>
      hle j (hG.2.2.1 _ _ _ h0 (by rw [hG.2.1]; exact hj))
    have hμ0 : (minPart r : ℕ) ≠ 0 := fun h => by
      have := hG.2.2.2.1 0 (inn (minPart r)) (by simp [h])
      rw [h0] at this; exact absurd this (by simp)
    refine ⟨goodR_restrict hG, ?_, hmin, hμ0⟩
    rw [← blocks_extAtt (goodR_restrict hG) hmin hμ0, extAttR_restrict hG hi']
    exact hk
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_symBell] at hp ⊢
    obtain ⟨hG, hk, hmin, hμ0⟩ := hp
    refine ⟨goodR_extAtt hG hmin hμ0, by rw [blocks_extAtt hG hmin hμ0]; exact hk, ?_⟩
    intro h
    have := h p.2
    simp [extAttR, hG.1] at this
  · intro r hr
    simp only [mem_filter, mem_symBell] at hr
    obtain ⟨hG, -, hex⟩ := hr
    push Not at hex
    obtain ⟨i, hi⟩ := hex
    exact extAttR_restrict hG (by simpa using hi)
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_symBell] at hp
    obtain ⟨hG, -, hmin, -⟩ := hp
    have hμ : extAttR p.1 p.2 0 (inn p.2) = true := by simp [extAttR, hG.1]
    obtain ⟨h0, hle⟩ := minPart_spec hμ
    refine Prod.ext ?_ ?_
    · funext i j
      simp [restrictR, extAttR]
    · simp only [extAttR, prA_zero, prA_inn] at h0
      exact le_antisymm (hle _ hμ) (hmin _ (by rw [hG.2.1]; exact h0))

private theorem card_bellPairs (s : ℕ) (k : ℤ) :
    ((((symmetricBellDiagrams (s + 1)) ×ˢ (univ : Finset (Fin (s + 1)))).filter
        fun p => ((blocks p.1).card : ℤ) = k + 1 ∧ IsMin p.1 p.2 ∧ (p.2 : ℕ) ≠ 0).card : ℤ) =
      k * symmetricBellCount (s + 1) k := by
  rw [card_filter, sum_product, symmetricBellCount, card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hG := mem_symBell.mp hr
  have hb : ((blocks r).card : ℤ) =
      1 + ∑ μ : Fin (s + 1), if IsMin r μ ∧ (μ : ℕ) ≠ 0 then (1 : ℤ) else 0 := by
    rw [card_blocks hG.1 hG.2.1 hG.2.2.1, ← add_sum_erase _ _ (mem_univ 0),
      ← add_sum_erase _ _ (mem_univ 0)]
    have h1 : ∑ μ ∈ univ.erase (0 : Fin (s + 1)),
        (if IsMin r μ ∧ (μ : ℕ) ≠ 0 then (1 : ℤ) else 0) =
        ∑ μ ∈ univ.erase (0 : Fin (s + 1)), (if IsMin r μ then 1 else 0) := by
      refine sum_congr rfl fun μ hμ => ?_
      have : (μ : ℕ) ≠ 0 := fun h => ne_of_mem_erase hμ (Fin.ext h)
      simp [this]
    have h0 : IsMin r 0 := fun y _ => Fin.zero_le _
    rw [h1]; push_cast; simp [h0]
  by_cases hk : ((blocks r).card : ℤ) = k + 1
  · have : (∑ μ : Fin (s + 1),
        if ((blocks r).card : ℤ) = k + 1 ∧ IsMin r μ ∧ (μ : ℕ) ≠ 0 then (1 : ℤ) else 0) =
        ∑ μ : Fin (s + 1), if IsMin r μ ∧ (μ : ℕ) ≠ 0 then (1 : ℤ) else 0 :=
      sum_congr rfl fun μ _ => by simp [hk]
    rw [this]
    simp only [hk, ↓reduceIte, mul_one]
    linarith
  · simp [hk]

end BellArc

private theorem symmetricBellCount_rec' (s : ℕ) (k : ℤ) :
    (symmetricBellCount (s + 1 + 1 + 1) k : ℤ) = k * symmetricBellCount (s + 1) k +
      symmetricBellCount (s + 1) (k - 1) + symmetricBellCount (s + 1) (k - 2) := by
  have h1 := card_filter_add_card_filter_not
    (s := (symmetricBellDiagrams (s + 1 + 1 + 1)).filter
      fun r => ((blocks r).card : ℤ) = k + 1) (fun r => ∀ i, r 0 (inn i) = false)
  have h2 := card_filter_add_card_filter_not
    (s := ((symmetricBellDiagrams (s + 1 + 1 + 1)).filter
      fun r => ((blocks r).card : ℤ) = k + 1).filter fun r => ∀ i, r 0 (inn i) = false)
    (fun r => r 0 (Fin.last (s + 1 + 1)) = true)
  simp only [filter_filter] at h1 h2
  rw [symmetricBellCount, ← h1, ← h2, card_bellFree, card_bellPair _ (by omega), card_bellArc]
  push_cast
  rw [card_bellPairs]
  ring

/-- **Component recurrence for symmetric arc diagrams of Bell type.** For every natural number
`n ≥ 3` and every integer `k`, `A(n,k) = k A(n-2,k) + A(n-2,k-1) + A(n-2,k-2)`, where
`A = symmetricBellCount`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Theorem 5.1. -/
theorem symmetricBellCount_recurrence (n : ℕ) (hn : 3 ≤ n) (k : ℤ) :
    (symmetricBellCount n k : ℤ) = k * symmetricBellCount (n - 2) k +
      symmetricBellCount (n - 2) (k - 1) + symmetricBellCount (n - 2) (k - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  rw [show s + 1 + 1 + 1 - 2 = s + 1 by omega]
  exact symmetricBellCount_rec' s k

private theorem one_le_card_blocks {n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin n → Bool) :
    1 ≤ (blocks r).card :=
  card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ ⟨0, hn⟩)⟩

private theorem card_blocks_le {n : ℕ} (r : Fin n → Fin n → Bool) : (blocks r).card ≤ n :=
  card_image_le.trans (by simp)

private theorem iso_le {n : ℕ} (σ : Fin n → Fin n) : isolatedNodes σ ≤ n :=
  (card_filter_le _ _).trans (by simp)

/-- **Range of the component index.** For every natural number `n ≥ 1` and every integer `k`
with `k < 0` or `n ≤ k`, `symmetricBellCount n k = 0`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (the triangle `A(n,k)`, `0 ≤ k ≤ n - 1`). -/
theorem symmetricBellCount_eq_zero {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : k < 0 ∨ (n : ℤ) ≤ k) :
    symmetricBellCount n k = 0 := by
  rw [symmetricBellCount, card_eq_zero, filter_eq_empty_iff]
  intro r _ h
  have h1 := one_le_card_blocks hn r
  have h2 := card_blocks_le r
  omega

/-- **Range of the isolated-node index.** For every natural number `n` and every integer `k`
with `k < 0` or `n < k`, `crossingCount n k = 0`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Theorem 3.2 (`P(n,k) = 0` if `k < 0` or `k > n`). -/
theorem crossingCount_eq_zero {n : ℕ} {k : ℤ} (hk : k < 0 ∨ (n : ℤ) < k) :
    crossingCount n k = 0 := by
  rw [crossingCount, card_eq_zero, filter_eq_empty_iff]
  intro σ _ h
  have := iso_le σ
  omega

/-- **Range of the isolated-node index, symmetric case.** For every natural number `n` and
every integer `k` with `k < 0` or `n < k`, `symmetricCrossingCount n k = 0`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Theorem 3.4 (`Q(2n,k) = 0` if `k < 0` or `k > 2n`). -/
theorem symmetricCrossingCount_eq_zero {n : ℕ} {k : ℤ} (hk : k < 0 ∨ (n : ℤ) < k) :
    symmetricCrossingCount n k = 0 := by
  rw [symmetricCrossingCount, card_eq_zero, filter_eq_empty_iff]
  intro σ _ h
  have := iso_le σ
  omega

/-- **Arc diagrams with crossings, total count.** For every natural number `n`,
`P_n = ∑_{k=0}^{n} P(n,k)`, where `P_n = crossingTotal n` and `P = crossingCount`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (`P_n = ∑_{k=0}^n P(n,k)`). -/
theorem crossingTotal_eq_sum (n : ℕ) :
    crossingTotal n = ∑ k ∈ range (n + 1), crossingCount n k := by
  rw [crossingTotal, card_eq_sum_card_fiberwise (f := isolatedNodes) (t := range (n + 1))
    fun σ _ => mem_range.mpr (Nat.lt_succ_of_le (iso_le σ))]
  refine sum_congr rfl fun k _ => ?_
  rw [crossingCount]
  congr 1
  exact filter_congr fun σ _ => by omega

/-- **Symmetric arc diagrams with crossings, total count.** For every natural number `n`,
`Q_n = ∑_{k=0}^{n} Q(n,k)`, where `Q_n = symmetricCrossingTotal n` and
`Q = symmetricCrossingCount`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (the sum defining `Q_n`). -/
theorem symmetricCrossingTotal_eq_sum (n : ℕ) :
    symmetricCrossingTotal n = ∑ k ∈ range (n + 1), symmetricCrossingCount n k := by
  rw [symmetricCrossingTotal, card_eq_sum_card_fiberwise (f := isolatedNodes)
    (t := range (n + 1)) fun σ _ => mem_range.mpr (Nat.lt_succ_of_le (iso_le σ))]
  refine sum_congr rfl fun k _ => ?_
  rw [symmetricCrossingCount]
  congr 1
  exact filter_congr fun σ _ => by omega

/-- **Symmetric arc diagrams of Bell type, total count.** For every natural number `n ≥ 1`,
`A_n = ∑_{k=0}^{n-1} A(n,k)`, where `A_n = symmetricBellTotal n` and
`A = symmetricBellCount`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (`A_n = ∑_{k=0}^{n-1} A(n,k)`). -/
theorem symmetricBellTotal_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    symmetricBellTotal n = ∑ k ∈ range n, symmetricBellCount n k := by
  rw [symmetricBellTotal, card_eq_sum_card_fiberwise (f := fun r => (blocks r).card - 1)
    (t := range n) fun r _ => by
      have := one_le_card_blocks hn r
      have := card_blocks_le r
      exact mem_range.mpr (by dsimp only; omega)]
  refine sum_congr rfl fun k _ => ?_
  rw [symmetricBellCount]
  congr 1
  refine filter_congr fun r _ => ?_
  have := one_le_card_blocks hn r
  omega

private theorem symmetricBellCount_one_zero' : symmetricBellCount 1 0 = 1 := by decide

private theorem symmetricBellCount_two_zero' : symmetricBellCount 2 0 = 0 := by decide

private theorem symmetricBellCount_two_one' : symmetricBellCount 2 1 = 1 := by decide

/-- **No symmetric Bell-type diagram with a single block.** For every natural number `n ≥ 2`,
`symmetricBellCount n 0 = 0`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (`A(n,0) = 0` for `n > 1`). -/
theorem symmetricBellCount_zero (n : ℕ) (hn : 2 ≤ n) : symmetricBellCount n 0 = 0 := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · exact symmetricBellCount_two_zero'
  · have h := symmetricBellCount_recurrence n h3 0
    rw [symmetricBellCount_eq_zero (n := n - 2) (k := 0 - 1) (by omega) (Or.inl (by omega)),
      symmetricBellCount_eq_zero (n := n - 2) (k := 0 - 2) (by omega) (Or.inl (by omega))] at h
    simpa using h

/-- **Unique symmetric Bell-type diagram with two blocks.** For every natural number `n ≥ 2`,
`symmetricBellCount n 1 = 1`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (`A(n,1) = 1` for `n > 1`). -/
theorem symmetricBellCount_one (n : ℕ) (hn : 2 ≤ n) : symmetricBellCount n 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
    · exact symmetricBellCount_two_one'
    · have h := symmetricBellCount_recurrence 3 le_rfl 1
      rw [show (3 : ℕ) - 2 = 1 by omega, show (1 : ℤ) - 1 = 0 by omega,
        show (1 : ℤ) - 2 = -1 by omega, symmetricBellCount_one_zero',
        symmetricBellCount_eq_zero (n := 1) (k := 1) le_rfl (Or.inr (by omega)),
        symmetricBellCount_eq_zero (n := 1) (k := -1) le_rfl (Or.inl (by omega))] at h
      simpa using h
    · have h := symmetricBellCount_recurrence n (by omega) 1
      rw [show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) - 2 = -1 by omega,
        ih (n - 2) (by omega) (by omega), symmetricBellCount_zero (n - 2) (by omega),
        symmetricBellCount_eq_zero (n := n - 2) (k := -1) (by omega) (Or.inl (by omega))] at h
      simpa using h

/-- **Unique symmetric Bell-type diagram of singleton blocks.** For every natural number
`n ≥ 1`, `symmetricBellCount n (n - 1) = 1`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (`A(n,n-1) = 1`). -/
theorem symmetricBellCount_sub_one (n : ℕ) (hn : 1 ≤ n) :
    symmetricBellCount n ((n : ℤ) - 1) = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
    · rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega]; exact symmetricBellCount_one_zero'
    · rw [show ((2 : ℕ) : ℤ) - 1 = 1 by omega]; exact symmetricBellCount_two_one'
    · have h := symmetricBellCount_recurrence n h3 ((n : ℤ) - 1)
      rw [symmetricBellCount_eq_zero (n := n - 2) (k := (n : ℤ) - 1) (by omega)
          (Or.inr (by omega)),
        symmetricBellCount_eq_zero (n := n - 2) (k := (n : ℤ) - 1 - 1) (by omega)
          (Or.inr (by omega)),
        show (n : ℤ) - 1 - 2 = ((n - 2 : ℕ) : ℤ) - 1 by omega,
        ih (n - 2) (by omega) (by omega)] at h
      simpa using h

/-- **Symmetric Bell-type diagrams with one two-node block.** For every natural number
`n ≥ 2`, `symmetricBellCount n (n - 2) = (n - 1) / 2` (natural-number division, that is,
`⌊(n - 1)/2⌋`).

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5 (`A(n,n-2) = ⌊(n-1)/2⌋` for `n > 1`). -/
theorem symmetricBellCount_sub_two (n : ℕ) (hn : 2 ≤ n) :
    symmetricBellCount n ((n : ℤ) - 2) = (n - 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
    · rw [show ((2 : ℕ) : ℤ) - 2 = 0 by omega, symmetricBellCount_two_zero']
    · rw [show ((3 : ℕ) : ℤ) - 2 = 1 by omega, symmetricBellCount_one 3 (by omega)]
    · have h := symmetricBellCount_recurrence n (by omega) ((n : ℤ) - 2)
      rw [symmetricBellCount_eq_zero (n := n - 2) (k := (n : ℤ) - 2) (by omega)
          (Or.inr (by omega)),
        show (n : ℤ) - 2 - 1 = ((n - 2 : ℕ) : ℤ) - 1 by omega,
        symmetricBellCount_sub_one (n - 2) (by omega),
        show (n : ℤ) - 2 - 2 = ((n - 2 : ℕ) : ℤ) - 2 by omega,
        ih (n - 2) (by omega) (by omega)] at h
      push_cast at h
      omega

end ArcDiagram
end MetaMathlibExt
