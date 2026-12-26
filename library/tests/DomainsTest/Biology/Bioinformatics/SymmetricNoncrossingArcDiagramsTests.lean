/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Bioinformatics.SymmetricNoncrossingArcDiagrams
import Mathlib.Tactic.NormNum

/-! # Tests for symmetric noncrossing arc diagrams enumeration -/

open NoncrossingPartition MetaMathlibExt Cslib.Bioinformatics.RNA.PartitionFunction
open WantedExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagramsWanted

private abbrev symEnum := @symmetricArcDiagram_enumeration

private lemma bot3_block (i : Fin 3) :
    NoncrossingPartition.block
      ⟨⊥, NoncrossingPartition.isNoncrossing_of_le_three (by decide) ⊥⟩ i = {i} := by
  have hm : Finpartition.part (⊥ : SetPartition 3) i ∈ (⊥ : SetPartition 3).parts := by
    rw [Finpartition.part_mem]; exact Finset.mem_univ i
  obtain ⟨a, _, ha⟩ := Finpartition.mem_bot_iff.mp hm
  have hia : i ∈ ({a} : Finset (Fin 3)) := by
    rw [ha, Finpartition.mem_part_self]; exact Finset.mem_univ i
  rw [Finset.mem_singleton] at hia
  change Finpartition.part (⊥ : SetPartition 3) i = {i}
  rw [← ha, hia]

-- Clause 1: trivial partition on `n = 0` and symmetric matching on `n = 3`.
example :
    ∃ e : {P : NoncrossingPartition 0 // P.IsMatching ∧ P.SeparatesAdjacent} ≃
        {σ : Fin 0 → Fin 0 // σ ∈ ArcDiagram.crossingDiagrams 0 ∧
          ¬ ∃ a b c d : Fin 0, a < b ∧ b < c ∧ c < d ∧
            σ c < σ d ∧ σ d < σ a ∧ σ a < σ b},
      ∀ P, (∀ i, P.1.block i = {i, (e P).1 i}) ∧
        (P.1.IsSymmetric ↔ (e P).1 ∈ ArcDiagram.symmetricCrossingDiagrams 0) :=
  symEnum.1 0

example :
    ∃ σ ∈ ArcDiagram.symmetricCrossingDiagrams 3,
      ∀ i, ({i} : Finset (Fin 3)) = {i, σ i} := by
  obtain ⟨e, he⟩ := symEnum.1 3
  let bot3 : {P : NoncrossingPartition 3 // P.IsMatching ∧ P.SeparatesAdjacent} :=
    ⟨⟨⊥, NoncrossingPartition.isNoncrossing_of_le_three (by decide) ⊥⟩,
      fun i => by rw [bot3_block i]; simp,
      fun i hi hval => by simp only [bot3_block, Finset.mem_singleton]; intro h; subst h; omega⟩
  have hsym : bot3.1.IsSymmetric := fun i j => by
    simp [bot3, bot3_block]
  refine ⟨(e bot3).1, (he bot3).2.mp hsym, fun i => ?_⟩
  simpa [bot3, bot3_block] using (he bot3).1 i

-- Clause 2: small values S_0..S_7, Waterman recursion, and watermanNumber equality.
example :
    (List.range 7).map (fun n => secondaryStructureCount (n + 1)) = [1, 1, 2, 4, 8, 17, 37] :=
  symEnum.2.1

example :
    secondaryStructureCount 0 = 1 ∧ secondaryStructureCount 1 = 1 ∧
      secondaryStructureCount 2 = 1 ∧ secondaryStructureCount 5 = watermanNumber 1 5 :=
  ⟨symEnum.2.2.1, symEnum.2.2.2.1, symEnum.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.1 5⟩

example :
    secondaryStructureCount 8 = secondaryStructureCount 7 +
      ∑ j ∈ Finset.Icc 3 8,
        secondaryStructureCount (j - 2) * secondaryStructureCount (8 - j) := by
  have step : ∀ (S : ℕ → ℕ),
      (∀ n, 3 ≤ n → S n = S (n - 1) + ∑ j ∈ Finset.Icc 3 n, S (j - 2) * S (n - j)) →
      S 8 = S 7 + ∑ j ∈ Finset.Icc 3 8, S (j - 2) * S (8 - j) := fun S hS => by
    have h8 := hS 8 (by decide)
    rwa [show 8 - 1 = 7 from rfl] at h8
  exact step secondaryStructureCount symEnum.2.2.2.2.2.1

-- Clauses 3 and 4: values R_1..R_10 and Theorem 2.2 recursion at n = 6.
example :
    (List.range 10).map (fun n => symmetricSecondaryStructureCount (n + 1)) =
      [1, 1, 2, 2, 4, 5, 9, 12, 21, 29] :=
  symEnum.2.2.2.2.2.2.2.1

example :
    symmetricSecondaryStructureCount 6 = 2 * symmetricSecondaryStructureCount 4 +
      secondaryStructureCount 1 * symmetricSecondaryStructureCount 0 := by
  have step : ∀ (S R : ℕ → ℕ),
      (∀ n, 6 ≤ n →
        R n = 2 * R (n - 2) + ∑ j ∈ Finset.Icc 3 (n / 2), S (j - 2) * R (n - 2 * j)) →
      R 6 = 2 * R 4 + S 1 * R 0 := fun S R hR => by
    have h6 := hR 6 (by decide)
    have hIcc : (Finset.Icc 3 (6 / 2) : Finset ℕ) = {3} := by decide
    rw [hIcc, Finset.sum_singleton] at h6
    simpa using h6
  exact step secondaryStructureCount symmetricSecondaryStructureCount
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

-- Clause 5: Proposition 2.4 at n = 3 (R_7 = R_6 + R_5 and R_6 = R_5 + R_4 - S_2).
example :
    symmetricSecondaryStructureCount 7 =
      symmetricSecondaryStructureCount 6 + symmetricSecondaryStructureCount 5 ∧
    (symmetricSecondaryStructureCount 6 : ℤ) =
      symmetricSecondaryStructureCount 5 + symmetricSecondaryStructureCount 4 -
        secondaryStructureCount 2 := by
  have step : ∀ (S R : ℕ → ℕ),
      (∀ n, 1 ≤ n → R (2 * n + 1) = R (2 * n) + R (2 * n - 1) ∧
        (R (2 * n) : ℤ) = R (2 * n - 1) + R (2 * n - 2) - S (n - 1)) →
      R 7 = R 6 + R 5 ∧ (R 6 : ℤ) = R 5 + R 4 - S 2 := fun S R h => by
    simpa using h 3 (by decide)
  exact step secondaryStructureCount symmetricSecondaryStructureCount
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

-- Clause 6: M_1..M_6, Motzkin number equality, and symmetric Motzkin path correspondence.
example :
    motzkinDiagramCount 1 = 1 ∧ motzkinDiagramCount 2 = 1 ∧
      motzkinDiagramCount 3 = 2 ∧ motzkinDiagramCount 4 = 4 ∧
      motzkinDiagramCount 5 = 9 ∧ motzkinDiagramCount 6 = 21 ∧
      motzkinDiagramCount 4 = motzkinNumber 3 :=
  ⟨symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 3⟩

example :
    ∃ e : {P : NoncrossingPartition 3 // P.SeparatesAdjacent} ≃
        {p : Fin 2 → Fin 3 // IsMotzkinPrefix 2 0 p},
      ∀ P, P.1.IsSymmetric ↔ ∀ i, (e P).1 i.rev = ((e P).1 i).rev :=
  symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2

-- Clause 7: Theorem 4.2 base values L_0..L_4 and L_5 recurrence.
example :
    symmetricMotzkinDiagramCount 0 = 1 ∧ symmetricMotzkinDiagramCount 1 = 1 ∧
      symmetricMotzkinDiagramCount 2 = 1 ∧ symmetricMotzkinDiagramCount 3 = 2 ∧
      symmetricMotzkinDiagramCount 4 = 2 :=
  ⟨symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

example :
    symmetricMotzkinDiagramCount 5 = 2 * symmetricMotzkinDiagramCount 3 +
      motzkinDiagramCount 1 * symmetricMotzkinDiagramCount 1 := by
  have step : ∀ (M L : ℕ → ℕ),
      (∀ n, 4 < n → L n = 2 * L (n - 2) +
        ∑ j ∈ Finset.Icc 3 ((n + 1) / 2), M (j - 2) * L (n + 2 - 2 * j)) →
      L 5 = 2 * L 3 + M 1 * L 1 := fun M L hL => by
    have h5 := hL 5 (by decide)
    have hIcc : (Finset.Icc 3 ((5 + 1) / 2) : Finset ℕ) = {3} := by decide
    rw [hIcc, Finset.sum_singleton] at h5
    simpa using h5
  exact step motzkinDiagramCount symmetricMotzkinDiagramCount
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

-- Clause 8: Theorem 4.4 recurrence for a_k = L_{2k-1} at n = 1, 2, 3.
example :
    symmetricMotzkinDiagramCount 5 = 5 ∧
      symmetricMotzkinDiagramCount 5 =
        motzkinDiagramCount 1 * symmetricMotzkinDiagramCount 3 +
          motzkinDiagramCount 2 * symmetricMotzkinDiagramCount 1 +
          motzkinDiagramCount 3 * 1 := by
  have hm1 : motzkinDiagramCount 1 = 1 :=
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm2 : motzkinDiagramCount 2 = 1 :=
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm3 : motzkinDiagramCount 3 = 2 :=
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl1 : symmetricMotzkinDiagramCount 1 = 1 :=
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl3 : symmetricMotzkinDiagramCount 3 = 2 :=
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have step : ∀ (M L : ℕ → ℕ), M 1 = 1 → M 2 = 1 → M 3 = 2 → L 1 = 1 → L 3 = 2 →
      (let a : ℕ → ℕ := fun k => if k = 0 then 1 else L (2 * k - 1)
        ∀ n, 1 ≤ n → a n = ∑ j ∈ Finset.range n, M (j + 1) * a (n - 1 - j) ∧
          (a (n + 1) : ℤ) = 3 * a n - M n) →
      L 5 = 5 ∧ L 5 = M 1 * L 3 + M 2 * L 1 + M 3 * 1 :=
    fun M L hm1' hm2' hm3' hl1' hl3' hc8 => by
      have h2 := (hc8 2 (by decide)).2
      have h3 := (hc8 3 (by decide)).1
      dsimp only at h2 h3
      norm_num [hm1', hm2', hm3', hl1', hl3'] at h2 h3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
      norm_num [hm1', hm2', hm3', hl1', hl3'] at h3
      rw [hm1', hm2', hm3', hl1', hl3']
      omega
  exact step motzkinDiagramCount symmetricMotzkinDiagramCount hm1 hm2 hm3 hl1 hl3
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

-- Clause 9: Theorem 4.6 base-3 digit sum counts for n = 1, 2, 3.
example :
    symmetricMotzkinDiagramCount 1 = 1 ∧
      symmetricMotzkinDiagramCount 3 = 2 ∧
      symmetricMotzkinDiagramCount 5 = 5 := by
  have step : ∀ (L : ℕ → ℕ),
      (∀ n, 1 ≤ n → L (2 * n - 1) =
        ((Finset.Ico (3 ^ (n - 1)) (3 ^ n)).filter fun k => (Nat.digits 3 k).sum = n).card) →
      L 1 = 1 ∧ L 3 = 2 ∧ L 5 = 5 := fun L hc9 => by
    have h1 := hc9 1 (by decide)
    have h2 := hc9 2 (by decide)
    have h3 := hc9 3 (by decide)
    have hd1 : ((Finset.Ico (3 ^ 0) (3 ^ 1)).filter
        fun k => (Nat.digits 3 k).sum = 1).card = 1 := by decide
    have hd2 : ((Finset.Ico (3 ^ 1) (3 ^ 2)).filter
        fun k => (Nat.digits 3 k).sum = 2).card = 2 := by decide
    have hd3 : ((Finset.Ico (3 ^ 2) (3 ^ 3)).filter
        fun k => (Nat.digits 3 k).sum = 3).card = 5 := by decide
    norm_num at hd1 hd2 hd3 h1 h2 h3
    rw [hd1] at h1; rw [hd2] at h2; rw [hd3] at h3
    omega
  exact step symmetricMotzkinDiagramCount
    symEnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
