/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.ModalTablesAtMostTwoModalTables

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for modal tables in a fixed-score class

The class with margins `(6, 6, 8)` has four tables and two adjacent interior modes.
The examples exercise every clause of
`WantedExt.Biology.ModalTablesWanted.atMostTwo_modal_tables`, as well as a unique interior
mode and an empty class.
`DomainsTest.Biology.Omics.ModalTablesAtMostTwoModalTables.empty_class_unimodal`
checks unimodality for the empty class.

Source: C. T. Fakhry, P. Choudhary, A. Gutteridge, B. Sidders, P. Chen, D. Ziemek,
and K. Zarringhalam, "Interpreting transcriptional changes using causal graphs: new methods
and their practical utility on public networks", BMC Bioinformatics (2016), Methods,
"Model", Definitions 1-2, Theorem 1 and Eqs. (9)-(10),
https://doi.org/10.1186/s12859-016-1181-8.
-/

namespace DomainsTest.Biology.Omics.ModalTablesAtMostTwoModalTables

open WantedExt.Biology.ModalTablesWanted WantedExt.Biology.QuaternaryScoreWanted
  Domains.Biology.Omics.ModalTables

private def margins : Fin 3 → ℕ := ![6, 6, 8]

private def family (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℕ :=
  ![![1, 3 - k.val, 2 + k.val], ![k.val, 1, 5 - k.val], ![5 - k.val, 2 + k.val, 1]]

private lemma family_mem (k : Fin 4) : family k ∈ fixedScoreClass margins margins (-1) 1 1 := by
  fin_cases k <;>
    norm_num [fixedScoreClass, HasMargins, Fin.sum_univ_three, correctnessScore3, family, margins]
  all_goals refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals first | (intro i; fin_cases i <;> norm_num) | norm_num

private lemma family_index (k : Fin 4) : family k 1 0 = k.val := by
  simp [family]

private lemma family_weight (k : Fin 4) :
    tableProb3 (family k) = if k = 1 ∨ k = 2 then 1 / 41472 else 1 / 345600 := by
  fin_cases k <;> norm_num [tableProb3, Fin.prod_univ_three, family]

private lemma family_exhaustive (t : Matrix (Fin 3) (Fin 3) ℕ)
    (ht : t ∈ fixedScoreClass margins margins (-1) 1 1) :
    ∃ k : Fin 4, t = family k := by
  have hs := ht.2.1
  have h0 := ht.2.2.1
  have h1 := ht.2.2.2
  simp only [correctnessScore3] at hs
  have hk : t 1 0 < 4 := by omega
  let k : Fin 4 := ⟨t 1 0, hk⟩
  refine ⟨k, ?_⟩
  apply (atMostTwo_modal_tables margins margins (-1) 1 1).2.1 t ht (family k) (family_mem k)
  simp [family_index, k]

private lemma family_mode (k : Fin 4) (hk : k = 1 ∨ k = 2)
    (t : Matrix (Fin 3) (Fin 3) ℕ) (ht : t ∈ fixedScoreClass margins margins (-1) 1 1) :
    tableProb3 t ≤ tableProb3 (family k) := by
  obtain ⟨j, rfl⟩ := family_exhaustive t ht
  rw [family_weight, family_weight]
  simp only [hk, ite_true]
  split_ifs <;> norm_num

example : sigma1 (family 2) ∈ fixedScoreClass margins margins (-1) 1 1 ∧
    sigma1 (family 2) 1 0 + 1 = family 2 1 0 := by
  apply (atMostTwo_modal_tables margins margins (-1) 1 1).1 (family 2) (family_mem 2)
  all_goals norm_num [family]

example (t : Matrix (Fin 3) (Fin 3) ℕ)
    (ht : t ∈ fixedScoreClass margins margins (-1) 1 1) (hi : t 1 0 = 1) :
    t = family 1 := by
  apply (atMostTwo_modal_tables margins margins (-1) 1 1).2.1 t ht (family 1) (family_mem 1)
  simpa [family] using hi

example (k : Fin 4) : ∃ t ∈ fixedScoreClass margins margins (-1) 1 1, t 1 0 = k.val := by
  apply (atMostTwo_modal_tables margins margins (-1) 1 1).2.2.1
    (family 0) (family_mem 0) (family 3) (family_mem 3) k.val
  · simp [family]
  · simpa [family] using (show k.val ≤ 3 by omega)

example : sigma1 (family 2) = family 1 := by
  apply (atMostTwo_modal_tables margins margins (-1) 1 1).2.2.2.1
    (family 2) (family_mem 2) (family 1) (family_mem 1)
  norm_num [family]

example (t : Matrix (Fin 3) (Fin 3) ℕ)
    (ht : t ∈ fixedScoreClass margins margins (-1) 1 1)
    (hp : ∀ u ∈ fixedScoreClass margins margins (-1) 1 1, tableProb3 u ≤ tableProb3 t) :
    t = family 1 ∨ t = family 2 := by
  have h := (atMostTwo_modal_tables margins margins (-1) 1 1).2.2.2.2.1
    t ht (family 1) (family_mem 1) (family 2) (family_mem 2) hp
    (family_mode 1 (Or.inl rfl)) (family_mode 2 (Or.inr rfl))
  rcases h with h | h | h
  · exact Or.inl h
  · have hi := congrArg (fun a => a 1 0) h
    norm_num [family] at hi
  · exact Or.inr h

example : family 1 ≠ family 2 ∧
    (sigma1 (family 1) = family 2 ∨ sigma1 (family 2) = family 1) := by
  have hn : family 1 ≠ family 2 := by
    intro h
    have hi := congrArg (fun a => a 1 0) h
    norm_num [family] at hi
  refine ⟨hn, ?_⟩
  exact (atMostTwo_modal_tables margins margins (-1) 1 1).2.2.2.2.2.1
    (family 1) (family_mem 1) (family 2) (family_mem 2)
    (family_mode 1 (Or.inl rfl)) (family_mode 2 (Or.inr rfl)) hn

example : tableProb3 (family 0) < tableProb3 (family 1) ∧
    tableProb3 (family 1) = tableProb3 (family 2) ∧
    tableProb3 (family 3) < tableProb3 (family 2) := by
  norm_num [family_weight]

example : ∃ m : ℕ,
    (∀ i j : Fin 4, i.val ≤ j.val → j.val ≤ m → tableProb3 (family i) ≤ tableProb3 (family j)) ∧
    (∀ i j : Fin 4, m ≤ i.val → i.val ≤ j.val → tableProb3 (family j) ≤ tableProb3 (family i)) := by
  obtain ⟨m, hi, hd⟩ := (atMostTwo_modal_tables margins margins (-1) 1 1).2.2.2.2.2.2
  refine ⟨m, ?_, ?_⟩
  · intro i j hij hjm
    apply hi (family i) (family_mem i) (family j) (family_mem j)
    · simpa [family] using hij
    · simpa [family] using hjm
  · intro i j hmi hij
    apply hd (family i) (family_mem i) (family j) (family_mem j)
    · simpa [family] using hmi
    · simpa [family] using hij

private def uniqueMargins : Fin 3 → ℕ := ![5, 5, 7]

private def uniqueFamily (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℕ :=
  ![![1, 2 - k.val, 2 + k.val], ![k.val, 1, 4 - k.val], ![4 - k.val, 2 + k.val, 1]]

private lemma uniqueFamily_mem (k : Fin 3) :
    uniqueFamily k ∈ fixedScoreClass uniqueMargins uniqueMargins 0 1 1 := by
  fin_cases k <;>
    norm_num [fixedScoreClass, HasMargins, Fin.sum_univ_three, correctnessScore3,
      uniqueFamily, uniqueMargins]
  all_goals refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals first | (intro i; fin_cases i <;> norm_num) | norm_num

private lemma uniqueFamily_weight (k : Fin 3) :
    tableProb3 (uniqueFamily k) = if k = 1 then 1 / 1296 else 1 / 4608 := by
  fin_cases k <;> norm_num [tableProb3, Fin.prod_univ_three, uniqueFamily]

example (t : Matrix (Fin 3) (Fin 3) ℕ)
    (ht : t ∈ fixedScoreClass uniqueMargins uniqueMargins 0 1 1)
    (hp : tableProb3 (uniqueFamily 1) ≤ tableProb3 t) : t = uniqueFamily 1 := by
  have hs := ht.2.1
  have h0 := ht.2.2.1
  have h1 := ht.2.2.2
  simp only [correctnessScore3] at hs
  have hk : t 1 0 < 3 := by omega
  let k : Fin 3 := ⟨t 1 0, hk⟩
  have he : t = uniqueFamily k := by
    apply (atMostTwo_modal_tables uniqueMargins uniqueMargins 0 1 1).2.1
      t ht (uniqueFamily k) (uniqueFamily_mem k)
    simp [uniqueFamily, k]
  rw [he, uniqueFamily_weight, uniqueFamily_weight] at hp
  have hk1 : k = 1 := by
    by_contra hn
    norm_num [hn] at hp
  exact he.trans (congrArg uniqueFamily hk1)

example : fixedScoreClass (fun _ => 0) (fun _ => 0) 1 0 0 = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  have hs := ht.2.1
  have h0 := ht.2.2.1
  have h1 := ht.2.2.2
  simp only [correctnessScore3] at hs
  omega

/-- Unimodality also holds for the empty fixed-score class. -/
public theorem empty_class_unimodal : ∃ m : ℕ,
    (∀ a ∈ fixedScoreClass (fun _ => 0) (fun _ => 0) 1 0 0,
      ∀ b ∈ fixedScoreClass (fun _ => 0) (fun _ => 0) 1 0 0,
        a 1 0 ≤ b 1 0 → b 1 0 ≤ m → tableProb3 a ≤ tableProb3 b) ∧
    (∀ a ∈ fixedScoreClass (fun _ => 0) (fun _ => 0) 1 0 0,
      ∀ b ∈ fixedScoreClass (fun _ => 0) (fun _ => 0) 1 0 0,
        m ≤ a 1 0 → a 1 0 ≤ b 1 0 → tableProb3 b ≤ tableProb3 a) := by
  exact (atMostTwo_modal_tables (fun _ => 0) (fun _ => 0) 1 0 0).2.2.2.2.2.2

end DomainsTest.Biology.Omics.ModalTablesAtMostTwoModalTables
