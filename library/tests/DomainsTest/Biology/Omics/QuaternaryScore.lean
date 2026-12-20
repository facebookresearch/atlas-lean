/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.QuaternaryScore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Quaternary null examples

The fixtures `DomainsTest.Biology.QuaternaryScore.prediction` and
`DomainsTest.Biology.QuaternaryScore.table` exercise labeling counts, table fibers,
table mass, normalization, and inclusive score tails.
`DomainsTest.Biology.QuaternaryScore.unsignedTable` exercises enrichment and pooling;
`DomainsTest.Biology.QuaternaryScore.signedTable` exercises correctness.
`DomainsTest.Biology.QuaternaryScore.specs` and
`DomainsTest.Biology.QuaternaryScore.enumeration_member` supply enumeration checks in all four
dimensions.
The unsigned distribution is checked at every supported score and above its support.

Source: C. T. Fakhry, P. Choudhary, A. Gutteridge, B. Sidders, P. Chen, D. Ziemek,
and K. Zarringhalam, "Interpreting transcriptional changes using causal graphs: new methods
and their practical utility on public networks", BMC Bioinformatics (2016), Methods,
"Approach", Eqs. (1)–(6) and Table 1, https://doi.org/10.1186/s12859-016-1181-8.
-/

namespace DomainsTest.Biology.QuaternaryScore

open Finset MeasureTheory ProbabilityTheory WantedExt.Biology.QuaternaryScoreWanted

private lemma enumeration_member (r c N : ℕ) (q : Fin (r + 1) → ℕ)
    (n : Fin (c + 1) → ℕ) (hs : EnumerationSpec r c)
    (hq : ∑ a, q a = N) (hn : ∑ b, n b = N)
    (t : Matrix (Fin (r + 1)) (Fin (c + 1)) ℕ) (ht : HasMargins (r + 1) (c + 1) t q n) :
    t ∈ enumerateTables N r c q n := (hs N q n hq hn).1 t |>.mp ht

private def prediction : Fin 6 → Fin 4 := ![0, 1, 2, 2, 3, 3]

private def table : Matrix (Fin 4) (Fin 3) ℕ :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1], ![0, 1, 1]]

example : (labelings 6 ![2, 2, 2]).card = 90 ∧
    IsProbabilityMeasure (labelingLaw 6 ![2, 2, 2]) ∧
    (labelingLaw 6 ![2, 2, 2]).real {o | contingencyTable 6 4 3 prediction o = table} = 2 / 45 ∧
    (∑ t ∈ enumerateTables 6 3 2 ![1, 1, 2, 2] ![2, 2, 2], tableMass ![2, 2, 2] t) = 1 ∧
    (labelingLaw 6 ![2, 2, 2]).real {o |
      3 ≤ quaternaryScore (contingencyTable 6 4 3 prediction o)} =
      ∑ t ∈ (enumerateTables 6 3 2 ![1, 1, 2, 2] ![2, 2, 2]).filter
        (fun t => 3 ≤ quaternaryScore t), tableMass ![2, 2, 2] t := by
  classical
  have h := quaternary_null 6 prediction ![1, 1, 2, 2] ![2, 2, 2] (by decide) (by decide)
  rcases h with ⟨_, hc, hp, _, _, hm, hn, ht, _⟩
  have htable : HasMargins 4 3 table ![1, 1, 2, 2] ![2, 2, 2] := by
    unfold HasMargins table
    decide
  refine ⟨?_, hp, ?_, hn, ht quaternaryScore 3⟩
  · norm_num [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial] at hc
    exact hc
  · rw [hm table htable]
    norm_num [tableMass, table, Nat.multinomial, Fin.prod_univ_four,
      Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]

example (N : ℕ) (hN : N = 6) (p : Fin N → Fin 4)
    (hp : ∀ a, (univ.filter fun g => p g = a).card = ![1, 1, 2, 2] a) :
    ((labelings N ![2, 2, 2]).filter fun o => contingencyTable N 4 3 p o = table).card = 4 := by
  classical
  have h := quaternary_null N p ![1, 1, 2, 2] ![2, 2, 2] hp (by rw [hN]; decide)
  rcases h with ⟨_, _, _, _, hf, _, _, _, _, _, _, _, _, hen⟩
  have ht : HasMargins 4 3 table ![1, 1, 2, 2] ![2, 2, 2] := by
    unfold HasMargins table
    decide
  have hmember := enumeration_member 3 2 N ![1, 1, 2, 2] ![2, 2, 2] hen
    (by rw [hN]; decide) (by rw [hN]; decide) table ht
  have he := hf table hmember
  norm_num [table, Nat.multinomial, Fin.prod_univ_four, Fin.sum_univ_three,
    Fin.prod_univ_three, Nat.factorial] at he
  exact he

private def unsignedTable : Matrix (Fin 4) (Fin 3) ℕ :=
  ![![0, 0, 0], ![0, 0, 0], ![1, 1, 1], ![1, 0, 2]]

example :
    (∀ k : Fin 4, (labelingLaw 6 ![2, 1, 3]).real {o |
      enrichmentScore (contingencyTable 6 4 3 ![2, 2, 2, 3, 3, 3] o) = k.val} =
        ![(1 / 20 : ℝ), 9 / 20, 9 / 20, 1 / 20] k) ∧
    (labelingLaw 6 ![2, 1, 3]).real {o |
      enrichmentScore (contingencyTable 6 4 3 ![2, 2, 2, 3, 3, 3] o) = 4} = 0 ∧
    quaternaryScore unsignedTable = (enrichmentScore unsignedTable : ℤ) ∧
    HasMargins 2 2 (pooledTable unsignedTable) ![3, 3] ![3, 3] := by
  classical
  have h := quaternary_null 6 ![2, 2, 2, 3, 3, 3] ![0, 0, 3, 3] ![2, 1, 3]
    (by decide) (by decide)
  rcases h with ⟨_, _, _, _, _, _, _, _, hu, _⟩
  rcases hu rfl rfl with ⟨hs, hh, _, hp⟩
  have ht : HasMargins 4 3 unsignedTable ![0, 0, 3, 3] ![2, 1, 3] := by
    unfold HasMargins unsignedTable
    decide
  refine ⟨?_, ?_, hs unsignedTable ht, hp unsignedTable ht⟩
  · intro k
    fin_cases k <;> rw [hh] <;> norm_num [hypergeometricReal, Nat.choose]
  · rw [hh]
    norm_num [hypergeometricReal, Nat.choose]

private def signedTable : Matrix (Fin 4) (Fin 3) ℕ :=
  ![![1, 1, 0], ![0, 1, 1], ![0, 0, 0], ![1, 0, 1]]

example : quaternaryScore signedTable = correctnessScore signedTable ∧
    correctnessScore signedTable = 1 := by
  classical
  have h := quaternary_null 6 ![0, 0, 1, 1, 3, 3] ![2, 2, 0, 2] ![2, 2, 2]
    (by decide) (by decide)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hs, _⟩
  refine ⟨hs rfl signedTable (by unfold HasMargins signedTable; decide), ?_⟩
  norm_num [correctnessScore, signedTable]

private lemma specs : EnumerationSpec 1 1 ∧ EnumerationSpec 1 2 ∧
    EnumerationSpec 2 2 ∧ EnumerationSpec 3 2 := by
  classical
  have h := quaternary_null 6 prediction ![1, 1, 2, 2] ![2, 2, 2] (by decide) (by decide)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, he⟩
  exact he

example (N : ℕ) (hN : N = 6) :
    ![![1, 2], ![2, 1]] ∈ enumerateTables N 1 1 ![3, 3] ![3, 3] ∧
    completeTable 1 1 ![3, 3] ![3, 3] ![![1]] = ![![1, 2], ![2, 1]] := by
  classical
  let t : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 2], ![2, 1]]
  have ht : HasMargins 2 2 t ![3, 3] ![3, 3] := by unfold HasMargins t; decide
  have hspec := specs.1
  unfold EnumerationSpec at hspec
  have h := hspec N ![3, 3] ![3, 3] (by rw [hN]; decide) (by rw [hN]; decide)
  have hb : (fun a : Fin 1 => fun b : Fin 1 => t a.castSucc b.castSucc) = ![![1]] := by
    funext a b
    fin_cases a; fin_cases b; rfl
  have he := h.2 t ht
  rw [hb] at he
  constructor
  · change t ∈ _
    exact enumeration_member 1 1 N ![3, 3] ![3, 3] hspec
      (by rw [hN]; decide) (by rw [hN]; decide) t ht
  · exact he

example (N : ℕ) (hN : N = 5) :
    ![![1, 1, 0], ![0, 1, 2]] ∈ enumerateTables N 1 2 ![2, 3] ![1, 2, 2] ∧
    completeTable 1 2 ![2, 3] ![1, 2, 2] ![![1, 1]] = ![![1, 1, 0], ![0, 1, 2]] := by
  classical
  let t : Matrix (Fin 2) (Fin 3) ℕ := ![![1, 1, 0], ![0, 1, 2]]
  have ht : HasMargins 2 3 t ![2, 3] ![1, 2, 2] := by unfold HasMargins t; decide
  have hspec := specs.2.1
  unfold EnumerationSpec at hspec
  have h := hspec N ![2, 3] ![1, 2, 2] (by rw [hN]; decide) (by rw [hN]; decide)
  have hb : (fun a : Fin 1 => fun b : Fin 2 => t a.castSucc b.castSucc) = ![![1, 1]] := by
    funext a b
    fin_cases a; fin_cases b <;> rfl
  have he := h.2 t ht
  rw [hb] at he
  constructor
  · change t ∈ _
    exact enumeration_member 1 2 N ![2, 3] ![1, 2, 2] hspec
      (by rw [hN]; decide) (by rw [hN]; decide) t ht
  · exact he

example (N : ℕ) (hN : N = 6) :
    ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] ∈ enumerateTables N 2 2 ![2, 2, 2] ![2, 2, 2] ∧
    completeTable 2 2 ![2, 2, 2] ![2, 2, 2] ![![1, 1], ![0, 1]] =
      ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] := by
  classical
  let t : Matrix (Fin 3) (Fin 3) ℕ := ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]
  have ht : HasMargins 3 3 t ![2, 2, 2] ![2, 2, 2] := by unfold HasMargins t; decide
  have hspec := specs.2.2.1
  unfold EnumerationSpec at hspec
  have h := hspec N ![2, 2, 2] ![2, 2, 2] (by rw [hN]; decide) (by rw [hN]; decide)
  have hb : (fun a : Fin 2 => fun b : Fin 2 => t a.castSucc b.castSucc) =
      ![![1, 1], ![0, 1]] := by
    funext a b
    fin_cases a <;> fin_cases b <;> rfl
  have he := h.2 t ht
  rw [hb] at he
  constructor
  · change t ∈ _
    exact enumeration_member 2 2 N ![2, 2, 2] ![2, 2, 2] hspec
      (by rw [hN]; decide) (by rw [hN]; decide) t ht
  · exact he

example (N : ℕ) (hN : N = 6) : table ∈ enumerateTables N 3 2 ![1, 1, 2, 2] ![2, 2, 2] ∧
    completeTable 3 2 ![1, 1, 2, 2] ![2, 2, 2] ![![1, 0], ![0, 1], ![1, 0]] = table := by
  classical
  have ht : HasMargins 4 3 table ![1, 1, 2, 2] ![2, 2, 2] := by unfold HasMargins table; decide
  have hspec := specs.2.2.2
  unfold EnumerationSpec at hspec
  have h := hspec N ![1, 1, 2, 2] ![2, 2, 2] (by rw [hN]; decide) (by rw [hN]; decide)
  have hb : (fun a : Fin 3 => fun b : Fin 2 => table a.castSucc b.castSucc) =
      ![![1, 0], ![0, 1], ![1, 0]] := by
    funext a b
    fin_cases a <;> fin_cases b <;> rfl
  have he := h.2 table ht
  rw [hb] at he
  exact ⟨enumeration_member 3 2 N ![1, 1, 2, 2] ![2, 2, 2] hspec
    (by rw [hN]; decide) (by rw [hN]; decide) table ht, he⟩

end DomainsTest.Biology.QuaternaryScore
