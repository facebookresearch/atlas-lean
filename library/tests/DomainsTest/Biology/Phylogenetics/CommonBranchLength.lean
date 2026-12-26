/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CommonBranchLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the common branch length

The test tree is the three-tip caterpillar with arcs `0 → 1`, `0 → 2`, `1 → 3`, `1 → 4` and
weights `1`, `2`, `3`, `4`: tip `2` hangs from the root and the cherry `{3, 4}` from vertex `1`.

* `commonBranchLength` of the samples `{2, 3}` and `{2, 4}` is `w(0, 1) + w(0, 2) = 3`, the weight
  of the arcs that both samples span.
* `expected_commonBranchLength` for two samples of two tips: every arc has `pₑ(2) = 2/3`, so the
  expectation is `(1 + 2 + 3 + 4) · (2/3)² = 40/9`. The same value is computed directly as the
  average of the nine common branch lengths `6, 3, 3, 3, 7, 4, 3, 4, 7`.
-/

namespace DomainsTest.Biology.Phylogenetics.CommonBranchLength

open WantedExt.Biology.CommonBranchLengthWanted
open Domains.Biology.Phylogenetics.CommonBranchLength
open scoped BigOperators

/-- The test tree: arcs `0 → 1`, `0 → 2`, `1 → 3`, `1 → 4`. -/
private def testDigraph : Digraph (Fin 5) where
  Adj u v := (u, v) ∈ [(0, 1), (0, 2), (1, 3), (1, 4)]

private instance : DecidableRel testDigraph.Adj := fun u v => by
  simp only [testDigraph]
  infer_instance

/-- Reachability in the test tree, as an explicit pair list. -/
private def testReachList : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 2), (3, 3), (4, 4)]

private theorem testReach_mem : ∀ {u v : Fin 5},
    Relation.ReflTransGen testDigraph.Adj u v → (u, v) ∈ testReachList := by
  intro u v h
  induction h
  case refl => fin_cases u <;> decide
  case tail b c _ h2 ih =>
    revert ih h2
    fin_cases u <;> fin_cases b <;> fin_cases c <;> decide

private theorem testReach_iff (u v : Fin 5) :
    Relation.ReflTransGen testDigraph.Adj u v ↔ (u, v) ∈ testReachList := by
  refine ⟨testReach_mem, fun h => ?_⟩
  have h01 : testDigraph.Adj 0 1 := by decide
  have h02 : testDigraph.Adj 0 2 := by decide
  have h13 : testDigraph.Adj 1 3 := by decide
  have h14 : testDigraph.Adj 1 4 := by decide
  simp only [testReachList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h02
  · exact (Relation.ReflTransGen.single h01).tail h13
  · exact (Relation.ReflTransGen.single h01).tail h14
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h13
  · exact Relation.ReflTransGen.single h14
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.refl

private theorem testUniqueParent : ∀ v : Fin 5, v ≠ 0 → ∃! u, testDigraph.Adj u v := by
  intro v hv
  have hcard : (Finset.univ.filter fun u => testDigraph.Adj u v).card = 1 := by
    revert v
    decide
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  refine ⟨p, ?_, fun y hy => ?_⟩
  · have hm : p ∈ Finset.univ.filter fun u => testDigraph.Adj u v := by
      rw [hp]
      exact Finset.mem_singleton_self p
    simpa using hm
  · have hm : y ∈ Finset.univ.filter fun u => testDigraph.Adj u v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    rw [hp] at hm
    simpa using hm

private theorem testIsTree : testDigraph.IsRootedTree 0 := by
  rw [Digraph.isRootedTree_iff]
  refine ⟨by decide, testUniqueParent, fun v => (testReach_iff 0 v).mpr ?_⟩
  fin_cases v <;> decide

private theorem testLeaves : testDigraph.leaves = {2, 3, 4} := by decide

/-- Test weights: `1`, `2`, `3`, `4` on the arcs `0 → 1`, `0 → 2`, `1 → 3`, `1 → 4`, and `0`
elsewhere. -/
private def testWeight (e : Fin 5 × Fin 5) : ℝ :=
  if e = (0, 1) then 1 else if e = (0, 2) then 2 else if e = (1, 3) then 3 else
    if e = (1, 4) then 4 else 0

private theorem testWeight_pos : ∀ u v, testDigraph.Adj u v → 0 < testWeight (u, v) := by
  intro u v h
  fin_cases u <;> fin_cases v <;> first | exact absurd h (by decide) | norm_num [testWeight]

private theorem testSampleEdges23 : sampleEdges testDigraph {2, 3} = {(0, 1), (0, 2), (1, 3)} := by
  ext ⟨u, v⟩
  simp only [sampleEdges, Finset.mem_filter, Finset.mem_univ, true_and, testReach_iff]
  fin_cases u <;> fin_cases v <;> decide

private theorem testSampleEdges24 : sampleEdges testDigraph {2, 4} = {(0, 1), (0, 2), (1, 4)} := by
  ext ⟨u, v⟩
  simp only [sampleEdges, Finset.mem_filter, Finset.mem_univ, true_and, testReach_iff]
  fin_cases u <;> fin_cases v <;> decide

private theorem testSampleEdges34 : sampleEdges testDigraph {3, 4} = {(1, 3), (1, 4)} := by
  ext ⟨u, v⟩
  simp only [sampleEdges, Finset.mem_filter, Finset.mem_univ, true_and, testReach_iff]
  fin_cases u <;> fin_cases v <;> decide

/-- The samples `{2, 3}` and `{2, 4}` both span the arcs `0 → 1` and `0 → 2`, so their common
branch length is `1 + 2 = 3`. -/
example (hA : ({2, 3} : Finset (Fin 5)) ⊆ testDigraph.leaves)
    (hB : ({2, 4} : Finset (Fin 5)) ⊆ testDigraph.leaves) (hAn : ({2, 3} : Finset (Fin 5)).Nonempty)
    (hBn : ({2, 4} : Finset (Fin 5)).Nonempty) :
    (commonBranchLength testDigraph 0 testIsTree testWeight testWeight_pos {2, 3} {2, 4} hA hB hAn
      hBn).val = 3 := by
  rw [(commonBranchLength testDigraph 0 testIsTree testWeight testWeight_pos {2, 3} {2, 4} hA hB
    hAn hBn).2, testSampleEdges23, testSampleEdges24]
  have hinter : ({(0, 1), (0, 2), (1, 3)} ∩ {(0, 1), (0, 2), (1, 4)} : Finset (Fin 5 × Fin 5)) =
      {(0, 1), (0, 2)} := by decide
  rw [hinter, Finset.sum_pair (by decide)]
  norm_num [testWeight]

open Classical in
/-- `expected_commonBranchLength` for two samples of two tips: every arc is spanned by two of the
three two-tip samples, so the expected common branch length is `(1 + 2 + 3 + 4) · (2/3)² = 40/9`. -/
example :
    𝔼 A ∈ (testDigraph.leaves.powersetCard 2).attach,
      𝔼 B ∈ (testDigraph.leaves.powersetCard 2).attach,
        (commonBranchLength testDigraph 0 testIsTree testWeight testWeight_pos A B
          (Finset.mem_powersetCard.1 A.2).1 (Finset.mem_powersetCard.1 B.2).1
          (Finset.card_pos.1 (Nat.lt_of_lt_of_eq two_pos (Finset.mem_powersetCard.1 A.2).2.symm))
          (Finset.card_pos.1
            (Nat.lt_of_lt_of_eq two_pos (Finset.mem_powersetCard.1 B.2).2.symm))).val =
      40 / 9 := by
  rw [expected_commonBranchLength testDigraph 0 testIsTree testWeight testWeight_pos two_pos
    (by rw [testLeaves]; decide) two_pos (by rw [testLeaves]; decide)]
  have harcs : Finset.univ.filter (fun e : Fin 5 × Fin 5 => testDigraph.Adj e.1 e.2) =
      {(0, 1), (0, 2), (1, 3), (1, 4)} := by decide
  have hbelow : ∀ v : Fin 5,
      testDigraph.leaves.filter (Relation.ReflTransGen testDigraph.Adj v) =
        ({2, 3, 4} : Finset (Fin 5)).filter fun x => (v, x) ∈ testReachList := by
    intro v
    rw [testLeaves]
    exact Finset.filter_congr fun x _ => testReach_iff v x
  have h1 : (({2, 3, 4} : Finset (Fin 5)).filter fun x => ((1 : Fin 5), x) ∈ testReachList).card =
      2 := by decide
  have h2 : (({2, 3, 4} : Finset (Fin 5)).filter fun x => ((2 : Fin 5), x) ∈ testReachList).card =
      1 := by decide
  have h3 : (({2, 3, 4} : Finset (Fin 5)).filter fun x => ((3 : Fin 5), x) ∈ testReachList).card =
      1 := by decide
  have h4 : (({2, 3, 4} : Finset (Fin 5)).filter fun x => ((4 : Fin 5), x) ∈ testReachList).card =
      1 := by decide
  have hs : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
  rw [harcs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hbelow]
  simp only [testLeaves, h1, h2, h3, h4, hs]
  norm_num [testWeight, Nat.choose]

-- An expectation over the attached set of samples is the expectation over the samples.
private theorem testExpect_attach (P : Finset (Finset (Fin 5))) (F : Finset (Fin 5) → ℝ) :
    𝔼 A ∈ P.attach, F A = 𝔼 A ∈ P, F A := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_attach,
    Finset.sum_attach P F]

/-- The same expectation computed directly from the definition: the two-tip samples `{2, 3}`,
`{2, 4}`, `{3, 4}` span the arc sets `{0 → 1, 0 → 2, 1 → 3}`, `{0 → 1, 0 → 2, 1 → 4}`,
`{1 → 3, 1 → 4}`, so the nine common branch lengths are `6, 3, 3, 3, 7, 4, 3, 4, 7`, with average
`40/9`. -/
example :
    𝔼 A ∈ (testDigraph.leaves.powersetCard 2).attach,
      𝔼 B ∈ (testDigraph.leaves.powersetCard 2).attach,
        (commonBranchLength testDigraph 0 testIsTree testWeight testWeight_pos A B
          (Finset.mem_powersetCard.1 A.2).1 (Finset.mem_powersetCard.1 B.2).1
          (Finset.card_pos.1 (Nat.lt_of_lt_of_eq two_pos (Finset.mem_powersetCard.1 A.2).2.symm))
          (Finset.card_pos.1
            (Nat.lt_of_lt_of_eq two_pos (Finset.mem_powersetCard.1 B.2).2.symm))).val =
      40 / 9 := by
  have hval : ∀ (A B : Finset (Fin 5)) (hA : A ⊆ testDigraph.leaves)
      (hB : B ⊆ testDigraph.leaves) (hAn : A.Nonempty) (hBn : B.Nonempty),
      (commonBranchLength testDigraph 0 testIsTree testWeight testWeight_pos A B hA hB hAn
        hBn).val = ∑ e ∈ sampleEdges testDigraph A ∩ sampleEdges testDigraph B, testWeight e :=
    fun A B hA hB hAn hBn =>
      (commonBranchLength testDigraph 0 testIsTree testWeight testWeight_pos A B hA hB hAn hBn).2
  simp only [hval]
  have hinner : ∀ A : Finset (Fin 5),
      𝔼 B ∈ (testDigraph.leaves.powersetCard 2).attach,
          ∑ e ∈ sampleEdges testDigraph A ∩ sampleEdges testDigraph B, testWeight e =
        𝔼 B ∈ testDigraph.leaves.powersetCard 2,
          ∑ e ∈ sampleEdges testDigraph A ∩ sampleEdges testDigraph B, testWeight e :=
    fun A => testExpect_attach _
      (fun B => ∑ e ∈ sampleEdges testDigraph A ∩ sampleEdges testDigraph B, testWeight e)
  simp only [hinner]
  rw [testExpect_attach _ (fun A => 𝔼 B ∈ testDigraph.leaves.powersetCard 2,
    ∑ e ∈ sampleEdges testDigraph A ∩ sampleEdges testDigraph B, testWeight e)]
  have hP : testDigraph.leaves.powersetCard 2 = {{2, 3}, {2, 4}, {3, 4}} := by
    rw [testLeaves]
    decide
  have hn1 : ({2, 3} : Finset (Fin 5)) ∉ ({{2, 4}, {3, 4}} : Finset (Finset (Fin 5))) := by
    decide
  have hn2 : ({2, 4} : Finset (Fin 5)) ∉ ({{3, 4}} : Finset (Finset (Fin 5))) := by decide
  have hcard : ({{2, 3}, {2, 4}, {3, 4}} : Finset (Finset (Fin 5))).card = 3 := by decide
  have i1 : ({(0, 1), (0, 2), (1, 3)} ∩ {(0, 1), (0, 2), (1, 4)} : Finset (Fin 5 × Fin 5)) =
      {(0, 1), (0, 2)} := by decide
  have i2 : ({(0, 1), (0, 2), (1, 3)} ∩ {(1, 3), (1, 4)} : Finset (Fin 5 × Fin 5)) = {(1, 3)} := by
    decide
  have i3 : ({(0, 1), (0, 2), (1, 4)} ∩ {(0, 1), (0, 2), (1, 3)} : Finset (Fin 5 × Fin 5)) =
      {(0, 1), (0, 2)} := by decide
  have i4 : ({(0, 1), (0, 2), (1, 4)} ∩ {(1, 3), (1, 4)} : Finset (Fin 5 × Fin 5)) = {(1, 4)} := by
    decide
  have i5 : ({(1, 3), (1, 4)} ∩ {(0, 1), (0, 2), (1, 3)} : Finset (Fin 5 × Fin 5)) = {(1, 3)} := by
    decide
  have i6 : ({(1, 3), (1, 4)} ∩ {(0, 1), (0, 2), (1, 4)} : Finset (Fin 5 × Fin 5)) = {(1, 4)} := by
    decide
  have s1 : ∑ e ∈ ({(0, 1), (0, 2), (1, 3)} : Finset (Fin 5 × Fin 5)), testWeight e = 6 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [testWeight]
  have s2 : ∑ e ∈ ({(0, 1), (0, 2), (1, 4)} : Finset (Fin 5 × Fin 5)), testWeight e = 7 := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [testWeight]
  have s3 : ∑ e ∈ ({(1, 3), (1, 4)} : Finset (Fin 5 × Fin 5)), testWeight e = 7 := by
    rw [Finset.sum_pair (by decide)]
    norm_num [testWeight]
  have s4 : ∑ e ∈ ({(0, 1), (0, 2)} : Finset (Fin 5 × Fin 5)), testWeight e = 3 := by
    rw [Finset.sum_pair (by decide)]
    norm_num [testWeight]
  have s5 : ∑ e ∈ ({(1, 3)} : Finset (Fin 5 × Fin 5)), testWeight e = 3 := by
    rw [Finset.sum_singleton]
    norm_num [testWeight]
  have s6 : ∑ e ∈ ({(1, 4)} : Finset (Fin 5 × Fin 5)), testWeight e = 4 := by
    rw [Finset.sum_singleton]
    norm_num [testWeight]
  rw [hP]
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_insert hn1, Finset.sum_insert hn2,
    Finset.sum_singleton, hcard, testSampleEdges23, testSampleEdges24, testSampleEdges34,
    Finset.inter_self, i1, i2, i3, i4, i5, i6, s1, s2, s3, s4, s5, s6]
  norm_num

end DomainsTest.Biology.Phylogenetics.CommonBranchLength
