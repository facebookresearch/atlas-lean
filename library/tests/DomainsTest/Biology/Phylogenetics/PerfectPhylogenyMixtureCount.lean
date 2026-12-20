/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PerfectPhylogenyMixtureCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for counting perfect phylogeny mixture solutions

Frequency matrices on the mutations `0, 1, 2`:

* One sample with frequencies `1/2, 2/5, 1/10`: there are exactly `2` solutions and the in-degree
  bound is `2`; the tree with edges `0 → 1` and `0 → 2` and the path `0 → 1 → 2` are solutions;
  the branching coefficient is `0`; and the first tree, hung below the normal clone, gives a
  factorization of the matrix through a mixture matrix and its clone matrix.
* Two samples, the first and `1/2, 1/10, 2/5`: the only pair of mutations `c < d` joined by no
  edge in either direction is `(1, 2)`, and the branching coefficient is `1/3`; neither of
  mutations `1` and `2` reaches the other in any solution; there is exactly `1` solution and the
  in-degree bound is `1`; every solution is a solution for the first sample alone; and the same
  frequencies, encoded as a bitstring, have the solution count `1`.

Degenerate inputs, in general:

* every encoded instance whose two samples list different numbers of mutations has solution
  count `0`;
* every real matrix with no columns (no mutations), whatever its number of rows, has no solution.
-/

namespace DomainsTest.Biology.Phylogenetics.PerfectPhylogenyMixtureCount

open Domains.Biology.Phylogenetics.PerfectPhylogenyMixtureCount
open scoped Matrix

-- One sample: the frequencies of mutations `0, 1, 2` are `1/2, 2/5, 1/10`.
private noncomputable def oneSample : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ => ![1 / 2, 2 / 5, 1 / 10]

-- The first sample again, and a second sample with frequencies `1/2, 1/10, 2/5`.
private noncomputable def twoSamples : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 2 / 5, 1 / 10], ![1 / 2, 1 / 10, 2 / 5]]

-- Mutation `0` is the parent of mutations `1` and `2`.
private def fork : Digraph (Fin 3) where
  Adj a b := (a, b) = (0, 1) ∨ (a, b) = (0, 2)

-- The path `0 → 1 → 2`.
private def path : Digraph (Fin 3) where
  Adj a b := (a, b) = (0, 1) ∨ (a, b) = (1, 2)

private theorem fork_isRootedTree : fork.IsRootedTree 0 := by
  refine Digraph.isRootedTree_iff.mpr ⟨fun u hu => ?_, fun v hv => ?_, fun v => ?_⟩
  · simp [fork] at hu
  · fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, Or.inl rfl, fun u hu => by fin_cases u <;> simp_all [fork]⟩
    · exact ⟨0, Or.inr rfl, fun u hu => by fin_cases u <;> simp_all [fork]⟩
  · fin_cases v
    · exact .refl
    · exact .single (Or.inl rfl)
    · exact .single (Or.inr rfl)

private theorem path_isRootedTree : path.IsRootedTree 0 := by
  refine Digraph.isRootedTree_iff.mpr ⟨fun u hu => ?_, fun v hv => ?_, fun v => ?_⟩
  · simp [path] at hu
  · fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, Or.inl rfl, fun u hu => by fin_cases u <;> simp_all [path]⟩
    · exact ⟨1, Or.inr rfl, fun u hu => by fin_cases u <;> simp_all [path]⟩
  · fin_cases v
    · exact .refl
    · exact .single (Or.inl rfl)
    · exact (Relation.ReflTransGen.single (show path.Adj 0 1 from Or.inl rfl)).tail
        (show path.Adj 1 2 from Or.inr rfl)

private theorem oneSample_injective : Function.Injective oneSampleᵀ := by
  intro c d h
  have h0 := congrFun h 0
  fin_cases c <;> fin_cases d <;> first | rfl | norm_num [oneSample] at h0

private theorem oneSample_le (p : Fin 1) (c : Fin 3) : oneSample p c ≤ oneSample p 0 := by
  fin_cases c <;> norm_num [oneSample]

-- The in-degrees of mutations `1` and `2` in the one-sample ancestry graph are `1` and `2`.
private theorem oneSample_parents :
    (ancestryDigraph oneSample).parentsOf 1 = {0} ∧
      (ancestryDigraph oneSample).parentsOf 2 = {0, 1} := by
  constructor <;> ext u <;> fin_cases u <;>
    norm_num [Digraph.mem_parentsOf, oneSample, Fin.forall_fin_one]

private theorem fork_le_oneSample : fork ≤ ancestryDigraph oneSample := by
  intro u v huv
  simp only [fork, Prod.mk.injEq] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [oneSample, Fin.forall_fin_one]

private theorem path_le_oneSample : path ≤ ancestryDigraph oneSample := by
  intro u v huv
  simp only [path, Prod.mk.injEq] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [oneSample, Fin.forall_fin_one]

open Classical in
private theorem fork_sum_oneSample (p : Fin 1) (c : Fin 3) :
    ∑ d ∈ Finset.univ.filter (fork.Adj c ·), oneSample p d ≤ oneSample p c := by
  fin_cases p
  fin_cases c <;> simp [Finset.sum_filter, Fin.sum_univ_three, fork, oneSample] <;> norm_num

open Classical in
private theorem path_sum_oneSample (p : Fin 1) (c : Fin 3) :
    ∑ d ∈ Finset.univ.filter (path.Adj c ·), oneSample p d ≤ oneSample p c := by
  fin_cases p
  fin_cases c <;> simp [Finset.sum_filter, path, oneSample] <;> norm_num

private theorem fork_mem_oneSample : fork ∈ ppmSolutions oneSample :=
  (mem_ppmSolutions (F := oneSample) (T := fork)).mpr
    ⟨fork_le_oneSample, ⟨0, fork_isRootedTree⟩, fork_sum_oneSample⟩

private theorem path_mem_oneSample : path ∈ ppmSolutions oneSample :=
  (mem_ppmSolutions (F := oneSample) (T := path)).mpr
    ⟨path_le_oneSample, ⟨0, path_isRootedTree⟩, path_sum_oneSample⟩

-- The fork and the path are different trees.
private theorem fork_ne_path : fork ≠ path := by
  intro h
  have : path.Adj 0 2 := h ▸ Or.inr rfl
  simp [path] at this

-- The in-degree bound for one sample: the product of the in-degrees of mutations `1` and `2`.
private theorem oneSample_bound :
    ∏ c ∈ Finset.univ.erase (0 : Fin 3), ((ancestryDigraph oneSample).parentsOf c).card = 2 := by
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [herase, Finset.prod_pair (by decide), oneSample_parents.1, oneSample_parents.2]
  decide

/-- With one sample there are exactly $2$ solutions, and the in-degree bound
$\deg^{\mathrm{in}}(1) \cdot \deg^{\mathrm{in}}(2)$ is $2$. -/
example : (ppmSolutions oneSample).card = 2 ∧
    ∏ c ∈ Finset.univ.erase (0 : Fin 3), ((ancestryDigraph oneSample).parentsOf c).card = 2 := by
  classical
  refine ⟨le_antisymm ?_ ?_, oneSample_bound⟩
  · exact (card_ppmSolutions_le oneSample oneSample_injective 0 oneSample_le).trans
      oneSample_bound.le
  · calc 2 = ({fork, path} : Finset (Digraph (Fin 3))).card :=
          (Finset.card_pair fork_ne_path).symm
      _ ≤ (ppmSolutions oneSample).card := by
          refine Finset.card_le_card fun T hT => ?_
          rcases Finset.mem_insert.mp hT with rfl | hT
          · exact fork_mem_oneSample
          · rw [Finset.mem_singleton.mp hT]
            exact path_mem_oneSample

private theorem oneSample_bounds (p : Fin 1) (c : Fin 3) :
    0 ≤ oneSample p c ∧ oneSample p c ≤ 1 := by
  fin_cases c <;> norm_num [oneSample]

-- The fork hung below the normal clone `0`, the mutation `c` becoming the vertex `c + 1`.
private def hungFork (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = (0 : Fin 3).succ) ∨ ∃ c d, a = c.succ ∧ b = d.succ ∧ fork.Adj c d

open WantedExt.Biology.PerfectPhylogenyMixtureWanted in
/-- Hung below the normal clone, the fork gives a factorization $F = UB$ of the one-sample matrix
$F$, with a mixture matrix $U$ and the clone matrix $B$ of the hung fork. -/
example : ∃ U, IsMixtureMatrix U ∧ oneSample = U * cloneMatrix hungFork := by
  have h := exists_mixtureMatrix_of_mem_ppmSolutions oneSample oneSample_bounds
    fork_mem_oneSample fork_isRootedTree hungFork fun _ _ => Iff.rfl
  exact h.2.2.2

/-- One sample has branching coefficient $0$. -/
example : branchingCoefficient oneSample = 0 :=
  branchingCoefficient_eq_zero_of_le_one oneSample le_rfl

private theorem twoSamples_injective : Function.Injective twoSamplesᵀ := by
  intro c d h
  have h0 := congrFun h 0
  fin_cases c <;> fin_cases d <;> first | rfl | norm_num [twoSamples] at h0

private theorem twoSamples_le (p : Fin 2) (c : Fin 3) : twoSamples p c ≤ twoSamples p 0 := by
  fin_cases p <;> fin_cases c <;> norm_num [twoSamples]

-- Mutations `1` and `2` are incomparable in the two-sample ancestry graph.
private theorem twoSamples_incomparable :
    ¬ (ancestryDigraph twoSamples).Adj 1 2 ∧ ¬ (ancestryDigraph twoSamples).Adj 2 1 :=
  (not_adj_and_not_adj_iff (by decide)).mpr ⟨0, 1, by norm_num [twoSamples]⟩

/-- With two samples, the only pair of mutations $c < d$ joined by no edge of the ancestry graph in
either direction is $(1, 2)$, and the branching coefficient is $1/3$. -/
example : (Finset.univ.filter fun cd : Fin 3 × Fin 3 => cd.1 < cd.2 ∧
      ¬ (ancestryDigraph twoSamples).Adj cd.1 cd.2 ∧
      ¬ (ancestryDigraph twoSamples).Adj cd.2 cd.1) = {(1, 2)} ∧
    branchingCoefficient twoSamples = 1 / 3 := by
  have h : (Finset.univ.filter fun cd : Fin 3 × Fin 3 => cd.1 < cd.2 ∧
      ¬ (ancestryDigraph twoSamples).Adj cd.1 cd.2 ∧
      ¬ (ancestryDigraph twoSamples).Adj cd.2 cd.1) = {(1, 2)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      norm_num [twoSamples, Fin.forall_fin_two]
  refine ⟨h, ?_⟩
  rw [branchingCoefficient, h, Finset.card_singleton]
  norm_num [Nat.choose]

/-- In every two-sample solution $T$, neither of the mutations $1$ and $2$ is reachable from the
other along a directed walk in $T$. -/
example (T : Digraph (Fin 3)) (hT : T ∈ ppmSolutions twoSamples) :
    ¬ Relation.ReflTransGen T.Adj 1 2 ∧ ¬ Relation.ReflTransGen T.Adj 2 1 :=
  not_reflTransGen_of_not_adj (mem_ppmSolutions.mp hT).1 (by decide) twoSamples_incomparable

private theorem fork_le_twoSamples : fork ≤ ancestryDigraph twoSamples := by
  intro u v huv
  simp only [fork, Prod.mk.injEq] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [twoSamples, Fin.forall_fin_two]

open Classical in
private theorem fork_sum_twoSamples (p : Fin 2) (c : Fin 3) :
    ∑ d ∈ Finset.univ.filter (fork.Adj c ·), twoSamples p d ≤ twoSamples p c := by
  fin_cases p <;> fin_cases c <;>
    simp [Finset.sum_filter, Fin.sum_univ_three, fork, twoSamples] <;> norm_num

-- The in-degree bound for two samples: mutations `1` and `2` both have the single parent `0`.
private theorem twoSamples_bound :
    ∏ c ∈ Finset.univ.erase (0 : Fin 3), ((ancestryDigraph twoSamples).parentsOf c).card = 1 := by
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have hp1 : (ancestryDigraph twoSamples).parentsOf 1 = {0} := by
    ext u
    fin_cases u <;> norm_num [Digraph.mem_parentsOf, twoSamples, Fin.forall_fin_two]
  have hp2 : (ancestryDigraph twoSamples).parentsOf 2 = {0} := by
    ext u
    fin_cases u <;> norm_num [Digraph.mem_parentsOf, twoSamples, Fin.forall_fin_two]
  rw [herase, Finset.prod_pair (by decide), hp1, hp2]
  decide

-- With two samples there is exactly one solution.
private theorem twoSamples_card : (ppmSolutions twoSamples).card = 1 := by
  refine le_antisymm ?_ (Finset.card_pos.mpr ⟨fork, ?_⟩)
  · exact (card_ppmSolutions_le twoSamples twoSamples_injective 0 twoSamples_le).trans
      twoSamples_bound.le
  · exact (mem_ppmSolutions (F := twoSamples) (T := fork)).mpr
      ⟨fork_le_twoSamples, ⟨0, fork_isRootedTree⟩, fork_sum_twoSamples⟩

/-- With two samples there is exactly $1$ solution, and the in-degree bound
$\deg^{\mathrm{in}}(1) \cdot \deg^{\mathrm{in}}(2)$ is $1$. -/
example : (ppmSolutions twoSamples).card = 1 ∧
    ∏ c ∈ Finset.univ.erase (0 : Fin 3), ((ancestryDigraph twoSamples).parentsOf c).card = 1 :=
  ⟨twoSamples_card, twoSamples_bound⟩

/-- Every two-sample solution is a solution for the first sample alone. -/
example : ppmSolutions twoSamples ⊆ ppmSolutions oneSample :=
  (ppmSolutions_subset_of_rows oneSample twoSamples fun _ =>
    ⟨0, funext fun c => by fin_cases c <;> rfl⟩).2.2.1

open Domains.Biology.CancerGenomics.PerfectPhylogenyMixtureDeconvolution

-- The two samples above as an instance: the pairs `(a, b)` of the frequencies `a / b`.
private def twoSampleInstance : Instance :=
  ([(1, 2), (2, 5), (1, 10)], [(1, 2), (1, 10), (2, 5)])

/-- Encoded as a bitstring, the two-sample instance with frequencies $1/2, 2/5, 1/10$ and
$1/2, 1/10, 2/5$ has solution count $1$. -/
example :
    twoSampleSolutionCount (MetaMathlibExt.BitstringEncoding.bitEncode twoSampleInstance) = 1 := by
  have hwf : WellFormed twoSampleInstance := by
    refine ⟨rfl, ?_⟩
    simp [twoSampleInstance]
  have hF : (Matrix.of fun (p : Fin 2) (c : Fin 3) => stateOneFreq twoSampleInstance p c) =
      twoSamples := by
    ext p c
    fin_cases p <;> fin_cases c <;> norm_num [stateOneFreq, twoSampleInstance, twoSamples]
  simp only [twoSampleSolutionCount, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode, hwf,
    ite_true]
  exact (congrArg (fun F => (ppmSolutions F).card) hF).trans twoSamples_card

/-- Every encoded instance whose two samples list different numbers of mutations has solution
count $0$. -/
example (i : Instance) (h : i.2.length ≠ i.1.length) :
    twoSampleSolutionCount (MetaMathlibExt.BitstringEncoding.bitEncode i) = 0 := by
  simp [twoSampleSolutionCount, WellFormed, h]

/-- A real matrix with no columns (no mutations) has no solution, whatever its number of rows. -/
example {m : ℕ} (F : Matrix (Fin m) (Fin 0) ℝ) : ppmSolutions F = ∅ :=
  Finset.eq_empty_of_forall_notMem fun T hT => by
    obtain ⟨r, -⟩ := (mem_ppmSolutions.mp hT).2.1
    exact r.elim0

end DomainsTest.Biology.Phylogenetics.PerfectPhylogenyMixtureCount
