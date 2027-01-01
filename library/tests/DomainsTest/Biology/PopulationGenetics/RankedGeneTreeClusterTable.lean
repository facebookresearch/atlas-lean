/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeClusterTable
import Mathlib.Tactic.FinCases

/-!
# Checks for the table of clusters

The probability `1 - (2/3) exp (-t)` that the gene tree of three genes matches the species tree is
computed from the identities of the table, and agrees with `geneTreeProb_triple_matching`.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeClusterTable

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree
open Finset

private def pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : LineagePair n := ⟨{a, b}, card_pair h⟩

private def ab : RankedHistory 3
  | ⟨0, _⟩ => pair (n := 3) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 2) 0 1 (by decide)

private noncomputable def dated (t : ℝ) (ht : 0 < t) : DatedTree 3 where
  history := ab
  age i := if i.val = 0 then 1 else 1 + t
  increasing := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  nonneg := by intro i; split <;> linarith

variable {t : ℝ} (ht : 0 < t)

/-- The ages of the nodes, and the subtree below the first divergence. -/
example : nodeAge (dated t ht) 2 = 0 ∧ nodeAge (dated t ht) 3 = 1 ∧ nodeAge (dated t ht) 4 = 1 + t ∧
    speciesSubtree (dated t ht) (by decide) 3 = .node (.leaf 0) (.leaf 1) 0 := by
  refine ⟨by simp [nodeAge], by simp [nodeAge, mergerAge, dated],
    by simp [nodeAge, mergerAge, dated], ?_⟩
  have hA : fstChild (dated t ht).history 0 = 0 := by change fstChild ab 0 = 0; decide +kernel
  have hB : sndChild (dated t ht).history 0 = 1 := by change sndChild ab 0 = 1; decide +kernel
  simp [speciesSubtree, withStem, hA, hB]

private noncomputable abbrev table (x s : ℕ) (J : Finset ℕ) : ℝ :=
  clusterTable (dated t ht) (by decide) ab x s J

private noncomputable abbrev top (x : ℕ) (u : ℝ) (J : Finset ℕ) : ℝ :=
  branchTopLaw (dated t ht) (by decide) ab x u J

private theorem children : fstChild ab 0 = 0 ∧ sndChild ab 0 = 1 ∧ fstChild ab 1 = 3 ∧
    sndChild ab 1 = 2 := by decide +kernel

private theorem clusters_nodes : nodeCluster ab 0 = {0} ∧ nodeCluster ab 1 = {1} ∧
    nodeCluster ab 2 = {2} ∧ nodeCluster ab 3 = {0, 1} ∧ nodeCluster ab 4 = univ := by
  decide +kernel

/-- The population of a leaf passes on its gene. -/
private theorem top_leaf {x : ℕ} (hx : x < 3) (u : ℝ) : top ht x u ∅ = 1 := by
  have h1 : tavareProb 1 1 u = 1 := by simp [tavareProb, Nat.descFactorial]; norm_num
  simp only [top, branchTopLaw, sum_range_succ, sum_range_zero, clusterTable, hx, ite_true]
  rw [nodeCluster_leaf _ hx]
  simp [h1]

private theorem age_first : mergerAge (dated t ht) 1 - nodeAge (dated t ht) 3 = t := by
  simp [nodeAge, mergerAge, dated]

private theorem start (x a b : ℕ) (i : ℕ) (hi : i < 2) (hx : x = 3 + i) (ha : fstChild ab i = a)
    (hb : sndChild ab i = b) (J Ja Jb : Finset ℕ) (hJ : J ⊆ range 2)
    (hJa : (J.filter fun c => nodeCluster ab (3 + c) ⊆ nodeCluster ab a) = Ja)
    (hJb : (J.filter fun c => nodeCluster ab (3 + c) ⊆ nodeCluster ab b) = Jb) :
    table ht x 0 J = if Ja ∪ Jb = J then
      top ht a (mergerAge (dated t ht) i - nodeAge (dated t ht) a) Ja *
        top ht b (mergerAge (dated t ht) i - nodeAge (dated t ht) b) Jb else 0 := by
  subst hx ha hb hJa hJb
  exact clusterTable_merger_zero (dated t ht) (by decide) hi hJ

/-- In the population above species `0` and `1` there is at most one merger. -/
private theorem table_three : table ht 3 0 ∅ = 1 ∧ table ht 3 0 {0} = 0 ∧ table ht 3 1 {0} = 1 ∧
    table ht 3 1 ∅ = 0 ∧ table ht 3 2 {0} = 0 := by
  have h1 : table ht 3 0 ∅ = 1 := by
    rw [start ht 3 0 1 0 (by decide) rfl children.1 children.2.1 ∅ ∅ ∅ (by decide)
      (by decide +kernel) (by decide +kernel), ite_eq_left (by decide), top_leaf ht (by decide),
      top_leaf ht (by decide), mul_one]
  have h2 : table ht 3 0 {0} = 0 := by
    rw [start ht 3 0 1 0 (by decide) rfl children.1 children.2.1 {0} ∅ ∅ (by decide)
      (by decide +kernel) (by decide +kernel), ite_eq_right (by decide)]
  have step : ∀ s J, J ⊆ range 2 → IsChildClosed ab J →
      (∀ c ∈ J, nodeCluster ab (3 + c) ⊆ nodeCluster ab 3) →
        table ht 3 (s + 1) J = (∑ c ∈ J, table ht 3 s (J.erase c)) /
          (#(nodeCluster ab 3) - #J + 1).choose 2 := fun s J hJ hcl hz =>
    clusterTable_merger_succ (dated t ht) (by decide) (i := 0) (by decide) s hJ hcl hz
  have hcl : IsChildClosed ab {0} := by unfold IsChildClosed; decide +kernel
  have hz : ∀ c ∈ ({0} : Finset ℕ), nodeCluster ab (3 + c) ⊆ nodeCluster ab 3 := by decide +kernel
  have hc : (#(nodeCluster ab 3) - #({0} : Finset ℕ) + 1).choose 2 = 1 := by decide +kernel
  have h4 : table ht 3 1 ∅ = 0 := by
    rw [step 0 ∅ (by decide) (fun c hc => absurd hc (notMem_empty c))
      fun c hc => absurd hc (notMem_empty c)]
    simp
  refine ⟨h1, h2, ?_, h4, ?_⟩
  · rw [step 0 {0} (by decide) hcl hz, hc, sum_singleton,
      show ({0} : Finset ℕ).erase 0 = ∅ by decide, h1]
    simp
  · rw [step 1 {0} (by decide) hcl hz, hc, sum_singleton,
      show ({0} : Finset ℕ).erase 0 = ∅ by decide, h4]
    simp

/-- At the top of the inner branch the genes `0` and `1` have merged with probability
`1 - exp (-t)`. -/
private theorem top_three : top ht 3 t {0} = 1 - Real.exp (-t) ∧ top ht 3 t ∅ = Real.exp (-t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := table_three ht
  have h6 : table ht 3 2 ∅ = 0 := by
    have := clusterTable_merger_succ (dated t ht) (by decide) (G := ab) (J := ∅) (i := 0)
      (by decide) 1 (by decide) (fun c hc => absurd hc (notMem_empty c))
      fun c hc => absurd hc (notMem_empty c)
    exact this.trans (by simp)
  have hc : #(nodeCluster (dated t ht).history 3) = 2 := by
    change #(nodeCluster ab 3) = 2
    decide +kernel
  constructor <;> simp only [top, branchTopLaw, sum_range_succ, sum_range_zero, hc]
  · rw [show clusterTable (dated t ht) _ ab 3 0 {0} = 0 from h2,
      show clusterTable (dated t ht) _ ab 3 1 {0} = 1 from h3,
      show clusterTable (dated t ht) _ ab 3 2 {0} = 0 from h5]
    simp [tavareProb_two_one]
  · rw [show clusterTable (dated t ht) _ ab 3 0 ∅ = 1 from h1,
      show clusterTable (dated t ht) _ ab 3 1 ∅ = 0 from h4,
      show clusterTable (dated t ht) _ ab 3 2 ∅ = 0 from h6]
    simp [tavareProb_two_two]

/-- **Three genes.** The sum of the table at the root is `1 - (2/3) exp (-t)`: one merger happens in
the inner branch, or all three lineages reach the root population and the matching pair merges
first. -/
private theorem sum_table_root :
    ∑ s ∈ range 3, clusterTable (dated t ht) (by decide) ab 4 s (range 2) =
      1 - 2 / 3 * Real.exp (-t) := by
  have hstart := fun J Ja Jb =>
    start ht 4 3 2 1 (by decide) rfl children.2.2.1 children.2.2.2 J Ja Jb
  have h00 : table ht 4 0 {0, 1} = 0 := by
    rw [hstart {0, 1} {0} ∅ (by decide) (by decide +kernel) (by decide +kernel),
      ite_eq_right (by decide)]
  have h0 : table ht 4 0 {0} = 1 - Real.exp (-t) := by
    rw [hstart {0} {0} ∅ (by decide) (by decide +kernel) (by decide +kernel),
      ite_eq_left (by decide), age_first, (top_three ht).1, top_leaf ht (by decide), mul_one]
  have he : table ht 4 0 ∅ = Real.exp (-t) := by
    rw [hstart ∅ ∅ ∅ (by decide) (by decide +kernel) (by decide +kernel),
      ite_eq_left (by decide), age_first, (top_three ht).2, top_leaf ht (by decide), mul_one]
  have h1 : ∀ s, table ht 4 s {1} = 0 := fun s =>
    clusterTable_merger_eq_zero (dated t ht) (by decide) (i := 1) (by decide) s (by decide)
      (by unfold IsChildClosed; decide +kernel)
  have step : ∀ s J, J ⊆ range 2 → IsChildClosed ab J →
      (∀ c ∈ J, nodeCluster ab (3 + c) ⊆ nodeCluster ab 4) →
        table ht 4 (s + 1) J = (∑ c ∈ J, table ht 4 s (J.erase c)) /
          (#(nodeCluster ab 4) - #J + 1).choose 2 := fun s J hJ hcl hz =>
    clusterTable_merger_succ (dated t ht) (by decide) (i := 1) (by decide) s hJ hcl hz
  have hcl : IsChildClosed ab {0} ∧ IsChildClosed ab {0, 1} := by
    unfold IsChildClosed; decide +kernel
  have hc : (#(nodeCluster ab 4) - #({0} : Finset ℕ) + 1).choose 2 = 3 ∧
      (#(nodeCluster ab 4) - #({0, 1} : Finset ℕ) + 1).choose 2 = 1 := by decide +kernel
  have e : ({0, 1} : Finset ℕ).erase 0 = {1} ∧ ({0, 1} : Finset ℕ).erase 1 = {0} ∧
      ({0} : Finset ℕ).erase 0 = ∅ := by decide
  have h10 : table ht 4 1 {0} = Real.exp (-t) / 3 := by
    rw [step 0 {0} (by decide) hcl.1 (by decide +kernel), hc.1, sum_singleton, e.2.2, he]
    norm_num
  have two : ∀ s, table ht 4 (s + 1) {0, 1} = table ht 4 s {0} := fun s => by
    rw [step s {0, 1} (by decide) hcl.2 (by decide +kernel), hc.2, sum_pair (by decide), e.1, e.2.1,
      h1]
    simp
  rw [show range 2 = {0, 1} by decide, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero]
  change 0 + table ht 4 0 {0, 1} + table ht 4 1 {0, 1} + table ht 4 2 {0, 1} = _
  rw [h00, two 0, two 1, h0, h10]
  ring

/-- The table gives the probability of the matching gene tree found by enumeration. -/
example : geneTreeProb ((dated t ht).toSpeciesTree (by decide)) (· = topology ab) =
    geneTreeProb (triple t) (· = tripleTree {0, 1}) := by
  rw [geneTreeProb_eq_sum_clusterTable (dated t ht) _ (by decide), geneTreeProb_triple_matching]
  exact sum_table_root ht

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeClusterTable
