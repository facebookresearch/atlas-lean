/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PhyloNetwork
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two lineages at one reticulation

This module proves `PhyloNetwork.routeProb_two_lineages`: at the single reticulation of a
phylogenetic network, with parents `p ≠ q` and inheritance probability `γ` from `p`, the four
routings of two lineages have probabilities `γ²`, `γ (1 - γ)`, `(1 - γ) γ` and `(1 - γ)²`, with
total `1`.
-/

@[expose] public section

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.PhyloNetwork

open Finset

variable {V : Type*} [Fintype V] (N : PhyloNetwork V)

/-- **Two lineages at one reticulation.** Let $v$ be the single reticulation node of a phylogenetic
network, with distinct parents $p$ and $q$, and let $\gamma$ be the inheritance probability from
$p$. Two lineages at $v$ choose their parents independently: the routing kernel gives probability
$\gamma^2$ to both choosing $p$, $\gamma (1 - \gamma)$ to the first choosing $p$ and the second
$q$, $(1 - \gamma) \gamma$ to the first choosing $q$ and the second $p$, and $(1 - \gamma)^2$ to
both choosing $q$, and these four probabilities sum to $1$. The hypothesis that $v$ is the
network's only reticulation is the page's; the proof does not use it, since the routing at $v$
involves only the parents of $v$ and their inheritance probabilities.

Source: as stated on the repository page `graph/roadmap/Biology/coalescent-theory/`
`multispecies-coalescent/fixed-network-coalescent/two-lineages-at-one-reticulation.md`, which
credits [C. Solís-Lemus and C. Ané, *Inferring Phylogenetic Networks with Maximum Pseudolikelihood
under Incomplete Lineage Sorting* (Models, quartet calculation immediately before Figure 3 (the
two lineages that did not coalesce below the hybrid; the formula groups the two split choices
together))][solislemus2016inferring] (not read; unverified). -/
theorem routeProb_two_lineages {v p q : V} (hv : N.IsReticulation v)
    (_hv : ∀ w, N.IsReticulation w → w = v) (hp : p ∈ N.parents v) (hq : q ∈ N.parents v)
    (hpq : p ≠ q) :
    N.routeProb v ![p, p] = N.inherit v p ^ 2 ∧
      N.routeProb v ![p, q] = N.inherit v p * (1 - N.inherit v p) ∧
      N.routeProb v ![q, p] = (1 - N.inherit v p) * N.inherit v p ∧
      N.routeProb v ![q, q] = (1 - N.inherit v p) ^ 2 ∧
      N.routeProb v ![p, p] + N.routeProb v ![p, q] + N.routeProb v ![q, p] +
        N.routeProb v ![q, q] = 1 := by
  classical
  -- The two given parents are all the parents of `v`.
  have hpar : N.parents v = {p, q} := by
    have hsub : ({p, q} : Finset V) ⊆ N.parents v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]
        exact hq
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_pair hpq]
    exact hv.le
  have hq' : N.inherit v q = 1 - N.inherit v p := N.inherit_eq_one_sub hpar hpq
  -- The kernel of two lineages is the product of their inheritance probabilities.
  have hroute : ∀ a b : V, N.routeProb v ![a, b] = N.inherit v a * N.inherit v b := by
    intro a b
    simp [PhyloNetwork.routeProb, AdmixtureGraph.routeProb, Fin.prod_univ_two]
  -- A reticulation has parents, so it is not the root.
  have hroot : v ≠ N.root := by
    rintro rfl
    rw [N.parents_root] at hp
    exact Finset.notMem_empty p hp
  -- The assignments of the two lineages to `{p, q}` are the four pairs.
  have hpi : Fintype.piFinset (fun _ : Fin 2 => N.parents v) =
      {![p, p], ![p, q], ![q, p], ![q, q]} := by
    ext a
    simp only [Fintype.mem_piFinset, hpar, Finset.mem_insert, Finset.mem_singleton,
      Fin.forall_fin_two]
    constructor
    · rintro ⟨h0 | h0, h1 | h1⟩
      · left
        ext i
        fin_cases i <;> simp [h0, h1]
      · right; left
        ext i
        fin_cases i <;> simp [h0, h1]
      · right; right; left
        ext i
        fin_cases i <;> simp [h0, h1]
      · right; right; right
        ext i
        fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hne : ∀ {a b c d : V}, ![a, b] = ![c, d] → a = c ∧ b = d := fun h =>
    ⟨congrFun h 0, congrFun h 1⟩
  have h1 : ![p, p] ∉ ({![p, q], ![q, p], ![q, q]} : Finset (Fin 2 → V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hpq (hne h).2, fun h => hpq (hne h).1, fun h => hpq (hne h).1⟩
  have h2 : ![p, q] ∉ ({![q, p], ![q, q]} : Finset (Fin 2 → V)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hpq (hne h).1, fun h => hpq (hne h).1⟩
  have h3 : ![q, p] ∉ ({![q, q]} : Finset (Fin 2 → V)) := by
    simp only [Finset.mem_singleton]
    exact fun h => hpq (hne h).2
  have hsum := N.sum_routeProb_parents hroot 2
  rw [hpi, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton] at hsum
  refine ⟨?_, ?_, ?_, ?_, by linarith⟩
  · rw [hroute]
    ring
  · rw [hroute, hq']
  · rw [hroute, hq']
  · rw [hroute, hq']
    ring

end MathlibExt.Biology.PopulationGenetics.Coalescent.PhyloNetwork
