/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber

/-!
# Zero-agnostic small parsimony in delta coordinates

A tree is supplied by its finite set of oriented edges, with each tree edge listed once, and
its set of leaves. The comparison is independent of rooting or acyclicity, so the same
formulas also apply to any finite set of edges and prescribed vertices.

We state the two minimization predicates and prove that the existing delta map carries
minimizers to minimizers and reflects minimality. The integer objective in delta coordinates
is twice the original copy-number cost, as in the unscaled objective of Problem 3. We do not
formalize the algorithmic relaxations, approximation guarantee, or star-tree algorithm.

Source: H. Schmidt, P. Sashittal and B. J. Raphael, *A zero-agnostic model for copy number
evolution in cancer*, PLoS Computational Biology 19 (2023), e1011590, §2.4, Problem 3 and
§2.3, Proposition 1 and Corollary 2, https://doi.org/10.1371/journal.pcbi.1011590.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ZeroAgnosticSmallParsimony

open Cslib.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber

variable {V : Type*} {n : ℕ}

/-- The total zero-agnostic transformation distance on the supplied edges. Each edge in the
sum is counted once, with its given orientation (Schmidt, Sashittal and Raphael 2023, §2.4). -/
noncomputable def copyNumberCost (edges : Finset (V × V)) (label : V → Fin n → ℤ) : ℤ :=
  ∑ e ∈ edges, (zcntDist (label e.1) (label e.2) : ℤ)

/-- The sum of absolute differences of the delta labels over all edges and coordinates,
without the factor `1/2` (Schmidt, Sashittal and Raphael 2023, §2.4, Problem 3). -/
def deltaCost (edges : Finset (V × V)) (label : V → Fin (n + 1) → ℤ) : ℤ :=
  ∑ e ∈ edges, ∑ i, |label e.1 i - label e.2 i|

/-- A copy-number labeling is optimal if it agrees with the observations at every given leaf
and its cost is at most that of any other such labeling. Entries of `observed` outside `leaves`
are not used (Schmidt, Sashittal and Raphael 2023, §2.4, Problem 3 in copy-number coordinates). -/
def IsCopyNumberMinimizer (edges : Finset (V × V)) (leaves : Finset V)
    (observed label : V → Fin n → ℤ) : Prop :=
  (∀ v ∈ leaves, label v = observed v) ∧
    ∀ label', (∀ v ∈ leaves, label' v = observed v) →
      copyNumberCost edges label ≤ copyNumberCost edges label'

/-- A feasible delta labeling has coordinate sum zero at every vertex and agrees with the delta
map of each observed leaf label (Schmidt, Sashittal and Raphael 2023, §2.4, Problem 3). -/
def IsFeasibleDelta (leaves : Finset V) (observed : V → Fin n → ℤ)
    (label : V → Fin (n + 1) → ℤ) : Prop :=
  (∀ v, ∑ i, label v i = 0) ∧ (∀ v ∈ leaves, label v = deltaMap (observed v))

/-- A delta labeling solves the small-parsimony problem if it is feasible and its unscaled
absolute-difference cost is at most that of every feasible labeling (Schmidt, Sashittal and
Raphael 2023, §2.4, Problem 3). -/
def IsDeltaMinimizer (edges : Finset (V × V)) (leaves : Finset V)
    (observed : V → Fin n → ℤ) (label : V → Fin (n + 1) → ℤ) : Prop :=
  IsFeasibleDelta leaves observed label ∧
    ∀ label', IsFeasibleDelta leaves observed label' →
      deltaCost edges label ≤ deltaCost edges label'

/-- Applying the delta map to each vertex gives an unscaled delta cost equal to twice the
copy-number cost. This sums the pairwise distance identity of Schmidt, Sashittal and Raphael
(2023, Corollary 2) over the edges in Problem 3. -/
theorem deltaCost_map_eq_two_mul (edges : Finset (V × V)) (label : V → Fin n → ℤ) :
    deltaCost edges (fun v ↦ deltaMap (label v)) = 2 * copyNumberCost edges label := by
  simp only [deltaCost, copyNumberCost, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦
    ((zcntDist_closed_form (n := n)).2.2.2.2.1 (label e.1) (label e.2)).symm

/-- The delta image of an integer copy-number labeling is a minimizer of the balanced delta
problem exactly when the original labeling minimizes total zero-agnostic distance. The same
prescribed leaf set is used on both sides (Schmidt, Sashittal and Raphael 2023, §2.4, Problem 3,
using Proposition 1 and Corollary 2). -/
theorem isDeltaMinimizer_map_iff (edges : Finset (V × V)) (leaves : Finset V)
    (observed label : V → Fin n → ℤ) :
    IsDeltaMinimizer edges leaves observed (fun v ↦ deltaMap (label v)) ↔
      IsCopyNumberMinimizer edges leaves observed label := by
  have hDelta := (zcntDist_closed_form (n := n)).1
  have feasible (p : V → Fin n → ℤ) (hp : ∀ v ∈ leaves, p v = observed v) :
      IsFeasibleDelta leaves observed (fun v ↦ deltaMap (p v)) := by
    refine ⟨fun v ↦ hDelta.mapsTo (Set.mem_univ (p v)), ?_⟩
    intro v hv
    exact congrArg deltaMap (hp v hv)
  constructor
  · rintro ⟨hlabel, hmin⟩
    refine ⟨?_, ?_⟩
    · intro v hv
      exact hDelta.injOn (Set.mem_univ _) (Set.mem_univ _) (hlabel.2 v hv)
    · intro p hp
      have h := hmin (fun v ↦ deltaMap (p v)) (feasible p hp)
      rw [deltaCost_map_eq_two_mul, deltaCost_map_eq_two_mul] at h
      omega
  · rintro ⟨hlabel, hmin⟩
    refine ⟨feasible label hlabel, ?_⟩
    intro q hq
    have hex (v : V) : ∃ p : Fin n → ℤ, deltaMap p = q v := by
      obtain ⟨p, -, hp⟩ := hDelta.surjOn (hq.1 v)
      exact ⟨p, hp⟩
    choose p hp using hex
    have hleaf (v : V) (hv : v ∈ leaves) : p v = observed v :=
      hDelta.injOn (Set.mem_univ _) (Set.mem_univ _) ((hp v).trans (hq.2 v hv))
    have h := hmin p hleaf
    rw [← funext hp, deltaCost_map_eq_two_mul, deltaCost_map_eq_two_mul]
    omega

end Domains.Biology.CancerGenomics.ZeroAgnosticSmallParsimony
