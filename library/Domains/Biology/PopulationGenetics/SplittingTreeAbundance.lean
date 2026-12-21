/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTreeImmigration

/-!
# Species abundance in splitting trees with immigration

Each immigrant founds a new species. Grouping the immigrants by their family sizes gives the
frequency spectrum, whose first moment counts the whole population.
-/

@[expose] public section

open Finset ProbabilityTheory
open Domains.Biology.PopulationGenetics.SplittingTree

namespace Domains.Biology.PopulationGenetics.SplittingTreeImmigration

variable {Ω : Type*} (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample) (t : ℝ)

/-- The number `I_t(k)` of immigrant families with exactly `k` individuals alive at time `t`.
On an initially empty island, immigrant `i` (indexed from zero) founds a distinct species with
splitting tree `F i` at the `(i + 1)`-st arrival of the interarrival sequence `T`. Count only
families that have arrived, so `I_t(0)` counts extinct families, not future immigrants.

As in `immTotal`, use the first `PoissonProcess.count T t.toNNReal` families, at ages given by
`t` minus their arrival times. This convention uses time `max t 0` for the arrival count, and
returns zero for an infinite arrival count or, in `popSize`, for an infinite family size.

Source: [A. Lambert, *Species abundance distributions in neutral models with immigration or
mutation and general lifetimes* (arXiv:1009.0118v1, §§1, 3–4,
pp. 2–3, 5 and 9)][lambert2010species]. -/
noncomputable def abundance (k : ℕ) (ω : Ω) : ℕ :=
  #{i ∈ range (PoissonProcess.count T t.toNNReal ω) |
    popSize (F i ω) (t - PoissonProcess.arrivalTime T (i + 1) ω) = k}

/-- Counting `k` individuals for each family of size `k` recovers the total population
`I_t = ∑ k I_t(k)` on each sample, with the same counting conventions as `abundance`.
The sum includes the zero contribution of extinct families.

Source: [A. Lambert, *Species abundance distributions in neutral models with immigration or
mutation and general lifetimes* (arXiv:1009.0118v1, §4, p. 9)][lambert2010species]. -/
theorem hasSum_mul_abundance (ω : Ω) :
    HasSum (fun k => k * abundance T F t k ω) (immTotal T F t ω) := by
  let s := range (PoissonProcess.count T t.toNNReal ω)
  let f := fun i => popSize (F i ω) (t - PoissonProcess.arrivalTime T (i + 1) ω)
  change HasSum (fun k => k * #{i ∈ s | f i = k}) (∑ i ∈ s, f i)
  have h : ∑ i ∈ s, f i = ∑ k ∈ s.image f, k * #{i ∈ s | f i = k} := by
    simpa only [id_eq, smul_eq_mul, mul_comm] using s.sum_comp id f
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  have hempty : {i ∈ s | f i = k} = ∅ :=
    filter_eq_empty_iff.mpr fun i hi he => hk (mem_image.mpr ⟨i, hi, he⟩)
  simp [hempty]

end Domains.Biology.PopulationGenetics.SplittingTreeImmigration
