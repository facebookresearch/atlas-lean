/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTreeImmigration

/-!
# Tests for splitting trees with Poisson immigration

* `famLimit` is the limit of `e^{-η t} N_t` whenever that limit exists, and `0` when it does not.
* `survMark` marks exactly the surviving families, and `survLim` reads `famLimit` at the index
  of the `i`-th surviving family.
* With no arrival by time `t`, the total population `immTotal` at `t` is `0`.
-/

@[expose] public section

open ProbabilityTheory Filter Topology
open Domains.Biology.PopulationGenetics.SplittingTree
open Domains.Biology.PopulationGenetics.SplittingTreeImmigration

namespace DomainsTest.Biology.PopulationGenetics.SplittingTreeImmigration

variable {Ω : Type*} (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample)

/-- `famLimit` returns the limit of `e^{-η t} N_t` when it exists. -/
theorem famLimit_eq_of_tendsto {η L : ℝ} {j : ℕ} {ω : Ω}
    (h : Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop (𝓝 L)) :
    famLimit F η j ω = L := by
  have hex : ∃ L : ℝ, Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ))
      atTop (𝓝 L) := ⟨L, h⟩
  rw [famLimit, dif_pos hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) h

/-- `famLimit` is `0` when `e^{-η t} N_t` has no limit. -/
theorem famLimit_eq_zero_of_not {η : ℝ} {j : ℕ} {ω : Ω}
    (h : ¬ ∃ L : ℝ, Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ))
      atTop (𝓝 L)) :
    famLimit F η j ω = 0 := by
  rw [famLimit, dif_neg h]

/-- The survival mark of a family is `true` exactly when its tree survives. -/
theorem survMark_eq_true_iff (j : ℕ) (ω : Ω) : survMark F j ω = true ↔ Survives (F j ω) := by
  simp [survMark]

/-- The limit of the `i`-th surviving family is the family limit at its index. -/
example (η : ℝ) (i : ℕ) (ω : Ω) : survLim F η i ω = famLimit F η (survIdx F i ω) ω := rfl

/-- With no arrival by time `t`, nobody is alive at `t`. -/
theorem immTotal_eq_zero_of_count_eq_zero {t : ℝ} {ω : Ω}
    (h : PoissonProcess.count T t.toNNReal ω = 0) :
    immTotal T F t ω = 0 := by
  simp [immTotal, h]

end DomainsTest.Biology.PopulationGenetics.SplittingTreeImmigration
