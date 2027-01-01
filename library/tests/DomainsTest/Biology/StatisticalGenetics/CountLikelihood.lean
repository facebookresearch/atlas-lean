/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.CountLikelihood
import Mathlib.Algebra.BigOperators.Fin

/-! # Allele-count likelihood for one haploid and one diploid sample -/

open CountLikelihood MeasureTheory ProbabilityTheory
open WantedExt.Biology.SiteAlleleFrequencyWanted WantedExt.Biology.GenotypeLikelihoodWanted

namespace DomainsTest.Biology.StatisticalGenetics.CountLikelihood

private def ploidy (i : Fin 2) : ℕ := i.val + 1

variable (k l : Fin 2 → ℕ) (ε : ∀ i, Fin (k i) → unitInterval) (hl : ∀ i, l i ≤ k i)

include hl in
-- With a total of one, the diploid sample can supply the reference copy in two ways.
example :
    let L := fun i g => (readLaw (ploidy i) g (k i) (ε i)).real {orderedReads (k i) (l i)}
    cell ploidy L 2 1 = L 0 1 * L 1 0 + L 0 0 * 2 * L 1 1 := by
  intro L
  have h := likelihood ploidy k l ε (by decide) (by decide) hl
  have hfirst := h.2.2.1 0
  simp only [Fin.val_zero, Nat.zero_add] at hfirst
  have hlast := h.2.2.1 1 1
  change cell ploidy L 2 1 = _ at hlast
  rw [hlast]
  simp [Finset.sum_range_succ, show ploidy 1 = 2 from rfl, show ploidy 0 = 1 from rfl,
    hfirst, h.1, Nat.choose, L]

include hl in
-- The conditional probability of the reference copy being in the haploid sample is one third.
example (ψ : unitInterval) :
    let P := genotypeReadLaw 2 ploidy k ε ψ
    let B := {x : (Fin 2 → ℕ) × ((i : Fin 2) → Fin (k i) → Bool) | ∑ i, x.1 i = 1}
    0 < P B → (cond P B).real {x | x.1 = fun i => 1 - i.val} = 1 / 3 := by
  intro P B hB
  have h := likelihood ploidy k l ε (by decide) (by decide) hl
  have hc := (h.2.2.2.2 1 (by simp [ploidy, Fin.sum_univ_two])).2 ψ hB
  simpa [P, B, ploidy, Fin.sum_univ_two, Fin.prod_univ_two, Nat.choose] using
    hc.1 (fun i => 1 - i.val)

end DomainsTest.Biology.StatisticalGenetics.CountLikelihood
