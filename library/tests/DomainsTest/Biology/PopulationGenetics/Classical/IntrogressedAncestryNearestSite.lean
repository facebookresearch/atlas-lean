/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.IntrogressedAncestryNearestSite
import Mathlib.Tactic

/-!
# Tests for expected introgressed ancestry from the nearest selected site

With one exon that holds a selected site with probability `1/10`, at recombination fraction
`1/2` from the neutral site, and `s = 1/2`, the autosomal factor after one generation is
`f_a = 1/4 + 1/2 = 3/4` and the X-linked factor is `f_X = (1/9 + 1/3) / (2/3) = 2/3`, so
`g = 3/40 + 9/10 = 39/40` on an autosome and `g = 1/15 + 9/10 = 29/30` on the X chromosome. The
expected frequency after one generation is then `39/40` of the initial frequency on an autosome,
here computed from explicit solutions of the single-pulse recurrences. With no exons near two
sites with observed frequencies `1/4` and `3/4`, `g = 1` at both, and their mean `1/2` minimizes
the residual sum of squares.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory unitInterval Finset MathlibExt.Probability.Combinatorics.RandomSubset
open Domains.Biology.PopulationGenetics.Classical.IntrogressedAncestryNearestSite

namespace DomainsTest.Biology.PopulationGenetics.Classical.IntrogressedAncestryNearestSite

/-- At `t = 0` the autosomal factor is `1`, for all `r` and `s`. -/
example (r s : ℝ) : geneFlowFactor r s 0 = 1 := by
  unfold geneFlowFactor
  split_ifs <;> simp

/-- One exon with `μ l = 1/10`, `r = 1/2`, `s = 1/2` and `t = 1`: `g = 39/40` on an autosome. -/
theorem nearestSiteFactor_example :
    nearestSiteFactor geneFlowFactor (1 / 10) ![1] ![1 / 2] (1 / 2) 1 = 39 / 40 := by
  have h : Iio (0 : Fin 1) = ∅ := by decide
  simp only [nearestSiteFactor, Fin.sum_univ_one, Fin.prod_univ_one, h, prod_empty,
    geneFlowFactor]
  norm_num

/-- The same exon on the X chromosome: `g = 29/30`. -/
example : nearestSiteFactor geneFlowFactorX (1 / 10) ![1] ![1 / 2] (1 / 2) 1 = 29 / 30 := by
  have h : Iio (0 : Fin 1) = ∅ := by decide
  simp only [nearestSiteFactor, Fin.sum_univ_one, Fin.prod_univ_one, h, prod_empty,
    geneFlowFactorX]
  norm_num

-- Explicit solutions of the single-pulse recurrences: `p₀ cᵗ` copies stay linked, and
-- `p₀ q ∑_{m < t} cᵐ` have escaped.
private def linked (p₀ c : ℝ) (t : ℕ) : ℝ := p₀ * c ^ t

private def escaped (p₀ c q : ℝ) (t : ℕ) : ℝ := p₀ * q * ∑ m ∈ range t, c ^ m

private theorem linked_succ (p₀ c : ℝ) (t : ℕ) : linked p₀ c (t + 1) = c * linked p₀ c t := by
  simp only [linked, pow_succ]
  ring

private theorem escaped_succ (p₀ c q : ℝ) (t : ℕ) :
    escaped p₀ c q (t + 1) = escaped p₀ c q t + q * linked p₀ c t := by
  simp only [escaped, linked, sum_range_succ]
  ring

-- The exon of the example holds a selected site with probability `1/10`.
private noncomputable def q : Fin 1 → I := fun _ => ⟨1 / 10, by norm_num, by norm_num⟩

/-- The expected frequency after one generation, for the exon of the example and an initial
frequency `p₀ ∈ [0, 1]`, is `39/40 · p₀` on an autosome. -/
example (p₀ : ℝ) (hp₀ : p₀ ∈ Set.Icc 0 1) :
    ∫ ω, (firstElem ω).elim p₀
        (fun i => linked p₀ ((1 - 1 / 2) * (1 - ![(1 : ℝ) / 2] i)) 1 +
          escaped p₀ ((1 - 1 / 2) * (1 - ![(1 : ℝ) / 2] i)) (![(1 : ℝ) / 2] i) 1)
        ∂randomSubsetLaw q = 39 / 40 * p₀ := by
  have h := (expected_frequency_and_least_squares (p₀ := p₀) (s := 1 / 2) (μ := 1 / 10)
    (l := ![1]) (r := ![1 / 2]) hp₀ ⟨by norm_num, by norm_num⟩
    (fun i => by fin_cases i; norm_num) q (fun i => by simp [q])
    (fun i => linked p₀ ((1 - 1 / 2) * (1 - ![(1 : ℝ) / 2] i)))
    (fun i => escaped p₀ ((1 - 1 / 2) * (1 - ![(1 : ℝ) / 2] i)) (![(1 : ℝ) / 2] i))
    (fun i => linked p₀ ((1 - 1 / 2) * (1 - (2 / 3 : ℝ) * ![(1 : ℝ) / 2] i)))
    (fun i => escaped p₀ ((1 - 1 / 2) * (1 - (2 / 3 : ℝ) * ![(1 : ℝ) / 2] i))
      ((2 / 3 : ℝ) * ![(1 : ℝ) / 2] i))
    (fun i => by simp [linked, escaped]) (fun i => by simp [linked, escaped])
    (fun i t => ⟨linked_succ _ _ t, escaped_succ _ _ _ t⟩)
    (fun i t => ⟨linked_succ _ _ t, escaped_succ _ _ _ t⟩)).2.2.1 1
  rw [h, nearestSiteFactor_example]
  ring

-- Two sites with no exons nearby.
private def noExon : (k : Fin 2) → Fin 0 → ℝ := fun _ i => i.elim0

/-- With no exons near two sites with observed frequencies `1/4` and `3/4`, the initial frequency
`1/2` minimizes the residual sum of squares. -/
example (p' : ℝ) :
    rss geneFlowFactor ![1 / 4, 3 / 4] noExon noExon 1 (1 / 2) (1 / 2) (1 / 10) ≤
      rss geneFlowFactor ![1 / 4, 3 / 4] noExon noExon 1 p' (1 / 2) (1 / 10) := by
  have h := (expected_frequency_and_least_squares (p₀ := 1 / 2) (s := 1 / 2)
    (μ := 1 / 10) (l := (Fin.elim0 : Fin 0 → ℝ)) (r := Fin.elim0) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)).2.2.2.2
    ![1 / 4, 3 / 4] noExon noExon 1 (1 / 2) (1 / 10) (1 / 2) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (fun _ i => i.elim0) (fun _ i => i.elim0)
  refine h.1.2 ?_ p'
  simp only [p0Min, nearestSiteFactor, univ_eq_empty, sum_empty, prod_empty, zero_add,
    Fin.sum_univ_two]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Classical.IntrogressedAncestryNearestSite
