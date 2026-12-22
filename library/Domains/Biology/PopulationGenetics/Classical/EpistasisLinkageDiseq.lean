/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import Domains.Biology.PopulationGenetics.Selection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Epistasis generates linkage disequilibrium under haploid selection

Consider two biallelic loci in an infinite haploid population, with haplotype frequencies
`x_AB, x_Ab, x_aB, x_ab ≥ 0` summing to `1` and positive fitnesses `w_AB, w_Ab, w_aB, w_ab`. One
generation of selection without recombination changes the linkage disequilibrium
`D = x_AB x_ab - x_Ab x_aB` to `(x_AB x_ab w_AB w_ab - x_Ab x_aB w_Ab w_aB) / w̄²`, where `w̄` is
the mean fitness, and, when `x_Ab x_aB > 0`, multiplies the crossproduct ratio
`x_AB x_ab / (x_Ab x_aB)` by `w_AB w_ab / (w_Ab w_aB)`. Starting from linkage equilibrium,
selection therefore keeps the population in linkage equilibrium exactly when the fitnesses are
multiplicative across loci or a locus is monomorphic, and otherwise creates disequilibrium of the
sign of `w_AB w_ab - w_Ab w_aB`; additive fitnesses with `st > 0` create negative disequilibrium
when both loci are polymorphic.

## References

* As stated on the repository page
  [Haploid selection and the crossproduct ratio: epistasis generates linkage disequilibrium](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Biology/population-genetics/haploid-selection-and-multiplicative-fitnesses/epistasis-generates-linkage-disequilibrium.md),
  which credits [J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text,
  University of Washington, version of December 2019; Section VIII.2, equations (VIII-3)–(VIII-9),
  pp. 360–361)][felsenstein2019teg] (not read; unverified).
-/

public section

open scoped BigOperators

namespace Domains.Biology.PopulationGenetics.Classical.EpistasisLinkageDiseq

open MathlibExt.Biology.PopulationGenetics.Linkage MathlibExt.Biology.PopulationGenetics.Selection

/-- **Haploid selection and the crossproduct ratio: epistasis generates linkage disequilibrium.**
A haplotype of two biallelic loci is `g : Bool × Bool`, with `true` for the alleles $A$ and $B$.
Write $x_1, x_2, x_3, x_4$ for the frequencies of $AB$, $Ab$, $aB$, $ab$ in an infinite haploid
population, with $x_i \ge 0$ and $x_1 + x_2 + x_3 + x_4 = 1$, and $w_1, w_2, w_3, w_4 > 0$ for
their fitnesses. Haploid selection without recombination gives $x_i' = x_i w_i / \bar w$ with
mean fitness $\bar w = \sum_i x_i w_i$ (`select`), and the linkage disequilibrium is
$D = x_1 x_4 - x_2 x_3$ (`linkageDiseq`). Let $p_A = x_1 + x_2$ and $p_B = x_1 + x_3$ be the
allele frequencies of $A$ and $B$, $p_a = 1 - p_A$ and $p_b = 1 - p_B$. Then:

* $D' = (x_1 x_4 w_1 w_4 - x_2 x_3 w_2 w_3) / \bar w^2$;
* if $x_2 x_3 > 0$, the crossproduct ratio $R = x_1 x_4 / (x_2 x_3)$ becomes
  $R' = x_1' x_4' / (x_2' x_3') = R \cdot w_1 w_4 / (w_2 w_3)$;
* if $D = 0$ (linkage equilibrium), then $x_1 x_4 = x_2 x_3 = p_A p_a p_B p_b$ and
  $D' = p_A p_a p_B p_b (w_1 w_4 - w_2 w_3) / \bar w^2$; so $D' = 0$ if and only if
  $w_1 w_4 = w_2 w_3$ (fitnesses multiplicative across loci) or a locus is monomorphic
  ($p_A \in \{0, 1\}$ or $p_B \in \{0, 1\}$), and if both loci are polymorphic
  ($0 < p_A < 1$ and $0 < p_B < 1$), then $D' > 0$ if and only if $w_1 w_4 > w_2 w_3$, and
  $D' < 0$ if and only if $w_1 w_4 < w_2 w_3$;
* if $w_1 = (1 + s)(1 + t)(1 + E)$, $w_2 = 1 + s$, $w_3 = 1 + t$ and $w_4 = 1$ for reals $s$, $t$,
  $E$, then $w_1 w_4 / (w_2 w_3) = 1 + E$, so the epistasis $E$ measures the departure from
  multiplicative fitness;
* if the fitnesses are additive, $w_1 = 1 + s + t$, $w_2 = 1 + s$, $w_3 = 1 + t$ and $w_4 = 1$, and
  $E$ satisfies $w_1 = (1 + s)(1 + t)(1 + E)$, then $E = -st / ((1 + s)(1 + t))$; if moreover
  $st > 0$, then $E < 0$, and from linkage equilibrium with both loci polymorphic selection
  creates negative disequilibrium, $D' < 0$.

Source: as stated on the repository page
[Haploid selection and the crossproduct ratio: epistasis generates linkage disequilibrium](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Biology/population-genetics/haploid-selection-and-multiplicative-fitnesses/epistasis-generates-linkage-disequilibrium.md),
which credits [J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text,
University of Washington, version of December 2019; Section VIII.2, equations (VIII-3)–(VIII-9),
pp. 360–361)][felsenstein2019teg] (not read; unverified). -/
theorem linkageDiseq_select_epistasis (x w : Bool × Bool → ℝ) (hx0 : ∀ g, 0 ≤ x g)
    (hx1 : ∑ g, x g = 1) (hw : ∀ g, 0 < w g) :
    linkageDiseq (select x w) =
        (x (true, true) * x (false, false) * (w (true, true) * w (false, false)) -
          x (true, false) * x (false, true) * (w (true, false) * w (false, true))) /
          meanFitness x w ^ 2 ∧
      (0 < x (true, false) * x (false, true) →
        select x w (true, true) * select x w (false, false) /
            (select x w (true, false) * select x w (false, true)) =
          x (true, true) * x (false, false) / (x (true, false) * x (false, true)) *
            (w (true, true) * w (false, false) / (w (true, false) * w (false, true)))) ∧
      (linkageDiseq x = 0 →
        x (true, true) * x (false, false) =
            alleleFreqFst x true * (1 - alleleFreqFst x true) *
              (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) ∧
          x (true, false) * x (false, true) =
            alleleFreqFst x true * (1 - alleleFreqFst x true) *
              (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) ∧
          linkageDiseq (select x w) =
            alleleFreqFst x true * (1 - alleleFreqFst x true) *
                (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) *
              (w (true, true) * w (false, false) - w (true, false) * w (false, true)) /
              meanFitness x w ^ 2 ∧
          (linkageDiseq (select x w) = 0 ↔
            w (true, true) * w (false, false) = w (true, false) * w (false, true) ∨
              alleleFreqFst x true = 0 ∨ alleleFreqFst x true = 1 ∨
              alleleFreqSnd x true = 0 ∨ alleleFreqSnd x true = 1) ∧
          (0 < alleleFreqFst x true → alleleFreqFst x true < 1 →
            0 < alleleFreqSnd x true → alleleFreqSnd x true < 1 →
            (0 < linkageDiseq (select x w) ↔
                w (true, false) * w (false, true) < w (true, true) * w (false, false)) ∧
              (linkageDiseq (select x w) < 0 ↔
                w (true, true) * w (false, false) < w (true, false) * w (false, true)))) ∧
      (∀ s t E : ℝ, w (true, true) = (1 + s) * (1 + t) * (1 + E) → w (true, false) = 1 + s →
        w (false, true) = 1 + t → w (false, false) = 1 →
        w (true, true) * w (false, false) / (w (true, false) * w (false, true)) = 1 + E) ∧
      (∀ s t E : ℝ, w (true, true) = 1 + s + t → w (true, false) = 1 + s →
        w (false, true) = 1 + t → w (false, false) = 1 →
        w (true, true) = (1 + s) * (1 + t) * (1 + E) →
        E = -(s * t) / ((1 + s) * (1 + t)) ∧
          (0 < s * t → E < 0 ∧
            (linkageDiseq x = 0 → 0 < alleleFreqFst x true → alleleFreqFst x true < 1 →
              0 < alleleFreqSnd x true → alleleFreqSnd x true < 1 →
              linkageDiseq (select x w) < 0))) := by
  set W := meanFitness x w with hW
  have hWpos : 0 < W := meanFitness_pos hx0 hx1 hw
  have hW0 : W ≠ 0 := hWpos.ne'
  -- The selected disequilibrium, for any frequencies.
  have hD' : linkageDiseq (select x w) =
      (x (true, true) * x (false, false) * (w (true, true) * w (false, false)) -
        x (true, false) * x (false, true) * (w (true, false) * w (false, true))) / W ^ 2 := by
    simp only [linkageDiseq, select, ← hW]
    field_simp
  -- At linkage equilibrium both crossproducts equal `p_A p_a p_B p_b`.
  have hLE : linkageDiseq x = 0 →
      x (true, true) * x (false, false) =
          alleleFreqFst x true * (1 - alleleFreqFst x true) *
            (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) ∧
        x (true, false) * x (false, true) =
          alleleFreqFst x true * (1 - alleleFreqFst x true) *
            (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) := by
    intro hD
    have hs : x (true, true) + x (true, false) + x (false, true) + x (false, false) = 1 := by
      rw [← hx1, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      ring
    have h4 : x (false, false) = 1 - x (true, true) - x (true, false) - x (false, true) := by
      linarith
    simp only [linkageDiseq] at hD
    simp only [alleleFreqFst, alleleFreqSnd, Fintype.sum_bool]
    rw [h4] at hD ⊢
    constructor
    · linear_combination (x (true, true) + (1 - x (true, true) - x (true, false) -
        x (false, true)) - (x (true, true) * (1 - x (true, true) - x (true, false) -
        x (false, true)) - x (true, false) * x (false, true))) * hD
    · linear_combination (-(x (true, false) + x (false, true)) - (x (true, true) *
        (1 - x (true, true) - x (true, false) - x (false, true)) -
        x (true, false) * x (false, true))) * hD
  -- From linkage equilibrium, the selected disequilibrium has the sign of the epistasis.
  have hLE' : linkageDiseq x = 0 → linkageDiseq (select x w) =
      alleleFreqFst x true * (1 - alleleFreqFst x true) *
          (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) *
        (w (true, true) * w (false, false) - w (true, false) * w (false, true)) / W ^ 2 := by
    intro hD
    obtain ⟨h1, h2⟩ := hLE hD
    rw [hD', h1, h2]
    ring
  have hW2 : 0 < W ^ 2 := by positivity
  have hsign : linkageDiseq x = 0 → 0 < alleleFreqFst x true → alleleFreqFst x true < 1 →
      0 < alleleFreqSnd x true → alleleFreqSnd x true < 1 →
      (0 < linkageDiseq (select x w) ↔
          w (true, false) * w (false, true) < w (true, true) * w (false, false)) ∧
        (linkageDiseq (select x w) < 0 ↔
          w (true, true) * w (false, false) < w (true, false) * w (false, true)) := by
    intro hD hA0 hA1 hB0 hB1
    have hH : 0 < alleleFreqFst x true * (1 - alleleFreqFst x true) *
        (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) := by
      have : 0 < 1 - alleleFreqFst x true := by linarith
      have : 0 < 1 - alleleFreqSnd x true := by linarith
      positivity
    rw [hLE' hD]
    constructor
    · constructor
      · intro h
        by_contra hc
        have h0 : 0 ≤ -(alleleFreqFst x true * (1 - alleleFreqFst x true) *
            (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) *
            (w (true, true) * w (false, false) - w (true, false) * w (false, true))) :=
          by nlinarith [not_lt.mp hc]
        have h0' : 0 ≤ -(alleleFreqFst x true * (1 - alleleFreqFst x true) *
            (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) *
            (w (true, true) * w (false, false) - w (true, false) * w (false, true))) / W ^ 2 :=
          div_nonneg h0 hW2.le
        rw [neg_div] at h0'
        linarith
      · intro h
        exact div_pos (mul_pos hH (by linarith)) hW2
    · constructor
      · intro h
        by_contra hc
        have h0 : 0 ≤ alleleFreqFst x true * (1 - alleleFreqFst x true) *
            (alleleFreqSnd x true * (1 - alleleFreqSnd x true)) *
            (w (true, true) * w (false, false) - w (true, false) * w (false, true)) :=
          mul_nonneg hH.le (by linarith [not_lt.mp hc])
        have h0' := div_nonneg h0 hW2.le
        linarith
      · intro h
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hH (by linarith)) hW2
  refine ⟨hD', ?_, ?_, ?_, ?_⟩
  · intro hx23
    have h2 : x (true, false) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hx23
      exact lt_irrefl _ hx23
    have h3 : x (false, true) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hx23
      exact lt_irrefl _ hx23
    have hw2 := (hw (true, false)).ne'
    have hw3 := (hw (false, true)).ne'
    simp only [select, ← hW]
    field_simp
  · intro hD
    obtain ⟨h1, h2⟩ := hLE hD
    refine ⟨h1, h2, hLE' hD, ?_, hsign hD⟩
    rw [hLE' hD, div_eq_zero_iff, or_iff_left hW2.ne']
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · rcases mul_eq_zero.mp h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
      · exact Or.inl (by linarith)
    · rintro (h | h | h | h | h)
      · rw [h, sub_self, mul_zero]
      · rw [h]
        ring
      · rw [h]
        ring
      · rw [h]
        ring
      · rw [h]
        ring
  · intro s t E h1 h2 h3 h4
    have hs : 1 + s ≠ 0 := h2 ▸ (hw _).ne'
    have ht : 1 + t ≠ 0 := h3 ▸ (hw _).ne'
    rw [h1, h2, h3, h4]
    field_simp
  · intro s t E h1 h2 h3 h4 hE
    have hs : 0 < 1 + s := h2 ▸ hw _
    have ht : 0 < 1 + t := h3 ▸ hw _
    have hEeq : E = -(s * t) / ((1 + s) * (1 + t)) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hE.symm.trans h1
    refine ⟨hEeq, fun hst => ⟨?_, fun hD hA0 hA1 hB0 hB1 => ?_⟩⟩
    · rw [hEeq]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hst) (by positivity)
    · refine (hsign hD hA0 hA1 hB0 hB1).2.mpr ?_
      rw [h1, h2, h3, h4]
      nlinarith

end Domains.Biology.PopulationGenetics.Classical.EpistasisLinkageDiseq
