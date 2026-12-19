/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-sample gene-set enrichment score

The genes `ι` of one sample, `N` of them, are ranked by decreasing expression, `r i ∈ {1, …, N}`
being the rank of gene `i`. For a gene signature `S` of `n` genes, with `0 < n < N`, the empirical
distribution functions of the ranks of its genes and of the other genes are
`F_S k = #{i ∈ S | r i ≤ k} / n` and `F_{Sᶜ} k = #{i ∈ Sᶜ | r i ≤ k} / (N - n)`, and the
single-sample enrichment score of `S` is their integrated difference along the rank list,
`ES S = ∑_{k = 1}^{N} (F_S k - F_{Sᶜ} k)`. This is the score with which Yoshihara et al. compute
the stromal and immune scores of a tumour expression profile, by single-sample gene set enrichment
analysis.

Both distribution functions are nondecreasing, start at or above `0` and end at `1`, and the
score is positive exactly when the genes of `S` sit, on average, nearer the top of the rank list
than the others, that is, when the mean rank of the genes of `S` is smaller than that of the other
genes, and negative exactly when it is larger. The proof counts, for each gene, the positions
`k ≥ r i`: `∑_{k = 1}^{N} F_S k = N + 1 - (1 / n) ∑_{i ∈ S} r i`, so that the score is the mean
rank of the other genes minus that of the genes of `S`.

## Main results

* `Domains.Biology.Omics.SingleSampleEnrichment.enrichmentScore`: the score `ES S`.
* `Domains.Biology.Omics.SingleSampleEnrichment.enrichmentScore_spec`: for ranks in
  `{1, …, N}` and `0 < n < N`, the distribution functions are nondecreasing, start at or above
  `0` and end at `1`, and `ES S` is positive exactly when the signature's mean rank is the
  smaller and negative exactly when it is the larger.

## References

* K. Yoshihara, M. Shahmoradgoli, E. Martínez et al., "Inferring tumour purity and stromal and
  immune cell admixture from expression data", *Nature Communications* 4 (2013), 2612, Methods,
  "ESTIMATE". https://doi.org/10.1038/ncomms3612
* D. A. Barbie, P. Tamayo, J. S. Boehm et al., "Systematic RNA interference reveals that oncogenic
  KRAS-driven cancers require TBK1", *Nature* 462 (2009), 108–112, the single-sample gene set
  enrichment analysis that Yoshihara et al. cite. https://doi.org/10.1038/nature08460
-/

@[expose] public section

open Finset

namespace Domains.Biology.Omics.SingleSampleEnrichment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Single-sample gene-set enrichment score.** Let the `N` genes `ι` of a sample be ranked by
decreasing expression, `r i ∈ {1, …, N}` being the rank of gene `i`, and let `S` be a gene
signature of `n` genes with complement `Sᶜ`. With the empirical distribution functions
`F_S k = #{i ∈ S | r i ≤ k} / n` and `F_{Sᶜ} k = #{i ∈ Sᶜ | r i ≤ k} / (N - n)`, the
single-sample enrichment score of `S` is `ES S = ∑_{k = 1}^{N} (F_S k - F_{Sᶜ} k)`. The formula is
read for every `r : ι → ℕ` and every `S`, with `x / 0 = 0`. Its properties for ranks in
`{1, …, N}` and `0 < n < N` are `enrichmentScore_spec`. (Yoshihara et al., *Nature
Communications* 4 (2013), 2612, Methods, "ESTIMATE".) -/
noncomputable def enrichmentScore (r : ι → ℕ) (S : Finset ι) : ℝ :=
  ∑ k ∈ Icc 1 (Fintype.card ι),
    ((#{i ∈ S | r i ≤ k} : ℝ) / #S - (#{i ∈ Sᶜ | r i ≤ k} : ℝ) / #Sᶜ)

omit [DecidableEq ι] in
/-- Summing the counts `#{i ∈ T | r i ≤ k}` over the positions `k ∈ {1, …, N}` counts, for each
gene `i ∈ T`, the `N + 1 - r i` positions `k ≥ r i`. -/
private theorem sum_card_filter_le {r : ι → ℕ} (hr : ∀ i, r i ∈ Icc 1 (Fintype.card ι))
    (T : Finset ι) :
    ∑ k ∈ Icc 1 (Fintype.card ι), (#{i ∈ T | r i ≤ k} : ℝ) =
      ∑ i ∈ T, ((Fintype.card ι : ℝ) + 1 - r i) := by
  calc ∑ k ∈ Icc 1 (Fintype.card ι), (#{i ∈ T | r i ≤ k} : ℝ)
      = ∑ k ∈ Icc 1 (Fintype.card ι), ∑ i ∈ T, if r i ≤ k then (1 : ℝ) else 0 := by
        simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ i ∈ T, ∑ k ∈ Icc 1 (Fintype.card ι), if r i ≤ k then (1 : ℝ) else 0 := sum_comm
    _ = ∑ i ∈ T, ((Fintype.card ι : ℝ) + 1 - r i) := by
        refine sum_congr rfl fun i _ ↦ ?_
        have hi := mem_Icc.1 (hr i)
        have hf : {k ∈ Icc 1 (Fintype.card ι) | r i ≤ k} = Icc (r i) (Fintype.card ι) := by
          ext k
          simp only [mem_filter, mem_Icc]
          omega
        rw [← sum_filter, sum_const, nsmul_one, hf, Nat.card_Icc,
          Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]

/-- **Single-sample gene-set enrichment score: distribution functions and sign.** Let the
`N` genes `ι` of a sample have ranks `r i ∈ {1, …, N}`, let `S` be a signature of `n` genes with
`0 < n < N` (`S` and its complement `Sᶜ` nonempty), and let
`F_S k = #{i ∈ S | r i ≤ k} / n` and `F_{Sᶜ} k = #{i ∈ Sᶜ | r i ≤ k} / (N - n)`, so that
`ES S = ∑_{k = 1}^{N} (F_S k - F_{Sᶜ} k)`. Then:

1. `F_S` and `F_{Sᶜ}` are nondecreasing.
2. `F_S` and `F_{Sᶜ}` start at or above `0` and end at `1`: `0 ≤ F_S 1`, `0 ≤ F_{Sᶜ} 1` and
   `F_S N = F_{Sᶜ} N = 1`.
3. `ES S` is positive exactly when the genes of `S` sit, on average, nearer the top of the rank
   list than the other genes, and negative exactly when they sit nearer the bottom: `0 < ES S`
   exactly when `(1 / n) ∑_{i ∈ S} r i < (1 / (N - n)) ∑_{i ∉ S} r i`, and `ES S < 0` exactly
   when `(1 / (N - n)) ∑_{i ∉ S} r i < (1 / n) ∑_{i ∈ S} r i`.

(Yoshihara et al., *Nature Communications* 4 (2013), 2612, Methods, "ESTIMATE".) -/
theorem enrichmentScore_spec {r : ι → ℕ} (hr : ∀ i, r i ∈ Icc 1 (Fintype.card ι))
    {S : Finset ι} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    let FS : ℕ → ℝ := fun k ↦ (#{i ∈ S | r i ≤ k} : ℝ) / #S
    let FSc : ℕ → ℝ := fun k ↦ (#{i ∈ Sᶜ | r i ≤ k} : ℝ) / #Sᶜ
    (Monotone FS ∧ Monotone FSc) ∧
    (0 ≤ FS 1 ∧ 0 ≤ FSc 1 ∧ FS (Fintype.card ι) = 1 ∧ FSc (Fintype.card ι) = 1) ∧
    (0 < enrichmentScore r S ↔ (∑ i ∈ S, (r i : ℝ)) / #S < (∑ i ∈ Sᶜ, (r i : ℝ)) / #Sᶜ) ∧
    (enrichmentScore r S < 0 ↔ (∑ i ∈ Sᶜ, (r i : ℝ)) / #Sᶜ < (∑ i ∈ S, (r i : ℝ)) / #S) := by
  intro FS FSc
  have hcard (T : Finset ι) (hT : T.Nonempty) : (#T : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_pos.2 hT).ne'
  have hmono (T : Finset ι) : Monotone fun k : ℕ ↦ (#{i ∈ T | r i ≤ k} : ℝ) / #T :=
    fun k l hkl ↦ div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun i hi ↦ by
      rw [mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans hkl⟩)) (Nat.cast_nonneg _)
  have hend (T : Finset ι) (hT : T.Nonempty) :
      (#{i ∈ T | r i ≤ Fintype.card ι} : ℝ) / #T = 1 := by
    rw [filter_true_of_mem fun i _ ↦ (mem_Icc.1 (hr i)).2, div_self (hcard T hT)]
  -- The score as a difference of mean ranks.
  have hmean (T : Finset ι) (hT : T.Nonempty) :
      ∑ k ∈ Icc 1 (Fintype.card ι), (#{i ∈ T | r i ≤ k} : ℝ) / #T =
        (Fintype.card ι : ℝ) + 1 - (∑ i ∈ T, (r i : ℝ)) / #T := by
    rw [← sum_div, sum_card_filter_le hr, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ (hcard T hT)]
  have hES : enrichmentScore r S = (∑ i ∈ Sᶜ, (r i : ℝ)) / #Sᶜ - (∑ i ∈ S, (r i : ℝ)) / #S := by
    rw [enrichmentScore, sum_sub_distrib, hmean S hS, hmean Sᶜ hSc]
    ring
  refine ⟨⟨hmono S, hmono Sᶜ⟩, ⟨by positivity, by positivity, hend S hS, hend Sᶜ hSc⟩, ?_, ?_⟩
  · rw [hES, sub_pos]
  · rw [hES, sub_neg]

end Domains.Biology.Omics.SingleSampleEnrichment
