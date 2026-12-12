/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kolmogorov–Smirnov connectivity enrichment score

The rank statistic with which the Connectivity Map scores a query gene signature against the
expression profile of a drug: J. Lamb et al., *The Connectivity Map: using gene-expression
signatures to connect small molecules, genes, and disease*, Science 313 (2006), 1929–1935
(doi:10.1126/science.1132939), in the form of Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and
F. Cheng, *Network-based drug repurposing for novel coronavirus 2019-nCoV/SARS-CoV-2*, Cell
Discovery 6 (2020), 14 (doi:10.1038/s41421-020-0153-3), Methods, “Gene set enrichment analysis”,
Eqs. (5) and (6) and the rule that follows them.

## Model

A drug profile ranks `r` genes, from `1` (most up-regulated) to `r`. A query signature of `s ≠ 0`
genes is given by the ranks of its genes in the profile, sorted increasingly, `V : Fin s → ℕ`: the
signature genes are indexed from `0`, so `V j` is the rank of the `(j + 1)`-th of them, and the
ranks of a signature satisfy `1 ≤ V 0 < V 1 < ⋯ < V (s - 1) ≤ r`. The statistics

* `enrichmentScore.a`: `a = max_{j < s} ((j + 1) / s - V j / r)`, the source's
  `max_{1 ≤ j ≤ s} (j / s - V(j) / r)`;
* `enrichmentScore.b`: `b = max_{j < s} (V j / r - j / s)`, the source's
  `max_{1 ≤ j ≤ s} (V(j) / r - (j - 1) / s)`,

are, for the ranks of a signature, the one-sided Kolmogorov–Smirnov distances between the
empirical distribution function of the scaled ranks `V j / r` and that of the uniform distribution
on `[0, 1]`. The enrichment score `enrichmentScore` is `a` if `a > b`, and `-b` otherwise. The
source sets it to `a` when `a > b` and to `-b` when `b > a`; on a tie `a = b` the definition takes
`-b`. The score of the up-regulated part of a disease signature and that of its down-regulated
part are `ES_up` and `ES_down`.

## Main results

* `enrichmentScore.bounds`: if `1 ≤ V j ≤ r` for every `j`, as for the ranks of a signature, then
  `0 ≤ a < 1`, `0 < b ≤ 1` and `1 / s ≤ a + b`.
* `enrichmentScore.a_eq_of_top`: if `s ≤ r` and the signature occupies the top `s` ranks,
  `V j = j + 1` for every `j`, then `a = 1 - s / r`.
* `enrichmentScore.b_eq_of_bottom`: if `s ≤ r` and the signature occupies the bottom `s` ranks,
  `V j = r - s + j + 1` for every `j`, then `b = 1 - (s - 1) / r`.

This file does not model the combination of `ES_up` and `ES_down` into one connectivity score,
`ES_up - ES_down` when they have opposite signs and `0` otherwise (Eq. (4) of Zhou et al.), nor
the permutation test of the score's significance.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Omics.ConnectivityEnrichment

open Finset

variable {s : ℕ} [NeZero s]

/-- **Kolmogorov–Smirnov connectivity enrichment score.** A drug profile ranks `r` genes from `1`
(most up-regulated) to `r`, and a query signature of `s ≠ 0` genes has the ranks
`V 0 < V 1 < ⋯ < V (s - 1)` in the profile, sorted increasingly, so that `V j` is the rank of its
`(j + 1)`-th gene. With the statistics

* `a = max_{j < s} ((j + 1) / s - V j / r)` (`enrichmentScore.a`) and
* `b = max_{j < s} (V j / r - j / s)` (`enrichmentScore.b`),

which are `max_{1 ≤ j ≤ s} (j / s - V(j) / r)` and `max_{1 ≤ j ≤ s} (V(j) / r - (j - 1) / s)` with
the genes indexed from `1`, the enrichment score is `a` if `a > b`, and `-b` otherwise, the tie
`a = b` included. The score of the up-regulated part of a disease signature and that of its
down-regulated part are `ES_up` and `ES_down`. The formula is read for every `V : Fin s → ℕ` and
every `r`, with `x / 0 = 0` when `r = 0`.

Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, Cell Discovery 6 (2020), 14, Methods,
“Gene set enrichment analysis”, Eqs. (5) and (6) and the rule that follows them, after J. Lamb et
al., Science 313 (2006), 1929–1935. -/
noncomputable def enrichmentScore (r : ℕ) (V : Fin s → ℕ) : ℝ :=
  if b < a then a else -b
where
  /-- The statistic `a = max_{j < s} ((j + 1) / s - V j / r)` of the Kolmogorov–Smirnov connectivity
  enrichment score. For sorted ranks, it is the largest excess of the fraction `(j + 1) / s` of the
  signature genes ranked at most `V j` over the scaled rank `V j / r`. -/
  a : ℝ := univ.sup' univ_nonempty fun j : Fin s => ((j : ℕ) + 1 : ℝ) / s - V j / r
  /-- The statistic `b = max_{j < s} (V j / r - j / s)` of the Kolmogorov–Smirnov connectivity
  enrichment score. For sorted ranks, it is the largest excess of the scaled rank `V j / r` over
  the fraction `j / s` of the signature genes ranked below `V j`. -/
  b : ℝ := univ.sup' univ_nonempty fun j : Fin s => (V j : ℝ) / r - (j : ℕ) / s

variable {r : ℕ} {V : Fin s → ℕ}

theorem enrichmentScore_eq_a (h : enrichmentScore.b r V < enrichmentScore.a r V) :
    enrichmentScore r V = enrichmentScore.a r V :=
  ite_eq_left h

theorem enrichmentScore_eq_neg_b (h : enrichmentScore.a r V ≤ enrichmentScore.b r V) :
    enrichmentScore r V = -enrichmentScore.b r V :=
  ite_eq_right h.not_gt

namespace enrichmentScore

theorem le_a (j : Fin s) : ((j : ℕ) + 1 : ℝ) / s - V j / r ≤ a r V :=
  le_sup' (fun j : Fin s => ((j : ℕ) + 1 : ℝ) / s - V j / r) (mem_univ j)

theorem le_b (j : Fin s) : (V j : ℝ) / r - (j : ℕ) / s ≤ b r V :=
  le_sup' (fun j : Fin s => (V j : ℝ) / r - (j : ℕ) / s) (mem_univ j)

-- The term of `a` at the last signature gene, whose `(j + 1) / s` is `1`.
private theorem one_sub_le_a :
    1 - (V ⟨s - 1, Nat.sub_one_lt (NeZero.ne s)⟩ : ℝ) / r ≤ a r V := by
  have h := le_a (r := r) (V := V) ⟨s - 1, Nat.sub_one_lt (NeZero.ne s)⟩
  rwa [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne s)), Nat.cast_one, sub_add_cancel,
    div_self (Nat.cast_ne_zero.2 (NeZero.ne s))] at h

theorem a_nonneg (hr : ∀ j, V j ≤ r) : 0 ≤ a r V := by
  have hV : (V ⟨s - 1, Nat.sub_one_lt (NeZero.ne s)⟩ : ℝ) / r ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hr _) (by positivity)
  linarith [one_sub_le_a (r := r) (V := V)]

theorem a_lt_one (h1 : ∀ j, 1 ≤ V j) (hr : ∀ j, V j ≤ r) : a r V < 1 := by
  rw [a, sup'_lt_iff]
  intro j _
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hjs : ((j : ℕ) + 1 : ℝ) / s ≤ 1 := (div_le_one hs).2 (by exact_mod_cast j.isLt)
  have hVj : (0 : ℝ) < V j := by exact_mod_cast h1 j
  have hr' : (0 : ℝ) < r := by exact_mod_cast (h1 j).trans (hr j)
  have : 0 < (V j : ℝ) / r := div_pos hVj hr'
  linarith

theorem b_pos (h1 : ∀ j, 1 ≤ V j) (hr : ∀ j, V j ≤ r) : 0 < b r V := by
  refine lt_of_lt_of_le ?_ (le_b (r := r) (V := V) 0)
  have hV0 : (0 : ℝ) < V 0 := by exact_mod_cast h1 0
  have hr' : (0 : ℝ) < r := by exact_mod_cast (h1 0).trans (hr 0)
  simpa using div_pos hV0 hr'

theorem b_le_one (hr : ∀ j, V j ≤ r) : b r V ≤ 1 := by
  rw [b, sup'_le_iff]
  intro j _
  have hVj : (V j : ℝ) / r ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr j) (by positivity)
  have hj : 0 ≤ ((j : ℕ) : ℝ) / s := by positivity
  linarith

theorem one_div_le_a_add_b : 1 / (s : ℝ) ≤ a r V + b r V := by
  have ha := le_a (r := r) (V := V) 0
  have hb := le_b (r := r) (V := V) 0
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, zero_div, sub_zero] at ha hb
  linarith

/-- **Bounds of the Kolmogorov–Smirnov connectivity statistics.** For a drug profile ranking `r`
genes and a query signature of `s ≠ 0` genes whose ranks satisfy `1 ≤ V j ≤ r` for every `j`, as the
sorted ranks `1 ≤ V 0 < ⋯ < V (s - 1) ≤ r` of a signature do, the statistics
`a = max_{j < s} ((j + 1) / s - V j / r)` and `b = max_{j < s} (V j / r - j / s)` of the
Kolmogorov–Smirnov connectivity enrichment score satisfy `a ∈ [0, 1)`, `b ∈ (0, 1]` and
`a + b ≥ 1 / s`.

The statistics are those of Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, Cell
Discovery 6 (2020), 14, Methods, “Gene set enrichment analysis”, Eqs. (5) and (6). -/
theorem bounds (h1 : ∀ j, 1 ≤ V j) (hr : ∀ j, V j ≤ r) :
    a r V ∈ Set.Ico 0 1 ∧ b r V ∈ Set.Ioc 0 1 ∧ 1 / (s : ℝ) ≤ a r V + b r V :=
  ⟨⟨a_nonneg hr, a_lt_one h1 hr⟩, ⟨b_pos h1 hr, b_le_one hr⟩, one_div_le_a_add_b⟩

/-- **The statistic `a` of a signature at the top of the profile.** For a drug profile ranking `r`
genes and a query signature of `s` genes with `0 < s ≤ r` that occupies the top `s` ranks, so that
its `(j + 1)`-th gene has the rank `V j = j + 1`, the statistic
`a = max_{j < s} ((j + 1) / s - V j / r)` of the Kolmogorov–Smirnov connectivity enrichment score
is `1 - s / r`.

The statistic is that of Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, Cell
Discovery 6 (2020), 14, Methods, “Gene set enrichment analysis”, Eq. (5). -/
theorem a_eq_of_top (hsr : s ≤ r) (hV : ∀ j : Fin s, V j = j + 1) :
    a r V = 1 - (s : ℝ) / r := by
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hr : (0 : ℝ) < r := hs.trans_le hsr'
  apply le_antisymm
  · rw [a, sup'_le_iff]
    intro j _
    rw [hV j]
    push_cast
    have hjs : ((j : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast j.isLt
    have hk : 0 ≤ 1 / (s : ℝ) - 1 / r := sub_nonneg.2 (one_div_le_one_div_of_le hs hsr')
    have hL : (((j : ℕ) : ℝ) + 1) / s - (((j : ℕ) : ℝ) + 1) / r =
        (((j : ℕ) : ℝ) + 1) * (1 / s - 1 / r) := by ring
    have hR : 1 - (s : ℝ) / r = s * (1 / s - 1 / r) := by field_simp
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hjs hk
  · have hlast := one_sub_le_a (r := r) (V := V)
    rwa [hV, Nat.cast_add, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne s)), Nat.cast_one,
      sub_add_cancel] at hlast

/-- **The statistic `b` of a signature at the bottom of the profile.** For a drug profile ranking
`r` genes and a query signature of `s` genes with `0 < s ≤ r` that occupies the bottom `s` ranks,
so that its `(j + 1)`-th gene has the rank `V j = r - s + j + 1`, the statistic
`b = max_{j < s} (V j / r - j / s)` of the Kolmogorov–Smirnov connectivity enrichment score is
`1 - (s - 1) / r`.

The statistic is that of Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, Cell
Discovery 6 (2020), 14, Methods, “Gene set enrichment analysis”, Eq. (6). -/
theorem b_eq_of_bottom (hsr : s ≤ r) (hV : ∀ j : Fin s, V j = r - s + (j + 1)) :
    b r V = 1 - ((s : ℝ) - 1) / r := by
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hr : (0 : ℝ) < r := hs.trans_le hsr'
  apply le_antisymm
  · rw [b, sup'_le_iff]
    intro j _
    rw [hV j]
    push_cast [Nat.cast_sub hsr]
    have hj : ((j : ℕ) : ℝ) / r ≤ ((j : ℕ) : ℝ) / s :=
      div_le_div_of_nonneg_left (by positivity) hs hsr'
    have hL : ((r : ℝ) - s + (((j : ℕ) : ℝ) + 1)) / r =
        1 - ((s : ℝ) - 1) / r + ((j : ℕ) : ℝ) / r := by
      field_simp
      ring
    rw [hL]
    linarith
  · have h0 := le_b (r := r) (V := V) 0
    rw [hV] at h0
    push_cast [Nat.cast_sub hsr] at h0
    have hL : ((r : ℝ) - s + 1) / r = 1 - ((s : ℝ) - 1) / r := by
      field_simp
      ring
    simpa [hL] using h0

end enrichmentScore

end Domains.Biology.Omics.ConnectivityEnrichment
