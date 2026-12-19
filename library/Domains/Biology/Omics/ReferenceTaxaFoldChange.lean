/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CompositionalCoherence
public import MathlibExt.Probability.Statistics.MidpointMedian
import Mathlib.Algebra.BigOperators.Field

/-!
# Recovering absolute fold changes from relative abundances

Consider two strictly positive profiles on a finite, nonempty taxon set. Normalizing each profile
to total one multiplies every absolute fold change by the same ratio of totals. This preserves
order but loses the common scale: even a doubling of every abundance is invisible. A known
nonempty reference set of unchanged taxa lets us recover each absolute fold change. When unchanged
taxa form a strict majority, their common relative fold change is the midpoint sample median.

Source: M. Wang, S. Fontaine, H. Jiang and G. Li, *ADAPT: Analysis of Microbiome Differential
Abundance by Pooling Tobit Models*, Bioinformatics (2024), §2.2, Propositions 1–4,
<https://doi.org/10.1093/bioinformatics/btae661>.
-/

@[expose] public section

namespace Domains.Biology.Omics.ReferenceTaxaFoldChange

open Finset

variable {ι : Type*}

/-- The total abundance of a finite profile `A` is `∑ j, A j`. -/
noncomputable def totalAbundance [Fintype ι] (A : ι → ℝ) : ℝ := ∑ j, A j

/-- The relative abundance of taxon `j` in a finite profile `A` is `A j / totalAbundance A`.
For a nonempty, strictly positive profile this divides by a positive total. -/
noncomputable def relAbundance [Fintype ι] (A : ι → ℝ) (j : ι) : ℝ := A j / totalAbundance A

/-- The absolute fold change of taxon `j` from `A₁` to `A₂` is `A₂ j / A₁ j`. -/
noncomputable def absFoldChange (A₁ A₂ : ι → ℝ) (j : ι) : ℝ := A₂ j / A₁ j

/-- The relative fold change of taxon `j` between two finite profiles is the relative abundance
in `A₂` divided by that in `A₁`. -/
noncomputable def relFoldChange [Fintype ι] (A₁ A₂ : ι → ℝ) (j : ι) : ℝ :=
  relAbundance A₂ j / relAbundance A₁ j

/-- Taxon `j` is differentially abundant exactly when its absolute abundances differ:
`A₂ j ≠ A₁ j`. -/
def IsDifferentiallyAbundant (A₁ A₂ : ι → ℝ) (j : ι) : Prop := A₂ j ≠ A₁ j

variable [Fintype ι] {A A₁ A₂ : ι → ℝ}

/-- On a finite nonempty taxon set, if every absolute abundance is positive, then
`0 < totalAbundance A`. -/
theorem totalAbundance_pos [Nonempty ι] (hA : ∀ j, 0 < A j) : 0 < totalAbundance A :=
  sum_pos (fun j _ ↦ hA j) univ_nonempty

/-- On a finite nonempty taxon set, if every absolute abundance is positive, then
`0 < relAbundance A j` for each taxon `j`. -/
theorem relAbundance_pos [Nonempty ι] (hA : ∀ j, 0 < A j) (j : ι) : 0 < relAbundance A j :=
  div_pos (hA j) (totalAbundance_pos hA)

open MathlibExt.Biology.Omics.CompositionalCoherence in
/-- For a strictly positive profile `A` on a finite nonempty taxon set, the relative abundance
of `j` equals coordinate `j` of its closure: `relAbundance A j = (closureOp ⟨A, hA⟩).1 j`. -/
theorem relAbundance_eq_closureOp [Nonempty ι] (hA : ∀ j, 0 < A j) (j : ι) :
    relAbundance A j = (closureOp ⟨A, hA⟩).1 j := rfl

/-- For two finite profiles the relative fold change at `j` equals the absolute fold change
multiplied by `totalAbundance A₁ / totalAbundance A₂`. This algebraic identity does not
require positivity (division on the reals is totalized). -/
theorem relFoldChange_eq (A₁ A₂ : ι → ℝ) (j : ι) :
    relFoldChange A₁ A₂ j = absFoldChange A₁ A₂ j * (totalAbundance A₁ / totalAbundance A₂) := by
  simp only [relFoldChange, relAbundance, absFoldChange, div_eq_mul_inv, mul_inv_rev, inv_inv,
    mul_comm, mul_left_comm, mul_assoc]

/-- **Reference-set recovery (Proposition 1).** For two strictly positive profiles on a finite
nonempty taxon set, let `T₀` be a nonempty set on which `A₂ k = A₁ k`. For every taxon `j`,
dividing its relative abundance by the summed relative abundances over `T₀` in each condition,
then dividing condition two by condition one, gives exactly `A₂ j / A₁ j`. -/
theorem referenceSet_recovery [Nonempty ι] (h₁ : ∀ j, 0 < A₁ j) (h₂ : ∀ j, 0 < A₂ j)
    (T₀ : Finset ι) (hne : T₀.Nonempty) (href : ∀ k ∈ T₀, A₂ k = A₁ k) (j : ι) :
    (relAbundance A₂ j / ∑ k ∈ T₀, relAbundance A₂ k) /
      (relAbundance A₁ j / ∑ k ∈ T₀, relAbundance A₁ k) = A₂ j / A₁ j := by
  have hmass : 0 < ∑ k ∈ T₀, A₁ k := sum_pos (fun k _ ↦ h₁ k) hne
  simp only [relAbundance, ← sum_div]
  rw [div_div_div_cancel_right₀ (totalAbundance_pos h₂).ne',
    div_div_div_cancel_right₀ (totalAbundance_pos h₁).ne', sum_congr rfl href,
    div_div_div_cancel_right₀ hmass.ne']

/-- **Null case (Proposition 2, forward).** On a finite taxon set, if `A₂ j = A₁ j` for
every `j`, then `relAbundance A₂ j = relAbundance A₁ j` for every `j`. This direction does
not require positivity. -/
theorem relAbundance_eq_of_noDA (h : ∀ j, A₂ j = A₁ j) (j : ι) :
    relAbundance A₂ j = relAbundance A₁ j := by rw [funext h]

/-- **Null case (Proposition 2, converse).** If two strictly positive profiles on a finite
nonempty taxon set have equal relative abundances at every taxon, then each absolute fold
change `A₂ j / A₁ j` equals `totalAbundance A₂ / totalAbundance A₁`, not necessarily one. -/
theorem absFoldChange_eq_total_ratio [Nonempty ι] (h₁ : ∀ j, 0 < A₁ j) (h₂ : ∀ j, 0 < A₂ j)
    (h : ∀ j, relAbundance A₂ j = relAbundance A₁ j) (j : ι) :
    absFoldChange A₁ A₂ j = totalAbundance A₂ / totalAbundance A₁ := by
  apply (div_eq_div_iff (h₁ j).ne' (totalAbundance_pos h₁).ne').2
  rw [mul_comm (totalAbundance A₂)]
  exact (div_eq_div_iff (totalAbundance_pos h₂).ne' (totalAbundance_pos h₁).ne').1 (h j)

/-- On a finite nonempty taxon set, if both profiles are strictly positive and every taxon's
relative abundance is unchanged, then `A₂ j / A₁ j = A₂ k / A₁ k` for any taxa `j` and `k`. -/
theorem absFoldChange_eq_of_relAbundance_eq [Nonempty ι]
    (h₁ : ∀ j, 0 < A₁ j) (h₂ : ∀ j, 0 < A₂ j)
    (h : ∀ j, relAbundance A₂ j = relAbundance A₁ j) (j k : ι) :
    absFoldChange A₁ A₂ j = absFoldChange A₁ A₂ k :=
  (absFoldChange_eq_total_ratio h₁ h₂ h j).trans (absFoldChange_eq_total_ratio h₁ h₂ h k).symm

/-- **Order preservation (Proposition 3).** For strictly positive profiles on a finite nonempty
taxon set and any `j, k`, the relative fold change at `j` is at most that at `k` if and only
if the absolute fold change at `j` is at most that at `k`. -/
theorem relFoldChange_le_iff [Nonempty ι] (h₁ : ∀ j, 0 < A₁ j) (h₂ : ∀ j, 0 < A₂ j) (j k : ι) :
    relFoldChange A₁ A₂ j ≤ relFoldChange A₁ A₂ k ↔
      absFoldChange A₁ A₂ j ≤ absFoldChange A₁ A₂ k := by
  rw [relFoldChange_eq, relFoldChange_eq,
    mul_le_mul_iff_of_pos_right (div_pos (totalAbundance_pos h₁) (totalAbundance_pos h₂))]

/-- For strictly positive profiles on a finite nonempty taxon set and any `j, k`, the relative
fold change at `j` is strictly less than that at `k` if and only if the absolute fold change
at `j` is strictly less than that at `k`. -/
theorem relFoldChange_lt_iff [Nonempty ι] (h₁ : ∀ j, 0 < A₁ j) (h₂ : ∀ j, 0 < A₂ j) (j k : ι) :
    relFoldChange A₁ A₂ j < relFoldChange A₁ A₂ k ↔
      absFoldChange A₁ A₂ j < absFoldChange A₁ A₂ k := by
  rw [lt_iff_not_ge, lt_iff_not_ge, relFoldChange_le_iff h₁ h₂]

/-- For a real profile `x` on a finite taxon set of size `P > 0`, the sample median is the
average of sorted entries `(P - 1) / 2` and `P / 2` (zero-based), counting every taxon once
and retaining ties. The underlying midpoint median assigns zero to the empty sample. -/
noncomputable def median (x : ι → ℝ) : ℝ := (univ.val.map x).midpointMedian

-- If neither side of a rank has room for all copies of `c`, the entry there must equal `c`.
private theorem eq_at_rank {xs : List ℝ} (hs : xs.SortedLE) (c : ℝ) {i : ℕ}
    (hi : i < xs.length) (hleft : i < xs.count c) (hright : xs.length - (i + 1) < xs.count c) :
    xs[i] = c := by
  have splitCount (n : ℕ) : (xs.take n).count c + (xs.drop n).count c = xs.count c := by
    rw [← List.count_append, List.take_append_drop]
  rcases lt_trichotomy xs[i] c with h | h | h
  · have hn : c ∉ xs.take (i + 1) := by
      intro hc
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem hc
      have hj' : j < i + 1 := hj.trans_le (List.length_take_le _ _)
      rw [List.getElem_take] at he
      exact (not_le_of_gt h) (he ▸ hs.getElem_le_getElem_of_le (by omega : j ≤ i))
    have hc := splitCount (i + 1)
    rw [List.count_eq_zero.mpr hn, zero_add] at hc
    have hb := List.count_le_length (a := c) (l := xs.drop (i + 1))
    rw [List.length_drop, hc] at hb
    omega
  · exact h
  · have hn : c ∉ xs.drop i := by
      intro hc
      obtain ⟨j, hj, he⟩ := List.getElem_of_mem hc
      rw [List.getElem_drop] at he
      exact (not_le_of_gt h) (he ▸ hs.getElem_le_getElem_of_le (Nat.le_add_right i j))
    have hc := splitCount i
    rw [List.count_eq_zero.mpr hn, add_zero] at hc
    have hb := (List.count_le_length (a := c) (l := xs.take i)).trans (List.length_take_le i xs)
    omega

/-- If strictly more than half the indices of a finite real profile `x` have value `c`,
then `median x = c`: both middle entries are `c`, even for an even number of indices. -/
private theorem median_eq_of_strictMajority (x : ι → ℝ) (c : ℝ)
    (hmaj : Fintype.card ι < 2 * (univ.filter fun j ↦ x j = c).card) : median x = c := by
  let s := univ.val.map x
  let xs := s.sort (· ≤ ·)
  have hlen : xs.length = Fintype.card ι := by simp [xs, s]
  have hcount : xs.count c = (univ.filter fun j ↦ x j = c).card := by
    rw [← Multiset.coe_count, Multiset.sort_eq, Multiset.count_map]
    change (univ.filter fun j ↦ c = x j).card = _
    exact congrArg Finset.card (filter_congr fun _ _ ↦ eq_comm)
  have hm : xs.length < 2 * xs.count c := by simpa only [hlen, hcount] using hmaj
  have hb := List.count_le_length (a := c) (l := xs)
  have middle (i : ℕ) (hi : i = (xs.length - 1) / 2 ∨ i = xs.length / 2) :
      xs[i]?.getD 0 = c := by
    have hi' : i < xs.length := by rcases hi with h | h <;> omega
    rw [List.getElem?_eq_getElem hi', Option.getD_some]
    exact eq_at_rank (xs := xs) (s.pairwise_sort (· ≤ ·)).sortedLE c hi' (by omega) (by omega)
  rw [median, Multiset.midpointMedian_eq_sorted]
  change (xs[(xs.length - 1) / 2]?.getD 0 + xs[xs.length / 2]?.getD 0) / 2 = c
  rw [middle _ (Or.inl rfl), middle _ (Or.inr rfl), add_self_div_two]

private theorem relFoldChange_eq_ratio_iff [Nonempty ι]
    (h₁ : ∀ j, 0 < A₁ j) (h₂ : ∀ j, 0 < A₂ j) (j : ι) :
    relFoldChange A₁ A₂ j = totalAbundance A₁ / totalAbundance A₂ ↔ A₂ j = A₁ j := by
  rw [relFoldChange_eq, mul_eq_right₀ (div_pos (totalAbundance_pos h₁) (totalAbundance_pos h₂)).ne',
    absFoldChange, div_eq_one_iff_eq (h₁ j).ne']

/-- **Median under a strict majority (Proposition 4).** For strictly positive profiles on a
finite nonempty taxon set, if strictly more than half the taxa satisfy `A₂ j = A₁ j`, then
`median (relFoldChange A₁ A₂) = totalAbundance A₁ / totalAbundance A₂`. -/
theorem median_relFoldChange [Nonempty ι] (h₁ : ∀ j, 0 < A₁ j) (h₂ : ∀ j, 0 < A₂ j)
    (hmaj : Fintype.card ι < 2 * (univ.filter fun j ↦ A₂ j = A₁ j).card) :
    median (relFoldChange A₁ A₂) = totalAbundance A₁ / totalAbundance A₂ := by
  apply median_eq_of_strictMajority
  rwa [filter_congr fun j _ ↦ relFoldChange_eq_ratio_iff h₁ h₂ j]

/-- **Median rule (Proposition 4).** For strictly positive profiles on a finite nonempty taxon
set with strictly more than half the taxa unchanged, a taxon `j` satisfies `A₂ j = A₁ j` if and
only if `relFoldChange A₁ A₂ j = median (relFoldChange A₁ A₂)`. -/
theorem nonDA_iff_relFoldChange_eq_median [Nonempty ι]
    (h₁ : ∀ j, 0 < A₁ j) (h₂ : ∀ j, 0 < A₂ j)
    (hmaj : Fintype.card ι < 2 * (univ.filter fun j ↦ A₂ j = A₁ j).card) (j : ι) :
    A₂ j = A₁ j ↔ relFoldChange A₁ A₂ j = median (relFoldChange A₁ A₂) := by
  rw [median_relFoldChange h₁ h₂ hmaj]
  exact (relFoldChange_eq_ratio_iff h₁ h₂ j).symm

end Domains.Biology.Omics.ReferenceTaxaFoldChange
