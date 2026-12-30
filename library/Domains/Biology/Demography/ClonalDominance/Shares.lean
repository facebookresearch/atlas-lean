/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.ClonalDominance.Growth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Calendar-time clone sizes, shares, and repertoire comparisons -/

open MeasureTheory Set Finset
open scoped ENNReal Topology

@[expose] public section

namespace Domains.Biology.Demography.ClonalDominance

/-- One sample path of the arrival and clonal count processes. Indices start at zero;
`arrivals t` counts the founders present by time `t`. Times at infinity represent founders
that never arrive. An arrival law must match the count with the ordered epochs.

Source: Hyrien and Yanev, [PMC11161549, equation (9), §§3.5.2 and 5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
structure Repertoire where
  /-- Calendar-time number of founder arrivals. -/
  arrivals : ℝ → ℕ
  /-- Time of each successive founder. -/
  arrivalTime : ℕ → ℝ≥0∞
  /-- Number of live descendants measured at each clone's own age. -/
  cloneSize : ℕ → ℝ → ℕ

variable (C : Repertoire)

/-- Clone count on the calendar clock. A founder not counted by the observation, or never
arriving, contributes zero. This avoids interpreting the `toReal` of infinite time as an age.

Source: Hyrien and Yanev, [PMC11161549, equations (9), (21), and §5.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def count (t : ℝ) (k : ℕ) : ℕ :=
  if k < C.arrivals t ∧ C.arrivalTime k ≠ ⊤ then C.cloneSize k (t - (C.arrivalTime k).toReal)
  else 0

/-- Total number of cells descended from the founders observed by time `t`.

Source: Hyrien and Yanev, [PMC11161549, §§3.6 and 5.1, total Y(t)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def total (t : ℝ) : ℕ := ∑ k ∈ range (C.arrivals t), count C t k

/-- Relative clone abundance, taking the paper's zero convention for an empty population.

Source: Hyrien and Yanev, [PMC11161549, §5.1, definition of F_k](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def share (t : ℝ) (k : ℕ) : ℝ := (count C t k : ℝ) / (total C t : ℝ)

/-- Dominance among already founded clones is the weak maximum of their counts. Ties are
allowed, as in the source. If all observed clones have vanished, the comparison alone still
allows zero-size ties; a biological claim about positive dominance needs a positive total.

Source: Hyrien and Yanev, [PMC11161549, §5.1, Definition 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
def Dominates (t : ℝ) (k : ℕ) : Prop :=
  k < C.arrivals t ∧ ∀ j < C.arrivals t, count C t j ≤ count C t k

/-- Each clone count is bounded by the total, including for a founder not yet arrived.

Source: Hyrien and Yanev, [PMC11161549, §5.1, definition of F_k](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The bound follows by retaining one summand. -/
theorem count_le_total (t : ℝ) (k : ℕ) : count C t k ≤ total C t := by
  by_cases hk : k < C.arrivals t
  · exact single_le_sum (f := count C t) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  · simp [count, hk]

/-- With a positive total, the normalized abundances sum to one over the arrived founders.

Source: Hyrien and Yanev, [PMC11161549, §5.1 and equation (21)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This is the finite-sum normalization identity. -/
theorem sum_share_eq_one (t : ℝ) (ht : 0 < total C t) :
    ∑ k ∈ range (C.arrivals t), share C t k = 1 := by
  unfold share
  rw [← Finset.sum_div]
  have hsum : ∑ k ∈ range (C.arrivals t), (count C t k : ℝ) = (total C t : ℝ) := by
    unfold total
    norm_cast
  rw [hsum, div_self (by exact_mod_cast ht.ne')]

/-- If the comparison clone has positive size, the total cancels from the ratio of shares.
The limit in Proposition 4 concerns such a surviving comparison clone.

Source: Hyrien and Yanev, [PMC11161549, §5.3 and proof of Proposition 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

The identity is derived here without division by a vanished clone. -/
theorem share_ratio (t : ℝ) (i j : ℕ) (h : 0 < count C t j) :
    share C t i / share C t j = (count C t i : ℝ) / (count C t j : ℝ) := by
  have hj : (count C t j : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have ht : (total C t : ℝ) ≠ 0 := by exact_mod_cast (h.trans_le (count_le_total C t j)).ne'
  unfold share
  field_simp [hj, ht]

/-- Each clone share is at most its count divided by the size of a present comparison clone.

Source: Hyrien and Yanev, [PMC11161549, proof of Proposition 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/).

This is the finite-population inequality preceding the limit. -/
theorem share_le_count_ratio (t : ℝ) (i j : ℕ) (h : 0 < count C t j) :
    share C t i ≤ (count C t i : ℝ) / (count C t j : ℝ) := by
  unfold share
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h)
    (by exact_mod_cast count_le_total C t j)

/-- Simpson concentration, not inverse-Simpson diversity. When the total is positive,
this is the probability of drawing the same clone twice with replacement. At an empty
observation the totalized value is zero, not a sampling probability.

Source: Hyrien and Yanev, [PMC11161549, §5.1, equation (21)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def simpson (t : ℝ) : ℝ := ∑ k ∈ range (C.arrivals t), share C t k ^ 2

/-- Calendar-time Bray–Curtis comparison over the earlier cohort `t` with later observation `u`.
Raw counts, not normalized shares, enter the numerator. The denominator is the sum of the
complete sizes. For `t ≤ u` this is the §5.1 normalized count comparison when that sum is
positive. At two empty observations it returns zero by convention, not a dissimilarity.

Source: Hyrien and Yanev, [PMC11161549, §5.1, paragraph after (21)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def brayCurtis (t u : ℝ) : ℝ :=
  (∑ k ∈ range (C.arrivals t), |(count C u k : ℝ) - (count C t k : ℝ)|) /
    ((total C u : ℝ) + (total C t : ℝ))

/-- Bhattacharyya overlap of the two normalized compositions when both totals are positive.
Founders missing at the earlier observation contribute zero, so the earlier cohort suffices
when `t ≤ u`. With an empty observation the totalized overlap is zero by convention.

Source: Hyrien and Yanev, [PMC11161549, §5.1, paragraph after (21)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def bhattacharyya (t u : ℝ) : ℝ :=
  ∑ k ∈ range (C.arrivals t), Real.sqrt (share C u k * share C t k)

/-- Proportion of similarity, using the earlier founder range as displayed in §5.1, for `t ≤ u`
and two positive totals. The raw formula returns one at two empty observations; this is a
convention, not evidence of compositional similarity.

Source: Hyrien and Yanev, [PMC11161549, §5.1, paragraph after (21)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def similarity (t u : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * ∑ k ∈ range (C.arrivals t), |share C u k - share C t k|

/-- The indices with positive live counts, rather than all founders ever observed.

Source: Hyrien and Yanev, [PMC11161549, §5.1, clonal richness](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def livingClones (t : ℝ) : Finset ℕ :=
  (range (C.arrivals t)).filter (fun k => 0 < count C t k)

/-- Jaccard distance between the living clone sets. If both are empty, this totalized
extension takes the distance to be zero; the source uses nonempty repertoires.

Source: Hyrien and Yanev, [PMC11161549, equations (14) and (25), Proposition 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def jaccard (t u : ℝ) : ℝ :=
  let a := livingClones C t
  let b := livingClones C u
  if (a ∪ b).Nonempty then 1 - ((a ∩ b).card : ℝ) / ((a ∪ b).card : ℝ) else 0

/-- Hellinger distance, the square root of one minus the Bhattacharyya coefficient.
Its interpretation as a distance between probability profiles uses two positive totals.
At two empty observations the value is one by convention, not biological dissimilarity.

Source: Hyrien and Yanev, [PMC11161549, equation (16) and after (18)](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def hellinger (t u : ℝ) : ℝ := Real.sqrt (1 - bhattacharyya C t u)

/-- The initial-delay factor in the common-rate limit. Founders never arriving have weight zero.

Source: Hyrien and Yanev, [PMC11161549, Proposition 3 and its proof](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def discount (a : ℝ) (s : ℝ≥0∞) : ℝ :=
  if s = ⊤ then 0 else Real.exp (-(a * s.toReal))

/-- The limiting weight of a founder, including the calendar-time discount. It is normalized
by the sum over all founders only when that sum is finite and strictly positive.

Source: Hyrien and Yanev, [PMC11161549, Proposition 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC11161549/). -/
noncomputable def weight (a : ℝ) (W : ℕ → ℝ) (k : ℕ) : ℝ := W k * discount a (C.arrivalTime k)

end Domains.Biology.Demography.ClonalDominance
