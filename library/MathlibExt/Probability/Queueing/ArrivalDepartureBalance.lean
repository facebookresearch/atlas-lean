/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Probability.IdentDistrib
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Pathwise comparison of the queue lengths seen by arriving and departing customers -/

public section

open Finset Filter Set MeasureTheory
open scoped Topology NNReal

namespace ProbabilityTheory.Queueing

/-- **Counts of arrivals and departures seeing selected queue lengths.** For queue lengths $L_j$
at successive event epochs, the first count records upward steps among the first $N$ events
whose starting level is in $S$. The second records downward steps whose ending level is in $S$.

Source: N. D. van Foreest, *Level Crossing and Balance Equations*,
[§4.6, (4.6.1)–(4.6.3)](https://nicky.vanforeest.com/courses/sor/level_crossing.html),
uses single levels for unit jumps; here the counts allow a set of levels. -/
@[expose] noncomputable def queueEpochCounts (L : ℕ → ℕ) (N : ℕ) (S : Set ℕ) : ℕ × ℕ := by
  classical
  exact ⟨∑ k ∈ Finset.range N, if L k < L (k + 1) ∧ L k ∈ S then 1 else 0,
    ∑ k ∈ Finset.range N, if L (k + 1) < L k ∧ L (k + 1) ∈ S then 1 else 0⟩

open scoped Classical in
private noncomputable abbrev rank (S : Set ℕ) := Nat.count (· ∈ S)

private lemma rank_singleton (i q : ℕ) : rank {i} q = if i < q then 1 else 0 := by
  classical by_cases hi : i < q <;> simp [rank, Nat.count_eq_card_filter_range, hi]

private lemma rank_compl (S : Set ℕ) (q : ℕ) : rank S q + rank Sᶜ q = q := by
  classical simpa only [rank, Nat.count_eq_card_filter_range, mem_compl_iff, card_range] using
    Finset.card_filter_add_card_filter_not (s := Finset.range q) (fun i ↦ i ∈ S)

private lemma balance (L : ℕ → ℕ) (jump : ∀ k, L (k + 1) = L k + 1 ∨ L k = L (k + 1) + 1)
    (N : ℕ) (S : Set ℕ) :
    (queueEpochCounts L N S).1 + rank S (L 0) = (queueEpochCounts L N S).2 + rank S (L N) := by
  classical
  have succ (q : ℕ) : rank S (q + 1) = rank S q + (if q ∈ S then 1 else 0) := Nat.count_succ _ q
  induction N with
  | zero => simp [queueEpochCounts]
  | succ n ih =>
    let z := queueEpochCounts L n S
    change z.1 + _ = z.2 + _ at ih
    simp only [queueEpochCounts, sum_range_succ]
    change (z.1 + _) + _ = (z.2 + _) + _
    rcases jump n with up | down
    · have h : L n < L (n + 1) := by omega
      simp only [h, h.not_gt, true_and, false_and, ite_false, add_zero]
      rw [up, succ]; omega
    · have h : L (n + 1) < L n := by omega
      have hh := succ (L (n + 1)); rw [← down] at hh
      simp only [h, h.not_gt, true_and, false_and, ite_false, add_zero]; omega

private lemma counts_le (L : ℕ → ℕ) (N : ℕ) (S : Set ℕ) :
    (queueEpochCounts L N S).1 ≤ (queueEpochCounts L N univ).1 ∧
    (queueEpochCounts L N S).2 ≤ (queueEpochCounts L N univ).2 := by
  classical
  simp only [queueEpochCounts, mem_univ, and_true]
  constructor <;> apply sum_le_sum <;> intro k _ <;> split_ifs <;> simp_all

-- When A ≥ D, the arrival histogram contains the departure histogram. The unmatched
-- counts on any event are at most A-D. Keep that common mass when normalizing.
private lemma fraction_bound {a d A D : ℝ} (hD : 0 < D) (hDA : D ≤ A) (hd : 0 ≤ d)
    (hdD : d ≤ D) (hda : d ≤ a) (hex : a - d ≤ A - D) : |a / A - d / D| ≤ (A - D) / A := by
  have hA := hD.trans_le hDA
  have hAD := mul_pos hA hD
  have h₁ : a / A - d / D = (a * D - d * A) / (A * D) := by field_simp
  have h₂ : (A - D) / A = ((A - D) * D) / (A * D) := by field_simp
  rw [h₁, h₂, abs_div, abs_of_pos hAD, div_le_div_iff_of_pos_right hAD, abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hdD) (sub_nonneg.mpr hDA),
      mul_nonneg (sub_nonneg.mpr hda) hD.le]
  · nlinarith [mul_nonneg hd (sub_nonneg.mpr hDA), mul_le_mul_of_nonneg_right hex hD.le]

open scoped Classical in
/-- **Arrival and departure queue lengths on a finite observation interval.** Suppose every
event changes the queue length by one. At each level the arrival count and the departure count
differ by at most one. For any set of levels $S$, their signed difference is the change in the
number of levels of $S$ strictly below the queue length, from the initial to the final epoch.
If the total arrival and departure counts $A,D$ are positive, the two empirical fractions
for $S$ differ by at most $|A-D|/\max(A,D)$.

Sources:
- N. D. van Foreest, *Level Crossing and Balance Equations*,
  [§4.6, (4.6.3)](https://nicky.vanforeest.com/courses/sor/level_crossing.html), for the
  single-level discrepancy. The endpoint identity and uniform fraction bound are derived here.
- I. Adan and J. Resing, *Queueing Systems* (2015),
  [§7.1, pp. 61–62](https://www.win.tue.nl/~iadan/queueing.pdf#page=62), for comparing
  pre-arrival and post-departure counts by crossings. -/
theorem queue_epoch_crossing_balance (L : ℕ → ℕ)
    (jump : ∀ k, L (k + 1) = L k + 1 ∨ L k = L (k + 1) + 1) (N : ℕ) :
    let counts := queueEpochCounts L N
    let A := (counts univ).1
    let D := (counts univ).2
    (∀ i : ℕ, |((counts {i}).1 : ℤ) - (counts {i}).2| ≤ 1) ∧
    (∀ S : Set ℕ, let below := fun q : ℕ ↦ ((range q).filter (· ∈ S)).card
      (counts S).1 + below (L 0) = (counts S).2 + below (L N)) ∧
    (∀ S : Set ℕ, 0 < A → 0 < D →
      |((counts S).1 : ℝ) / A - (counts S).2 / D| ≤ |(A : ℝ) - D| / max (A : ℝ) D) := by
  classical
  intro counts A D
  refine ⟨fun i ↦ ?_, fun S ↦ ?_, fun S hA hD ↦ ?_⟩
  · have e := balance L jump N {i}; simp only [rank_singleton] at e
    change |((queueEpochCounts L N {i}).1 : ℤ) - (queueEpochCounts L N {i}).2| ≤ 1
    rw [abs_le]; split_ifs at e <;> omega
  · simpa only [rank, Nat.count_eq_card_filter_range] using balance L jump N S
  · have e := balance L jump N S
    have tot := balance L jump N univ
    have ru (z : ℕ) : rank Set.univ z = z := by simp [rank, Nat.count_eq_card_filter_range]
    simp only [ru] at tot
    let a := (counts S).1; let d := (counts S).2
    change a + _ = d + _ at e; change A + _ = D + _ at tot
    obtain ⟨ha, hd⟩ := counts_le L N S
    have compl₀ := rank_compl S (L 0); have complN := rank_compl S (L N)
    change |(a : ℝ) / A - d / D| ≤ |(A : ℝ) - D| / max (A : ℝ) D
    change a ≤ A at ha; change d ≤ D at hd
    have mono (T : Set ℕ) : Monotone (rank T) := Nat.count_monotone _
    by_cases order : D ≤ A
    · have q : L 0 ≤ L N := by omega
      have u := mono S q; have v := mono Sᶜ q
      have hr : (D : ℝ) ≤ A := by exact_mod_cast order
      rw [abs_of_nonneg (sub_nonneg.mpr hr), max_eq_left hr]
      apply fraction_bound (by exact_mod_cast hD) (by exact_mod_cast order) (by positivity)
        (by exact_mod_cast hd) (by exact_mod_cast (show d ≤ a by omega))
      exact_mod_cast (show (a : ℤ) - d ≤ (A : ℤ) - D by omega)
    · have q : L N ≤ L 0 := by omega
      have u := mono S q; have v := mono Sᶜ q
      have hr : (A : ℝ) ≤ D := by exact_mod_cast (le_of_not_ge order)
      rw [abs_sub_comm ((a : ℝ) / A), abs_of_nonpos (sub_nonpos.mpr hr), max_eq_right hr, neg_sub]
      apply fraction_bound (by exact_mod_cast hA) (by exact_mod_cast le_of_not_ge order)
        (by positivity)
        (by exact_mod_cast ha) (by exact_mod_cast (show a ≤ d by omega))
      exact_mod_cast (show (d : ℤ) - a ≤ (D : ℤ) - A by omega)

/-- **Limits of arrival and departure fractions along a queue path.** Suppose each event
is a single arrival or departure. Let $N(t)$ be the event index at observation time $t$.
At every horizon, the two counts at each individual level differ by at most one. If the
ratio of total arrivals to departures tends to one, the difference of the fractions
seeing levels in $S$ tends to zero. Thus either fraction converges to a given value exactly
when the other does. The set $S$ may even vary with $t$; in particular the claim applies to
each fixed queue length, measured before arrival and after departure.

Source: I. Adan and J. Resing, *Queueing Systems* (2015),
[§7.1, pp. 61–62](https://www.win.tue.nl/~iadan/queueing.pdf#page=62), compare limiting
arrival and departure frequencies at each fixed level. The uniform pathwise conclusion for
varying sets under the count-ratio hypothesis is derived here. -/
theorem arrival_departure_queue_length_limits (L : ℕ → ℕ)
    (jump : ∀ k, L (k + 1) = L k + 1 ∨ L k = L (k + 1) + 1) (N : ℝ≥0 → ℕ) :
    let A := fun t ↦ ((queueEpochCounts L (N t) Set.univ).1 : ℝ)
    let D := fun t ↦ ((queueEpochCounts L (N t) Set.univ).2 : ℝ)
    (∀ t i, let counts := queueEpochCounts L (N t) {i}
      |(counts.1 : ℤ) - counts.2| ≤ 1) ∧
    (Tendsto (fun t ↦ A t / D t) atTop (𝓝 1) → ∀ S : ℝ≥0 → Set ℕ,
      let a := fun t ↦ (queueEpochCounts L (N t) (S t)).1 / A t
      let d := fun t ↦ (queueEpochCounts L (N t) (S t)).2 / D t
      Tendsto (fun t ↦ a t - d t) atTop (𝓝 0) ∧
      ∀ p : ℝ, Tendsto a atTop (𝓝 p) ↔ Tendsto d atTop (𝓝 p)) := by
  intro A D
  refine ⟨fun t i ↦ (queue_epoch_crossing_balance L jump (N t)).1 i, ?_⟩
  intro hr S a d
  have hb : Tendsto (fun t ↦ |A t / D t - 1|) atTop (𝓝 0) := by
    simpa using (hr.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
  have e : Tendsto (fun t ↦ a t - d t) atTop (𝓝 0) := by
    have he : ∀ᶠ t in atTop, |a t - d t| ≤ |A t / D t - 1| := by
      filter_upwards [hr.eventually_const_lt (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
      have ha : 0 < A t := lt_of_le_of_ne (Nat.cast_nonneg _) (fun h ↦ by simp [← h] at ht)
      have hd : 0 < D t := lt_of_le_of_ne (Nat.cast_nonneg _) (fun h ↦ by simp [← h] at ht)
      have h := (queue_epoch_crossing_balance L jump (N t)).2.2 (S t)
        (Nat.cast_pos.mp ha) (Nat.cast_pos.mp hd)
      calc |a t - d t| ≤ |A t - D t| / max (A t) (D t) := h
           _ ≤ |A t - D t| / D t := div_le_div_of_nonneg_left (abs_nonneg _) hd (le_max_right ..)
           _ = |A t / D t - 1| := by
             rw [show A t / D t - 1 = (A t - D t) / D t by field_simp, abs_div, abs_of_pos hd]
    exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using he) hb
  refine ⟨e, fun p ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · simpa using h.sub e
  · simpa using e.add h

/-- **Expected crossing counts for equal endpoint laws.** Observe a random queue path with unit
jumps up to a finite, possibly random event index. If the initial and final occupancies have
the same distribution, the expected number of arrivals finding any given level equals the
expected number of departures leaving that level, provided the arrival count is integrable.
No assumption on the mean queue length or independence of the observation index is needed.

Source: I. Adan and J. Resing, *Queueing Systems* (2015),
[§7.1, p. 62](https://www.win.tue.nl/~iadan/queueing.pdf#page=62), equate the equilibrium
upward and downward crossing rates. The finite-interval statement under equality of the two
endpoint laws is not stated there and is proved here. -/
theorem integral_queue_epoch_counts_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L : Ω → ℕ → ℕ) (N : Ω → ℕ)
    (jump : ∀ᵐ ω ∂μ, ∀ k, L ω (k + 1) = L ω k + 1 ∨ L ω k = L ω (k + 1) + 1)
    (ends : IdentDistrib (fun ω ↦ L ω 0) (fun ω ↦ L ω (N ω)) μ μ) (i : ℕ) :
    let a := fun ω ↦ ((queueEpochCounts (L ω) (N ω) {i}).1 : ℝ)
    let d := fun ω ↦ ((queueEpochCounts (L ω) (N ω) {i}).2 : ℝ)
    Integrable a μ → Integrable d μ ∧ (∫ ω, a ω ∂μ) = ∫ ω, d ω ∂μ := by
  classical
  intro a d ha
  let g := fun q : ℕ ↦ if i < q then (1 : ℝ) else 0
  let start := fun ω ↦ g (L ω 0)
  let stop := fun ω ↦ g (L ω (N ω))
  have pair := ends.comp (Measurable.of_discrete (f := g))
  have bnd (q : ℕ) : ‖g q‖ ≤ 1 := by dsimp [g]; split_ifs <;> norm_num
  have hs : Integrable start μ := Integrable.of_bound pair.aemeasurable_fst.aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ bnd (L ω 0))
  have ht : Integrable stop μ := pair.integrable_snd hs
  have same : (∫ ω, start ω ∂μ) = ∫ ω, stop ω ∂μ := pair.integral_eq
  have eqn : d =ᵐ[μ] a + start - stop := by
    filter_upwards [jump] with ω h
    have eqn := balance (L ω) h (N ω) {i}
    simp only [rank_singleton] at eqn
    change ((queueEpochCounts (L ω) (N ω) {i}).2 : ℝ) = _
    dsimp only [Pi.sub_apply, Pi.add_apply, a, start, stop, g]
    rw [eq_sub_iff_add_eq]
    by_cases h₀ : i < L ω 0 <;> by_cases hN : i < L ω (N ω) <;>
      simp only [h₀, hN, ite_true, ite_false] at eqn ⊢ <;> exact_mod_cast eqn.symm
  refine ⟨((ha.add hs).sub ht).congr eqn.symm, ?_⟩
  rw [integral_congr_ae eqn, integral_sub' (ha.add hs) ht, integral_add' ha hs, same,
    add_sub_cancel_right]

end ProbabilityTheory.Queueing
