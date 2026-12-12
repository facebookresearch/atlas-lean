/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Peristimulus time histogram

The bin heights of a peristimulus time histogram built from the spike lists of repeated trials,
and the fact that over any finite partition of a window into half-open bins the heights times the
widths sum to the mean spike count per trial.

## Main definitions

- `WantedExt.Biology.PeristimulusTimeHistogramWanted.peristimulusTimeHistogram` : the bin-height
  function, with the partition identity.

The declarations keep the full names under which they were stated with the wanted definition, so
their pages stay linked.

## References

- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (2014), §7.2.2.
-/

@[expose] public section

namespace WantedExt.Biology.PeristimulusTimeHistogramWanted

open scoped BigOperators

open Classical in
/-- Number of spike occurrences in the half-open interval `[a, b)`. Repeated timestamps
in the list contribute separately. -/
noncomputable def spikeCount (spikes : List ℝ) (a b : ℝ) : ℕ :=
  spikes.countP (fun s => decide (s ∈ Set.Ico a b))

/-- Counting over pairwise disjoint pieces that cover `T` adds up to counting over `T`. -/
private lemma sum_countP_eq_countP {M : ℕ} (l : List ℝ) (S : Fin M → Set ℝ) (T : Set ℝ)
    [∀ i, DecidablePred (· ∈ S i)] [DecidablePred (· ∈ T)]
    (hcover : (⋃ i, S i) = T) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∑ i, l.countP (fun s => decide (s ∈ S i)) = l.countP (fun s => decide (s ∈ T)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    congr 1
    by_cases hx : x ∈ T
    · have hx' := hx
      rw [← hcover, Set.mem_iUnion] at hx'
      obtain ⟨i₀, hi₀⟩ := hx'
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀, hx]
      · intro j _ hj
        have hxj : x ∉ S j := fun h => Set.disjoint_left.1 (hdisj j i₀ hj) h hi₀
        simp [hxj]
      · simp
    · have hxi : ∀ i, x ∉ S i := fun i hi => hx (hcover ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      simp [hxi, hx]

/-- **Peristimulus time histogram.** The lists `spikes k` record all spike occurrences
of one neuron in `K` complete repetitions of the same stimulus, aligned at the same
stimulus event. Times and widths are in seconds, and `hK` requires at least one trial.
For every positive width `Δ`, the height of the common bin `[t, t + Δ)` is the total
spike count across trials divided by `K * Δ`, in spikes per second.

For any finite partition of an observation window into positive-width, pairwise
disjoint half-open bins, the sum of height times width equals the mean spike count
per trial in that window. The bins cover exactly the window and may have different
widths, but each bin is shared by all trials. Lists provide finite counts while
preserving every spike occurrence, including multiple spikes in the same bin.
No distributional or Poisson hypothesis is required.

Source for the bin height: W. Gerstner, W. M. Kistler, R. Naud and L. Paninski,
*Neuronal Dynamics* (Cambridge University Press, 2014), §7.2.2, Eq. (7.6),
https://neuronaldynamics.epfl.ch/online/Ch7.S2.html. The source does not state the
identity for a partition. -/
@[nolint unusedArguments]
public noncomputable def peristimulusTimeHistogram
    (K : ℕ) (hK : 0 < K) (spikes : Fin K → List ℝ) :
    {height : ℝ → ℝ → ℝ //
      (∀ (t Δ : ℝ), 0 < Δ →
        height t Δ =
          (∑ k : Fin K, (spikeCount (spikes k) t (t + Δ) : ℝ)) / ((K : ℝ) * Δ)) ∧
      ∀ (a b : ℝ) (M : ℕ) (left width : Fin M → ℝ)
        (hwidth : ∀ i, 0 < width i)
        (hcover : (⋃ i, Set.Ico (left i) (left i + width i)) = Set.Ico a b)
        (hdisjoint : ∀ i j, i ≠ j →
          Disjoint (Set.Ico (left i) (left i + width i))
            (Set.Ico (left j) (left j + width j))),
        (∑ i : Fin M, height (left i) (width i) * width i) =
          (∑ k : Fin K, (spikeCount (spikes k) a b : ℝ)) / (K : ℝ)} :=
  ⟨fun t Δ => (∑ k : Fin K, (spikeCount (spikes k) t (t + Δ) : ℝ)) / ((K : ℝ) * Δ),
    fun _ _ _ => rfl,
    fun a b M left width hwidth hcover hdisjoint => by
      have hterm : ∀ i : Fin M,
          (∑ k : Fin K, (spikeCount (spikes k) (left i) (left i + width i) : ℝ)) /
              ((K : ℝ) * width i) * width i =
            (∑ k : Fin K, (spikeCount (spikes k) (left i) (left i + width i) : ℝ)) / K := by
        intro i
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (hwidth i).ne']
      refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := sum_countP_eq_countP (spikes k)
        (fun i => Set.Ico (left i) (left i + width i)) (Set.Ico a b) hcover hdisjoint
      simp only [spikeCount]
      exact_mod_cast hk⟩

end WantedExt.Biology.PeristimulusTimeHistogramWanted
