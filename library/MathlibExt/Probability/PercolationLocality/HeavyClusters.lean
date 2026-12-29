/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClusterWitness
public import MathlibExt.Probability.PercolationLocality.BondRelabel

/-! # Measurability of the heavy-cluster event -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation Filter
open scoped NNReal ENNReal

variable {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ)

/-- **Heavy root event.** The sum of the vertex weights from the root $o$ over its open component
is infinite. For modular weights this is the usual heavy-cluster event; for arbitrary real
weights only their nonnegative parts are used.

Source: Local definition for the distinction between heavy and light clusters; see [T.
Hutchcroft, *Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive
graphs* (§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
def heavyEvent (u : V) : Set (Sym2 V → Bool) :=
  {ω | ∑' z, (gcluster G ω u).indicator (fun v => ENNReal.ofReal (D u v)) z = ∞}

private def test (u : V) (n : ℕ) :=
  clusterWitness G u (fun K => (n : ℝ≥0∞) < ∑ z ∈ K, ENNReal.ofReal (D u z))

private theorem exhaustion (u : V) : (⋂ n, test G D u n) = heavyEvent G D u := by
  classical
  ext ω
  let C := gcluster G ω u
  let f z := ENNReal.ofReal (D u z)
  let W := C.indicator f
  change (ω ∈ ⋂ n, test G D u n) ↔ (∑' z, W z) = ∞
  rw [Set.mem_iInter, tsum_eq_iSup_sum]
  constructor
  · intro h
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    obtain ⟨n, hn⟩ := exists_nat_gt r
    obtain ⟨K, hK, hw⟩ := h n
    have hnk : (r : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn.le
    refine hnk.trans (hK.le.trans ((le_of_eq ?_).trans (le_iSup _ K)))
    exact Finset.sum_congr rfl fun z hz => (Set.indicator_of_mem (hw z hz) f).symm
  · intro h n
    have hn := (ENNReal.natCast_lt_top n).trans_eq h.symm
    obtain ⟨K, hK⟩ := lt_iSup_iff.mp hn
    refine ⟨K.filter (· ∈ C), ?_, fun z hz => (Finset.mem_filter.mp hz).2⟩
    change (n : ℝ≥0∞) < ∑ z ∈ K.filter (· ∈ C), f z
    rw [Finset.sum_filter]; exact hK

/-- **Measurable heavy clusters.** On any countable graph the event of infinite weighted
open-cluster volume at a fixed vertex $v$ is measurable.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem measurable_heavy [Countable V] (u : V) : MeasurableSet (heavyEvent G D u) := by
  rw [← exhaustion]
  exact MeasurableSet.iInter fun _ => measurable_clusterWitness G u _

end MathlibExt.Probability.PercolationLocality
