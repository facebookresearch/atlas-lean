/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.CompletelyRegular
/-!
# Connected sets of subsequential limits

Compactness gives a convergent subsequence. When successive jumps tend to zero it also puts a
constraint on all subsequential limits together: they cannot split into two separated pieces.
-/

public section

open Filter Set Metric
open scoped Topology

namespace MathlibExt.Metric

/-- **A sequence confined eventually to a compact set has connected limits if its jumps vanish.**
In a metric space, suppose a sequence is eventually in a compact set and the distances between
consecutive terms tend to zero. Its set of subsequential limits is nonempty, compact and
connected. No connectedness of the containing set is needed.

Source: proved here. For the related existence of a convergent subsequence of a bounded complex
sequence see Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.7, p. 143,
https://www.jirka.org/ra/. Mathlib supplies `tendsto_subseq_of_bounded`; the connectedness
conclusion uses the additional assumption on the jumps. -/
theorem compact_connected_clusterSet_of_tendsto_step {X : Type*} [MetricSpace X]
    {x : ℕ → X} {s : Set X} (hs : IsCompact s) (hx : ∀ᶠ n in atTop, x n ∈ s)
    (hstep : Tendsto (fun n ↦ dist (x (n + 1)) (x n)) atTop (𝓝 0)) :
    IsCompact {a | MapClusterPt a atTop x} ∧ IsConnected {a | MapClusterPt a atTop x} := by
  let C := {a | MapClusterPt a atTop x}
  have hc : IsClosed C := isClosed_setOfPred_clusterPt
  have hcs : IsCompact C :=
    hs.of_isClosed_subset hc (fun _ ha ↦ hs.isClosed.mem_of_mapClusterPt ha hx)
  obtain ⟨a, _, ha⟩ := hs.exists_mapClusterPt_of_frequently hx.frequently
  refine ⟨hcs, ⟨a, ha⟩, (isPreconnected_iff_subset_of_fully_disjoint_closed hc).mpr ?_⟩
  intro u v hu hv hcover huv
  by_cases hCv : C ⊆ v
  · exact Or.inr hCv
  left
  obtain ⟨p, hp, hpv⟩ := not_subset.mp hCv
  let A := C ∩ u
  let B := C ∩ v
  have hAB : Disjoint A B := huv.mono inter_subset_right inter_subset_right
  obtain ⟨r, hr, hsep⟩ := hAB.exists_thickenings (hcs.inter_right hu) (hc.inter hv)
  have hhalf : 0 < r / 2 := half_pos hr
  let U := thickening (r / 2) A
  let V := thickening (r / 2) B
  have cover : C ⊆ U ∪ V := by
    intro q hq
    rcases hcover hq with h | h
    · exact Or.inl (self_subset_thickening hhalf A ⟨hq, h⟩)
    · exact Or.inr (self_subset_thickening hhalf B ⟨hq, h⟩)
  have near := hs.tendsto_nhdsSet_of_mapClusterPt hx (s' := C) (fun _ _ h ↦ h)
  have ev : ∀ᶠ n in atTop, x n ∈ U ∪ V :=
    near ((isOpen_thickening.union isOpen_thickening).mem_nhdsSet.mpr cover)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ev.and ((tendsto_order.mp hstep).2 _ hhalf))
  have hpU : p ∈ U := self_subset_thickening hhalf A ⟨hp, (hcover hp).resolve_right hpv⟩
  obtain ⟨m, hm, hstart⟩ := frequently_atTop.mp (hp.frequently (isOpen_thickening.mem_nhds hpU)) N
  have stay (k : ℕ) (hk : m ≤ k) : x k ∈ U := by
    induction k, hk using Nat.le_induction with
    | base => exact hstart
    | succ k hk ih =>
      obtain ⟨z, hz, hzdist⟩ := mem_thickening_iff.mp ih
      have hnear : x (k + 1) ∈ thickening r A := mem_thickening_iff.mpr ⟨z, hz,
        by linarith [(hN k (hm.trans hk)).2, dist_triangle (x (k + 1)) (x k) z]⟩
      exact (hN (k + 1) (by omega)).1.resolve_right fun hV ↦
        Set.disjoint_left.mp hsep hnear (thickening_mono (by linarith : r / 2 ≤ r) B hV)
  intro q hq
  by_contra hqu
  have hqV : q ∈ V := self_subset_thickening hhalf B ⟨hq, (hcover hq).resolve_left hqu⟩
  obtain ⟨k, hk, hkV⟩ := frequently_atTop.mp (hq.frequently (isOpen_thickening.mem_nhds hqV)) m
  exact Set.disjoint_left.mp hsep (thickening_mono (by linarith : r / 2 ≤ r) A (stay k hk))
    (thickening_mono (by linarith : r / 2 ≤ r) B hkV)

/-- **With compact confinement and vanishing jumps, countably many cluster points force a limit.**
Let a sequence in a metric space eventually lie in a compact subset and suppose the distance
between each term and its successor tends to zero. Then it converges to a point of the space
if and only if it has at most countably many subsequential limits. Thus a nonconvergent
sequence under these hypotheses has uncountably many different subsequential limits.

Source: proved here. Compare Jiří Lebl, *Basic Analysis II*, v6.3, §11.1, Exercise 11.1.7,
p. 143, https://www.jirka.org/ra/, on existence of one convergent subsequence in the bounded
complex case. The countability criterion follows from connectedness and is not the exercise. -/
theorem countable_clusterSet_iff_tendsto_of_tendsto_step {X : Type*} [MetricSpace X]
    {x : ℕ → X} {s : Set X} (hs : IsCompact s) (hx : ∀ᶠ n in atTop, x n ∈ s)
    (hstep : Tendsto (fun n ↦ dist (x (n + 1)) (x n)) atTop (𝓝 0)) :
    {a | MapClusterPt a atTop x}.Countable ↔ ∃ a, Tendsto x atTop (𝓝 a) := by
  constructor
  · intro hcount
    have hC := (compact_connected_clusterSet_of_tendsto_step hs hx hstep).2
    obtain ⟨a, ha⟩ := hC.nonempty
    have hone := hcount.isTotallyDisconnected _ Subset.rfl hC.isPreconnected
    exact ⟨a, hs.tendsto_nhds_of_unique_mapClusterPt hx (fun _ _ h ↦ hone h ha)⟩
  · rintro ⟨a, ha⟩
    apply (countable_singleton a).mono
    intro b hb
    obtain ⟨φ, hφ, hsub⟩ := MapClusterPt.tendsto_subseq hb
    exact tendsto_nhds_unique hsub (ha.comp hφ.tendsto_atTop)

end MathlibExt.Metric
