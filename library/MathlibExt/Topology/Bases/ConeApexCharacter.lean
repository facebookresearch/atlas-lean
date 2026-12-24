/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Bases.ConeApexCollars
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic

/-! # The countability obstruction at the cone apex -/
noncomputable section
open Set Filter Function Topology
universe u
namespace ConeApex
variable {X : Type u} [TopologicalSpace X] [Nonempty X]
local notation "Cone" T:arg => TopCat.cone (TopCat.of T)
local notation "apex" T:arg => TopCat.conePoint (TopCat.of T) PUnit.unit

private lemma in_arm (x : X) {V : Set (Cone X)} (hv : V ∈ 𝓝 (apex X)) :
    ∃ t : unitInterval, t < 1 ∧ mark x t ∈ V := by
  have c : Continuous (mark x) := mark_quotient.continuous.comp
    (continuous_const.prodMk continuous_id)
  have h : (mark x) ⁻¹' V ∈ 𝓝 (1 : unitInterval) := c.continuousAt (by rwa [mark_top])
  have : (𝓝[<] (1 : unitInterval)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have lt : ∀ᶠ t : unitInterval in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  exact (lt.and (mem_nhdsWithin_of_mem_nhds h)).exists

omit [Nonempty X] in
private lemma closed_marks [T1Space X] (x : ℕ → X) (h : ∀ a, ¬ MapClusterPt a atTop x)
    (t : ℕ → unitInterval) : IsClosed (range (fun n ↦ (x n, t n))) := by
  have lf : LocallyFinite (fun n ↦ {(x n, t n)}) := by
    intro q; have hq := h q.1
    simp only [mapClusterPt_iff_frequently, not_forall, exists_prop, not_frequently] at hq
    obtain ⟨U, hu, avoid⟩ := hq
    obtain ⟨k, hk⟩ := eventually_atTop.mp avoid
    refine ⟨Prod.fst ⁻¹' U, continuous_fst.continuousAt hu, (finite_lt_nat k).subset ?_⟩
    intro n hm; obtain ⟨z, hz, hzu⟩ := hm; obtain rfl : z = (x n, t n) := hz
    exact lt_of_not_ge (fun hn ↦ hk n hn hzu)
  rw [range_eq_iUnion]; exact lf.isClosed_iUnion fun _ ↦ isClosed_singleton

/-- **Countable families of cone neighborhoods can fail to be cofinal.**
Suppose a nonempty T₁ base admits a sequence without a cluster point. Given any sequence
of apex neighborhoods, there is an open apex neighborhood containing none of them as a
subset.

Source: Derived here for the quotient cone in A. Hatcher, *Algebraic Topology*, author's
online edition, Ch. 0, p. 9 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem diagonal_obstruction [T1Space X] (x : ℕ → X)
    (hx : ∀ y, ¬ MapClusterPt y atTop x) (U : ℕ → Set (Cone X)) (hu : ∀ n, U n ∈ 𝓝 (apex X)) :
    ∃ V : Set (Cone X), IsOpen V ∧ apex X ∈ V ∧ ∀ n, ¬ U n ⊆ V := by
  choose t below inside using fun n ↦ in_arm (x n) (hu n)
  -- Remove one off-apex mark per candidate neighborhood.
  let points := range (fun n ↦ mark (x n) (t n))
  have eq : uncurry (mark (X := X)) ⁻¹' points = range (fun n ↦ (x n, t n)) := by
    ext ⟨y, s⟩; constructor
    · rintro ⟨n, en⟩; rcases (mark_eq_iff ..).mp en with e | e
      · exact ⟨n, Prod.ext e.1 e.2⟩
      · exact (below n).ne e.1 |>.elim
    · rintro ⟨n, e⟩; exact ⟨n, congrArg (uncurry mark) e⟩
  refine ⟨pointsᶜ, ?_, ?_, fun n sub ↦ sub (inside n) (mem_range_self n)⟩
  · apply mark_quotient.isOpen_preimage.mp
    rw [preimage_compl, eq]; exact (closed_marks x hx t).isOpen_compl
  · rintro ⟨n, h⟩; change mark (x n) (t n) = apex X at h
    exact (below n).ne (by rw [← height_mark (x n) (t n), h, height_apex])

private lemma countablyCompact_of_apex [T1Space X] (hc : (𝓝 (apex X)).IsCountablyGenerated) :
    CountablyCompactSpace X := by
  obtain ⟨U, hu⟩ := (𝓝 (apex X)).exists_antitone_basis
  apply isCountablyCompact_univ_iff.mp; apply IsCountablyCompact.of_seq_clusterPt
  intro x _; by_contra h
  have no (a : X) : ¬ MapClusterPt a atTop x := fun ha ↦ h ⟨a, mem_univ _, ha⟩
  obtain ⟨V, op, hv, avoids⟩ := diagonal_obstruction x no U hu.mem
  obtain ⟨n, sub⟩ := hu.mem_iff.mp (op.mem_nhds hv); exact avoids n sub

/-- **First countability at a cone apex detects countable compactness.**
Over a nonempty T₁ space, the cone apex has a countable neighborhood base if and only if
the base space is countably compact.

Source: Derived here for the quotient cone in A. Hatcher, *Algebraic Topology*, author's
online edition, Ch. 0, p. 9 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem countable_apex_iff_countablyCompact [T1Space X] :
    (𝓝 (apex X)).IsCountablyGenerated ↔ CountablyCompactSpace X := by
  refine ⟨countablyCompact_of_apex, fun h ↦ ?_⟩; rw [uniform_collars]; infer_instance

/-- **First countability at the apex of a cone over a metrizable space.**
For a nonempty metrizable base, its cone apex has a countable neighborhood base exactly
when the base is compact.

Source: Derived here for the quotient cone in A. Hatcher, *Algebraic Topology*, author's
online edition, Ch. 0, p. 9 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem countable_apex_iff [TopologicalSpace.MetrizableSpace X] :
    (𝓝 (apex X)).IsCountablyGenerated ↔ CompactSpace X := by
  constructor
  · intro h
    let := TopologicalSpace.pseudoMetrizableSpaceUniformity X
    have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
    have := countablyCompact_of_apex h
    exact compactSpace_iff_seqCompactSpace.mpr inferInstance
  · intro h; rw [uniform_collars]; infer_instance

end ConeApex
end
