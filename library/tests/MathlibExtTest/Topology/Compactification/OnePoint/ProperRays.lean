/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Compactification.OnePoint.PuncturedSineRays
import Mathlib.Tactic

open Set Function Filter TopologicalSpace Topology RayAccessibility
open scoped NNReal OnePoint

namespace ProperRaysTest

-- A compact factor has neither a proper ray nor an escaping sequence in a path component.
-- Its internal path components need not be open or path-connected to each other.
example {K Y : Type*} [MetricSpace K] [CompactSpace K] [MetricSpace Y] (k : K) (y : Y) :
    Joined ((k,y) : OnePoint (K × Y)) ∞ ↔ Joined (y : OnePoint Y) ∞ := by
  have no : ¬ Joined (k : OnePoint K) ∞ := by
    rw [joined_infty_iff]; rintro ⟨r,_⟩
    have h := r.isCompact_preimage (isCompact_univ (X := K))
    have hk : IsCompact (univ : Set ℝ≥0) := by simpa using h
    exact not_bddAbove_univ hk.bddAbove
  simpa [no,isClosed_closure.isCompact] using product_iff k y

-- Infinity can merge components that cannot meet anywhere in the finite part. Construct two
-- different copies of a half-line with the discrete Bool coordinate distinguishing them.
example : ¬ Joined (false,(0 : ℝ≥0)) (true,0) ∧
    Joined ((false,(0 : ℝ≥0)) : OnePoint (Bool × ℝ≥0)) ((true,(0 : ℝ≥0)) : OnePoint (Bool × ℝ≥0)) := by
  have ray (b : Bool) : ∃ r : CocompactMap ℝ≥0 (Bool × ℝ≥0), r 0 = (b,0) := by
    refine ⟨⟨⟨fun t ↦ (b,t),continuous_const.prodMk continuous_id⟩,
      hasBasis_cocompact.tendsto_right_iff.mpr ?_⟩,rfl⟩
    intro K hc; filter_upwards [(hc.image continuous_snd).compl_mem_cocompact] with t ht
    exact fun h ↦ ht ⟨(b,t),h,rfl⟩
  refine ⟨fun h ↦ ?_,(joined_finite_iff _ _).mpr (Or.inr ⟨ray _,ray _⟩)⟩
  obtain ⟨p⟩ := h.map continuous_fst
  have eq := (isPreconnected_range p.continuous).subsingleton
    (mem_range_self (f := p) 0) (mem_range_self (f := p) 1)
  rw [p.source,p.target] at eq; cases eq

-- The actual compactification of the punctured sine curve detects the difference between
-- properness in the path component and properness in the ambient space.
example : ∃ (X : Type) (_m : MetricSpace X) (_lc : LocallyCompactSpace X) (x : X),
    (∃ r : CocompactMap ℝ≥0 (pathComponent x), (r 0).val = x) ∧
    (¬ ∃ r : CocompactMap ℝ≥0 X, r 0 = x) ∧
    (∃ r : CocompactMap ℝ≥0 (X × X), r 0 = (x,x)) := by
  obtain ⟨lc,x,_,_,intr,no,sq⟩ := punctured_square
  exact ⟨_,inferInstance,lc,x,intr,fun h ↦ no ((joined_infty_iff _).mpr h),
    (joined_infty_iff _).mp sq⟩

end ProperRaysTest
