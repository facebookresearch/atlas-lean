/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianExtrema
import Mathlib.Tactic.NormNum

/-! # Brownian extrema: a shifted interval, minima, and absence of monotone segments -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace MathlibExtTest.Probability.BrownianExtrema

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

-- The first and the last maximizer coincide, also on an interval not starting at zero.
example (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P,
    let M := {t ∈ Icc (1 : ℝ≥0) 3 | IsMaxOn (B · ω) (Icc 1 3) t}
    sInf M = sSup M := by
  filter_upwards [hB.uniqueMaximizer (by norm_num : (1 : ℝ≥0) ≤ 3)] with ω h
  intro M; obtain ⟨x, hx, hu⟩ := h
  have he : M = {x} := Set.ext fun y ↦ ⟨fun hy ↦ hu y hy, fun hy ↦ mem_singleton_iff.mp hy ▸ hx⟩
  rw [he, csInf_singleton, csSup_singleton]

-- Negation changes peaks into valleys without changing their times.
example (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P, Dense {t | IsLocalMin (B · ω) t} ∧
    InjOn (B · ω) {t | IsLocalMin (B · ω) t} := by
  filter_upwards [hB.neg.localMaxima] with ω h
  have he : {t | IsLocalMin (B · ω) t} = {t | IsLocalMax ((-B) · ω) t} := by
    ext t; constructor
    · intro ht; exact ht.neg
    · intro ht; change IsLocalMin (B · ω) t
      simpa only [Pi.neg_apply, neg_neg] using ht.neg
  rw [he]; refine ⟨h.2.1, fun x hx y hy hxy ↦ h.2.2.1 hx hy ?_⟩
  exact congrArg Neg.neg hxy

-- One full-probability event rules out a monotone segment on *any* nontrivial interval.
example (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b →
    ¬ MonotoneOn (B · ω) (Icc a b) ∧ ¬ AntitoneOn (B · ω) (Icc a b) := by
  filter_upwards [hB.localMaxima] with ω h a b hab
  obtain ⟨x, hx, hm⟩ := h.2.1.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hab)
  have hs := h.2.2.2 x hm
  rw [eventually_nhdsWithin_iff] at hs
  have hN := inter_mem (Ioo_mem_nhds hx.1 hx.2) hs
  obtain ⟨l, r, hx', hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨a, hx.1⟩ ⟨b, hx.2⟩).1 hN
  obtain ⟨y, hy1, hy2⟩ := exists_between hx'.1
  obtain ⟨z, hz1, hz2⟩ := exists_between hx'.2
  have hy := hsub (show y ∈ Ioo l r from ⟨hy1, hy2.trans hx'.2⟩)
  have hz := hsub (show z ∈ Ioo l r from ⟨hx'.1.trans hz1, hz2⟩)
  exact ⟨fun hmon ↦ (not_lt_of_ge (hmon (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hz.1) hz1.le))
    (hz.2 hz1.ne'), fun hant ↦ (not_lt_of_ge (hant (Ioo_subset_Icc_self hy.1)
      (Ioo_subset_Icc_self hx) hy2.le)) (hy.2 hy2.ne)⟩

end MathlibExtTest.Probability.BrownianExtrema
