/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.LHopitalClusterInterval
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.NormNum

open Set Filter
open scoped Topology

-- Lebl's forward rule on an open interval, including the requested denominator check.
example {a b c L : ℝ} (hc : c ∈ Ioo a b) {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hf₀ : f c = 0) (hg₀ : g c = 0) (hn : ∀ x ∈ Ioo a b, x ≠ c → deriv g x ≠ 0)
    (hL : Tendsto (fun x => deriv f x / deriv g x) (𝓝[≠] c) (𝓝 L)) :
    (∀ x ∈ Ioo a b, x ≠ c → g x ≠ 0) ∧ Tendsto (fun x => f x / g x) (𝓝[≠] c) (𝓝 L) := by
  have hdiff {x} (hx : x ∈ Ioo a b) := hg.differentiableAt (isOpen_Ioo.mem_nhds hx)
  constructor
  · intro x hx hxc hzero
    rcases lt_or_gt_of_ne hxc with h | h
    · have hsub : Icc x c ⊆ Ioo a b := Icc_subset_Ioo hx.1 hc.2
      obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero h (hg.continuousOn.mono hsub)
        (hzero.trans hg₀.symm) (fun t ht => (hdiff (hsub (Ioo_subset_Icc_self ht))).hasDerivAt)
      exact hn z (hsub (Ioo_subset_Icc_self hz)) hz.2.ne hz'
    · have hsub : Icc c x ⊆ Ioo a b := Icc_subset_Ioo hc.1 hx.2
      obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero h (hg.continuousOn.mono hsub)
        (hg₀.trans hzero.symm) (fun t ht => (hdiff (hsub (Ioo_subset_Icc_self ht))).hasDerivAt)
      exact hn z (hsub (Ioo_subset_Icc_self hz)) hz.1.ne' hz'
  · have hnear : ∀ᶠ x in 𝓝[≠] c, x ∈ Ioo a b :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hc)
    apply HasDerivAt.lhopital_zero_nhdsNE
      (hnear.mono fun x hx => (hf.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt)
      (hnear.mono fun x hx => (hdiff hx).hasDerivAt) _ _ _ hL
    · filter_upwards [hnear, self_mem_nhdsWithin] with x hx hxc using hn x hx hxc
    · simpa [hf₀] using ((hf.differentiableAt (isOpen_Ioo.mem_nhds hc)).continuousAt.tendsto
        |>.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ)))
    · simpa [hg₀] using ((hdiff hc).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {c}ᶜ)))

-- The quotient limit need not be the midpoint. Both endpoints and the interior are cluster
-- values on the same side, while even the larger value 6 is excluded.
example : ∃ f g : ℝ → ℝ, Tendsto (fun x => f x / g x) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) ∧
    (∀ y ∈ Icc (-2 : ℝ) 5, MapClusterPt y (𝓝[>] 0) (fun x => deriv f x / deriv g x)) ∧
    (¬ MapClusterPt 6 (𝓝[>] 0) (fun x => deriv f x / deriv g x)) ∧
    ¬ ∃ L : ℝ, Tendsto (fun x => deriv f x / deriv g x) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨f, g, _, _, _, _, _, hq, h⟩ := Real.exists_lhopital_cluster_interval
    (by norm_num : (-2 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 5)
  refine ⟨f, g, hq, fun y hy => (h y).mpr hy, fun h₆ => (by norm_num : ¬ (6 : ℝ) ≤ 5)
    ((h 6).mp h₆).2, ?_⟩
  rintro ⟨L, hL⟩
  have he (y : ℝ) (hy : y ∈ Icc (-2 : ℝ) 5) : y = L := by
    obtain ⟨u, hq', hu⟩ := ((h y).mpr hy).exists_seq_tendsto
    exact tendsto_nhds_unique hq' (hL.comp hu)
  linarith [he (-2) (by norm_num [mem_Icc]), he 5 (by norm_num [mem_Icc])]
