/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Order.MonotoneGraphLimits

open Set Metric Filter Function MathlibExt.MonotoneGraphs
open scoped Topology unitInterval ENNReal

namespace MonotoneGraphLimitsTest

private def elbow : Set (I × I) := {p | p.2 = 0} ∪ {p | p.1 = 1}
private noncomputable def half : I := ⟨1/2, by constructor <;> norm_num⟩
private lemma closed_elbow : IsClosed elbow :=
  (isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_fst continuous_const)

private lemma chain_elbow : IsChain (· ≤ ·) elbow := by
  intro p hp q hq _
  rcases hp with hpb | hpr <;> rcases hq with hqb | hqr
  · change p.2 = 0 at hpb; change q.2 = 0 at hqb
    rcases le_total p.1 q.1 with h | h
    · exact Or.inl ⟨h, by simp [hpb, hqb]⟩
    · exact Or.inr ⟨h, by simp [hpb, hqb]⟩
  · change p.2 = 0 at hpb; change q.1 = 1 at hqr
    exact Or.inl ⟨hqr ▸ le_top, hpb ▸ bot_le⟩
  · change p.1 = 1 at hpr; change q.2 = 0 at hqb
    exact Or.inr ⟨hpr ▸ le_top, hqb ▸ bot_le⟩
  · change p.1 = 1 at hpr; change q.1 = 1 at hqr
    rcases le_total p.2 q.2 with h | h
    · exact Or.inl ⟨by simp [hpr, hqr], h⟩
    · exact Or.inr ⟨by simp [hpr, hqr], h⟩

private lemma full_elbow (t : I) : ∃ z ∈ elbow, level z = t := by
  by_cases h : 2 * (t : ℝ) ≤ 1
  · let x : I := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
    refine ⟨(x, 0), Or.inl rfl, Subtype.ext ?_⟩
    change (2 * (t : ℝ) + 0) / 2 = (t : ℝ); ring
  · let y : I := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
    refine ⟨(1, y), Or.inr rfl, Subtype.ext ?_⟩
    change (1 + (2 * (t : ℝ) - 1)) / 2 = (t : ℝ); ring

private lemma corner {p : I × I} (hp : p ∈ elbow) (hl : level p = half) : p = (1, 0) := by
  have h := congrArg Subtype.val hl
  change ((p.1 : ℝ) + p.2)/2 = 1/2 at h
  rcases hp with hb | hr
  · change p.2 = 0 at hb; rw [hb] at h
    exact Prod.ext (Subtype.ext (show (p.1 : ℝ) = 1 by simp only [Icc.coe_zero] at h; linarith)) hb
  · change p.1 = 1 at hr; rw [hr] at h
    exact Prod.ext hr (Subtype.ext (show (p.2 : ℝ) = 0 by simp only [Icc.coe_one] at h; linarith))

-- The normalized parameter passes through the corner at time one half.
example : ∃ q : I → I × I, range q = elbow ∧ LipschitzWith 2 q ∧ q half = (1, 0) := by
  obtain ⟨q, ⟨hr, hl, _, hq⟩, _⟩ := unique_parametrization chain_elbow full_elbow
  exact ⟨q, hr, hq, corner (hr ▸ mem_range_self half) (hl half)⟩

-- The distance between the diagonal and the bottom/right elbow is exactly one half.
example : hausdorffEDist elbow (range fun t : I ↦ (t, t)) = ENNReal.ofReal (1/2) := by
  obtain ⟨q, ⟨hr, hl, _, _⟩, _⟩ := unique_parametrization chain_elbow full_elbow
  have same (t : I) : level (q t) = level (t, t) := by
    rw [hl]; apply Subtype.ext; change (t : ℝ) = ((t : ℝ) + t) / 2; ring
  rw [← hr, hausdorff_eq_synchronized (fun _ _ h ↦ ⟨h, h⟩) same]
  apply le_antisymm
  · apply iSup_le; intro t; rw [edist_dist]; apply ENNReal.ofReal_le_ofReal
    have av := congrArg Subtype.val (hl t); change (((q t).1 : ℝ) + (q t).2) / 2 = (t : ℝ) at av
    change max |((q t).1 : ℝ) - t| |((q t).2 : ℝ) - t| ≤ 1/2
    apply max_le <;> apply abs_le.mpr <;> constructor <;>
      linarith [(q t).1.2.1, (q t).1.2.2, (q t).2.2.1, (q t).2.2.2]
  · apply le_trans _ (le_iSup (fun t : I ↦ edist (q t) (t, t)) half)
    rw [corner (hr ▸ mem_range_self half) (hl half), edist_dist]
    apply ENNReal.ofReal_le_ofReal; change 1/2 ≤ max |1 - (1/2 : ℝ)| |0 - (1/2 : ℝ)|; norm_num

-- A single-valued increasing homeomorphism can approximate *both* arms to prescribed precision.
example : ∃ a : I ≃o I, hausdorffEDist (range fun x ↦ (x, a x)) elbow ≤ ENNReal.ofReal (1/10) :=
  approximate_chain chain_elbow full_elbow ⟨1/10, by constructor <;> norm_num⟩ (by norm_num)

-- Comparability alone is not sufficient: the two diagonal endpoints miss the middle level.
example : ¬ ∃ a : ℕ → I ≃o I, Tendsto (fun n ↦ hausdorffEDist (range fun x ↦ (x, a n x))
    ({(0, 0), (1, 1)} : Set (I × I))) atTop (𝓝 0) := by
  intro H
  have closed := ((finite_singleton ((1, 1) : I × I)).insert (0, 0)).isClosed
  obtain ⟨z, hz, hl⟩ := ((graph_limit_iff closed).mp H).2 half
  have val := congrArg Subtype.val hl
  rcases hz with h | h
  · subst z; norm_num [level, half] at val
  · change z = (1, 1) at h; subst z; norm_num [level, half] at val

-- Meeting every antidiagonal is not sufficient either: opposite corners are incomparable.
example : ¬ ∃ a : ℕ → I ≃o I, Tendsto (fun n ↦ hausdorffEDist (range fun x ↦ (x, a n x))
    (univ : Set (I × I))) atTop (𝓝 0) := by
  intro H; have C := ((graph_limit_iff isClosed_univ).mp H).1
  have bad := C.total (mem_univ ((1, 0) : I × I)) (mem_univ ((0, 1) : I × I))
  rcases bad with h | h
  · have impossible : (1 : ℝ) ≤ 0 := h.1; norm_num at impossible
  · have impossible : (1 : ℝ) ≤ 0 := h.2; norm_num at impossible

-- Jiří Lebl, Basic Analysis I, v6.3, §6.2, Exercise 6.2.5, p. 243 (open interval).
-- The homeomorphisms selected by the graph criterion converge pointwise to zero in the
-- interior, but not uniformly there. Their graphs still converge to the whole elbow.
example : ∃ a : ℕ → I ≃o I,
    Tendsto (fun n ↦ hausdorffEDist (range fun x ↦ (x, a n x)) elbow) atTop (𝓝 0) ∧
    (∀ n, Continuous fun x ↦ (a n x : ℝ)) ∧
    (∀ x ∈ Ioo (0 : I) 1, Tendsto (fun n ↦ (a n x : ℝ)) atTop (𝓝 0)) ∧
    ¬ TendstoUniformlyOn (fun n x ↦ (a n x : ℝ)) (fun _ ↦ 0) atTop (Ioo (0 : I) 1) := by
  obtain ⟨a, ha⟩ := (graph_limit_iff closed_elbow).mpr ⟨chain_elbow, full_elbow⟩
  refine ⟨a, ha, fun n ↦ continuous_subtype_val.comp (a n).continuous, ?_, ?_⟩
  · intro x hx; apply Metric.tendsto_nhds.mpr; intro ε hε
    let δ := min ε (1 - (x : ℝ)); have xlt : (x : ℝ) < 1 := hx.2
    have hδ : 0 < δ := lt_min hε (sub_pos.mpr xlt)
    filter_upwards [ha.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)] with n hn
    obtain ⟨p, hp, d⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_range_self x) hn
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ, Prod.dist_eq] at d
    rcases hp with hb | hr
    · change p.2 = 0 at hb
      have dy := (max_lt_iff.mp d).2; rw [hb] at dy
      exact lt_of_lt_of_le dy (min_le_left ..)
    · change p.1 = 1 at hr
      have dx := (max_lt_iff.mp d).1; rw [hr] at dx
      change |(x : ℝ) - 1| < δ at dx
      linarith [neg_le_abs ((x : ℝ) - 1), (min_le_right ε (1 - (x : ℝ)))]
  · intro H
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp H (1/2) (by norm_num)).exists
    obtain ⟨x, ex⟩ := (a n).surjective half
    have at0 : a n 0 = 0 := (a n).map_bot
    have at1 : a n 1 = 1 := (a n).map_top
    have hx : x ∈ Ioo (0 : I) 1 := by
      constructor <;> apply (a n).strictMono.lt_iff_lt.mp
      · rw [at0, ex]; change (0 : ℝ) < 1/2; norm_num
      · rw [at1, ex]; change (1/2 : ℝ) < 1; norm_num
    have impossible := hn x hx; rw [ex] at impossible
    norm_num [half, Real.dist_eq] at impossible

end MonotoneGraphLimitsTest
