/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MobiusMaximal.Chart

/-!
# From finite interpolation to uniform approximation

Bracket image angles by finitely many test values and the endpoints of the angular interval.
Monotonicity controls the whole map, including both tails of the real chart. Uniform continuity
of the inverse of the target gives uniform convergence of the inverses as well.
-/

open Set Filter Topology Real

namespace MobiusMaximal

private lemma brackets (B : ℝ → ℝ) (hs : Function.Surjective B) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset ℝ, ∀ t ∈ Icc (-π) π,
      (t < -π + ε ∨ ∃ x ∈ s, angle (B x) < t ∧ t < angle (B x) + ε) ∧
      (π - ε < t ∨ ∃ x ∈ s, t < angle (B x) ∧ angle (B x) - ε < t) := by
  classical
  have hangle (t : ℝ) (ht : t ∈ Ioo (-π) π) : ∃ x, angle (B x) = t := by
    obtain ⟨x, hx⟩ := hs (tan (t / 2))
    obtain ⟨hl, hu⟩ := ht
    exact ⟨x, by rw [angle, hx, arctan_tan (by linarith) (by linarith),
      mul_div_cancel₀ _ (by norm_num)]⟩
  let P (s : Finset ℝ) (t : ℝ) :=
    (t < -π + ε ∨ ∃ x ∈ s, angle (B x) < t ∧ t < angle (B x) + ε) ∧
    (π - ε < t ∨ ∃ x ∈ s, t < angle (B x) ∧ angle (B x) - ε < t)
  have mono {s u : Finset ℝ} (h : s ⊆ u) {t : ℝ} (ht : P s t) : P u t := by
    exact ⟨ht.1.imp_right fun ⟨x, hx, h'⟩ => ⟨x, h hx, h'⟩,
      ht.2.imp_right fun ⟨x, hx, h'⟩ => ⟨x, h hx, h'⟩⟩
  apply isCompact_Icc.induction_on (p := fun S => ∃ s : Finset ℝ, ∀ t ∈ S, P s t)
  · exact ⟨∅, by simp⟩
  · rintro S T h ⟨s, hs'⟩
    exact ⟨s, fun t ht => hs' t (h ht)⟩
  · rintro S T ⟨s, hs'⟩ ⟨u, hu⟩
    exact ⟨s ∪ u, fun t ht => ht.elim (fun h => mono Finset.subset_union_left (hs' t h))
      (fun h => mono Finset.subset_union_right (hu t h))⟩
  · intro t ht
    obtain ⟨hl, hu⟩ := ht
    have low : ∃ x, ∀ᶠ v in 𝓝 t, v < -π + ε ∨ angle (B x) < v ∧ v < angle (B x) + ε := by
      rcases hl.eq_or_lt with h | h
      · exact ⟨0, (eventually_lt_nhds (show t < -π + ε by linarith)).mono fun _ H => .inl H⟩
      obtain ⟨y, h₁, h₂⟩ := exists_between (show max (-π) (t - ε) < t from
        max_lt_iff.mpr ⟨h, by linarith⟩)
      obtain ⟨h₃, h₄⟩ := max_lt_iff.mp h₁
      obtain ⟨x, rfl⟩ := hangle y ⟨h₃, h₂.trans_le hu⟩
      refine ⟨x, ?_⟩
      filter_upwards [Ioo_mem_nhds h₂ (show t < angle (B x) + ε by linarith)] with v hv
      exact .inr hv
    have high : ∃ x, ∀ᶠ v in 𝓝 t, π - ε < v ∨ v < angle (B x) ∧ angle (B x) - ε < v := by
      rcases hu.eq_or_lt with h | h
      · exact ⟨0, (eventually_gt_nhds (show π - ε < t by linarith)).mono fun _ H => .inl H⟩
      obtain ⟨y, h₁, h₂⟩ := exists_between (show t < min π (t + ε) from
        lt_min_iff.mpr ⟨h, by linarith⟩)
      obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₂
      obtain ⟨x, rfl⟩ := hangle y ⟨hl.trans_lt h₁, h₃⟩
      refine ⟨x, ?_⟩
      filter_upwards [Ioo_mem_nhds (show angle (B x) - ε < t by linarith) h₁] with v hv
      exact .inr hv.symm
    obtain ⟨x, hx⟩ := low
    obtain ⟨y, hy⟩ := high
    refine ⟨{v | P {x, y} v}, mem_nhdsWithin_of_mem_nhds ?_, {x, y}, fun _ h => h⟩
    filter_upwards [hx, hy] with v hx' hy'
    exact ⟨hx'.imp_right fun h => ⟨x, by simp, h⟩, hy'.imp_right fun h => ⟨y, by simp, h⟩⟩

private lemma angle_tests (B : ℝ → ℝ) (hB : StrictMono B) (hs : Function.Surjective B)
    {ε : ℝ} (hε : 0 < ε) : ∃ (s : Finset ℝ) (δ : ℝ), 0 < δ ∧
      ∀ g : ℝ → ℝ, StrictMono g → (∀ x ∈ s, |g x - B x| < δ) →
        ∀ x, |angle (B x) - angle (g x)| < ε := by
  obtain ⟨s, hs'⟩ := brackets B hs (half_pos hε)
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ s, ∀ u, |u - B x| < δ →
      |angle u - angle (B x)| < ε / 2 := by
    refine (s.eventually_all).mpr fun x _ => ?_
    have hc : Continuous angle := by unfold angle; fun_prop
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := B x)) _ (half_pos hε)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr)]
      with δ hδ u hu
    have hh : dist u (B x) < r := by rw [Real.dist_eq]; exact hu.trans hδ
    simpa only [Real.dist_eq] using h hh
  obtain ⟨δ, hδ, hd⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and he).exists
  refine ⟨s, δ, hδ, fun g hg h x => ?_⟩
  obtain ⟨lo, hi⟩ := hs' _ (Ioo_subset_Icc_self (angle_mem (B x)))
  rw [abs_sub_lt_iff]
  constructor
  · rcases lo with hl | ⟨y, hy, h₁, h₂⟩
    · linarith [(angle_mem (g x)).1]
    have hyx : angle (g y) < angle (g x) :=
      (angle_strictMono.comp hg) ((angle_strictMono.comp hB).lt_iff_lt.mp h₁)
    linarith [(abs_lt.mp (hd y hy _ (h y hy))).1]
  · rcases hi with hu | ⟨y, hy, h₁, h₂⟩
    · linarith [(angle_mem (g x)).2]
    have hxy : angle (g x) < angle (g y) :=
      (angle_strictMono.comp hg) ((angle_strictMono.comp hB).lt_iff_lt.mp h₁)
    linarith [(abs_lt.mp (hd y hy _ (h y hy))).2]

/-- Finite real-coordinate tests for uniform approximation of a circle homeomorphism fixing
`1` by another such homeomorphism, when both act increasingly in the chart. -/
public theorem uniform_tests {B : Circle ≃ₜ Circle} (hB : B 1 = 1) (hm : StrictMono (line B))
    {ε : ℝ} (he : 0 < ε) : ∃ (s : Finset ℝ) (δ : ℝ), 0 < δ ∧
      ∀ g : Circle ≃ₜ Circle, g 1 = 1 → StrictMono (line g) →
        (∀ x ∈ s, |line g x - line B x| < δ) → ∀ z, dist (B z) (g z) < ε := by
  have hc : UniformContinuousOn (fun t => -Circle.exp t) (Icc (-π) π) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp hc ε he
  obtain ⟨s, δ, hδ, h⟩ := angle_tests _ hm (line_bijective hB).2 hη
  refine ⟨s, δ, hδ, fun g hg hgm hs z => ?_⟩
  by_cases hz : z = 1
  · simpa [hz, hB, hg] using he
  rw [← point_coord hz, ← point_line hB, ← point_line hg]
  exact hu _ (Ioo_subset_Icc_self (angle_mem _)) _ (Ioo_subset_Icc_self (angle_mem _))
    (by rw [Real.dist_eq]; exact h _ hgm hs _)

/-- For a compact pseudometric space, uniform convergence to a homeomorphism also gives uniform
convergence of the inverse homeomorphisms. -/
public theorem uniform_symm {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {f : ℕ → X ≃ₜ X} {g : X ≃ₜ X} (h : TendstoUniformly (fun n => ⇑(f n)) ⇑g atTop) :
    TendstoUniformly (fun n => ⇑(f n).symm) ⇑g.symm atTop := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hi⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.symm.continuous) ε hε
  filter_upwards [h δ hδ] with n hn y
  have h' := hn ((f n).symm y)
  rw [(f n).apply_symm_apply, dist_comm] at h'
  simpa using hi h'

end MobiusMaximal
