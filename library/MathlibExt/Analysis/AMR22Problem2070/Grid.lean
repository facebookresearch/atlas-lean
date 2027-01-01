/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A square-root error bound from finite energy

Select horizontal and vertical lines with bounded energy in every unit interval. Integrating
the error along those lines controls the boundary of a small rectangle about each point.
Use the local maximum principle for the original function, not for its error.
-/

@[expose] public section

namespace MathlibExt.Analysis.ConformalWelding

open MeasureTheory Set Filter Metric Topology

private def GoodSlice (u : ℝ → ℂ) (E : ℝ) : Prop :=
  ∀ a b L : ℝ, 0 < L → |b - a| ≤ L ^ 2 → ‖u b - u a‖ ≤ L * (E + 1)

private lemma speed_bound {u : ℝ → ℂ} {k : ℝ → ℝ} (hu : Continuous u)
    (hk : Integrable k volume) (hd : ∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ u t ∧
      ‖deriv u t‖ ^ 2 ≤ k t) {L : ℝ} (hL : 0 < L) {a b : ℝ} (hab : a ≤ b) :
    ‖u b - u a‖ ≤ ∫ t in a..b, (L * k t + 1 / L) := by
  have hi (x y : ℝ) : IntervalIntegrable (fun t => L * k t + 1 / L) volume x y :=
    ((hk.const_mul L).intervalIntegrable).add intervalIntegrable_const
  have aux (x y : ℝ) (hxy : x ≤ y) (h : (0 : ℝ) ∉ Ioo x y) :
      ‖u y - u x‖ ≤ ∫ t in x..y, (L * k t + 1 / L) := by
    have hn (t : ℝ) (ht : t ∈ Ioo x y) : t ≠ 0 := fun e => h (e ▸ ht)
    apply norm_sub_le_integral_of_norm_deriv_le_of_le hxy hu.continuousOn
      (fun t ht => (hd t (hn t ht)).1.differentiableWithinAt) _ (hi x y)
    refine ae_of_all _ fun t ht => ?_
    have hb := (hd t (hn t ht)).2
    rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hL]
    nlinarith [sq_nonneg (L * ‖deriv u t‖ - 1), mul_le_mul_of_nonneg_left hb (sq_nonneg L),
      mul_nonneg hL.le (norm_nonneg (deriv u t))]
  by_cases h : (0 : ℝ) ∈ Ioo a b
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi a 0) (hi 0 b)]
    refine (norm_sub_le_norm_sub_add_norm_sub (u b) (u 0) (u a)).trans ?_
    rw [add_comm]
    exact add_le_add (aux a 0 h.1.le (by simp)) (aux 0 b h.2.le (by simp))
  exact aux a b hab h

private lemma goodSlice {u : ℝ → ℂ} {k : ℝ → ℝ} {E : ℝ} (hu : Continuous u)
    (hk : Integrable k volume) (hn : ∀ t, 0 ≤ k t) (he : (∫ t, k t) ≤ E)
    (hd : ∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ u t ∧ ‖deriv u t‖ ^ 2 ≤ k t) : GoodSlice u E := by
  intro a b L hL hdist
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev]
    exact this b a (by rw [abs_sub_comm]; exact hdist) (le_of_not_ge hab)
  apply (speed_bound hu hk hd hL hab).trans
  rw [intervalIntegral.integral_add (hk.const_mul L).intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_of_le hab, smul_eq_mul, mul_add, mul_one]
  refine add_le_add (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral hk (ae_of_all _ hn)).trans he) hL.le) ?_
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hL, ← sq]
  exact (le_abs_self _).trans hdist

private lemma select_line (a : ℝ) {f : ℝ → ℝ} (hi : Integrable f volume)
    (hf : ∀ t, 0 ≤ f t) {p : ℝ → Prop} (hp : ∀ᵐ t ∂volume, p t) :
    ∃ t ∈ Icc a (a + 1), p t ∧ t ≠ 0 ∧ f t ≤ ∫ x, f x := by
  let μ := (volume : Measure ℝ).restrict (Icc a (a + 1))
  have hm : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Icc]
  have he : ∀ᵐ t ∂μ, t ∈ Icc a (a + 1) ∧ p t ∧ t ≠ 0 := by
    have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    exact (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae (hp.and hne))
  obtain ⟨t, ht, hb⟩ := exists_notMem_null_le_integral (show Integrable f μ from hi.restrict)
    (ae_iff.mp he)
  obtain ⟨ht₁, ht₂, ht₃⟩ := not_not.mp ht
  exact ⟨t, ht₁, ht₂, ht₃, hb.trans (setIntegral_le_integral hi (ae_of_all _ hf))⟩

private lemma max_boundary {F : ℝ × ℝ → ℝ} (hc : Continuous F)
    (hm : ∀ p, IsLocalMax F p → ∀ᶠ q in 𝓝 p, F q = F p)
    {a b c d : ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc c d) :
    ∃ q ∈ Icc a b ×ˢ Icc c d, F p ≤ F q ∧
      (q.1 = a ∨ q.1 = b ∨ q.2 = c ∨ q.2 = d) := by
  let K := Icc a b ×ˢ Icc c d
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨u, hu, hmax⟩ := hk.exists_isMaxOn ⟨p, hp⟩ hc.continuousOn
  have hl := hk.inter_right (isClosed_eq hc (continuous_const (y := F u)))
  obtain ⟨q, ⟨hq, he⟩, hx⟩ := hl.exists_isMaxOn ⟨u, hu, rfl⟩ continuous_fst.continuousOn
  change F q = F u at he
  refine ⟨q, hq, (hmax hp).trans_eq he.symm, ?_⟩
  by_contra! hn
  have hN : K ∈ 𝓝 q := prod_mem_nhds
    (Icc_mem_nhds (lt_of_le_of_ne hq.1.1 hn.1.symm) (lt_of_le_of_ne hq.1.2 hn.2.1))
    (Icc_mem_nhds (lt_of_le_of_ne hq.2.1 hn.2.2.1.symm) (lt_of_le_of_ne hq.2.2 hn.2.2.2))
  have hM : IsMaxOn F K q := fun _ ht => (hmax ht).trans_eq he.symm
  have hE := hm q (hM.isLocalMax hN)
  have hV : ∀ᶠ t in 𝓝 q.1, t ≤ q.1 := by
    have hc' : Tendsto (fun t => (t, q.2)) (𝓝 q.1) (𝓝 q) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hc'.eventually (show ∀ᶠ x in 𝓝 q, x ∈ K from hN), hc'.eventually hE]
      with t h₁ h₂
    exact hx (show (t, q.2) ∈ K ∩ {z | F z = F u} from ⟨h₁, h₂.trans he⟩)
  obtain ⟨t, ht, ht'⟩ := ((hV.filter_mono (nhdsWithin_le_nhds (s := Ioi q.1))).and
    self_mem_nhdsWithin).exists
  exact (not_lt.mpr ht) ht'

/-- A continuous map satisfying the local maximum principle for distance from every complex
constant differs from a continuous model with bounded oscillation on squares of side length two
by at most a square-root error, if both directional speeds of the error have an integrable
square majorant off the horizontal axis. -/
theorem grid_bound {F M : ℝ × ℝ → ℂ} (hF : Continuous F) (hM : Continuous M)
    (hm : ∀ c p, IsLocalMax (fun z => ‖F z - c‖) p → ∀ᶠ q in 𝓝 p, F q = F p)
    {B : ℝ} (hB : 0 ≤ B) (hosc : ∀ p q : ℝ × ℝ, |p.1 - q.1| ≤ 2 → |p.2 - q.2| ≤ 2 →
      ‖M p - M q‖ ≤ B)
    {k : ℝ × ℝ → ℝ} (hk : Integrable k volume) (hn : ∀ p, 0 ≤ k p)
    (hd : ∀ x y : ℝ, y ≠ 0 →
      DifferentiableAt ℝ (fun t => (F - M) (t, y)) x ∧
      ‖deriv (fun t => (F - M) (t, y)) x‖ ^ 2 ≤ k (x, y) ∧
      DifferentiableAt ℝ (fun t => (F - M) (x, t)) y ∧
      ‖deriv (fun t => (F - M) (x, t)) y‖ ^ 2 ≤ k (x, y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖F p - M p‖ ≤ C * Real.sqrt (‖p‖ + 3) := by
  let u := F - M
  have hu : Continuous u := hF.sub hM
  let E := ∫ p, k p
  have hE : 0 ≤ E := integral_nonneg hn
  have vx (a : ℝ) : ∃ x ∈ Icc a (a + 1), GoodSlice (fun t => u (x, t)) E := by
    obtain ⟨x, hx, hi, -, hb⟩ := select_line a hk.integral_prod_left
      (fun x => integral_nonneg (fun t => hn (x, t))) hk.prod_right_ae
    refine ⟨x, hx, goodSlice (hu.comp (continuous_const.prodMk continuous_id)) hi
      (fun t => hn (x, t)) ?_ (fun t ht => (hd x t ht).2.2)⟩
    exact hb.trans_eq (integral_prod k hk).symm
  have vy (a : ℝ) : ∃ y ∈ Icc a (a + 1), GoodSlice (fun t => u (t, y)) E := by
    obtain ⟨y, hy, hi, hy', hb⟩ := select_line a hk.integral_prod_right
      (fun y => integral_nonneg (fun t => hn (t, y))) hk.prod_left_ae
    refine ⟨y, hy, goodSlice (hu.comp (continuous_id.prodMk continuous_const)) hi
      (fun t => hn (t, y)) ?_ (fun t _ => ⟨(hd t y hy').1, (hd t y hy').2.1⟩)⟩
    exact hb.trans_eq (integral_prod_symm k hk).symm
  obtain ⟨x₀, ⟨hx₀, hx₁⟩, gx⟩ := vx 0
  obtain ⟨y₀, ⟨hy₀, hy₁⟩, gy⟩ := vy 0
  refine ⟨2 * (E + 1) + ‖u (x₀, y₀)‖ + B, by positivity, ?_⟩
  intro p
  obtain ⟨a, ⟨ha, ha'⟩, ga⟩ := vx (p.1 - 2)
  obtain ⟨b, ⟨hb, hb'⟩, gb⟩ := vx (p.1 + 1)
  obtain ⟨c, ⟨hc, hc'⟩, gc⟩ := vy (p.2 - 2)
  obtain ⟨d, ⟨hd, hd'⟩, gd⟩ := vy (p.2 + 1)
  have hp : p ∈ Icc a b ×ˢ Icc c d := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hm' (z : ℝ × ℝ) (hl : IsLocalMax (fun t => ‖F t - M p‖) z) :
      ∀ᶠ t in 𝓝 z, ‖F t - M p‖ = ‖F z - M p‖ := (hm _ z hl).mono fun _ ht => by rw [ht]
  obtain ⟨⟨x, y⟩, ⟨⟨hxa, hxb⟩, ⟨hyc, hyd⟩⟩, hmax, he⟩ :=
    max_boundary (hF.sub continuous_const).norm hm' hp
  change a ≤ x at hxa
  change x ≤ b at hxb
  change c ≤ y at hyc
  change y ≤ d at hyd
  have hx : |x - p.1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy : |y - p.2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  let L := Real.sqrt (‖p‖ + 3)
  have hL : 1 ≤ L := Real.le_sqrt_of_sq_le (by linarith [norm_nonneg p])
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsq : L ^ 2 = ‖p‖ + 3 := Real.sq_sqrt (by positivity)
  have hx' : |x - x₀| ≤ L ^ 2 := by
    have h₀ : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
    rw [Real.norm_eq_abs] at h₀
    obtain ⟨h₁, h₂⟩ := abs_le.mp h₀
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy' : |y - y₀| ≤ L ^ 2 := by
    have h₀ : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
    rw [Real.norm_eq_abs] at h₀
    obtain ⟨h₁, h₂⟩ := abs_le.mp h₀
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg : GoodSlice (fun t => u (x, t)) E ∨ GoodSlice (fun t => u (t, y)) E := by
    change x = a ∨ x = b ∨ y = c ∨ y = d at he
    rcases he with h | h | h | h
    · exact Or.inl (h.symm ▸ ga)
    · exact Or.inl (h.symm ▸ gb)
    · exact Or.inr (h.symm ▸ gc)
    · exact Or.inr (h.symm ▸ gd)
  have hu' : ‖u (x, y) - u (x₀, y₀)‖ ≤ L * (E + 1) + L * (E + 1) := by
    rcases hg with h | h
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (u (x, y₀)) _).trans
        (add_le_add (h _ _ _ hL' hy') (gy _ _ _ hL' hx'))
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (u (x₀, y)) _).trans
        (add_le_add (h _ _ _ hL' hx') (gx _ _ _ hL' hy'))
  apply hmax.trans
  calc
    ‖F (x, y) - M p‖ ≤ ‖u (x, y)‖ + B :=
      (norm_sub_le_norm_sub_add_norm_sub _ (M (x, y)) _).trans
        (add_le_add le_rfl (hosc (x, y) p hx hy))
    _ ≤ _ := by
      have h₀ := norm_le_norm_sub_add (u (x, y)) (u (x₀, y₀))
      change _ ≤ _ * L
      nlinarith [mul_le_mul_of_nonneg_left hL (add_nonneg (norm_nonneg (u (x₀, y₀))) hB)]

end MathlibExt.Analysis.ConformalWelding
