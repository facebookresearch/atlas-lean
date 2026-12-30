/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.StarPairing
public import MathlibExt.Analysis.Complex.ValueDistribution.WeakGradient

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Maps from a cylinder to a star with subharmonic components

A map `p ↦ (u · p, v p)` from `ℝ × ℝ`, periodic in the second variable, to the star with rays
indexed by `B` is called a subharmonic star map (`ValueDistribution.IsSubharmonicStarMap`) if `v`
and all functions `v - 2 * u b` are weakly subharmonic. The distance in the star between the values
at two points of a coordinate line is bounded in terms of the weak derivative of `v`.
-/

@[expose] public section

open Set MeasureTheory Real Filter Topology Function
open scoped ContDiff

namespace ValueDistribution

variable {B : Type*} {u : B → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}

/-- A map `p ↦ (u · p, v p)` from `ℝ × ℝ` to the star with rays indexed by `B`, measurable, bounded
on strips, `2π`-periodic in the second variable, such that the height `v` and all the functions
`v - 2 * u b` are weakly subharmonic. -/
structure IsSubharmonicStarMap (u : B → ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) : Prop where
  measurable_height : Measurable v
  measurable_coord : ∀ b, Measurable (u b)
  isStarPoint : ∀ p, IsStarPoint (u · p) (v p)
  bounded : BoundedOnStrips v
  periodic_height : ∀ s θ, v (s, θ + 2 * π) = v (s, θ)
  periodic_coord : ∀ b s θ, u b (s, θ + 2 * π) = u b (s, θ)
  subharmonic_height : IsWeaklySubharmonic v
  subharmonic_coord : ∀ b, IsWeaklySubharmonic fun p ↦ v p - 2 * u b p

namespace IsSubharmonicStarMap

theorem abs_height_sub_le (h : IsSubharmonicStarMap u v) (b : B) (p : ℝ × ℝ) :
    |v p - 2 * u b p| ≤ v p := by
  have h1 := (h.isStarPoint p).coord_nonneg b
  have h2 := (h.isStarPoint p).coord_le b
  rw [abs_le]
  constructor <;> linarith

theorem bounded_coord (h : IsSubharmonicStarMap u v) (b : B) :
    BoundedOnStrips fun p ↦ v p - 2 * u b p := by
  intro S
  obtain ⟨M, hM⟩ := h.bounded S
  exact ⟨M, fun s θ hs ↦ (h.abs_height_sub_le b _).trans ((le_abs_self _).trans (hM s θ hs))⟩

/-- The squared distance of the images of two points. -/
noncomputable def distSq (u : B → ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) : ℝ :=
  starDistSq (u · p) (v p) (u · q) (v q)

/-- The signed pairing of the images of two points. -/
noncomputable def pairing (u : B → ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ) (p q : ℝ × ℝ) : ℝ :=
  starPairing (u · p) (v p) (u · q) (v q)

theorem measurable_pairing [Countable B] (h : IsSubharmonicStarMap u v) :
    Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ pairing u v z.1 z.2 := by
  have h1 : (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ pairing u v z.1 z.2) = fun z ↦
      2 * (∑' b, ENNReal.ofReal (u b z.1 * u b z.2)).toReal - v z.1 * v z.2 := by
    ext z
    rw [pairing, starPairing, ENNReal.tsum_toReal_eq fun b ↦ ENNReal.ofReal_ne_top]
    congr 3
    ext b
    rw [ENNReal.toReal_ofReal]
    exact mul_nonneg ((h.isStarPoint _).coord_nonneg b) ((h.isStarPoint _).coord_nonneg b)
  rw [h1]
  refine ((Measurable.ennreal_toReal ?_).const_mul 2).sub
    ((h.measurable_height.comp measurable_fst).mul (h.measurable_height.comp measurable_snd))
  exact Measurable.tsum fun b ↦ (((h.measurable_coord b).comp measurable_fst).mul
    ((h.measurable_coord b).comp measurable_snd)).ennreal_ofReal

theorem measurable_distSq [Countable B] (h : IsSubharmonicStarMap u v) :
    Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ distSq u v z.1 z.2 := by
  simp only [distSq, starDistSq]
  exact (((h.measurable_height.comp measurable_fst).pow_const 2).add
    ((h.measurable_height.comp measurable_snd).pow_const 2)).sub (h.measurable_pairing.const_mul 2)

end IsSubharmonicStarMap

-- If `c ≥ 0` is a primitive of `g` on `[a, b]` and `d` is a continuous function with
-- `d ^ 2 = c ^ 2`, then the increments of `d` are bounded by the integral of `|g|`.
theorem abs_sub_le_integral_abs_of_sq_eq {a b : ℝ} (hab : a ≤ b) {c d g : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a b)) (hc0 : ∀ x ∈ Icc a b, 0 ≤ c x)
    (hsq : ∀ x ∈ Icc a b, d x ^ 2 = c x ^ 2) (hg : IntervalIntegrable g volume a b)
    (hcg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, c y - c x = ∫ t in x..y, g t) :
    |d b - d a| ≤ ∫ t in a..b, |g t| := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hsub {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : IntervalIntegrable g volume x y :=
    hg.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hx hy)
  have habs {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |c y - c x| ≤ ∫ t in x..y, |g t| := by
    rw [hcg x hx y hy]
    exact intervalIntegral.abs_integral_le_integral_abs hxy
  have hdc {x : ℝ} (hx : x ∈ Icc a b) : d x = c x ∨ d x = -c x :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (hsq x hx)
  -- if `d` changes sign, it vanishes somewhere
  have hzero {z : ℝ} (hz : z ∈ Icc a b) (hz0 : d z = 0) :
      |d b| + |d a| ≤ ∫ t in a..b, |g t| := by
    have h0 : c z = 0 := by
      have := hsq z hz
      rw [hz0] at this
      nlinarith
    have h1 := habs ha hz hz.1
    have h2 := habs hz hb hz.2
    rw [h0, zero_sub, abs_neg] at h1
    rw [h0, sub_zero] at h2
    have h3 : |d a| = |c a| := by rw [← sq_eq_sq_iff_abs_eq_abs]; exact hsq a ha
    have h4 : |d b| = |c b| := by rw [← sq_eq_sq_iff_abs_eq_abs]; exact hsq b hb
    rw [← intervalIntegral.integral_add_adjacent_intervals (hsub ha hz).abs (hsub hz hb).abs,
      h3, h4]
    linarith
  rcases le_total 0 (d a) with h1 | h1 <;> rcases le_total 0 (d b) with h2 | h2
  · have e1 : d a = c a := by
      rcases hdc ha with h | h
      · exact h
      · have := hc0 a ha
        linarith
    have e2 : d b = c b := by
      rcases hdc hb with h | h
      · exact h
      · have := hc0 b hb
        linarith
    rw [e1, e2]
    exact habs ha hb hab
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hab hd (show (0 : ℝ) ∈ Icc (d b) (d a) from
      ⟨h2, h1⟩)
    have h3 := hzero hz hz0
    have h4 := abs_sub (d b) (d a)
    linarith
  · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hab hd (show (0 : ℝ) ∈ Icc (d a) (d b) from
      ⟨h1, h2⟩)
    have h3 := hzero hz hz0
    have h4 := abs_sub (d b) (d a)
    linarith
  · have e1 : d a = -c a := by
      rcases hdc ha with h | h
      · have := hc0 a ha
        linarith
      · exact h
    have e2 : d b = -c b := by
      rcases hdc hb with h | h
      · have := hc0 b hb
        linarith
      · exact h
    rw [e1, e2, show -c b - -c a = -(c b - c a) by ring, abs_neg]
    exact habs ha hb hab

-- The Cauchy–Schwarz inequality against a constant on an interval.
theorem sq_integral_abs_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b) :
    (∫ t in a..b, |g t|) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  set S := ∫ t in a..b, |g t| with hS
  set Q := ∫ t in a..b, g t ^ 2 with hQ
  -- integrate `(|g| - m) ^ 2 ≥ 0`
  have key (m : ℝ) : 0 ≤ Q - 2 * m * S + m ^ 2 * (b - a) := by
    have h1 : 0 ≤ ∫ t in a..b, (|g t| - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    have h2 : ∫ t in a..b, (|g t| - m) ^ 2 = Q - 2 * m * S + m ^ 2 * (b - a) := by
      have h3 : ∀ t, (|g t| - m) ^ 2 = g t ^ 2 - 2 * m * |g t| + m ^ 2 := by
        intro t
        rw [sub_sq, sq_abs]
        ring
      simp only [h3]
      rw [intervalIntegral.integral_add (hg2.sub (hg.abs.const_mul _))
        (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_sub hg2 (hg.abs.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  rcases hab.eq_or_lt with rfl | hlt
  · simp [hS]
  · have h1 := key (S / (b - a))
    have h2 : 0 < b - a := sub_pos.2 hlt
    have h3 : Q - 2 * (S / (b - a)) * S + (S / (b - a)) ^ 2 * (b - a) = Q - S ^ 2 / (b - a) := by
      field_simp
      ring
    rw [h3, sub_nonneg, div_le_iff₀ h2] at h1
    linarith

-- Distances of the star along a line: if the height `φ` agrees almost everywhere with a primitive
-- of `g`, and all functions `φ - 2 * ψ b` agree almost everywhere with continuous functions, then
-- the squared distance of the points at `s` and `s + x` is at most `x` times the integral of
-- `g ^ 2`.
theorem ae_starDistSq_le_of_line [Countable B] {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    {ψ : B → ℝ → ℝ} (hstar : ∀ s, IsStarPoint (ψ · s) (φ s)) {g : ℝ → ℝ}
    (hφ : ∃ c : ℝ → ℝ, ContinuousOn c (Icc a b) ∧ (∀ᵐ s ∂volume.restrict (Icc a b), φ s = c s) ∧
      IntervalIntegrable g volume a b ∧
      ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, c s' - c s = ∫ t in s..s', g t)
    (hψ : ∀ i, ∃ c : ℝ → ℝ, ContinuousOn c (Icc a b) ∧
      ∀ᵐ s ∂volume.restrict (Icc a b), φ s - 2 * ψ i s = c s)
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ s ∂volume.restrict (Icc a (b - x)),
      starDistSq (ψ · s) (φ s) (ψ · (s + x)) (φ (s + x)) ≤ x * ∫ t in 0..x, g (s + t) ^ 2 := by
  obtain ⟨c, hc, hφc, hg, hcg⟩ := hφ
  choose d hd hψd using hψ
  have hc0 : ∀ s ∈ Icc a b, 0 ≤ c s := by
    have h1 := Measure.eqOn_Icc_of_ae_eq volume hab.ne (f := fun s ↦ |c s|) (g := c)
      (hφc.mono fun s hs ↦ by
        simp only
        rw [← hs, abs_of_nonneg (hstar s).nonneg]) hc.abs hc
    intro s hs
    rw [← h1 hs]
    exact abs_nonneg _
  have hdc (i : B) : ∀ s ∈ Icc a b, d i s ^ 2 = c s ^ 2 := by
    refine Measure.eqOn_Icc_of_ae_eq volume hab.ne (f := fun s ↦ d i s ^ 2)
      (g := fun s ↦ c s ^ 2) ?_ ((hd i).pow 2) (hc.pow 2)
    filter_upwards [hφc, hψd i] with s h1 h2
    rw [← h1, ← h2]
    exact (hstar s).sub_two_mul_sq i
  have hgood : ∀ᵐ s, s ∈ Icc a b → φ s = c s ∧ ∀ i, φ s - 2 * ψ i s = d i s := by
    have h1 := (ae_restrict_iff' measurableSet_Icc).1 (hφc.and (ae_all_iff.2 hψd))
    exact h1
  have hgood' : ∀ᵐ s, s + x ∈ Icc a b →
      φ (s + x) = c (s + x) ∧ ∀ i, φ (s + x) - 2 * ψ i (s + x) = d i (s + x) :=
    (measurePreserving_add_right volume x).quasiMeasurePreserving.ae hgood
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hgood, hgood'] with s h1 h2 hs
  have hsI : s ∈ Icc a b := ⟨hs.1, by linarith [hs.2]⟩
  have hsI' : s + x ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨e1, e2⟩ := h1 hsI
  obtain ⟨e3, e4⟩ := h2 hsI'
  have hsx : s ≤ s + x := by linarith
  have hss : Icc s (s + x) ⊆ Icc a b := Icc_subset_Icc hsI.1 hsI'.2
  have huss : uIcc s (s + x) ⊆ uIcc a b := by rwa [uIcc_of_le hsx, uIcc_of_le hab.le]
  have hint : ∫ t in s..s + x, g t ^ 2 = ∫ t in 0..x, g (s + t) ^ 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun t ↦ g t ^ 2) s, add_zero]
  have hCS := sq_integral_abs_le hsx (hg.mono_set huss) (hg2.mono_set huss)
  rw [hint, add_sub_cancel_left] at hCS
  have hsq {y : ℝ} (hy : |y| ≤ ∫ t in s..s + x, |g t|) :
      y ^ 2 ≤ x * ∫ t in 0..x, g (s + t) ^ 2 := by
    refine le_trans ?_ hCS
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  obtain ⟨-, ⟨h0, h0'⟩ | ⟨i, hi, hi'⟩⟩ := hstar s
  · rw [starDistSq_eq_of_forall h0' h0, e1, e3]
    refine hsq ?_
    exact abs_sub_le_integral_abs_of_sq_eq hsx (hc.mono hss) (fun t ht ↦ hc0 t (hss ht))
      (fun _ _ ↦ rfl) (hg.mono_set huss) fun t ht t' ht' ↦ hcg t (hss ht) t' (hss ht')
  · rw [starDistSq_eq_of_forall_ne (x := fun b ↦ ψ b s) hi hi' ((hstar (s + x)).sub_two_mul_sq i),
      e2 i, e4 i]
    refine hsq ?_
    exact abs_sub_le_integral_abs_of_sq_eq hsx ((hd i).mono hss) (fun t ht ↦ hc0 t (hss ht))
      (fun t ht ↦ hdc i t (hss ht)) (hg.mono_set huss)
      fun t ht t' ht' ↦ hcg t (hss ht) t' (hss ht')

namespace IsSubharmonicStarMap

theorem exists_isWeakGradient (h : IsSubharmonicStarMap u v) {R : ℝ} (hR : 0 < R) :
    ∃ gs gθ, IsWeakGradient v R gs gθ :=
  ValueDistribution.exists_isWeakGradient h.measurable_height h.bounded h.periodic_height
    h.subharmonic_height hR

theorem exists_isWeakGradient_coord (h : IsSubharmonicStarMap u v) (b : B) {R : ℝ} (hR : 0 < R) :
    ∃ gs gθ, IsWeakGradient (fun p ↦ v p - 2 * u b p) R gs gθ :=
  ValueDistribution.exists_isWeakGradient (w := fun p ↦ v p - 2 * u b p)
    (h.measurable_height.sub ((h.measurable_coord b).const_mul 2)) (h.bounded_coord b)
    (fun s θ ↦ by simp only [h.periodic_height, h.periodic_coord]) (h.subharmonic_coord b) hR

-- Distances of the star along lines in the first variable.
theorem ae_distSq_fst_le [Countable B] (h : IsSubharmonicStarMap u v) {R : ℝ} (hR : 0 < R)
    {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ p ∂volume.restrict (Icc (-R) (R - x) ×ˢ Icc 0 (4 * π)),
      distSq u v p (p.1 + x, p.2) ≤ x * ∫ t in 0..x, gs (p.1 + t, p.2) ^ 2 := by
  choose gs' gθ' hg' using fun b ↦ h.exists_isWeakGradient_coord b hR
  have hsq : ∀ᵐ θ ∂volume.restrict (Icc 0 (4 * π)),
      IntervalIntegrable (fun t ↦ gs (t, θ) ^ 2) volume (-R) R := by
    have h1 := hg.memLp_fst.integrable_sq
    rw [volume_restrict_cylinder] at h1
    filter_upwards [h1.prod_left_ae] with θ hθ
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact hθ
  have h1 : ∀ᵐ θ ∂volume.restrict (Icc 0 (4 * π)), ∀ᵐ s ∂volume.restrict (Icc (-R) (R - x)),
      distSq u v (s, θ) (s + x, θ) ≤ x * ∫ t in 0..x, gs (s + t, θ) ^ 2 := by
    filter_upwards [hg.line_fst, ae_all_iff.2 fun b ↦ (hg' b).line_fst, hsq] with θ h1 h2 h3
    refine ae_starDistSq_le_of_line (by linarith) (fun s ↦ h.isStarPoint (s, θ)) h1
      (fun b ↦ ?_) h3 hx
    obtain ⟨c, hc, hc', -⟩ := h2 b
    exact ⟨c, hc, hc'⟩
  have hm : MeasurableSet {p : ℝ × ℝ | distSq u v (p.1, p.2) (p.1 + x, p.2) ≤
      x * ∫ t in 0..x, gs (p.1 + t, p.2) ^ 2} := by
    refine measurableSet_le (h.measurable_distSq.comp (f := fun p : ℝ × ℝ ↦
      ((p.1, p.2), (p.1 + x, p.2))) (by fun_prop)) (Measurable.const_mul ?_ _)
    simp only [intervalIntegral.integral_of_le hx]
    exact (((hg.stronglyMeasurable_fst.comp_measurable (g := fun q : (ℝ × ℝ) × ℝ ↦
      (q.1.1 + q.2, q.1.2)) (by fun_prop)).pow 2).integral_prod_right').measurable
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (Measure.ae_prod_iff_ae_ae hm).2 ((Measure.ae_ae_comm hm).2 h1)

-- Distances of the star along lines in the second variable.
theorem ae_distSq_snd_le [Countable B] (h : IsSubharmonicStarMap u v) {R : ℝ} (hR : 0 < R)
    {gs gθ : ℝ × ℝ → ℝ} (hg : IsWeakGradient v R gs gθ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ p ∂volume.restrict (Icc (-R) R ×ˢ Icc 0 (4 * π - x)),
      distSq u v p (p.1, p.2 + x) ≤ x * ∫ t in 0..x, gθ (p.1, p.2 + t) ^ 2 := by
  choose gs' gθ' hg' using fun b ↦ h.exists_isWeakGradient_coord b hR
  have h4π : (0 : ℝ) < 4 * π := by positivity
  have hsq : ∀ᵐ s ∂volume.restrict (Icc (-R) R),
      IntervalIntegrable (fun t ↦ gθ (s, t) ^ 2) volume 0 (4 * π) := by
    have h1 := hg.memLp_snd.integrable_sq
    rw [volume_restrict_cylinder] at h1
    filter_upwards [h1.prod_right_ae] with s hs
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h4π.le]
    exact hs
  have h1 : ∀ᵐ s ∂volume.restrict (Icc (-R) R), ∀ᵐ θ ∂volume.restrict (Icc 0 (4 * π - x)),
      distSq u v (s, θ) (s, θ + x) ≤ x * ∫ t in 0..x, gθ (s, θ + t) ^ 2 := by
    filter_upwards [hg.line_snd, ae_all_iff.2 fun b ↦ (hg' b).line_snd, hsq] with s h1 h2 h3
    refine ae_starDistSq_le_of_line h4π (fun θ ↦ h.isStarPoint (s, θ)) h1
      (fun b ↦ ?_) h3 hx
    obtain ⟨c, hc, hc', -⟩ := h2 b
    exact ⟨c, hc, hc'⟩
  have hm : MeasurableSet {p : ℝ × ℝ | distSq u v (p.1, p.2) (p.1, p.2 + x) ≤
      x * ∫ t in 0..x, gθ (p.1, p.2 + t) ^ 2} := by
    refine measurableSet_le (h.measurable_distSq.comp (f := fun p : ℝ × ℝ ↦
      ((p.1, p.2), (p.1, p.2 + x))) (by fun_prop)) (Measurable.const_mul ?_ _)
    simp only [intervalIntegral.integral_of_le hx]
    exact (((hg.stronglyMeasurable_snd.comp_measurable (g := fun q : (ℝ × ℝ) × ℝ ↦
      (q.1.1, q.1.2 + q.2)) (by fun_prop)).pow 2).integral_prod_right').measurable
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (Measure.ae_prod_iff_ae_ae hm).2 h1

end IsSubharmonicStarMap

end ValueDistribution
