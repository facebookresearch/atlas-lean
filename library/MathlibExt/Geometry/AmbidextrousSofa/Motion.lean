/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AmbidextrousSofa.Profile
public import MathlibExt.Geometry.MovingSofa
import MathlibExt.Geometry.AmbidextrousSofa.Support
import MathlibExt.Geometry.AmbidextrousSofaGibbsLower
import Mathlib.Topology.Connected.PathConnected

/-!
# Moving the symmetric sofa

Fill the vertical slices between opposite copies of the profile. Translate, turn through
a right angle with the prescribed supports against the two outer walls, and translate again.
Central symmetry permits joining this path to its reversed half-turn for the Z passage.
-/

open Real Set

noncomputable section

namespace MovingSofa.Romik.Parameters

variable (p : Parameters) {h : ℝ → ℝ}

/-- The closed vertical slices with half-height `h` at distance `|x|` from the vertical axis. -/
@[expose] public def shape (h : ℝ → ℝ) : Set ℂ :=
  {z | |z.re| ≤ p.a ∧ |z.im| ≤ h |z.re|}

private lemma regular (hh : p.Profile h) : IsCompact (p.shape h) ∧ IsConnected (p.shape h) := by
  let f (x : ℝ × ℝ) : ℂ := ⟨x.1, x.2 * h |x.1|⟩
  have cf : Continuous f := by
    have ch := hh.cont
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous (fun x : ℝ × ℝ ↦ (x.1, x.2 * h |x.1|)) by fun_prop)
  have e : f '' (Icc (-p.a) p.a ×ˢ Icc (-1) 1) = p.shape h := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      change |x| ≤ p.a ∧ |y * h (|x|)| ≤ h |x|
      have hx' : |x| ≤ p.a := abs_le.mpr hx
      have hh' := (p.height hh ⟨abs_nonneg x, hx'⟩).1
      rw [abs_mul, abs_of_nonneg hh']
      exact ⟨hx', mul_le_of_le_one_left hh' (abs_le.mpr hy)⟩
    · rintro ⟨hx, hy⟩
      rcases ((abs_nonneg z.im).trans hy).eq_or_lt with hz | hz
      · have him : z.im = 0 := abs_eq_zero.mp (le_antisymm (hy.trans hz.ge) (abs_nonneg _))
        exact ⟨(z.re, 0), ⟨abs_le.mp hx, show (0 : ℝ) ∈ Icc (-1) 1 by norm_num⟩,
          Complex.ext rfl (show 0 * h |z.re| = z.im by rw [zero_mul, him])⟩
      · refine ⟨(z.re, z.im / h |z.re|), ⟨abs_le.mp hx, abs_le.mp ?_⟩,
          Complex.ext rfl (div_mul_cancel₀ _ hz.ne')⟩
        rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, one_mul]
        exact hy
  rw [← e]
  exact ⟨(isCompact_Icc.prod isCompact_Icc).image cf,
    ((isConnected_Icc (show -p.a ≤ p.a by linarith [p.a_pos])).prod
      (isConnected_Icc (show (-1 : ℝ) ≤ 1 by norm_num))).image f cf.continuousOn⟩

private lemma box (hh : p.Profile h) {z : ℂ} (hz : z ∈ p.shape h) :
    z.re ∈ Icc (-p.a) p.a ∧ z.im ∈ Icc (-(1 / 2)) (1 / 2) :=
  ⟨abs_le.mp hz.1, abs_le.mp (hz.2.trans (p.height hh ⟨abs_nonneg _, hz.1⟩).2)⟩

-- Keep the angle as a real coordinate while joining the paths.
private abbrev Pose := ℝ × ℝ × ℝ

private def place (v : Pose) (z : ℂ) : ℂ :=
  ⟨cos v.1 * z.re - sin v.1 * z.im + v.2.1, cos v.1 * z.im + sin v.1 * z.re + v.2.2⟩

private def safe (S : Set ℂ) : Set Pose := {v | ∀ z ∈ S, place v z ∈ corridor}

private def turn (t : ℝ) : Pose := (t, 1 - p.H t, p.H (π / 2 - t))

private lemma safe_turn (hh : p.Profile h) {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    p.turn t ∈ safe (p.shape h) := by
  intro z hz
  have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
  have hx : |z.re| ∈ Icc 0 p.a := ⟨abs_nonneg _, hz.1⟩
  have hy := abs_le.mp hz.2
  have h₁ := p.clear hh hx ht
  have h₂ := p.clear hh hx (show π / 2 - t ∈ Icc 0 (π / 2) from
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)
  rw [cos_pi_div_two_sub, sin_pi_div_two_sub, sub_sub_cancel] at h₂
  have hX : cos t * z.re - sin t * z.im + (1 - p.H t) ≤ 1 := by
    linarith only [h₁.1, mul_le_mul_of_nonneg_left (le_abs_self z.re) hc,
      mul_le_mul_of_nonneg_left hy.1 hs]
  have hY : 0 ≤ cos t * z.im + sin t * z.re + p.H (π / 2 - t) := by
    linarith only [h₂.1, mul_le_mul_of_nonneg_left (neg_le_abs z.re) hs,
      mul_le_mul_of_nonneg_left hy.1 hc]
  unfold turn place
  have he := mul_le_mul_of_nonneg_left hy.2 hs
  have he' := mul_le_mul_of_nonneg_left hy.2 hc
  rcases le_total 0 z.re with hr | hr
  · rw [abs_of_nonneg hr] at h₁ he he'
    rcases h₁.2 with h | h
    · exact Or.inr ⟨by dsimp; linarith only [h, he], hX, hY⟩
    · exact Or.inl ⟨hX, hY, by dsimp; linarith only [h, he']⟩
  · rw [abs_of_nonpos hr] at h₂ he he'
    rcases h₂.2 with h | h
    · exact Or.inl ⟨hX, hY, by dsimp; linarith only [h, he']⟩
    · exact Or.inr ⟨by dsimp; linarith only [h, he], hX, hY⟩

private lemma path (hh : p.Profile h) :
    JoinedIn (safe (p.shape h)) (0, -p.a, 1 / 2) (π / 2, 1 / 2, p.a + 1) := by
  have h₀ : p.H 0 = p.a := by simp [H, X, p.β_pos.le]
  have h₁ : p.H (π / 2) = 1 / 2 := by simp [H, p.top.2.1]
  have ch : Continuous p.H := by
    obtain ⟨cx, cy⟩ := p.continuous_outer
    unfold H; fun_prop
  refine JoinedIn.trans (y := p.turn 0) ?_ (JoinedIn.trans (y := p.turn (π / 2)) ?_ ?_)
  · apply JoinedIn.ofLine (f := fun t ↦ (0, t - p.a, 1 / 2)) (by fun_prop)
      (by simp) (by simp [turn, h₀, h₁])
    rintro _ ⟨t, ⟨_, ht⟩, rfl⟩ z hz
    obtain ⟨⟨_, hx⟩, ⟨hy, hy'⟩⟩ := p.box hh hz
    unfold place
    left
    simp only [mem_ofPred_eq, cos_zero, sin_zero, one_mul, zero_mul, sub_zero, add_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  · apply JoinedIn.ofLine (f := fun t ↦ p.turn (t * (π / 2))) (by unfold turn; fun_prop)
      (by simp) (by simp)
    rintro _ ⟨t, ht, rfl⟩
    exact p.safe_turn hh ⟨mul_nonneg ht.1 (by positivity),
      mul_le_of_le_one_left (by positivity) ht.2⟩
  · apply JoinedIn.ofLine (f := fun t ↦ (π / 2, 1 / 2, p.a + t)) (by fun_prop)
      (by norm_num [turn, h₀, h₁]) rfl
    rintro _ ⟨t, ⟨ht, _⟩, rfl⟩ z hz
    obtain ⟨⟨hx, _⟩, ⟨hy, hy'⟩⟩ := p.box hh hz
    unfold place
    right
    simp only [mem_ofPred_eq, cos_pi_div_two, sin_pi_div_two, one_mul, zero_mul, zero_add]
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma pass (hh : p.Profile h) : CanPass (p.shape h) := by
  obtain ⟨g, hg⟩ := p.path hh
  let m : Motion := ⟨⟨fun t ↦ Circle.exp (g t).1, Circle.exp.continuous.comp g.continuous.fst⟩,
    ⟨fun t ↦ ⟨(g t).2.1, (g t).2.2⟩,
      Complex.equivRealProdCLM.symm.continuous.comp g.continuous.snd⟩⟩
  have pos (t z) : m.position t z = place (g t) z := by
    change (Circle.exp (g t).1 : ℂ) * z + ⟨(g t).2.1, (g t).2.2⟩ = _
    apply Complex.ext <;> simp [place, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  refine ⟨m, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨_, hx⟩, ⟨hy, hy'⟩⟩ := p.box hh hz
    rw [pos, g.source]
    unfold place
    simp only [entrance, mem_ofPred_eq, cos_zero, sin_zero, one_mul, zero_mul, sub_zero, add_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨hx, _⟩, ⟨hy, hy'⟩⟩ := p.box hh hz
    rw [pos, g.target]
    unfold place
    simp only [MovingSofa.exit, mem_ofPred_eq, cos_pi_div_two, sin_pi_div_two, one_mul,
      zero_mul, zero_add]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro t _ ⟨z, hz, rfl⟩
    rw [pos]
    exact hg t z hz

/-- The shape filled from the three arcs is an ambidextrous sofa, including a single
continuous passage through every sufficiently long Z corridor. -/
public theorem ambidextrous (hh : p.Profile h) : IsAmbidextrousSofa (p.shape h) := by
  obtain ⟨hc, hk⟩ := p.regular hh
  have hp := p.pass hh
  refine ⟨⟨hc.measurableSet.nullMeasurableSet, hk, hp⟩,
    GibbsCertificate.canPassZ_of_symmetry hc ?_ hp⟩
  intro z hz
  simpa [shape] using hz

end MovingSofa.Romik.Parameters
