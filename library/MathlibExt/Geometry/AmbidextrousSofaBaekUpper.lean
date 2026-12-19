/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AmbidextrousSofaHammersleyUpper
public import MathlibExt.Geometry.MovingSofa

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Baek upper bound for the ambidextrous sofa

This module proves `AmbidextrousSofaWanted.baek_upper`.
-/

open MeasureTheory Set MovingSofa
open scoped ENNReal ComplexConjugate

@[expose] public section

namespace AmbidextrousSofaWanted

section Helpers

private def cell (a b c d l h l' h' : ℝ) : Set ℂ :=
  {z | a * z.re + b * z.im ∈ Icc l h ∧ c * z.re + d * z.im ∈ Icc l' h'}

private theorem volume_cell (a b c d l h l' h' : ℝ) (hne : a * d - b * c ≠ 0) :
    volume (cell a b c d l h l' h') =
      ENNReal.ofReal |(a * d - b * c)⁻¹| * (ENNReal.ofReal (h - l) * ENNReal.ofReal (h' - l')) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  let box : Set (Fin 2 → ℝ) := Icc ![l, l'] ![h, h']
  have hdet : LinearMap.det M.toLin' = a * d - b * c := by
    simp [M, LinearMap.det_toLin', Matrix.det_fin_two_of]
  have heq : cell a b c d l h l' h' =
      Complex.measurableEquivPi ⁻¹' (M.toLin' ⁻¹' box) := by
    ext z
    change (_ ∈ Icc l h ∧ _ ∈ Icc l' h') ↔
      M.toLin' (Complex.measurableEquivPi z) ∈ box
    simp [box, M, Matrix.toLin'_apply, Pi.le_def, Fin.forall_fin_two, and_and_and_comm, mul_comm]
  rw [heq, Complex.volume_preserving_equiv_pi.measure_preimage_equiv,
    Measure.addHaar_preimage_linearMap _ (hdet ▸ hne), hdet]
  simp [box, Real.volume_Icc_pi, Fin.prod_univ_two]

private abbrev rectangle (a b c d : ℝ) : Set ℂ := cell 1 0 0 1 a b c d

private theorem mem_rectangle {a b c d : ℝ} {z : ℂ} :
    z ∈ rectangle a b c d ↔ z.re ∈ Icc a b ∧ z.im ∈ Icc c d := by
  simp [cell]

private theorem volume_rectangle {a b c d : ℝ} (hx : a ≤ b) :
    volume (rectangle a b c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [volume_cell 1 0 0 1 a b c d (by norm_num)]
  norm_num [ENNReal.ofReal_mul (sub_nonneg.mpr hx)]

private def diagonal (l h c d : ℝ) : Set ℂ := cell (-1) 1 0 1 l h c d

private theorem volume_diagonal {l h c d : ℝ} (hw : h - l ≤ 2) :
    volume (diagonal l h c d) ≤ ENNReal.ofReal (2 * (d - c)) := by
  rw [diagonal, volume_cell (-1) 1 0 1 l h c d (by norm_num)]
  norm_num
  have hh : ENNReal.ofReal (h - l) ≤ (2 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hw
  gcongr

private def corners (a b c d l h : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc a b ∧ z.im ∈ Icc c d ∧ z.im - z.re ∈ Icc l h ∧
    (b - 1 ≤ z.re ∨ z.im ≤ c + 1) ∧ (z.re ≤ a + 1 ∨ d - 1 ≤ z.im)}

private theorem volume_corners_of_height_le_two {a b c d l h : ℝ}
    (hH : d - c ≤ 2) (hw : h - l ≤ 2) :
    volume (corners a b c d l h) ≤ ENNReal.ofReal 2 := by
  by_cases hshort : d - c ≤ 1
  · refine (measure_mono (show corners a b c d l h ⊆ diagonal l h c d from ?_)).trans
      ((volume_diagonal hw).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    rintro z ⟨_, hz, hb, _, _⟩
    simpa [diagonal, cell, sub_eq_add_neg, add_comm] using And.intro hb hz
  · let low := rectangle a (a + 1) c (d - 1)
    let middle := diagonal l h (d - 1) (c + 1)
    let high := rectangle (b - 1) b (c + 1) d
    have hsub : corners a b c d l h ⊆ (low ∪ middle) ∪ high := by
      rintro z ⟨hx, hy', hb, hlow, hhigh⟩
      by_cases hbott : z.im < d - 1
      · have hleft := hhigh.resolve_right (not_le.mpr hbott)
        exact Or.inl (Or.inl (mem_rectangle.mpr ⟨⟨hx.1, hleft⟩, ⟨hy'.1, hbott.le⟩⟩))
      by_cases htop : c + 1 < z.im
      · have hright := hlow.resolve_right (not_le.mpr htop)
        exact Or.inr (mem_rectangle.mpr ⟨⟨hright, hx.2⟩, ⟨htop.le, hy'.2⟩⟩)
      have hi : z.im ∈ Icc (d - 1) (c + 1) := ⟨le_of_not_gt hbott, le_of_not_gt htop⟩
      exact Or.inl (Or.inr (by
        simpa [middle, diagonal, cell, sub_eq_add_neg, add_comm] using And.intro hb hi))
    have hlower : 0 ≤ d - 1 - c := by linarith
    have hupper : 0 ≤ d - (c + 1) := by linarith
    have hmiddle : 0 ≤ 2 * (c + 1 - (d - 1)) := by linarith
    calc
      _ ≤ (volume low + volume middle) + volume high :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _))
      _ ≤ ENNReal.ofReal (d - 1 - c) + ENNReal.ofReal (2 * (c + 1 - (d - 1))) +
          ENNReal.ofReal (d - (c + 1)) := by
        have hb₁ : volume low = ENNReal.ofReal (d - 1 - c) := by
          dsimp [low]
          rw [volume_rectangle (by linarith)]
          congr 1
          ring
        have hb₂ : volume high = ENNReal.ofReal (d - (c + 1)) := by
          dsimp [high]
          rw [volume_rectangle (by linarith)]
          congr 1
          ring
        rw [hb₁, hb₂]
        gcongr
        exact volume_diagonal hw
      _ = _ := by
        rw [← ENNReal.ofReal_add hlower hmiddle,
          ← ENNReal.ofReal_add (add_nonneg hlower hmiddle) hupper]
        congr 1
        ring

private noncomputable def coords (a b c d : ℝ) (z : ℂ) : ℂ :=
  ⟨a * z.re + b * z.im, c * z.re + d * z.im⟩

private noncomputable def coordsEquiv (a b c d : ℝ) (h : a * d - b * c ≠ 0) : ℂ ≃ᵐ ℂ where
  toFun := coords a b c d
  invFun z := ⟨(d * z.re - b * z.im) / (a * d - b * c),
    (a * z.im - c * z.re) / (a * d - b * c)⟩
  left_inv z := by
    apply Complex.ext <;> apply (div_eq_iff h).mpr <;> dsimp [coords] <;> ring
  right_inv z := by
    apply Complex.ext <;> dsimp [coords] <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div] <;>
      apply (div_eq_iff h).mpr <;> ring
  measurable_toFun := by
    change Measurable (fun z : ℂ ↦ Complex.measurableEquivRealProd.symm
      (a * z.re + b * z.im, c * z.re + d * z.im))
    exact Complex.measurableEquivRealProd.symm.measurable.comp (by fun_prop)
  measurable_invFun := by
    change Measurable (fun z : ℂ ↦ Complex.measurableEquivRealProd.symm
      ((d * z.re - b * z.im) / (a * d - b * c), (a * z.im - c * z.re) / (a * d - b * c)))
    exact Complex.measurableEquivRealProd.symm.measurable.comp (by fun_prop)

private theorem measurePreserving_coords (a b c d : ℝ) (h : |a * d - b * c| = 1) :
    MeasurePreserving (coords a b c d) volume volume := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  have hdet : LinearMap.det M.toLin' = a * d - b * c := by
    simp [M, LinearMap.det_toLin', Matrix.det_fin_two_of]
  have hne : a * d - b * c ≠ 0 := by
    intro hz
    simp [hz] at h
  have hmeas : Measurable (coords a b c d) := (coordsEquiv a b c d hne).measurable
  refine ⟨hmeas, Measure.ext fun S hS ↦ ?_⟩
  let S' := Complex.measurableEquivPi.symm ⁻¹' S
  have heq : coords a b c d ⁻¹' S =
      Complex.measurableEquivPi ⁻¹' (M.toLin' ⁻¹' S') := by
    have hcoord (z : ℂ) :
        M.toLin' (Complex.measurableEquivPi z) = Complex.measurableEquivPi (coords a b c d z) := by
      funext i
      fin_cases i <;> simp [M, coords, Matrix.toLin'_apply, Matrix.mulVec]
    ext z
    change coords a b c d z ∈ S ↔
      Complex.measurableEquivPi.symm (M.toLin' (Complex.measurableEquivPi z)) ∈ S
    rw [hcoord, MeasurableEquiv.symm_apply_apply]
  rw [Measure.map_apply hmeas hS, heq,
    Complex.volume_preserving_equiv_pi.measure_preimage_equiv,
    Measure.addHaar_preimage_linearMap _ (hdet ▸ hne), hdet, abs_inv, h, inv_one,
    ENNReal.ofReal_one, one_mul, ← Complex.volume_preserving_equiv_pi.symm.measure_preimage_equiv]

private theorem volume_image_equiv (f : ℂ ≃ᵐ ℂ) (hf : MeasurePreserving f volume volume)
    (S : Set ℂ) : volume (f '' S) = volume S := by
  rw [← hf.measure_preimage_equiv, Set.preimage_image_eq _ f.injective]

private theorem volume_corners {a b c d l h : ℝ} (hw : h - l ≤ 2) :
    volume (corners a b c d l h) ≤ ENNReal.ofReal 2 := by
  by_cases hH : d - c ≤ 2
  · exact volume_corners_of_height_le_two hH hw
  by_cases hW : b - a ≤ 2
  · let f := coordsEquiv 0 (-1) (-1) 0 (by norm_num)
    have hf : MeasurePreserving f volume volume :=
      measurePreserving_coords 0 (-1) (-1) 0 (by norm_num)
    have hsub : f '' corners a b c d l h ⊆ corners (-d) (-c) (-b) (-a) l h := by
      rintro _ ⟨z, ⟨hx, hy, hb, h₁, h₂⟩, rfl⟩
      have hfz : f z = ⟨-z.im, -z.re⟩ := by
        apply Complex.ext <;> simp [f, coordsEquiv, coords]
      rw [hfz]
      change -z.im ∈ Icc (-d) (-c) ∧ -z.re ∈ Icc (-b) (-a) ∧
        -z.re - -z.im ∈ Icc l h ∧
        (-c - 1 ≤ -z.im ∨ -z.re ≤ -b + 1) ∧ (-z.im ≤ -d + 1 ∨ -a - 1 ≤ -z.re)
      refine ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩,
        ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_, ?_, ?_⟩
      · rwa [show -z.re - -z.im = z.im - z.re by ring]
      · rcases h₁ with h₁ | h₁
        · right; linarith
        · left; linarith
      · rcases h₂ with h₂ | h₂
        · right; linarith
        · left; linarith
    rw [← volume_image_equiv f hf (corners a b c d l h)]
    exact (measure_mono hsub).trans (volume_corners_of_height_le_two (by linarith) hw)
  have hsub : corners a b c d l h ⊆
      rectangle a (a + 1) c (c + 1) ∪ rectangle (b - 1) b (d - 1) d := by
    rintro z ⟨hx, hy, _, h₁, h₂⟩
    rcases h₁ with hright | hbottom
    · have htop := h₂.resolve_left (by linarith)
      exact Or.inr (mem_rectangle.mpr ⟨⟨hright, hx.2⟩, ⟨htop, hy.2⟩⟩)
    · have hleft := h₂.resolve_right (by linarith)
      exact Or.inl (mem_rectangle.mpr ⟨⟨hx.1, hleft⟩, ⟨hy.1, hbottom⟩⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [volume_rectangle (by linarith), volume_rectangle (by linarith)]
  ring_nf
  norm_num

private noncomputable def phase (m : Motion) (t : unitInterval) : Circle :=
  m.rotation t * (m.rotation 0)⁻¹

private noncomputable def offset (m : Motion) (t : unitInterval) : ℂ :=
  m.translation t - (phase m t : ℂ) * m.translation 0

private theorem phase_zero (m : Motion) : phase m 0 = 1 := by simp [phase]

private theorem continuous_phase (m : Motion) : Continuous (fun t ↦ (phase m t : ℂ)) := by
  dsimp [phase]
  fun_prop

private theorem phase_norm (m : Motion) (t : unitInterval) :
    (phase m t : ℂ).re ^ 2 + (phase m t : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe (phase m t)

private theorem position_eq (m : Motion) (t : unitInterval) (z : ℂ) :
    m.position t z = (phase m t : ℂ) * m.position 0 z + offset m t := by
  have h : phase m t * m.rotation 0 = m.rotation t := by simp [phase, mul_assoc]
  have hc : (phase m t : ℂ) * m.rotation 0 = m.rotation t := congrArg Subtype.val h
  simp only [Motion.position, offset, mul_add, ← mul_assoc, hc]
  ring

private noncomputable def bandStart (m : Motion) (t : unitInterval) : ℝ :=
  (phase m t : ℂ).re * (offset m t).im - (phase m t : ℂ).im * (offset m t).re

private theorem position_band (m : Motion) (t : unitInterval) {z : ℂ}
    (hz : (m.position 0 z).im ∈ Icc 0 1) :
    -(phase m t : ℂ).im * (m.position t z).re + (phase m t : ℂ).re * (m.position t z).im ∈
      Icc (bandStart m t) (bandStart m t + 1) := by
  have heq :
      -(phase m t : ℂ).im * (m.position t z).re + (phase m t : ℂ).re * (m.position t z).im =
        (m.position 0 z).im + bandStart m t := by
    rw [position_eq m t z]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, bandStart]
    linear_combination (m.position 0 z).im * phase_norm m t
  rw [heq]
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

private theorem volume_position (m : Motion) (t : unitInterval) (K : Set ℂ) :
    volume (m.position t '' K) = volume K := by
  let u : ℂ := m.rotation t
  have hu : u.re * u.re - -u.im * u.im = 1 := by
    have h := Circle.normSq_coe (m.rotation t)
    change Complex.normSq u = 1 at h
    rw [Complex.normSq_apply] at h
    linarith
  let f := coordsEquiv u.re (-u.im) u.im u.re (by rw [hu]; norm_num)
  let g := MeasurableEquiv.addRight (m.translation t)
  have hf : MeasurePreserving f volume volume :=
    measurePreserving_coords _ _ _ _ (by rw [hu]; norm_num)
  have hg : MeasurePreserving g volume volume :=
    measurePreserving_add_right volume (m.translation t)
  have heq : m.position t = (f.trans g : ℂ ≃ᵐ ℂ) := by
    funext z
    change u * z + m.translation t = coords u.re (-u.im) u.im u.re z + m.translation t
    apply congrArg (· + m.translation t)
    apply Complex.ext <;> simp [coords, Complex.mul_re, Complex.mul_im, sub_eq_add_neg, add_comm]
  rw [heq]
  exact volume_image_equiv (f.trans g) (hg.comp hf) K

private theorem volume_unit_cell {a b c d l l' : ℝ} (h : 1 / 2 ≤ |a * d - b * c|) :
    volume (cell a b c d l (l + 1) l' (l' + 1)) ≤ ENNReal.ofReal 2 := by
  have hp : 0 < |a * d - b * c| := lt_of_lt_of_le (by norm_num) h
  rw [volume_cell a b c d l (l + 1) l' (l' + 1) (abs_pos.mp hp), abs_inv]
  have hh : l + 1 - l = 1 := by ring
  have hh' : l' + 1 - l' = 1 := by ring
  rw [hh, hh', ENNReal.ofReal_one, mul_one, mul_one]
  apply ENNReal.ofReal_le_ofReal
  exact (inv_le_iff_one_le_mul₀ hp).2 (by linarith)

private theorem bounded_cell {a b c d l h l' h' : ℝ} (hne : a * d - b * c ≠ 0) :
    Bornology.IsBounded (cell a b c d l h l' h') := by
  let f := coordsEquiv a b c d hne
  let g : ℝ × ℝ → ℂ := fun p ↦ f.symm (Complex.equivRealProdCLM.symm p)
  have hg : Continuous g := by
    change Continuous (fun p : ℝ × ℝ ↦ Complex.equivRealProdCLM.symm
      ((d * p.1 - b * p.2) / (a * d - b * c), (a * p.2 - c * p.1) / (a * d - b * c)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  have hsub : cell a b c d l h l' h' ⊆ g '' (Icc (l, l') (h, h') : Set (ℝ × ℝ)) := by
    intro z hz
    exact ⟨Complex.equivRealProdCLM (f z), ⟨⟨hz.1.1, hz.2.1⟩, ⟨hz.1.2, hz.2.2⟩⟩, by
      change f.symm (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (f z))) = z
      rw [Complex.equivRealProdCLM.symm_apply_apply, f.symm_apply_apply]⟩
  exact ((isCompact_Icc.image hg).isBounded).subset hsub

private theorem passage_diameter {K : Set ℂ} (hK : CanPass K) :
    ∃ R : ℝ, ∀ z ∈ K, ∀ w ∈ K, dist z w ≤ R := by
  obtain ⟨m, hstart, hend, hpass⟩ := hK
  have hb (t : unitInterval) (z : ℂ) (hz : z ∈ K) := position_band m t
    (show (m.position 0 z).im ∈ Icc 0 1 from (hstart (mem_image_of_mem _ hz)).2)
  suffices ∃ t : unitInterval, Bornology.IsBounded (m.position t '' K) by
    obtain ⟨t, ht⟩ := this
    obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp ht
    exact ⟨R, fun z hz w hw ↦ motion_preserves_distance m t z w ▸
      hR (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)⟩
  by_cases hr : (phase m 1 : ℂ).re = 0
  · have hcont : Continuous (fun t ↦ (phase m t : ℂ).re) :=
      Complex.continuous_re.comp (continuous_phase m)
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hcont
      (show (1 / 2 : ℝ) ∈ Icc _ _ from ⟨by rw [hr]; norm_num, by norm_num [phase_zero]⟩)
    change (phase m t : ℂ).re = 1 / 2 at ht
    let a := -(phase m t : ℂ).im
    let b := (phase m t : ℂ).re
    let l := bandStart m t
    have hvertical : Bornology.IsBounded (cell a b 1 0 l (l + 1) 0 1) :=
      bounded_cell (by dsimp [b]; rw [ht]; norm_num)
    have hhorizontal : Bornology.IsBounded (cell a b 0 1 l (l + 1) 0 1) := by
      apply bounded_cell
      dsimp [a, b]
      intro hz
      have hn := phase_norm m t
      rw [ht] at hn
      have him : (phase m t : ℂ).im = 0 := by linarith
      rw [him] at hn
      norm_num at hn
    refine ⟨t, (hvertical.union hhorizontal).subset ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases hpass t (mem_image_of_mem _ hz) with hh | hv
    · exact Or.inr ⟨hb t z hz, by simpa using hh.2⟩
    · exact Or.inl ⟨hb t z hz, by simpa using And.intro hv.1 hv.2.1⟩
  · refine ⟨1, (bounded_cell
        (a := -(phase m 1 : ℂ).im) (b := (phase m 1 : ℂ).re)
        (c := 1) (d := 0) (l := bandStart m 1) (h := bandStart m 1 + 1)
        (l' := 0) (h' := 1) (by simpa using hr)).subset ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have he := hend (mem_image_of_mem _ hz)
    exact ⟨hb 1 z hz, by simpa using And.intro he.1 he.2.1⟩

private theorem rescale_band_pos {a c : ℝ} (ha : 1 / 2 ≤ a) :
    ∃ l h : ℝ, l ≤ h ∧ h - l ≤ 2 ∧ ∀ x, a * x ∈ Icc c (c + 1) → x ∈ Icc l h := by
  have hp : 0 < a := by linarith
  refine ⟨c / a, (c + 1) / a, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hp.le
  · rw [← sub_div]
    exact (div_le_iff₀ hp).2 (by linarith)
  · rintro x ⟨hx, hx'⟩
    exact ⟨(div_le_iff₀ hp).2 (by linarith), (le_div_iff₀ hp).2 (by linarith)⟩

private theorem rescale_band {a c : ℝ} (ha : 1 / 2 ≤ |a|) :
    ∃ l h : ℝ, l ≤ h ∧ h - l ≤ 2 ∧ ∀ x, a * x ∈ Icc c (c + 1) → x ∈ Icc l h := by
  by_cases hs : 0 ≤ a
  · rw [abs_of_nonneg hs] at ha
    exact rescale_band_pos ha
  rw [abs_of_neg (lt_of_not_ge hs)] at ha
  obtain ⟨l, h, hl, hw, hsub⟩ := rescale_band_pos (c := -c - 1) ha
  refine ⟨l, h, hl, hw, fun x hx ↦ hsub x ⟨?_, ?_⟩⟩
  · nlinarith [hx.2]
  · nlinarith [hx.1]

private theorem mem_corridor_iff {p : ℂ} :
    p ∈ corridor ↔ p.re ≤ 1 ∧ 0 ≤ p.im ∧ (0 ≤ p.re ∨ p.im ≤ 1) := by
  unfold corridor
  simp only [mem_union, mem_ofPred_eq]
  tauto

private def upperCorridor (d : ℝ) : Set ℂ :=
  {p | 0 ≤ p.re ∧ p.im ≤ 2 + d ∧ (p.re ≤ 1 ∨ 1 + d ≤ p.im)}

-- In the other diagonal orientation, the two arms give a single unit interval in
-- each slice by the sum of the coordinates.
private theorem volume_wrong_diagonal {S : Set ℂ} {l h : ℝ} (hl : l ≤ h) (hw : h - l ≤ 2)
    (hS : S ⊆ corridor) (hb : ∀ p ∈ S, p.re + p.im ∈ Icc l h) :
    volume S ≤ ENNReal.ofReal 2 := by
  let mid := min (max l 1) h
  have hlm : l ≤ mid := le_min (le_max_left _ _) hl
  have hmh : mid ≤ h := min_le_right _ _
  let low := cell 1 1 0 1 l mid 0 1
  let high := cell 1 1 1 0 mid h 0 1
  have hsub : S ⊆ low ∪ high := by
    intro p hp
    obtain ⟨hx, hy, harm⟩ := mem_corridor_iff.mp (hS hp)
    have hs := hb p hp
    by_cases hc : p.re + p.im ≤ 1
    · left
      refine ⟨?_, ?_⟩
      · simpa only [one_mul, mem_Icc] using
          And.intro hs.1 (le_min (hc.trans (le_max_right l 1)) hs.2)
      · have hy' : p.im ≤ 1 := harm.elim (fun hh ↦ by linarith) id
        simpa using And.intro hy hy'
    · right
      have he : mid ≤ p.re + p.im :=
        (min_le_left _ _).trans (max_le hs.1 (le_of_not_ge hc))
      have hx' : 0 ≤ p.re := harm.elim id (fun hh ↦ by linarith)
      exact ⟨by simpa using And.intro he hs.2, by simpa using And.intro hx' hx⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  dsimp [low, high]
  rw [volume_cell 1 1 0 1 l mid 0 1 (by norm_num),
    volume_cell 1 1 1 0 mid h 0 1 (by norm_num)]
  norm_num
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hlm) (sub_nonneg.mpr hmh)]
  simpa using ENNReal.ofReal_le_ofReal (show mid - l + (h - mid) ≤ (2 : ℝ) by linarith)

private theorem volume_wrong_diagonal_upper {S : Set ℂ} {l h d : ℝ}
    (hl : l ≤ h) (hw : h - l ≤ 2) (hS : S ⊆ upperCorridor d)
    (hb : ∀ p ∈ S, p.re + p.im ∈ Icc l h) : volume S ≤ ENNReal.ofReal 2 := by
  let c : ℂ := ⟨1, 2 + d⟩
  let e := coordsEquiv (-1) 0 0 (-1) (by norm_num)
  let f := e.trans (MeasurableEquiv.addRight c)
  have he : MeasurePreserving e volume volume := measurePreserving_coords _ _ _ _ (by norm_num)
  have hf : MeasurePreserving f volume volume := (measurePreserving_add_right volume c).comp he
  have hfp (p : ℂ) : f p = ⟨1 - p.re, 2 + d - p.im⟩ := by
    apply Complex.ext <;> simp [f, e, c, coordsEquiv, coords, sub_eq_add_neg, add_comm]
  rw [← volume_image_equiv f hf S]
  apply volume_wrong_diagonal (l := 3 + d - h) (h := 3 + d - l) (by linarith) (by linarith)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hx, hy, harm⟩ := hS hp
    rw [hfp, mem_corridor_iff]
    exact ⟨by linarith, by linarith, harm.elim
      (fun hh ↦ Or.inl (by linarith)) (fun hh ↦ Or.inr (by linarith))⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hlp, hhp⟩ := hb p hp
    rw [hfp]
    exact ⟨by linarith, by linarith⟩

-- A sufficiently long middle channel separates the two corner configurations.
private theorem volume_z_passage {K : Set ℂ} (hK : IsAmbidextrousSofa K) :
    volume K ≤ ENNReal.ofReal 2 := by
  obtain ⟨R, hR⟩ := passage_diameter hK.1.2.2
  obtain ⟨p, hp⟩ := hK.1.2.1.nonempty
  obtain ⟨D, hD⟩ := hK.2
  let d := max D (2 * |R| + 2)
  obtain ⟨m, hstart, hend, hpass⟩ := hD d (le_max_left _ _)
  let mid := 1 + d / 2
  let y (t : unitInterval) := (m.position t p).im
  have hgap : R < d / 2 := by
    have hd : 2 * |R| + 2 ≤ d := le_max_right _ _
    linarith [le_abs_self R]
  have hdpos : 0 < d := by
    have hd : 2 * |R| + 2 ≤ d := le_max_right _ _
    linarith [abs_nonneg R]
  have hy (t : unitInterval) (z : ℂ) (hz : z ∈ K) :
      |(m.position t z).im - y t| ≤ R := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (by
      rw [← dist_eq_norm, motion_preserves_distance]
      exact hR z hz p hp)
  have hbottom (t : unitInterval) (ht : y t ≤ mid) : m.position t '' K ⊆ corridor := by
    rintro _ ⟨z, hz, rfl⟩
    have hlow : (m.position t z).im < 1 + d := by
      dsimp [mid] at ht
      linarith [le_trans (le_abs_self _) (hy t z hz)]
    rcases hpass t (mem_image_of_mem _ hz) with (hl | hc) | hu
    · exact Or.inl hl
    · exact Or.inr ⟨hc.1, hc.2.1, hc.2.2.1⟩
    · exact (not_le_of_gt hlow hu.2.1).elim
  have htop (t : unitInterval) (ht : mid ≤ y t) :
      m.position t '' K ⊆ upperCorridor d := by
    rintro _ ⟨z, hz, rfl⟩
    have hhigh : 1 < (m.position t z).im := by
      dsimp [mid] at ht
      linarith [le_trans (neg_le_abs _) (hy t z hz)]
    rcases hpass t (mem_image_of_mem _ hz) with (hl | hc) | hu
    · exact (not_le_of_gt hhigh hl.2.2).elim
    · exact ⟨hc.1, hc.2.2.2, Or.inl hc.2.1⟩
    · exact ⟨hu.1, hu.2.2, Or.inr hu.2.1⟩
  have hband (t : unitInterval) (q : ℂ) (hq : q ∈ m.position t '' K) :
      -(phase m t : ℂ).im * q.re + (phase m t : ℂ).re * q.im ∈
        Icc (bandStart m t) (bandStart m t + 1) := by
    obtain ⟨z, hz, rfl⟩ := hq
    exact position_band m t (hstart (mem_image_of_mem _ hz)).2
  have hycont : Continuous y := by
    unfold y Motion.position
    fun_prop
  have hy₀ : y 0 < mid := by
    have h := (hstart (mem_image_of_mem _ hp)).2.2
    change y 0 ≤ 1 at h
    dsimp [mid]
    linarith
  have hy₁ : mid < y 1 := by
    have h := (hend (mem_image_of_mem _ hp)).2.1
    change 1 + d ≤ y 1 at h
    dsimp [mid]
    linarith
  obtain ⟨tm, htm⟩ := intermediate_value_univ 0 1 hycont
    (show mid ∈ Icc (y 0) (y 1) from ⟨hy₀.le, hy₁.le⟩)
  change y tm = mid at htm
  by_contra hlarge
  let a (t : unitInterval) := (phase m t : ℂ).re
  let b (t : unitInterval) := (phase m t : ℂ).im
  have ha : Continuous a := Complex.continuous_re.comp (continuous_phase m)
  have hb : Continuous b := Complex.continuous_im.comp (continuous_phase m)
  have ha₀ : a 0 = 1 := by simp [a, phase_zero]
  have hb₀ : b 0 = 0 := by simp [b, phase_zero]
  have hab (t : unitInterval) : a t ^ 2 + b t ^ 2 = 1 := phase_norm m t
  have hnobad (t : unitInterval) : a t + b t ≠ 0 := by
    intro hz
    have hc : 1 / 2 ≤ |a t| := by
      have hsq : |a t| ^ 2 = 1 / 2 := by
        rw [sq_abs]
        linear_combination (hab t - (b t - a t) * hz) / 2
      by_contra! h
      nlinarith [abs_nonneg (a t)]
    obtain ⟨l, h, hl, hw, hs⟩ := rescale_band (c := bandStart m t) hc
    have hstrip : ∀ q ∈ m.position t '' K, q.re + q.im ∈ Icc l h := by
      intro q hq
      apply hs
      have he : -b t = a t := by linarith
      have hh := hband t q hq
      change -b t * q.re + a t * q.im ∈ _ at hh
      rw [he, ← mul_add] at hh
      exact hh
    apply hlarge
    rw [← volume_position m t K]
    rcases le_total (y t) mid with ht | ht
    · exact volume_wrong_diagonal hl hw (hbottom t ht) hstrip
    · exact volume_wrong_diagonal_upper hl hw (htop t ht) hstrip
  have hpos (t : unitInterval) : 0 < a t + b t := by
    by_contra! ht
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 (ha.add hb)
      (show (0 : ℝ) ∈ Icc (a t + b t) (a 0 + b 0) from
        ⟨ht, by rw [ha₀, hb₀]; norm_num⟩)
    exact hnobad s hs
  have hmid (t : unitInterval) (ht : y t = mid) : |a t| < 1 / 2 := by
    by_contra! hm
    apply hlarge
    rw [← volume_position m t K]
    refine (measure_mono (show m.position t '' K ⊆
      cell (-b t) (a t) 1 0 (bandStart m t) (bandStart m t + 1) 0 (0 + 1) from ?_)).trans
      (volume_unit_cell (by simpa using hm))
    intro q hq
    have hx := (htop t ht.ge hq).1
    have hx' := (mem_corridor_iff.mp (hbottom t ht.le hq)).1
    exact ⟨hband t q hq, by simpa using And.intro hx hx'⟩
  have hend' : |b 1| < 1 / 2 := by
    by_contra! he
    apply hlarge
    rw [← volume_position m 1 K]
    refine (measure_mono (show m.position 1 '' K ⊆
      cell (-b 1) (a 1) 0 1 (bandStart m 1) (bandStart m 1 + 1) (1 + d) (1 + d + 1)
      from ?_)).trans (volume_unit_cell (by simpa using he))
    intro q hq
    obtain ⟨_, hl, hu⟩ := hend hq
    refine ⟨hband 1 q hq, ?_⟩
    simp only [zero_mul, one_mul, zero_add, mem_Icc]
    exact ⟨hl, by linarith⟩
  have hzero_at_mid (t : unitInterval) (ht : y t = mid) : a t - b t < 0 := by
    have hs : a t ^ 2 < 1 / 4 := by
      have hh := (sq_lt_sq₀ (abs_nonneg (a t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (hmid t ht)
      rw [sq_abs] at hh
      nlinarith
    by_contra! hm
    have hm' := mul_nonneg hm (hpos t).le
    nlinarith [hab t]
  have hmneg := hzero_at_mid tm htm
  have hapos : 0 < a 1 - b 1 := by
    have hs : b 1 ^ 2 < 1 / 4 := by
      have hh := (sq_lt_sq₀ (abs_nonneg (b 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hend'
      rw [sq_abs] at hh
      nlinarith
    by_contra! he
    have he' := mul_nonpos_of_nonpos_of_nonneg he (hpos 1).le
    nlinarith [hab 1]
  -- The minimum detects the diagonal on the chosen side of the channel midpoint.
  obtain ⟨t₁, ht₁⟩ := intermediate_value_univ tm 0
    ((ha.sub hb).min (continuous_const.sub hycont))
    (show (0 : ℝ) ∈ Icc (min (a tm - b tm) (mid - y tm)) (min (a 0 - b 0) (mid - y 0))
      from ⟨(min_le_left _ _).trans hmneg.le, le_min (by rw [ha₀, hb₀]; norm_num)
        (sub_nonneg.mpr hy₀.le)⟩)
  change min (a t₁ - b t₁) (mid - y t₁) = 0 at ht₁
  obtain ⟨t₂, ht₂⟩ := intermediate_value_univ tm 1
    ((ha.sub hb).min (hycont.sub continuous_const))
    (show (0 : ℝ) ∈ Icc (min (a tm - b tm) (y tm - mid)) (min (a 1 - b 1) (y 1 - mid))
      from ⟨(min_le_left _ _).trans hmneg.le, le_min hapos.le (sub_nonneg.mpr hy₁.le)⟩)
  change min (a t₂ - b t₂) (y t₂ - mid) = 0 at ht₂
  have hside₁ : y t₁ ≤ mid := sub_nonneg.mp (ht₁ ▸ min_le_right _ _)
  have hside₂ : mid ≤ y t₂ := sub_nonneg.mp (ht₂ ▸ min_le_right _ _)
  have eq₁ : a t₁ = b t₁ := by
    have hylt : y t₁ < mid := by
      apply lt_of_le_of_ne hside₁
      intro he
      have hneg := (min_le_left (a t₁ - b t₁) (mid - y t₁)).trans_lt (hzero_at_mid t₁ he)
      rw [ht₁] at hneg
      exact (lt_irrefl _ hneg)
    rcases min_choice (a t₁ - b t₁) (mid - y t₁) with h | h <;> linarith
  have eq₂ : a t₂ = b t₂ := by
    have hylt : mid < y t₂ := by
      apply lt_of_le_of_ne hside₂
      intro he
      have hneg := (min_le_left (a t₂ - b t₂) (y t₂ - mid)).trans_lt (hzero_at_mid t₂ he.symm)
      rw [ht₂] at hneg
      exact (lt_irrefl _ hneg)
    rcases min_choice (a t₂ - b t₂) (y t₂ - mid) with h | h <;> linarith
  have ha₁ : 0 ≤ a t₁ := by linarith [hpos t₁]
  have ha₂ : 0 ≤ a t₂ := by linarith [hpos t₂]
  have hsq : a t₁ ^ 2 = a t₂ ^ 2 := by
    have h₁ := hab t₁
    have h₂ := hab t₂
    rw [← eq₁] at h₁
    rw [← eq₂] at h₂
    linarith
  have hreal : a t₁ = a t₂ :=
    le_antisymm ((sq_le_sq₀ ha₁ ha₂).mp hsq.le) ((sq_le_sq₀ ha₂ ha₁).mp hsq.ge)
  have hrot : (phase m t₂ : ℂ) = (phase m t₁ : ℂ) :=
    Complex.ext hreal.symm (eq₂.symm.trans (hreal.symm.trans eq₁))
  have ham : 1 / 2 ≤ a t₁ := by
    have hh := hab t₁
    rw [← eq₁] at hh
    by_contra! hn
    nlinarith
  obtain ⟨l, h, _, hw, hs⟩ := rescale_band_pos (c := bandStart m t₁) ham
  let δ := offset m t₂ - offset m t₁
  have hshift (z : ℂ) : m.position t₂ z = m.position t₁ z + δ := by
    rw [position_eq m t₂ z, position_eq m t₁ z, hrot]
    dsimp [δ]
    ring
  apply hlarge
  rw [← volume_position m t₁ K]
  refine (measure_mono (show m.position t₁ '' K ⊆ corners (-δ.re) 1 0 (2 + d - δ.im) l h
    from ?_)).trans (volume_corners hw)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hx, hy', hc⟩ := mem_corridor_iff.mp (hbottom t₁ hside₁ (mem_image_of_mem _ hz))
  have hu := htop t₂ hside₂ (mem_image_of_mem _ hz)
  rw [hshift] at hu
  obtain ⟨hu₁, hu₂, hu₃⟩ := hu
  simp only [Complex.add_re, Complex.add_im] at hu₁ hu₂ hu₃
  have hh := hband t₁ _ (mem_image_of_mem _ hz)
  change -b t₁ * (m.position t₁ z).re + a t₁ * (m.position t₁ z).im ∈ _ at hh
  rw [← eq₁] at hh
  refine ⟨⟨by linarith, hx⟩, ⟨hy', by linarith⟩, hs _ ?_, ?_, ?_⟩
  · convert hh using 1
    ring
  · simpa using hc
  · exact hu₃.elim (fun hh' ↦ Or.inl (by linarith)) (fun hh' ↦ Or.inr (by linarith))

end Helpers

/-- **Baek upper bound for the ambidextrous sofa.** The supremum of the areas of
ambidextrous sofas, taken in $[0, \infty]$, is at most $22196/10000 = 2.2196$.

Source: catalogue upper row, Baek (2024) naive bound from C41a. The catalogue
prints Gerver's constant truncated as `2.2195`; the endpoint here is rounded up to
`22196 / 10000` so that it dominates Gerver's constant `2.21953166…`, as Baek's
theorem requires. -/
public theorem baek_upper :
    MovingSofa.ambidextrousOptimalArea ≤
      ENNReal.ofReal ((22196 : ℝ) / 10000) := by
  apply iSup_le
  intro K
  apply iSup_le
  intro hK
  exact (volume_z_passage hK).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end AmbidextrousSofaWanted
