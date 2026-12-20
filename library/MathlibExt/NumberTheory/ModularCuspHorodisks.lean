/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.NumberTheory.Modular
import Mathlib.Tactic

/-!
# Intersection of the height-one horodisks at modular cusps

The denominator in the imaginary-part formula separates any translate not fixing infinity.
Conjugating this calculation gives a representative-independent neighborhood at every cusp.
-/

namespace MathlibExt.NumberTheory
open Matrix SpecialLinearGroup OnePoint UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane OnePoint Pointwise
noncomputable section

private abbrev H : Set ℍ := {z | 1 < z.im}
private lemma fix (g : SL(2, ℤ)) : mapGL ℚ g • (∞ : OnePoint ℚ) = ∞ ↔ g 1 0 = 0 := by
  rw [OnePoint.smul_infty_eq_self_iff]; change ((g 1 0 : ℤ):ℚ)=0 ↔ _; norm_cast
private lemma image_of_fix {g : SL(2, ℤ)} (h : g 1 0 = 0) : g • H = H := by
  obtain ⟨n,hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero h
  ext z; constructor
  · rintro ⟨w,hw,rfl⟩; change 1 < (g • w).im; rwa [hn,ModularGroup.im_T_zpow_smul]
  · intro hz; refine ⟨g⁻¹ • z,?_,smul_inv_smul _ _⟩
    have eq := congrArg UpperHalfPlane.im (hn (g⁻¹ • z))
    rw [smul_inv_smul,ModularGroup.im_T_zpow_smul] at eq
    change 1 < (g⁻¹ • z).im; rwa [← eq]
private lemma base (g : SL(2, ℤ)) : ((g • H) ∩ H).Nonempty ↔ g 1 0 = 0 := by
  constructor
  · rintro ⟨w,⟨z,hz,rfl⟩,hw⟩; by_contra hn
    change 1 < z.im at hz; change 1 < (g • z).im at hw
    have c : (1 : ℝ) ≤ (g 1 0 : ℝ)^2 := by
      exact_mod_cast (show 1 ≤ (g 1 0)^2 by
        have hpos : 0 < (g 1 0)^2 := sq_pos_of_ne_zero hn; omega)
    rw [ModularGroup.im_smul_eq_div_normSq,lt_div_iff₀
      (UpperHalfPlane.normSq_denom_pos g z.im_ne_zero)] at hw
    rw [ModularGroup.denom_apply,Complex.normSq_apply] at hw
    simp only [Complex.add_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,
      add_zero] at hw
    change 1 * (_ + (g 1 0 : ℝ)*z.im*((g 1 0 : ℝ)*z.im)) < z.im at hw
    nlinarith [sq_nonneg (((g 1 0 : ℂ)*(z:ℂ)+g 1 1).re),
      mul_nonneg (sub_nonneg.mpr c) (sq_nonneg z.im),mul_nonneg (sub_nonneg.mpr hz.le) z.im_pos.le]
  · intro h; rw [image_of_fix h,Set.inter_self]; exact ⟨⟨2*Complex.I,by norm_num⟩,by norm_num [H]⟩

/-- **Modular cusp horodisks meet precisely when their labels agree.** For every rational cusp
choose a matrix carrying infinity to it. The translate of the height-one horodisk does not
depend on this choice. Intersection after any further modular transformation is equivalent
to equality of the transported cusp labels, in which case the regions agree.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 19,
Lemma 19.2, p. 3, <https://math.mit.edu/classes/18.783/2017/LectureNotes19.pdf>.
The proof at infinity supplies the height-one separation argument. The
representative-independent family in the open upper half-plane and equality of meeting
translates are derived here by transport. -/
public theorem modular_cusp_horodisks_detect_transported_cusp :
    ∃ U : OnePoint ℚ → Set ℍ,
      (∀ g : SL(2, ℤ), U (mapGL ℚ g • ∞) = g • {z : ℍ | 1 < z.im}) ∧
      ∀ (g : SL(2, ℤ)) (u v : OnePoint ℚ),
        ((g • U u) ∩ U v).Nonempty ↔ mapGL ℚ g • u = v ∧ g • U u = U v := by
  classical
  let A (v : OnePoint ℚ) := (v.exists_mem_SL2 ℤ).choose
  have spec (v) : mapGL ℚ (A v) • ∞ = v := (v.exists_mem_SL2 ℤ).choose_spec
  have compare (a b : SL(2, ℤ)) : ((a • H) ∩ (b • H)).Nonempty ↔
      mapGL ℚ a • ∞ = mapGL ℚ b • (∞ : OnePoint ℚ) := by
    rw [← inv_smul_eq_iff,← mul_smul,← map_inv,← map_mul,fix,← base]
    constructor
    · rintro ⟨x,hx,hy⟩; refine ⟨b⁻¹ • x,?_,?_⟩
      · rw [mul_smul]; exact Set.smul_mem_smul_set hx
      · rwa [← Set.mem_smul_set_iff_inv_smul_mem]
    · rintro ⟨x,hx,hy⟩; refine ⟨b • x,?_,Set.smul_mem_smul_set hy⟩
      rw [mul_smul,Set.mem_inv_smul_set_iff] at hx; exact hx
  have equal (a b : SL(2, ℤ))
      (h : mapGL ℚ a • ∞ = mapGL ℚ b • (∞ : OnePoint ℚ)) : a • H = b • H := by
    rw [← inv_smul_eq_iff,← mul_smul] at h ⊢
    rw [← map_inv,← map_mul,fix] at h; exact image_of_fix h
  refine ⟨fun v ↦ A v • H,fun g ↦ equal _ _ (spec _),?_⟩
  intro g u v; rw [← mul_smul,compare, map_mul,mul_smul,spec,spec]
  refine ⟨fun e ↦ ⟨e,?_⟩,And.left⟩
  apply equal; simpa only [map_mul,mul_smul,spec] using e

end
end MathlibExt.NumberTheory
