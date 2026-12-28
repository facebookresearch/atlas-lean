/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Hyperbolic.KleinianGroup
import all MathlibExt.Geometry.Hyperbolic.KleinianGroup

/-!
# The upper half-space Möbius action and basepoint independence of the limit set

This module proves that the Poincaré extension formula on upper half-space descends from
$\mathrm{SL}_2(\mathbb C)$ to a multiplicative group action of $\mathrm{PSL}_2(\mathbb C)$ on
$\mathbb H^3$, and that the limit set of a Kleinian group is independent of its basepoint.

## Main definitions

* `MathlibExt.Hyperbolic.KleinianGroup.upperHalfSpaceMobiusAction`: the bundled action of
  $\mathrm{PSL}_2(\mathbb C)$ on upper half-space extending `upperHalfSpaceImage`.

## Main results

* `MathlibExt.Hyperbolic.KleinianGroup.limitSetAt_eq_limitSet`: the limit set at any basepoint
  $x \in \mathbb H^3$ equals the limit set at $(0, 1)$.

## References

* [M. Kapovich, *Kleinian Groups in Higher Dimensions*][kapovich2007kleinian]
-/

noncomputable section

open scoped ComplexConjugate MatrixGroups NNReal

namespace MathlibExt.Hyperbolic.KleinianGroup

private def denom (A : SL(2, ℂ)) (x : UpperHalfSpace3) : ℝ :=
  Complex.normSq (A 1 0 * x.1 + A 1 1) + Complex.normSq (A 1 0) * x.2.val ^ 2

private theorem denom_pos (A : SL(2, ℂ)) (x : UpperHalfSpace3) : 0 < denom A x :=
  denominator_pos A x

private theorem upperHalfSpace_ext {x y : UpperHalfSpace3}
    (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y :=
  Prod.ext h1 (Subtype.ext h2)

private theorem image_fst (A : SL(2, ℂ)) (x : UpperHalfSpace3) :
    (upperHalfSpaceImage A x).1 =
      ((A 0 0 * x.1 + A 0 1) * conj (A 1 0 * x.1 + A 1 1) +
        A 0 0 * conj (A 1 0) * (x.2.val : ℂ) ^ 2) / (denom A x : ℂ) := rfl

private theorem image_snd (A : SL(2, ℂ)) (x : UpperHalfSpace3) :
    (upperHalfSpaceImage A x).2.val = x.2.val / denom A x := rfl

private theorem image_one (x : UpperHalfSpace3) : upperHalfSpaceImage 1 x = x := by
  have hd : denom 1 x = 1 := by
    simp [denom, Complex.normSq_one, Complex.normSq_zero]
  apply upperHalfSpace_ext
  · simp [image_fst, hd]
  · simp [image_snd, hd]

private theorem image_neg (A : SL(2, ℂ)) (x : UpperHalfSpace3) :
    upperHalfSpaceImage (-A) x = upperHalfSpaceImage A x := by
  have hd : denom (-A) x = denom A x := by
    simp only [denom, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    have h1 : (-A 1 0) * x.1 + -A 1 1 = -(A 1 0 * x.1 + A 1 1) := by ring
    rw [h1, Complex.normSq_neg, Complex.normSq_neg]
  apply upperHalfSpace_ext
  · rw [image_fst, image_fst, hd]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    congr 1
    have h1 : (-A 0 0) * x.1 + -A 0 1 = -(A 0 0 * x.1 + A 0 1) := by ring
    have h2 : (-A 1 0) * x.1 + -A 1 1 = -(A 1 0 * x.1 + A 1 1) := by ring
    rw [h1, h2, map_neg, map_neg]
    ring
  · rw [image_snd, image_snd, hd]

private theorem image_center (A : SL(2, ℂ)) (hA : A ∈ Subgroup.center SL(2, ℂ))
    (x : UpperHalfSpace3) : upperHalfSpaceImage A x = x := by
  obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have hr' : r ^ 2 = (1 : ℂ) ^ 2 := by simpa using hr
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr' with rfl | rfl
  · have h1 : A = 1 := Subtype.ext <| by
      rw [← h]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    rw [h1, image_one]
  · have h1 : A = -1 := Subtype.ext <| by
      rw [← h]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    rw [h1, image_neg, image_one]

private def transMat (u : ℂ) : SL(2, ℂ) := ⟨!![1, u; 0, 1], by simp [Matrix.det_fin_two]⟩

private def dilMat (u : ℂˣ) : SL(2, ℂ) :=
  ⟨!![u.val, 0; 0, (u⁻¹).val], by simp [Matrix.det_fin_two]⟩

private def invMat : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private theorem image_transMat_fst (u : ℂ) (x : UpperHalfSpace3) :
    (upperHalfSpaceImage (transMat u) x).1 = x.1 + u := by
  have hd : denom (transMat u) x = 1 := by
    simp [denom, transMat, Complex.normSq_one, Complex.normSq_zero]
  rw [image_fst, hd]
  simp [transMat]

private theorem image_transMat_snd (u : ℂ) (x : UpperHalfSpace3) :
    (upperHalfSpaceImage (transMat u) x).2.val = x.2.val := by
  have hd : denom (transMat u) x = 1 := by
    simp [denom, transMat, Complex.normSq_one, Complex.normSq_zero]
  rw [image_snd, hd]
  simp

private theorem image_dilMat_fst (u : ℂˣ) (x : UpperHalfSpace3) :
    (upperHalfSpaceImage (dilMat u) x).1 = u.val ^ 2 * x.1 := by
  have hu : u.val ≠ 0 := u.ne_zero
  have hinv : (u⁻¹).val = u.val⁻¹ := by simp
  have hd : (denom (dilMat u) x : ℂ) = u.val⁻¹ * conj u.val⁻¹ := by
    simp only [denom, dilMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_add, Complex.normSq_zero, add_zero, Complex.normSq_eq_conj_mul_self, hinv]
    ring
  rw [image_fst, hd]
  simp only [dilMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, zero_add, add_zero, map_zero, mul_zero, hinv]
  have hc : conj u.val⁻¹ ≠ 0 :=
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (inv_ne_zero hu)
  field_simp [hc, hu]

private theorem image_dilMat_snd (u : ℂˣ) (x : UpperHalfSpace3) :
    (upperHalfSpaceImage (dilMat u) x).2.val = Complex.normSq u.val * x.2.val := by
  have hd : denom (dilMat u) x = (Complex.normSq u.val)⁻¹ := by
    simp [denom, dilMat, Complex.normSq_zero]
  have hns : Complex.normSq u.val ≠ 0 := (Complex.normSq_pos.mpr u.ne_zero).ne'
  rw [image_snd, hd]
  field_simp [hns]

private theorem image_invMat_denom (x : UpperHalfSpace3) :
    denom invMat x = Complex.normSq x.1 + x.2.val ^ 2 := by
  simp [denom, invMat, Complex.normSq_one]

private theorem image_invMat_fst (x : UpperHalfSpace3) :
    (upperHalfSpaceImage invMat x).1 =
      -conj x.1 / ((Complex.normSq x.1 + x.2.val ^ 2 : ℝ) : ℂ) := by
  rw [image_fst, image_invMat_denom]
  simp [invMat]

private theorem image_invMat_snd (x : UpperHalfSpace3) :
    (upperHalfSpaceImage invMat x).2.val = x.2.val / (Complex.normSq x.1 + x.2.val ^ 2) := by
  rw [image_snd, image_invMat_denom]

private theorem sl_mul_apply (A B : SL(2, ℂ)) (i j : Fin 2) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  change (A.val * B.val) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem image_transMat_mul (u : ℂ) (A : SL(2, ℂ)) (x : UpperHalfSpace3) :
    upperHalfSpaceImage (transMat u * A) x =
      upperHalfSpaceImage (transMat u) (upperHalfSpaceImage A x) := by
  have h10 : (transMat u * A) 1 0 = A 1 0 := by
    rw [sl_mul_apply]; simp [transMat]
  have h11 : (transMat u * A) 1 1 = A 1 1 := by
    rw [sl_mul_apply]; simp [transMat]
  have h00 : (transMat u * A) 0 0 = A 0 0 + u * A 1 0 := by
    rw [sl_mul_apply]; simp [transMat]
  have h01 : (transMat u * A) 0 1 = A 0 1 + u * A 1 1 := by
    rw [sl_mul_apply]; simp [transMat]
  have hd : denom (transMat u * A) x = denom A x := by
    simp only [denom, h10, h11]
  have hDpos : (denom A x : ℂ) ≠ 0 := by
    exact_mod_cast (denom_pos A x).ne'
  apply upperHalfSpace_ext
  · rw [image_transMat_fst, image_fst, image_fst, hd, h00, h01, h10, h11]
    have hD : (denom A x : ℂ) =
        (A 1 0 * x.1 + A 1 1) * conj (A 1 0 * x.1 + A 1 1) +
          A 1 0 * conj (A 1 0) * (x.2.val : ℂ) ^ 2 := by
      simp only [denom, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.normSq_eq_conj_mul_self]
      ring
    field_simp [hDpos]
    rw [hD]
    ring
  · rw [image_transMat_snd, image_snd, image_snd, hd]

private theorem image_dilMat_mul (u : ℂˣ) (A : SL(2, ℂ)) (x : UpperHalfSpace3) :
    upperHalfSpaceImage (dilMat u * A) x =
      upperHalfSpaceImage (dilMat u) (upperHalfSpaceImage A x) := by
  have h00 : (dilMat u * A) 0 0 = u.val * A 0 0 := by
    rw [sl_mul_apply]; simp [dilMat]
  have h01 : (dilMat u * A) 0 1 = u.val * A 0 1 := by
    rw [sl_mul_apply]; simp [dilMat]
  have h10 : (dilMat u * A) 1 0 = u.val⁻¹ * A 1 0 := by
    rw [sl_mul_apply]; simp [dilMat]
  have h11 : (dilMat u * A) 1 1 = u.val⁻¹ * A 1 1 := by
    rw [sl_mul_apply]; simp [dilMat]
  have hd : denom (dilMat u * A) x = (Complex.normSq u.val)⁻¹ * denom A x := by
    simp only [denom, h10, h11]
    have hlin :
        u.val⁻¹ * A 1 0 * x.1 + u.val⁻¹ * A 1 1 = u.val⁻¹ * (A 1 0 * x.1 + A 1 1) := by
      ring
    rw [hlin, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_inv]
    ring
  have hns : Complex.normSq u.val ≠ 0 := (Complex.normSq_pos.mpr u.ne_zero).ne'
  have hD : denom A x ≠ 0 := (denom_pos A x).ne'
  apply upperHalfSpace_ext
  · rw [image_dilMat_fst, image_fst, image_fst, hd, h00, h01, h10, h11]
    have hnum : (u.val * A 0 0 * x.1 + u.val * A 0 1) *
          conj (u.val⁻¹ * A 1 0 * x.1 + u.val⁻¹ * A 1 1) +
        u.val * A 0 0 * conj (u.val⁻¹ * A 1 0) * (x.2.val : ℂ) ^ 2 =
        u.val * conj u.val⁻¹ *
          ((A 0 0 * x.1 + A 0 1) * conj (A 1 0 * x.1 + A 1 1) +
            A 0 0 * conj (A 1 0) * (x.2.val : ℂ) ^ 2) := by
      have hlin1 : u.val * A 0 0 * x.1 + u.val * A 0 1 = u.val * (A 0 0 * x.1 + A 0 1) := by ring
      have hlin2 : u.val⁻¹ * A 1 0 * x.1 + u.val⁻¹ * A 1 1 =
          u.val⁻¹ * (A 1 0 * x.1 + A 1 1) := by ring
      rw [hlin1, hlin2, map_mul, map_mul]
      ring
    rw [hnum]
    have hu : u.val ≠ 0 := u.ne_zero
    have hns_c : (Complex.normSq u.val : ℂ) = u.val * conj u.val := by
      rw [Complex.normSq_eq_conj_mul_self]; ring
    have hcu : conj u.val ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hu
    have hDc : (denom A x : ℂ) ≠ 0 := by exact_mod_cast hD
    push_cast
    rw [hns_c, map_inv₀]
    field_simp [hu, hcu, hDc]
  · rw [image_dilMat_snd, image_snd, image_snd, hd]
    field_simp [hns, hD]

private theorem normSq_sub_eq (u v : ℂ) :
    Complex.normSq (u - v) =
      Complex.normSq u + Complex.normSq v - 2 * (u * conj v).re := by
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re]
  ring

private theorem normSq_add_eq (u v : ℂ) :
    Complex.normSq (u + v) =
      Complex.normSq u + Complex.normSq v + 2 * (u * conj v).re := by
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re]
  ring

private theorem normSq_num_add_sq (A : SL(2, ℂ)) (x : UpperHalfSpace3) :
    Complex.normSq
      ((A 0 0 * x.1 + A 0 1) * conj (A 1 0 * x.1 + A 1 1) +
        A 0 0 * conj (A 1 0) * (x.2.val : ℂ) ^ 2) + x.2.val ^ 2 =
      (Complex.normSq (A 0 0 * x.1 + A 0 1) + Complex.normSq (A 0 0) * x.2.val ^ 2) *
        denom A x := by
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  set z := x.1
  set t := x.2.val
  set p := a * z + b
  set q := c * z + d
  have hdet : a * d - b * c = 1 := by
    simpa only [Matrix.det_fin_two, a, b, c, d] using A.det_coe
  have hcross : p * c - a * q = -1 := by
    calc p * c - a * q = -(a * d - b * c) := by simp only [p, q]; ring
      _ = -1 := by rw [hdet]
  have hnc : Complex.normSq (p * c - a * q) = 1 := by
    rw [hcross, Complex.normSq_neg, Complex.normSq_one]
  have hrel : Complex.normSq p * Complex.normSq c + Complex.normSq a * Complex.normSq q =
      2 * (p * conj q * (conj a * c)).re + 1 := by
    have h1 := normSq_sub_eq (p * c) (a * q)
    rw [hnc, Complex.normSq_mul, Complex.normSq_mul, map_mul] at h1
    have h2 : p * c * (conj a * conj q) = p * conj q * (conj a * c) := by ring
    rw [h2] at h1
    linarith
  have hre : (p * conj q * conj (a * conj c * (t : ℂ) ^ 2)).re =
      (p * conj q * (conj a * c)).re * t ^ 2 := by
    have hconj : conj (a * conj c * (t : ℂ) ^ 2) = (conj a * c) * ((t ^ 2 : ℝ) : ℂ) := by
      simp [map_mul, map_pow]
    rw [hconj, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [normSq_add_eq, hre, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_conj, Complex.normSq_conj]
  have ht2 : Complex.normSq ((t : ℂ) ^ 2) = t ^ 4 := by
    rw [map_pow, Complex.normSq_ofReal]
    ring
  rw [ht2]
  simp only [denom]
  have hassoc :
      (p * conj q * (conj a * c)).re = (p * conj q * conj a * c).re := by
    congr 1; ring
  rw [hassoc] at hrel ⊢
  have hgoal := congrArg (fun r ↦ r * t ^ 2) hrel
  change Complex.normSq p * Complex.normSq q + Complex.normSq a * Complex.normSq c * t ^ 4 +
      2 * ((p * conj q * conj a * c).re * t ^ 2) + t ^ 2 =
    (Complex.normSq p + Complex.normSq a * t ^ 2) *
      (Complex.normSq q + Complex.normSq c * t ^ 2)
  linarith [hgoal]

private theorem image_invMat_mul (A : SL(2, ℂ)) (x : UpperHalfSpace3) :
    upperHalfSpaceImage (invMat * A) x =
      upperHalfSpaceImage invMat (upperHalfSpaceImage A x) := by
  have h00 : (invMat * A) 0 0 = -A 1 0 := by
    rw [sl_mul_apply]; simp [invMat]
  have h01 : (invMat * A) 0 1 = -A 1 1 := by
    rw [sl_mul_apply]; simp [invMat]
  have h10 : (invMat * A) 1 0 = A 0 0 := by
    rw [sl_mul_apply]; simp [invMat]
  have h11 : (invMat * A) 1 1 = A 0 1 := by
    rw [sl_mul_apply]; simp [invMat]
  set E := denom (invMat * A) x
  set D := denom A x
  have hE_eq : E = Complex.normSq (A 0 0 * x.1 + A 0 1) + Complex.normSq (A 0 0) * x.2.val ^ 2 := by
    simp only [E, denom, h10, h11]
  have hEpos : 0 < E := denom_pos (invMat * A) x
  have hDpos : 0 < D := denom_pos A x
  have hN : Complex.normSq (upperHalfSpaceImage A x).1 + (upperHalfSpaceImage A x).2.val ^ 2 =
      E / D := by
    rw [image_fst, image_snd, Complex.normSq_div, Complex.normSq_ofReal]
    have hDne : D ≠ 0 := hDpos.ne'
    have hid := normSq_num_add_sq A x
    rw [← hE_eq] at hid
    calc (Complex.normSq
            ((A 0 0 * x.1 + A 0 1) * conj (A 1 0 * x.1 + A 1 1) +
              A 0 0 * conj (A 1 0) * (x.2.val : ℂ) ^ 2)) / (D * D) +
          (x.2.val / D) ^ 2
        = (Complex.normSq
            ((A 0 0 * x.1 + A 0 1) * conj (A 1 0 * x.1 + A 1 1) +
              A 0 0 * conj (A 1 0) * (x.2.val : ℂ) ^ 2) + x.2.val ^ 2) / (D * D) := by
          field_simp [hDne]
      _ = (E * D) / (D * D) := by rw [hid]
      _ = E / D := by field_simp [hDne]
  apply upperHalfSpace_ext
  · rw [image_invMat_fst, hN, image_fst, image_fst, h00, h01, h10, h11]
    have hnum : (-A 1 0 * x.1 + -A 1 1) * conj (A 0 0 * x.1 + A 0 1) +
        -A 1 0 * conj (A 0 0) * (x.2.val : ℂ) ^ 2 =
        -conj ((A 0 0 * x.1 + A 0 1) * conj (A 1 0 * x.1 + A 1 1) +
          A 0 0 * conj (A 1 0) * (x.2.val : ℂ) ^ 2) := by
      simp only [map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
      ring
    rw [hnum, map_div₀, Complex.conj_ofReal]
    have hEc : (E : ℂ) ≠ 0 := by exact_mod_cast hEpos.ne'
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    push_cast
    change _ / (E : ℂ) = -(conj _ / (D : ℂ)) / ((E : ℂ) / (D : ℂ))
    field_simp [hEc, hDc]
  · rw [image_invMat_snd, hN, image_snd, image_snd]
    have hEne : E ≠ 0 := hEpos.ne'
    have hDne : D ≠ 0 := hDpos.ne'
    change x.2.val / E = x.2.val / D / (E / D)
    field_simp [hEne, hDne]

private theorem decompose_sl2 (A : SL(2, ℂ)) :
    (∃ (u : ℂ) (v : ℂˣ), A = transMat u * dilMat v) ∨
    (∃ (u w : ℂ) (v : ℂˣ), A = transMat u * invMat * dilMat v * transMat w) := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  by_cases hc : A 1 0 = 0
  · left
    have had : A 0 0 * A 1 1 = 1 := by simpa [hc] using hdet
    have ha : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
    refine ⟨A 0 1 * A 0 0, Units.mk0 (A 0 0) ha, ?_⟩
    apply Subtype.ext
    ext i j
    change A i j = ((transMat (A 0 1 * A 0 0)).val * (dilMat (Units.mk0 (A 0 0) ha)).val) i j
    have h01 : A 0 1 * A 0 0 * A 1 1 = A 0 1 := by rw [mul_assoc, had, mul_one]
    have h11 : (A 0 0)⁻¹ = A 1 1 := (eq_inv_of_mul_eq_one_right had).symm
    fin_cases i <;> fin_cases j <;>
      simp [transMat, dilMat, Matrix.mul_apply, Fin.sum_univ_two, hc, h11, h01]
  · right
    refine ⟨A 0 0 / A 1 0, A 1 1 / A 1 0, Units.mk0 (A 1 0) hc, ?_⟩
    apply Subtype.ext
    ext i j
    change A i j =
      ((transMat (A 0 0 / A 1 0)).val * invMat.val *
        (dilMat (Units.mk0 (A 1 0) hc)).val * (transMat (A 1 1 / A 1 0)).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [transMat, dilMat, invMat, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hc]
    · field_simp [hc]
      linear_combination -hdet
    · field_simp [hc]

private def LeftCompat (A : SL(2, ℂ)) : Prop :=
  ∀ (B : SL(2, ℂ)) (x : UpperHalfSpace3),
    upperHalfSpaceImage (A * B) x = upperHalfSpaceImage A (upperHalfSpaceImage B x)

private theorem leftCompat_mul {A B : SL(2, ℂ)} (hA : LeftCompat A) (hB : LeftCompat B) :
    LeftCompat (A * B) := by
  intro C x
  rw [mul_assoc, hA (B * C) x, hB C x, hA B (upperHalfSpaceImage C x)]

private theorem image_mul (A B : SL(2, ℂ)) (x : UpperHalfSpace3) :
    upperHalfSpaceImage (A * B) x = upperHalfSpaceImage A (upperHalfSpaceImage B x) := by
  rcases decompose_sl2 A with ⟨u, v, rfl⟩ | ⟨u, w, v, rfl⟩
  · exact leftCompat_mul (image_transMat_mul u) (image_dilMat_mul v) B x
  · exact leftCompat_mul
      (leftCompat_mul
        (leftCompat_mul (image_transMat_mul u) image_invMat_mul)
        (image_dilMat_mul v))
      (image_transMat_mul w) B x

private def slPermHom : SL(2, ℂ) →* Equiv.Perm UpperHalfSpace3 where
  toFun A :=
    { toFun := upperHalfSpaceImage A
      invFun := upperHalfSpaceImage A⁻¹
      left_inv := fun x ↦ by rw [← image_mul, inv_mul_cancel, image_one]
      right_inv := fun x ↦ by rw [← image_mul, mul_inv_cancel, image_one] }
  map_one' := Equiv.ext image_one
  map_mul' A B := Equiv.ext (image_mul A B)

private def pslPermHom : PSL(2, ℂ) →* Equiv.Perm UpperHalfSpace3 :=
  QuotientGroup.lift (Subgroup.center SL(2, ℂ)) slPermHom fun A hA ↦
    Equiv.ext (image_center A hA)

/-- **Möbius action on upper half-space.** The action of $\mathrm{PSL}_2(\mathbb C)$ on
hyperbolic three-space sends each point to its image under the Poincaré extension formula for
any determinant-one representative.

Source: [M. Kapovich, *Kleinian Groups in Higher Dimensions*
(§2, p. 487)][kapovich2007kleinian]. -/
public def upperHalfSpaceMobiusAction :
    {act : MulAction PSL(2, ℂ) UpperHalfSpace3 //
      ∀ (A : SL(2, ℂ)) (x : UpperHalfSpace3),
        @SMul.smul _ _ act.toSMul (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) A) x =
          upperHalfSpaceImage A x} :=
  ⟨MulAction.compHom UpperHalfSpace3 pslPermHom, fun _ _ ↦ rfl⟩

private def hyperbolicChord (x y : UpperHalfSpace3) : ℝ :=
  (Complex.normSq (x.1 - y.1) + (x.2.val - y.2.val) ^ 2) / (x.2.val * y.2.val)

private theorem hyperbolicChord_comm (x y : UpperHalfSpace3) :
    hyperbolicChord x y = hyperbolicChord y x := by
  simp only [hyperbolicChord]
  have h1 : Complex.normSq (x.1 - y.1) = Complex.normSq (y.1 - x.1) := by
    rw [← Complex.normSq_neg, neg_sub]
  rw [h1]
  ring

private theorem hyperbolicChord_nonneg (x y : UpperHalfSpace3) : 0 ≤ hyperbolicChord x y :=
  div_nonneg (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))
    (mul_pos x.2.prop y.2.prop).le

private theorem hyperbolicChord_transMat (u : ℂ) (x y : UpperHalfSpace3) :
    hyperbolicChord (upperHalfSpaceImage (transMat u) x) (upperHalfSpaceImage (transMat u) y) =
      hyperbolicChord x y := by
  simp [hyperbolicChord, image_transMat_fst, image_transMat_snd]

private theorem hyperbolicChord_dilMat (u : ℂˣ) (x y : UpperHalfSpace3) :
    hyperbolicChord (upperHalfSpaceImage (dilMat u) x) (upperHalfSpaceImage (dilMat u) y) =
      hyperbolicChord x y := by
  have hns : Complex.normSq u.val ≠ 0 := (Complex.normSq_pos.mpr u.ne_zero).ne'
  simp only [hyperbolicChord, image_dilMat_fst, image_dilMat_snd]
  have h1 : u.val ^ 2 * x.1 - u.val ^ 2 * y.1 = u.val ^ 2 * (x.1 - y.1) := by ring
  rw [h1, Complex.normSq_mul, map_pow]
  field_simp [hns, x.2.prop.ne', y.2.prop.ne']

private theorem hyperbolicChord_invMat (x y : UpperHalfSpace3) :
    hyperbolicChord (upperHalfSpaceImage invMat x) (upperHalfSpaceImage invMat y) =
      hyperbolicChord x y := by
  set Nx := Complex.normSq x.1 + x.2.val ^ 2
  set Ny := Complex.normSq y.1 + y.2.val ^ 2
  have hNx : 0 < Nx := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_pos x.2.prop)
  have hNy : 0 < Ny := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_pos y.2.prop)
  have hnum : Complex.normSq ((Ny : ℂ) * conj x.1 - (Nx : ℂ) * conj y.1) +
        (Ny * x.2.val - Nx * y.2.val) ^ 2 =
      Nx * Ny * (Complex.normSq (x.1 - y.1) + (x.2.val - y.2.val) ^ 2) := by
    rw [normSq_sub_eq, normSq_sub_eq, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_ofReal,
      Complex.normSq_conj, Complex.normSq_conj]
    have hre1 : ((Ny : ℂ) * conj x.1 * conj ((Nx : ℂ) * conj y.1)).re =
        Nx * Ny * (x.1 * conj y.1).re := by
      have hprod : (Ny : ℂ) * conj x.1 * conj ((Nx : ℂ) * conj y.1) =
          ((Nx * Ny : ℝ) : ℂ) * conj (x.1 * conj y.1) := by
        simp [map_mul, Complex.conj_ofReal]
        ring
      rw [hprod, Complex.mul_re]
      simp [Complex.conj_re]
    rw [hre1]
    simp only [Nx, Ny]
    ring
  simp only [hyperbolicChord, image_invMat_fst, image_invMat_snd]
  have hdiff : -conj x.1 / (Nx : ℂ) - -conj y.1 / (Ny : ℂ) =
      -((Ny : ℂ) * conj x.1 - (Nx : ℂ) * conj y.1) / ((Nx * Ny : ℝ) : ℂ) := by
    have hNxc : (Nx : ℂ) ≠ 0 := by exact_mod_cast hNx.ne'
    have hNyc : (Ny : ℂ) ≠ 0 := by exact_mod_cast hNy.ne'
    push_cast
    field_simp [hNxc, hNyc]
    ring
  have htdiff : x.2.val / Nx - y.2.val / Ny = (Ny * x.2.val - Nx * y.2.val) / (Nx * Ny) := by
    field_simp [hNx.ne', hNy.ne']
  rw [hdiff, htdiff, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_ofReal]
  have hmul : Complex.normSq ((Ny : ℂ) * conj x.1 - (Nx : ℂ) * conj y.1) /
          ((Nx * Ny) * (Nx * Ny)) +
        ((Ny * x.2.val - Nx * y.2.val) / (Nx * Ny)) ^ 2 =
      (Complex.normSq ((Ny : ℂ) * conj x.1 - (Nx : ℂ) * conj y.1) +
        (Ny * x.2.val - Nx * y.2.val) ^ 2) / ((Nx * Ny) * (Nx * Ny)) := by
    field_simp [hNx.ne', hNy.ne']
  rw [hmul, hnum]
  field_simp [hNx.ne', hNy.ne', x.2.prop.ne', y.2.prop.ne']
  simp only [Nx, Ny]
  ring

private theorem hyperbolicChord_image (A : SL(2, ℂ)) (x y : UpperHalfSpace3) :
    hyperbolicChord (upperHalfSpaceImage A x) (upperHalfSpaceImage A y) =
      hyperbolicChord x y := by
  have hmul : ∀ {B C : SL(2, ℂ)},
      (∀ p q, hyperbolicChord (upperHalfSpaceImage B p) (upperHalfSpaceImage B q) =
        hyperbolicChord p q) →
      (∀ p q, hyperbolicChord (upperHalfSpaceImage C p) (upperHalfSpaceImage C q) =
        hyperbolicChord p q) →
      ∀ p q, hyperbolicChord (upperHalfSpaceImage (B * C) p) (upperHalfSpaceImage (B * C) q) =
        hyperbolicChord p q := by
    intro B C hB hC p q
    rw [image_mul, image_mul, hB, hC]
  rcases decompose_sl2 A with ⟨u, v, rfl⟩ | ⟨u, w, v, rfl⟩
  · exact hmul (hyperbolicChord_transMat u) (hyperbolicChord_dilMat v) x y
  · exact hmul (hmul (hmul (hyperbolicChord_transMat u) hyperbolicChord_invMat)
      (hyperbolicChord_dilMat v)) (hyperbolicChord_transMat w) x y

private theorem height_le_of_chord {p q : UpperHalfSpace3} {C : ℝ}
    (h : hyperbolicChord p q = C) : q.2.val ≤ (C + 2) * p.2.val := by
  have hp : 0 < p.2.val := p.2.prop
  have hq : 0 < q.2.val := q.2.prop
  have heq : Complex.normSq (p.1 - q.1) + (p.2.val - q.2.val) ^ 2 = C * (p.2.val * q.2.val) := by
    have := congrArg (· * (p.2.val * q.2.val)) h
    simpa [hyperbolicChord, div_mul_cancel₀ _ (mul_pos hp hq).ne'] using this
  have hns : 0 ≤ Complex.normSq (p.1 - q.1) := Complex.normSq_nonneg _
  nlinarith [sq_nonneg p.2.val]

private theorem norm_sub_le_of_chord {p q : UpperHalfSpace3} {C : ℝ}
    (hC : 0 ≤ C) (h : hyperbolicChord p q = C) : ‖q.1 - p.1‖ ≤ (C + 2) * p.2.val := by
  have hp : 0 < p.2.val := p.2.prop
  have hq : 0 < q.2.val := q.2.prop
  have hqle : q.2.val ≤ (C + 2) * p.2.val := height_le_of_chord h
  have heq : Complex.normSq (p.1 - q.1) + (p.2.val - q.2.val) ^ 2 = C * (p.2.val * q.2.val) := by
    have := congrArg (· * (p.2.val * q.2.val)) h
    simpa [hyperbolicChord, div_mul_cancel₀ _ (mul_pos hp hq).ne'] using this
  have hsq : ‖q.1 - p.1‖ ^ 2 ≤ ((C + 2) * p.2.val) ^ 2 := by
    rw [norm_sub_rev, ← Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (p.2.val - q.2.val), mul_le_mul_of_nonneg_left hqle (mul_nonneg hC hp.le)]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem mem_ball_nnreal {z₀ w : ℂ} {s : ℝ≥0} {ε : ℝ} :
    (w, s) ∈ Metric.ball (z₀, (0 : ℝ≥0)) ε ↔ ‖w - z₀‖ < ε ∧ (s : ℝ) < ε := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, NNReal.dist_eq,
    NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]

private theorem mem_closedBall_nnreal {w : ℂ} {s : ℝ≥0} {R : ℝ} :
    (w, s) ∈ Metric.closedBall (0 : ℂ × ℝ≥0) R ↔ ‖w‖ ≤ R ∧ (s : ℝ) ≤ R := by
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  change dist w (0 : ℂ) ≤ R ∧ dist s (0 : ℝ≥0) ≤ R ↔ _
  rw [dist_eq_norm, sub_zero, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
    abs_of_nonneg s.coe_nonneg]

private theorem limitSetAt_subset (Γ : KleinianGroup) (x y : UpperHalfSpace3) :
    Γ.limitSetAt x ⊆ Γ.limitSetAt y := by
  set C := hyperbolicChord x y
  have hC : 0 ≤ C := hyperbolicChord_nonneg x y
  intro z hz
  simp only [limitSetAt, Set.mem_preimage] at hz ⊢
  rw [mem_closure_iff] at hz ⊢
  intro U hU hzU
  cases z using OnePoint.rec with
  | coe z₀ =>
    have hmem : (z₀, (0 : ℝ≥0)) ∈ OnePoint.some ⁻¹' U := by
      simpa [idealBoundary, OnePoint.map_some] using hzU
    have hopen : IsOpen (OnePoint.some ⁻¹' U) := hU.preimage OnePoint.continuous_coe
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen _ hmem
    set δ := ε / (2 * (C + 2))
    have hC2 : 0 < C + 2 := by linarith
    have hδ : 0 < δ := div_pos hε (by linarith)
    set W : Set (ℂ × ℝ≥0) := {r | ‖r.1 - z₀‖ < δ ∧ (r.2 : ℝ) < δ}
    have hWopen : IsOpen W :=
      (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
        (isOpen_lt (NNReal.continuous_coe.comp continuous_snd) continuous_const)
    set V : Set CompactifiedHalfSpace3 := OnePoint.some '' W
    have hVopen : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap W hWopen
    have hzV : idealBoundary (OnePoint.some z₀) ∈ V := by
      refine ⟨(z₀, 0), ?_, rfl⟩
      simp [W, hδ]
    obtain ⟨_, ⟨hVmem, ⟨A, rfl⟩⟩⟩ := hz V hVopen hzV
    obtain ⟨r, hrW, hrEq⟩ := hVmem
    have hr' : r = ((upperHalfSpaceImage A.val x).1,
        ⟨(upperHalfSpaceImage A.val x).2.val, (upperHalfSpaceImage A.val x).2.prop.le⟩) :=
      OnePoint.coe_eq_coe.mp hrEq
    rw [hr'] at hrW
    set p := upperHalfSpaceImage A.val x
    set q := upperHalfSpaceImage A.val y
    have hchord : hyperbolicChord p q = C := hyperbolicChord_image A.val x y
    have hq_ht : q.2.val < ε := by
      calc q.2.val ≤ (C + 2) * p.2.val := height_le_of_chord hchord
        _ < (C + 2) * δ := mul_lt_mul_of_pos_left hrW.2 hC2
        _ = ε / 2 := by simp only [δ]; field_simp [hC2.ne']
        _ < ε := half_lt_self hε
    have hq_z : ‖q.1 - z₀‖ < ε := by
      have h1 : ‖q.1 - p.1‖ < ε / 2 := by
        calc ‖q.1 - p.1‖ ≤ (C + 2) * p.2.val := norm_sub_le_of_chord hC hchord
          _ < (C + 2) * δ := mul_lt_mul_of_pos_left hrW.2 hC2
          _ = ε / 2 := by simp only [δ]; field_simp [hC2.ne']
      have h2 : δ ≤ ε / 2 := by
        simp only [δ]
        have : 2 ≤ 2 * (C + 2) := by linarith
        exact div_le_div_of_nonneg_left hε.le (by positivity) this
      calc ‖q.1 - z₀‖ = ‖(q.1 - p.1) + (p.1 - z₀)‖ := by ring_nf
        _ ≤ ‖q.1 - p.1‖ + ‖p.1 - z₀‖ := norm_add_le _ _
        _ < ε / 2 + δ := add_lt_add h1 hrW.1
        _ ≤ ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    refine ⟨interiorPoint q, ?_, ⟨A, rfl⟩⟩
    apply hball
    exact (mem_ball_nnreal (s := ⟨q.2.val, q.2.prop.le⟩)).mpr ⟨hq_z, hq_ht⟩
  | infty =>
    have hinfU : (OnePoint.infty : CompactifiedHalfSpace3) ∈ U := by
      simpa [idealBoundary, OnePoint.map_infty] using hzU
    have hKcomp : IsCompact (OnePoint.some ⁻¹' Uᶜ) :=
      (OnePoint.isOpen_iff_of_mem hinfU).mp hU |>.2
    have hKbdd : Bornology.IsBounded (OnePoint.some ⁻¹' Uᶜ) := hKcomp.isBounded
    obtain ⟨R, hR⟩ := hKbdd.subset_closedBall (0 : ℂ × ℝ≥0)
    set R' := max R 0
    have hR' : 0 ≤ R' := le_max_right R 0
    set K' : Set (ℂ × ℝ≥0) :=
      Metric.closedBall (0 : ℂ) ((C + 3) * R') ×ˢ
        Set.Icc (0 : ℝ≥0) ⟨(C + 2) * R', by positivity⟩
    have hK'comp : IsCompact K' :=
      (isCompact_closedBall (0 : ℂ) ((C + 3) * R')).prod isCompact_Icc
    set V : Set CompactifiedHalfSpace3 := (OnePoint.some '' K')ᶜ
    have hVopen : IsOpen V := by
      refine (OnePoint.isOpen_iff_of_mem (by simp [V])).mpr ⟨?_, ?_⟩
      · simpa [V, Set.preimage_compl, Set.preimage_image_eq _ OnePoint.coe_injective]
          using hK'comp.isClosed.isOpen_compl
      · simpa [V, Set.preimage_compl, Set.preimage_image_eq _ OnePoint.coe_injective]
          using hK'comp
    have hinfV : idealBoundary (OnePoint.infty : OnePoint ℂ) ∈ V := by
      simp [V, idealBoundary, OnePoint.map_infty]
    obtain ⟨_, ⟨hVmem, ⟨A, rfl⟩⟩⟩ := hz V hVopen hinfV
    refine ⟨interiorPoint (upperHalfSpaceImage A.val y), ?_, ⟨A, rfl⟩⟩
    by_contra hnotU
    set p := upperHalfSpaceImage A.val x
    set q := upperHalfSpaceImage A.val y
    have hqK : (q.1, (⟨q.2.val, q.2.prop.le⟩ : ℝ≥0)) ∈ OnePoint.some ⁻¹' Uᶜ := hnotU
    obtain ⟨hq_norm0, hq_ht0⟩ :=
      (mem_closedBall_nnreal (s := ⟨q.2.val, q.2.prop.le⟩)).mp (hR hqK)
    have hq_norm : ‖q.1‖ ≤ R' := hq_norm0.trans (le_max_left R 0)
    have hq_ht : q.2.val ≤ R' := hq_ht0.trans (le_max_left R 0)
    have hchord : hyperbolicChord q p = C := by
      rw [hyperbolicChord_comm, hyperbolicChord_image]
    have hp_ht : p.2.val ≤ (C + 2) * R' :=
      (height_le_of_chord hchord).trans (mul_le_mul_of_nonneg_left hq_ht (by linarith))
    have hp_norm : ‖p.1‖ ≤ (C + 3) * R' := by
      have h1 : ‖p.1 - q.1‖ ≤ (C + 2) * R' :=
        (norm_sub_le_of_chord hC hchord).trans (mul_le_mul_of_nonneg_left hq_ht (by linarith))
      calc ‖p.1‖ = ‖(p.1 - q.1) + q.1‖ := by ring_nf
        _ ≤ ‖p.1 - q.1‖ + ‖q.1‖ := norm_add_le _ _
        _ ≤ (C + 2) * R' + R' := add_le_add h1 hq_norm
        _ = (C + 3) * R' := by ring
    apply hVmem
    refine ⟨(p.1, ⟨p.2.val, p.2.prop.le⟩), ⟨?_, ?_⟩, rfl⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hp_norm
    · exact ⟨NNReal.zero_le_coe, by exact_mod_cast hp_ht⟩

/-- **Basepoint independence of the limit set.** For a Kleinian group, the set of ideal
boundary points in the orbit closure is the same for every point of hyperbolic three-space.

Source: [M. Kapovich, *Kleinian Groups in Higher Dimensions*
(§2, p. 488)][kapovich2007kleinian]. -/
public theorem limitSetAt_eq_limitSet (Γ : KleinianGroup) (x : UpperHalfSpace3) :
    Γ.limitSetAt x = Γ.limitSet :=
  Set.Subset.antisymm (limitSetAt_subset Γ x _) (limitSetAt_subset Γ _ x)

end MathlibExt.Hyperbolic.KleinianGroup
