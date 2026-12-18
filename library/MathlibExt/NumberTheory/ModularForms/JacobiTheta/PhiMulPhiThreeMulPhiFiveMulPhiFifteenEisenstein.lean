/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.NormTrace
import MathlibExt.NumberTheory.ModularForms.Gamma0Index
import MathlibExt.NumberTheory.ModularForms.EisensteinTwoGamma0
import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The theta product of levels 1, 3, 5 and 15

Write `A = η(z)η(3z)η(5z)η(15z)` and use subscripts for dilations. The theta
product is `A₂⁵ / (A₁² A₄²)`. To avoid a half-integral weight transformation law,
we identify `360 A U` with a quadratic expression in three weight-two Eisenstein
forms `U, V, W` of level 15. The 24th powers can be compared by Sturm's bound
using the discriminant; the first coefficient fixes the root of unity. Multiplying
the cleared theta identity by `U₁³ U₂⁵ U₄³` now gives a weight-32 relation at level 60.
Both comparisons use the same exact integer check through degree 384.
-/

open scoped MatrixGroups ModularForm Real UpperHalfPlane ArithmeticFunction.sigma
open Complex ModularForm CongruenceSubgroup UpperHalfPlane

namespace MetaMathlibExt
open phi_sq_mul_phi_sq_ten_eisenstein

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))
local notation "𝕢" => Function.Periodic.qParam 1
local notation "PS" => PowerSeries ℂ
local notation "𝐗" => (PowerSeries.X : PS)

namespace ThetaLevelSixty

section
variable {R : Type*} [CommRing R]

private def A (x : R) (f : ℕ → R) (d : ℕ) : R :=
  x ^ d * f d * f (3 * d) * f (5 * d) * f (15 * d)

private def U (e : ℕ → R) (d : ℕ) : R :=
  e d + 3 * e (3 * d) - 5 * e (5 * d) - 15 * e (15 * d)

private def V (e : ℕ → R) (d : ℕ) : R :=
  e d - 3 * e (3 * d) + 5 * e (5 * d) - 15 * e (15 * d)

private def W (e : ℕ → R) (d : ℕ) : R :=
  e d - 3 * e (3 * d) - 5 * e (5 * d) + 15 * e (15 * d)

private def quad (e : ℕ → R) (d : ℕ) : R :=
  28 * V e d ^ 2 + 17 * W e d ^ 2 - 20 * U e d ^ 2

private def auxDiff (a e : ℕ → R) : R := quad e 1 - 360 * (a 1 * U e 1)

private def mainDiff (a e : ℕ → R) : R :=
  48 * a 2 ^ 5 + a 1 ^ 2 * a 4 ^ 2 *
    (U e 1 - 2 * U e 2 + 4 * U e 4 - 72 * a 1 - 48 * a 2 - 288 * a 4)

end

noncomputable section

private def dil (d : ℕ) (P : PS) : PS :=
  if hd : d ≠ 0 then P.expand d hd else 0

private def E (d : ℕ) : PS := dil d (PowerSeries.mk fun n => (eisensteinCoefficient n : ℂ))
private def F (d : ℕ) : PS := dil d (PowerSeries.pentagonalSeries ℂ)
private def etaFour := A 𝐗 F

private lemma nome_dilate {d : ℕ} (hd : d ≠ 0) (z : ℍ) :
    𝕢 ((heckeDiagMatrix d • z : ℍ) : ℂ) = 𝕢 (z : ℂ) ^ d := by
  rw [coe_heckeDiagMatrix_smul hd]
  simp only [Function.Periodic.qParam, ofReal_one, div_one, ← exp_nat_mul]
  congr 1
  ring

private lemma dil_spec {d : ℕ} (hd : d ≠ 0) {P : PS} {f : ℍ → ℂ} (h : HasQSeries P f) :
    HasQSeries (dil d P) (fun z => f (heckeDiagMatrix d • z)) := by
  rw [dil, dite_eq_left hd]
  intro z
  have hi : Function.Injective (fun n : ℕ => d * n) :=
    fun _ _ hh => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) hh
  refine (hi.hasSum_iff fun n hn => ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩), zero_mul]
  · simpa only [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul, nome_dilate hd]
      using h (heckeDiagMatrix d • z)

private lemma E_spec {d : ℕ} (hd : d ≠ 0) :
    HasQSeries (E d) (fun z => EisensteinSeries.E2 (heckeDiagMatrix d • z)) := by
  apply dil_spec hd
  intro z
  simpa [eisensteinCoefficient_eq, smul_eq_mul, Function.Periodic.qParam, apply_ite] using
    EisensteinSeries.hasSum_qExpansion_E2 z

private lemma F_spec {d : ℕ} (hd : d ≠ 0) :
    HasQSeries (F d) (fun z => 𝔣 (𝕢 (z : ℂ) ^ d)) := by
  have he : HasQSeries (PowerSeries.pentagonalSeries ℂ) (fun z => 𝔣 (𝕢 (z : ℂ))) := by
    intro z
    have hq := Function.Periodic.norm_qParam_lt_one one_pos z.2
    change HasSum _ (𝔣 (𝕢 (z : ℂ)))
    rw [← euler_eq_raw _ hq]
    exact hasSum_eulerFunction_pentagonalSeries hq
  simpa only [F, nome_dilate hd] using dil_spec hd he

private lemma X_spec (d : ℕ) : HasQSeries (𝐗 ^ d) (fun z => 𝕢 (z : ℂ) ^ d) := by
  simpa only [map_one, one_mul] using HasQSeries.monomial d 1

private lemma eta_spec {d : ℕ} (hd : d ≠ 0) :
    HasQSeries (etaFour d) (fun z => A (𝕢 (z : ℂ)) (fun n => 𝔣 (𝕢 (z : ℂ) ^ n)) d) :=
  ((((X_spec d).mul (F_spec hd)).mul (F_spec (mul_ne_zero (by decide : 3 ≠ (0 : ℕ)) hd))).mul
    (F_spec (mul_ne_zero (by decide : 5 ≠ (0 : ℕ)) hd))).mul
      (F_spec (mul_ne_zero (by decide : 15 ≠ (0 : ℕ)) hd))

private def IsForm (N : ℕ) (k : ℤ) (P : PS) : Prop :=
  ∃ f : ModularForm (Gamma0 N) k, HasQSeries P f

section
variable {N : ℕ} {k l : ℤ} {P Q : PS}

private lemma IsForm.mul (hp : IsForm N k P) (hq : IsForm N l Q) :
    IsForm N (k + l) (P * Q) := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  exact ⟨f.mul g, hf.mul hg⟩

private lemma IsForm.pow (hp : IsForm N k P) (n : ℕ) : IsForm N (n * k) (P ^ n) := by
  obtain ⟨f, hf⟩ := hp
  exact ⟨f.pow n, by rw [ModularForm.coe_pow]; exact hf.pow n⟩

private lemma IsForm.add (hp : IsForm N k P) (hq : IsForm N k Q) : IsForm N k (P + Q) := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  exact ⟨f + g, hf.add hg⟩

private lemma IsForm.sub (hp : IsForm N k P) (hq : IsForm N k Q) : IsForm N k (P - Q) := by
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  exact ⟨f - g, hf.sub hg⟩

private lemma IsForm.scale (n : ℕ) (hp : IsForm N k P) : IsForm N k (n * P) := by
  obtain ⟨f, hf⟩ := hp
  refine ⟨(n : ℂ) • f, ?_⟩
  simpa only [map_natCast, FunLike.coe_smul] using hf.smul (n : ℂ)

private lemma IsForm.unscale {n : ℕ} (hn : n ≠ 0) (hp : IsForm N k (n * P)) :
    IsForm N k P := by
  obtain ⟨f, hf⟩ := hp
  refine ⟨(n : ℂ)⁻¹ • f, ?_⟩
  have he : PowerSeries.C (n : ℂ)⁻¹ * (n : PS) = 1 := by
    rw [← map_natCast (PowerSeries.C : ℂ →+* PS), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hn),
      map_one]
  simpa only [← mul_assoc, he, one_mul, FunLike.coe_smul] using hf.smul (n : ℂ)⁻¹

private lemma IsForm.zero [NeZero N] (hp : IsForm N k P)
    (hb : (k * ((Gamma0 N).index : ℤ)).toNat / 12 < 385) (hd : 𝐗 ^ 385 ∣ P) : P = 0 := by
  obtain ⟨f, hf⟩ := hp
  have hper : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [CongruenceSubgroup.strictPeriods_Gamma0]
  have he := ModularFormClass.qExpansion_coeff_unique (f := f) (c := fun n => P.coeff n)
    one_pos hper (fun z => by simpa only [smul_eq_mul] using hf z)
  have hz := ModularForm.sturm_bound_Gamma0 N f fun n hn => by
    rw [← he n]
    exact PowerSeries.X_pow_dvd_iff.mp hd n (hn.trans_lt hb)
  apply PowerSeries.ext
  intro n
  rw [he]
  simp [hz, qExpansion_zero]

end

private lemma old_E {d N : ℕ} (hd : d ∣ N) [NeZero N] :
    IsForm N 2 ((d : PS) * E d - E 1) := by
  have h : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne N) hd
  let : NeZero d := ⟨h⟩
  refine ⟨ModularForm.restrict (Subgroup.map_mono (CuspForm.Gamma0_le_Gamma0_of_dvd hd))
    (eisensteinTwoGamma0 d), ?_⟩
  intro z
  change HasSum _ (eisensteinTwoGamma0 d z)
  rw [eisensteinTwoGamma0_apply]
  simpa only [map_natCast, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    heckeDiagMatrix_one, one_smul] using (((E_spec h).smul (d : ℂ)).sub (E_spec one_ne_zero)) z

private lemma old_delta {d : ℕ} (hd : d ∣ 15) : IsForm 15 12 (𝐗 ^ d * F d ^ 24) := by
  have h : d ≠ 0 := ne_zero_of_dvd_ne_zero (by decide : 15 ≠ (0 : ℕ)) hd
  let Δ : CuspForm (Gamma0 1) 12 := CuspForm.discriminant.restrict (Subgroup.map_le_range _ _)
  let g := CuspForm.rescaleLin (show d * 1 ∣ 15 by simpa) 12 Δ
  refine ⟨((d : ℂ) ^ (11 : ℕ))⁻¹ • (g : ModularForm (Gamma0 15) 12), ?_⟩
  intro z
  change HasSum _ (((d : ℂ) ^ 11)⁻¹ * (ModularForm.discriminant ∣[(12 : ℤ)] heckeDiagMatrix d) z)
  rw [slash_heckeDiagMatrix_apply _ h, show (12 : ℤ) - 1 = 11 by decide,
    zpow_ofNat, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast h : (d : ℂ) ≠ 0)),
    one_mul, ModularForm.discriminant_eq_q_prod]
  have he := QPochhammer.hasProd_qPochhammerInf (𝕢 (z : ℂ) ^ d) (𝕢 (z : ℂ) ^ d)
    (by
      rw [← nome_dilate h]
      exact Function.Periodic.norm_qParam_lt_one one_pos (heckeDiagMatrix d • z : ℍ).2)
  have hp : (∏' n, (1 - eta_q n (heckeDiagMatrix d • z : ℍ)) ^ 24) =
      (𝔣 (𝕢 (z : ℂ) ^ d)) ^ 24 := by
    refine HasProd.tprod_eq ((he.pow 24).congr_fun fun n => ?_)
    simp only [eta_q, nome_dilate h, pow_succ' _ n]
  rw [hp, nome_dilate h]
  exact ((X_spec d).mul ((F_spec h).pow 24)) z

private lemma level_forms {N d : ℕ} [NeZero N] (h : 15 * d ∣ N) :
    IsForm N 2 (U E d) ∧ IsForm N 4 (quad E d) := by
  have h₁ := old_E ((dvd_mul_left d 15).trans h)
  have h₃ := old_E ((mul_dvd_mul (by decide : 3 ∣ 15) (dvd_refl d)).trans h)
  have h₅ := old_E ((mul_dvd_mul (by decide : 5 ∣ 15) (dvd_refl d)).trans h)
  have h₁₅ := old_E h
  have hd := ne_zero_of_dvd_ne_zero (NeZero.ne N) ((dvd_mul_left d 15).trans h)
  have hu : IsForm N 2 (U E d) := by
    apply IsForm.unscale hd
    convert ((h₁.add h₃).sub h₅).sub h₁₅ using 1
    unfold U
    push_cast
    ring
  have hv : IsForm N 2 (V E d) := by
    apply IsForm.unscale hd
    convert ((h₁.sub h₃).add h₅).sub h₁₅ using 1
    unfold V
    push_cast
    ring
  have hw : IsForm N 2 (W E d) := by
    apply IsForm.unscale hd
    convert ((h₁.sub h₃).sub h₅).add h₁₅ using 1
    unfold W
    push_cast
    ring
  refine ⟨hu, ?_⟩
  have hh := (((hv.pow 2).scale 28).add ((hw.pow 2).scale 17)).sub ((hu.pow 2).scale 20)
  norm_num [quad] at hh ⊢
  exact hh

private lemma eta_pow : IsForm 15 48 (etaFour 1 ^ 24) := by
  have h := (((old_delta (by decide : 1 ∣ 15)).mul (old_delta (by decide : 3 ∣ 15))).mul
    (old_delta (by decide : 5 ∣ 15))).mul (old_delta (by decide : 15 ∣ 15))
  change IsForm 15 48 _ at h
  convert h using 1
  simp only [etaFour, A, mul_one]
  ring

private lemma constant_E {d : ℕ} (hd : d ≠ 0) : (E d).constantCoeff = 1 := by
  simp [E, dil, hd, PowerSeries.constantCoeff_mk, eisensteinCoefficient_eq]

private lemma constant_U {d : ℕ} (hd : d ≠ 0) : (U E d).constantCoeff = -16 := by
  rw [U, map_sub, map_sub, map_add, map_mul, map_mul, map_mul, constant_E hd,
    constant_E (mul_ne_zero (by decide) hd), constant_E (mul_ne_zero (by decide) hd),
    constant_E (mul_ne_zero (by decide) hd)]
  norm_num [map_ofNat]

private lemma constant_F {d : ℕ} (hd : d ≠ 0) : (F d).constantCoeff = 1 := by
  rw [F, dil, dite_eq_left hd, PowerSeries.constantCoeff_expand,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← show pentagonal 0 = 0 by norm_num [pentagonal_def],
    PowerSeries.coeff_pentagonalSeries_pentagonal]
  simp

private lemma index_fifteen : (Gamma0 15).index = 24 := by
  rw [ModularCurve.Gamma0_index, show 15 = 3 * 5 by decide,
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide),
    ArithmeticFunction.dedekindPsi_prime (by decide),
    ArithmeticFunction.dedekindPsi_prime (by decide)]
  decide

private lemma index_sixty : (Gamma0 60).index = 144 := by
  have he := index_fifteen
  rw [ModularCurve.Gamma0_index] at he
  rw [ModularCurve.Gamma0_index, show 60 = 2 ^ 2 * 15 by decide,
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide),
    ArithmeticFunction.dedekindPsi_prime_pow (by decide) (by decide), he]
  decide

-- Cancel X and compare the constant terms in the geometric sum for x²⁴ - y²⁴.
private lemma recover_root {p q : PS} (h : p ^ 24 = (𝐗 * q) ^ 24)
    (hd : 𝐗 ^ 385 ∣ p - 𝐗 * q) (hq : q.constantCoeff ≠ 0) : p = 𝐗 * q := by
  obtain ⟨r, hr⟩ := hd
  let s := q + 𝐗 ^ 384 * r
  have hp : p = 𝐗 * s := by
    rw [sub_eq_iff_eq_add.mp hr, show 385 = 384 + 1 by decide, pow_succ']
    simp only [s, mul_add, mul_assoc, add_comm]
  rw [hp, mul_pow, mul_pow] at h
  have hs := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) h
  have he := geom_sum₂_mul s q 24
  rw [hs, sub_self] at he
  have hne : (∑ i ∈ Finset.range 24, s ^ i * q ^ (24 - 1 - i)) ≠ 0 := by
    intro hz
    have hm := congrArg PowerSeries.constantCoeff hz
    have hsc : s.constantCoeff = q.constantCoeff := by simp [s]
    simp only [map_sum, map_mul, map_pow, hsc, ← pow_add, map_zero] at hm
    have hsum : (∑ i ∈ Finset.range 24, q.constantCoeff ^ (i + (24 - 1 - i))) =
        ∑ _i ∈ Finset.range 24, q.constantCoeff ^ 23 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [show i + (24 - 1 - i) = 23 by omega]
    rw [hsum] at hm
    simp [hq] at hm
  rw [hp, sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)]

private lemma quad_identity (hd : 𝐗 ^ 385 ∣ auxDiff etaFour E) :
    quad E 1 = 360 * (etaFour 1 * U E 1) := by
  obtain ⟨hu, hr⟩ := level_forms (N := 15) (d := 1) (by decide)
  have hpow : IsForm 15 96 ((360 * (etaFour 1 * U E 1)) ^ 24) := by
    rw [mul_pow, mul_pow]
    have h : IsForm 15 96 (etaFour 1 ^ 24 * U E 1 ^ 24) := eta_pow.mul (hu.pow 24)
    have ha (m : ℕ) : IsForm 15 96 ((m : PS) ^ 24 * (etaFour 1 ^ 24 * U E 1 ^ 24)) := by
      rw [← Nat.cast_pow]
      exact h.scale _
    simpa only [Nat.cast_ofNat] using ha 360
  have hform : IsForm 15 96 (quad E 1 ^ 24 - (360 * (etaFour 1 * U E 1)) ^ 24) :=
    (hr.pow 24).sub hpow
  have he := hform.zero (by rw [index_fifteen]; decide) (by
    rw [← geom_sum₂_mul]
    exact dvd_mul_of_dvd_right hd _)
  let q := 360 * (F 1 * F 3 * F 5 * F 15 * U E 1)
  have hq : 360 * (etaFour 1 * U E 1) = 𝐗 * q := by
    simp only [etaFour, A, mul_one, pow_one, q]; ring
  rw [hq]
  unfold auxDiff at hd
  rw [hq] at hd he
  apply recover_root (sub_eq_zero.mp he) hd
  simp only [q, map_mul, constant_F (by decide : 1 ≠ 0), constant_F (by decide : 3 ≠ 0),
    constant_F (by decide : 5 ≠ 0), constant_F (by decide : 15 ≠ 0), constant_U one_ne_zero]
  norm_num [map_ofNat]

private lemma eta_U_form (h : quad E 1 = 360 * (etaFour 1 * U E 1)) {d : ℕ}
    (hd : 15 * d ∣ 60) : IsForm 60 4 (etaFour d * U E d) := by
  have hd' := ne_zero_of_dvd_ne_zero (by decide : 60 ≠ (0 : ℕ)) ((dvd_mul_left d 15).trans hd)
  let f := PowerSeries.expand (R := ℂ) d hd'
  have hf (n : ℕ) (hn : n ≠ 0) (p : PS) : f (dil n p) = dil (n * d) p := by
    rw [dil, dite_eq_left hn, mul_comm n d, dil, dite_eq_left (mul_ne_zero hd' hn),
      PowerSeries.expand_mul d hd' n hn]
  have hE (n : ℕ) (hn : n ≠ 0) : f (E n) = E (n * d) := hf n hn _
  have hF (n : ℕ) (hn : n ≠ 0) : f (F n) = F (n * d) := hf n hn _
  have he := congrArg f h
  simp only [quad, U, V, W, etaFour, A, mul_one, pow_one, map_sub, map_add, map_mul, map_pow,
    map_ofNat, hE 1 one_ne_zero, hE 3 (by decide), hE 5 (by decide), hE 15 (by decide),
    hF 1 one_ne_zero, hF 3 (by decide), hF 5 (by decide), hF 15 (by decide), one_mul,
    show f 𝐗 = 𝐗 ^ d from PowerSeries.expand_X d hd'] at he
  apply IsForm.unscale (by decide : 360 ≠ (0 : ℕ))
  rw [Nat.cast_ofNat]
  change quad E d = 360 * (etaFour d * U E d) at he
  rw [← he]
  exact (level_forms hd).2

private lemma main_form (h : quad E 1 = 360 * (etaFour 1 * U E 1)) :
    IsForm 60 32 (mainDiff etaFour E * (U E 1 ^ 3 * U E 2 ^ 5 * U E 4 ^ 3)) := by
  have u := (level_forms (N := 60) (d := 1) (by decide)).1
  have v := (level_forms (N := 60) (d := 2) (by decide)).1
  have w := (level_forms (N := 60) (d := 4) (by decide)).1
  have x := eta_U_form h (d := 1) (by decide)
  have y := eta_U_form h (d := 2) (by decide)
  have z := eta_U_form h (d := 4) (by decide)
  have lhs := (((y.pow 5).mul (u.pow 3)).mul (w.pow 3)).scale 48
  have rhs := (((x.pow 2).mul (z.pow 2)).mul (v.pow 4)).mul
    ((((((u.mul v).mul w).mul ((u.sub (v.scale 2)).add (w.scale 4))).sub
      (((x.mul v).mul w).scale 72)).sub (((u.mul y).mul w).scale 48)).sub
        (((u.mul v).mul z).scale 288))
  change IsForm 60 32 _ at lhs rhs
  convert lhs.add rhs using 1
  unfold mainDiff
  push_cast
  ring

private lemma series_identity (ha : 𝐗 ^ 385 ∣ auxDiff etaFour E)
    (hm : 𝐗 ^ 385 ∣ mainDiff etaFour E) : mainDiff etaFour E = 0 := by
  have h := (main_form (quad_identity ha)).zero (by rw [index_sixty]; decide)
    (dvd_mul_of_dvd_left hm _)
  have hn (d : ℕ) (hd : d ≠ 0) : U E d ≠ 0 := by
    intro hz
    have he := constant_U hd
    rw [hz, map_zero] at he
    norm_num at he
  exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (hn 1 (by decide))) (pow_ne_zero _ (hn 2 (by decide))))
      (pow_ne_zero _ (hn 4 (by decide))))

end

-- Verify both truncations by evaluating their integer polynomials at the same radix.
section
variable {R : Type*} [CommRing R]

private def eisen (x : R) (d : ℕ) : R :=
  ∑ n ∈ Finset.range (385 / d + 1), (eisensteinCoefficient n : R) * cutMonomial 385 x (d * n)

private def approx (b : Bool) (x : R) : R :=
  let a := A x (eulerApprox 385 16 x)
  if b then auxDiff a (eisen x) else mainDiff a (eisen x)

private lemma map_approx {S : Type*} [CommRing S] (f : R →+* S) (b : Bool) (x : R) :
    f (approx b x) = approx b (f x) := by
  simp only [approx, mainDiff, auxDiff, quad, U, V, W, A, eisen, eulerApprox, cutMonomial,
    map_add, map_sub, map_pow, map_mul, map_sum, map_intCast, map_ofNat, map_neg, map_one,
    apply_ite f, map_zero]

end

private def radix : ℤ := 2 ^ 512

-- The two evaluations need deep recursion through the divisor sums.
set_option maxRecDepth 10000 in
private lemma packed :
    approx true radix % radix ^ 385 = 0 ∧ approx false radix % radix ^ 385 = 0 := by
  decide +kernel

local notation "X₀" => (Polynomial.X : Polynomial ℤ)

private lemma eisen_bound (d : ℕ) : CoeffBound 385 (eisen X₀ d) 2000000000 := by
  unfold eisen
  refine (CoeffBound.sum (L := 385) (Finset.range (385 / d + 1)) _ 4000000
    (fun n hn => ?_)).weaken ?_
  · have hn' := Finset.mem_range.mp hn
    have h : n ≤ 385 := (Nat.le_of_lt_succ hn').trans (Nat.div_le_self _ _)
    have hs : (σ 1 n : ℕ) ≤ 385 ^ 2 := (ArithmeticFunction.sigma_le_pow_succ 1 n).trans
      (Nat.pow_le_pow_left h 2)
    refine ((cutMonomial_bdd 385 (d * n)).scale (eisensteinCoefficient n)).weaken ?_
    rw [eisensteinCoefficient_eq, mul_one]
    split
    · decide
    · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      norm_num
      omega
  · rw [Finset.card_range]
    have := Nat.div_le_self 385 d
    omega

private lemma approx_bound (b : Bool) (n : ℕ) (hn : n < 385) :
    |(approx b X₀).coeff n| < radix := by
  have ha (d : ℕ) : CoeffBound 385 (A X₀ (eulerApprox 385 16 X₀) d) (2 ^ 56) := by
    have hf := eulerApprox_bdd 385 16
    exact (((((CoeffBound.X_pow (L := 385) d).mul (hf d)).mul (hf (3 * d))).mul
      (hf (5 * d))).mul (hf (15 * d))).weaken (by decide)
  have h := eisen_bound
  have hu (d : ℕ) := (((h d).add ((h (3 * d)).scale 3)).sub ((h (5 * d)).scale 5)).sub
    ((h (15 * d)).scale 15)
  cases b with
  | true =>
    have hv := (((h 1).sub ((h 3).scale 3)).add ((h 5).scale 5)).sub ((h 15).scale 15)
    have hw := (((h 1).sub ((h 3).scale 3)).sub ((h 5).scale 5)).add ((h 15).scale 15)
    have hb := ((((hv.pow 2).scale 28).add ((hw.pow 2).scale 17)).sub
      (((hu 1).pow 2).scale 20)).sub (((ha 1).mul (hu 1)).scale 360)
    simpa only [approx, ite_true, auxDiff, quad, U, V, W, mul_one, Int.cast_ofNat] using
      (hb n hn).trans_lt (by decide +kernel : _ < radix)
  | false =>
    have hs := (((((hu 1).sub ((hu 2).scale 2)).add ((hu 4).scale 4)).sub
      ((ha 1).scale 72)).sub ((ha 2).scale 48)).sub ((ha 4).scale 288)
    have hb := (((ha 2).pow 5).scale 48).add ((((ha 1).pow 2).mul ((ha 4).pow 2)).mul hs)
    simpa only [approx, Bool.false_eq_true, ite_false, mainDiff, U, Int.cast_ofNat] using
      (hb n hn).trans_lt (by decide +kernel : _ < radix)

private lemma approx_zero (b : Bool) (n : ℕ) (hn : n < 385) : (approx b 𝐗).coeff n = 0 := by
  let f : Polynomial ℤ →+* PS :=
    (PowerSeries.map (Int.castRingHom ℂ)).comp Polynomial.coeToPowerSeries.ringHom
  have he : (approx b X₀).eval radix = approx b radix := by
    simpa using map_approx (Polynomial.evalRingHom radix) b Polynomial.X
  have hd : radix ^ 385 ∣ (approx b X₀).eval radix := by
    rw [he]
    apply Int.dvd_of_emod_eq_zero
    cases b
    · exact packed.2
    · exact packed.1
  have h := polynomial_coeff_eq_zero_of_eval_dvd radix (pow_pos (by decide) _) 385
    (approx b X₀) hd (approx_bound b) n hn
  have hf : f Polynomial.X = 𝐗 := by
    simp only [f, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, PowerSeries.map_X]
  rw [← hf, ← map_approx]
  simp only [f, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    PowerSeries.coeff_map, Polynomial.coeff_coe, h, map_zero]

private lemma eisen_coeff {d n : ℕ} (hd : d ≠ 0) (hn : n < 385) :
    (eisen 𝐗 d).coeff n = (E d).coeff n := by
  have hc (c : ℤ) (p : PS) : ((c : PS) * p).coeff n = (c : ℂ) * p.coeff n := by
    rw [show (c : PS) = PowerSeries.C (c : ℂ) by simp, PowerSeries.coeff_C_mul]
  simp only [eisen, map_sum, hc, coeff_cutMonomial hn, mul_ite, mul_one, mul_zero,
    E, dil, dite_eq_left hd, PowerSeries.coeff_expand, PowerSeries.coeff_mk]
  by_cases h : d ∣ n
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem (n / d) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hn.le)))]
    · simp [Nat.mul_div_cancel' h]
    · intro j _ hj
      exact ite_eq_right fun hh => hj (by
        rw [hh, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)])
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => h ⟨j, hj⟩

private lemma pentagonal_range {k : ℤ} (h : pentagonal k < 385) :
    -((16 : ℕ) : ℤ) ≤ k ∧ k ≤ ((16 : ℕ) : ℤ) := by
  have hc := two_mul_natCast_pentagonal k
  have hh : (pentagonal k : ℤ) < 385 := by exact_mod_cast h
  constructor
  · by_contra! hk
    nlinarith [show k ≤ -17 by omega]
  · by_contra! hk
    nlinarith [show 17 ≤ k by omega]

private lemma truncations : 𝐗 ^ 385 ∣ auxDiff etaFour E ∧ 𝐗 ^ 385 ∣ mainDiff etaFour E := by
  let I : Ideal PS := Ideal.span {𝐗 ^ 385}
  let f := Ideal.Quotient.mk I
  have he {p q : PS} : f p = f q ↔ ∀ n < 385, p.coeff n = q.coeff n := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    simp only [map_sub, sub_eq_zero]
  have heis (d : ℕ) (hd : d ≠ 0) : f (eisen 𝐗 d) = f (E d) :=
    he.mpr fun _ hn => eisen_coeff hd hn
  have heul (d : ℕ) (hd : d ≠ 0) : f (eulerApprox 385 16 𝐗 d) = f (F d) := by
    rw [F, dil, dite_eq_left hd]
    exact he.mpr fun _ hn => eulerApprox_coeff hd pentagonal_range hn
  have hz (b : Bool) : f (approx b 𝐗) = f 0 :=
    he.mpr fun n hn => by rw [approx_zero b n hn, map_zero]
  constructor
  · rw [PowerSeries.X_pow_dvd_iff]
    have h := hz true
    simp (disch := decide) only [approx, ite_true, auxDiff, quad, U, V, W, A,
      map_sub, map_add, map_mul, map_pow, heis, heul] at h
    have h' : f (auxDiff etaFour E) = f 0 := by
      simpa only [auxDiff, quad, U, V, W, etaFour, A, map_sub, map_add, map_mul, map_pow] using h
    simpa using he.mp h'
  · rw [PowerSeries.X_pow_dvd_iff]
    have h := hz false
    simp (disch := decide) only [approx, Bool.false_eq_true, ite_false, mainDiff, U, A,
      map_sub, map_add, map_mul, map_pow, heis, heul] at h
    have h' : f (mainDiff etaFour E) = f 0 := by
      simpa only [mainDiff, U, etaFour, A, map_sub, map_add, map_mul, map_pow] using h
    simpa using he.mp h'

private lemma scale_series {p : PS} {f : ℍ → ℂ} (n : ℕ) (h : HasQSeries p f) :
    HasQSeries (n * p) (fun z => n * f z) := by
  simpa only [map_natCast, Pi.smul_def, smul_eq_mul] using h.smul (n : ℂ)

private lemma U_spec {d : ℕ} (hd : d ≠ 0) :
    HasQSeries (U E d) (fun z => U (fun n => 𝐏 (𝕢 (z : ℂ) ^ n)) d) := by
  have h (n : ℕ) (hn : n ≠ 0) : HasQSeries (E n) (fun z => 𝐏 (𝕢 (z : ℂ) ^ n)) := by
    simpa only [← lambert_eq_e2, nome_dilate hn] using E_spec hn
  have hs := (((h d hd).add (scale_series 3 (h (3 * d) (mul_ne_zero (by decide) hd)))).sub
    (scale_series 5 (h (5 * d) (mul_ne_zero (by decide) hd)))).sub
      (scale_series 15 (h (15 * d) (mul_ne_zero (by decide) hd)))
  simpa only [Nat.cast_ofNat, U, Pi.add_def, Pi.sub_def] using hs

private lemma analytic_identity (z : ℍ) :
    mainDiff (A (𝕢 (z : ℂ)) (fun n => 𝔣 (𝕢 (z : ℂ) ^ n))) (fun n => 𝐏 (𝕢 (z : ℂ) ^ n)) = 0 := by
  have a := eta_spec (by decide : (1 : ℕ) ≠ 0)
  have b := eta_spec (by decide : (2 : ℕ) ≠ 0)
  have c := eta_spec (by decide : (4 : ℕ) ≠ 0)
  have u := U_spec (by decide : (1 : ℕ) ≠ 0)
  have v := U_spec (by decide : (2 : ℕ) ≠ 0)
  have w := U_spec (by decide : (4 : ℕ) ≠ 0)
  have hs := (((((u.sub (scale_series 2 v)).add (scale_series 4 w)).sub
    (scale_series 72 a)).sub (scale_series 48 b)).sub (scale_series 288 c))
  have hh := ((scale_series 48 (b.pow 5)).add (((a.pow 2).mul (c.pow 2)).mul hs)) z
  have he := series_identity truncations.1 truncations.2
  unfold mainDiff at he ⊢
  simp only [Nat.cast_ofNat, he, map_zero, zero_mul, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.pow_apply] at hh
  exact hh.unique hasSum_zero

private lemma norm_power {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hn

private lemma clear_theta (q : ℂ) (hq : ‖q‖ < 1) :
    let a := A q (fun n => 𝔣 (q ^ n))
    a 2 ^ 5 = a 1 ^ 2 * a 4 ^ 2 * (φ q * φ (q ^ 3) * φ (q ^ 5) * φ (q ^ 15)) := by
  have h (d : ℕ) (hd : d ≠ 0) :
      (𝔣 (q ^ (d * 2))) ^ 5 = (𝔣 (q ^ d)) ^ 2 * (𝔣 (q ^ (d * 4))) ^ 2 * φ (q ^ d) := by
    rw [pow_mul, pow_mul, phi_eq_products _ (norm_power hq hd)]
    have hn := raw_ne_zero _ (norm_power hq hd)
    have hm := raw_ne_zero _ (norm_power (norm_power hq hd) (by decide : (4 : ℕ) ≠ 0))
    field_simp
  have h₁ := h 1 one_ne_zero
  simp only [one_mul, pow_one] at h₁
  dsimp only [A]
  simp only [mul_pow, h₁, h 3 (by decide), h 5 (by decide), h 15 (by decide), mul_one, pow_one]
  ring

end ThetaLevelSixty

open ThetaLevelSixty in
/-- **Eisenstein-series formula for $\varphi(q)\varphi(q^3)\varphi(q^5)\varphi(q^{15})$.** Let $q$
be a complex number with $|q| < 1$. Write $\varphi(x) = \sum_{n \in \mathbb{Z}} x^{n^2}$ for
Ramanujan's theta function, $f_k = \prod_{m \ge 1} (1 - q^{km})$, and $P_k = P(q^k)$, where
$P(x) = 1 - 24 \sum_{m \ge 1} m x^m / (1 - x^m)$ is the weight-two Eisenstein series. Then
$$
\varphi(q)\varphi(q^3)\varphi(q^5)\varphi(q^{15}) = -\tfrac{1}{48}(P_1 - 2P_2 + 3P_3 + 4P_4 -
5P_5 - 6P_6 + 10P_{10} + 12P_{12} - 15P_{15} - 20P_{20} + 30P_{30} - 60P_{60}) +
\tfrac{3}{2} q f_1 f_3 f_5 f_{15} + q^2 f_2 f_6 f_{10} f_{30} + 6q^4 f_4 f_{12} f_{20} f_{60}.
$$

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Lemma 4.6 (not read; unverified). -/
public theorem phi_mul_phi_three_mul_phi_five_mul_phi_fifteen_eisenstein
    (q : ℂ) (hq : ‖q‖ < 1) :
    φ q * φ (q ^ 3) * φ (q ^ 5) * φ (q ^ 15) =
      -(1 / 48) * (𝐏 q - 2 * 𝐏 (q ^ 2) + 3 * 𝐏 (q ^ 3) + 4 * 𝐏 (q ^ 4) - 5 * 𝐏 (q ^ 5)
          - 6 * 𝐏 (q ^ 6) + 10 * 𝐏 (q ^ 10) + 12 * 𝐏 (q ^ 12) - 15 * 𝐏 (q ^ 15)
          - 20 * 𝐏 (q ^ 20) + 30 * 𝐏 (q ^ 30) - 60 * 𝐏 (q ^ 60))
        + 3 / 2 * q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
        + q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
        + 6 * q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60) := by
  by_cases hq0 : q = 0
  · subst q
    have hφ : φ (0 : ℂ) = 1 := by
      rw [phi_eq_products 0 hq]
      simp [QPochhammer.qPochhammerInfRaw]
    norm_num [hφ, zero_pow (Nat.succ_ne_zero _)]
  let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
  have hz : 𝕢 (z : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq0
  let a := A q (fun n => 𝔣 (q ^ n))
  have ha (d : ℕ) (hd : d ≠ 0) : a d ≠ 0 := by
    have h (n : ℕ) (hn : n ≠ 0) := raw_ne_zero _ (norm_power hq hn)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero d hq0) (h d hd))
      (h (3 * d) (mul_ne_zero (by decide) hd))) (h (5 * d) (mul_ne_zero (by decide) hd)))
        (h (15 * d) (mul_ne_zero (by decide) hd))
  have hh := analytic_identity z
  rw [hz, mainDiff, clear_theta q hq] at hh
  have hi : 48 * (φ q * φ (q ^ 3) * φ (q ^ 5) * φ (q ^ 15)) +
      (U (fun n => 𝐏 (q ^ n)) 1 - 2 * U (fun n => 𝐏 (q ^ n)) 2 + 4 * U (fun n => 𝐏 (q ^ n)) 4
        - 72 * a 1 - 48 * a 2 - 288 * a 4) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (ha 1 one_ne_zero))
      (pow_ne_zero 2 (ha 4 (by decide))))
    rw [mul_zero, mul_add, mul_left_comm _ (48 : ℂ)]
    exact hh
  simp only [a, A, U, pow_one, mul_one, Nat.reduceMul] at hi
  linear_combination hi / 48

end MetaMathlibExt
