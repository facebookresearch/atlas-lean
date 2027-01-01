/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.ThetaForms
public import MathlibExt.NumberTheory.ModularForms.OldForms
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.JExpansion
import MathlibExt.NumberTheory.ModularForms.Gamma0Cosets
import MathlibExt.NumberTheory.ModularForms.StrictPeriodsGamma0

/-!
# Descent by a discriminant quotient

An integral triangular factorization computes every transform of the quotient.
The new denominator contributes a twelfth power, even away from the identity
coset when the scaling index is a power of two.
-/

namespace MetaMathlibExt.RegularOverpartitionDyadicDensity

open ModularForm UpperHalfPlane CongruenceSubgroup Filter ModularCurve PowerSeries
open scoped MatrixGroups Manifold Topology

local notation "Δ" => ModularForm.discriminant
local notation "𝕢" => Function.Periodic.qParam
local notation "liftQ" => PowerSeries.map (Int.castRingHom ℂ)
local notation "red" => PowerSeries.map (Int.castRingHom (ZMod 2))

private noncomputable def ratio (M : ℕ) (z : ℍ) : ℂ :=
  Δ z ^ M / Δ (heckeDiagMatrix M • z)

private theorem factor_matrix (M : ℕ) [NeZero M] (γ : SL(2, ℤ)) :
    ∃ (a b v : ℕ) (δ : SL(2, ℤ)), 0 < a ∧ 0 < b ∧ a * b = M ∧
      !![(M : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), v; 0, b] := by
  obtain ⟨δ, hδ⟩ := WLight.exists_mul_eq_gamma0RightCosetsEquiv M γ
  let R := WLight.gamma0RightCosetsEquiv M (Quotient.mk _ γ)
  obtain ⟨h0, ha, hv, hb, hm, _⟩ := WLight.mem_modularPolynomialReps.mp R.2
  have hb' := hv.trans_lt hb
  refine ⟨(R.1 0 0).toNat, (R.1 1 1).toNat, (R.1 0 1).toNat, δ, by omega, by omega, ?_, ?_⟩
  · exact Int.ofNat_inj.mp (by rw [Nat.cast_mul, Int.toNat_of_nonneg ha.le,
      Int.toNat_of_nonneg hb'.le, hm])
  · rw [hδ, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hv, Int.toNat_of_nonneg hb'.le]
    congr 1
    change R.1 = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0]

private theorem disc_transform (γ : SL(2, ℤ)) (z : ℍ) :
    Δ (γ • z) = Δ z * denom γ z ^ 12 := by
  have h : Δ ∣[(12 : ℤ)] γ = Δ :=
    SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _ ⟨γ, rfl⟩
  have he := congrFun h z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at he
  exact (div_eq_iff (pow_ne_zero _ (denom_ne_zero γ z))).mp he

private theorem transform_of_factor {M a b v : ℕ} [NeZero M] (hb : 0 < b)
    (γ δ : SL(2, ℤ)) (hmat : !![(M : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), v; 0, b])
    (z w : ℍ) (hw : (w : ℂ) = (a * (z : ℂ) + v) / b) :
    (ratio M ∣[(12 * ((M : ℤ) - 1))] γ) z = (b : ℂ) ^ 12 * Δ z ^ M / Δ w := by
  have hrow (i : Fin 2) :
      (δ i 0 : ℤ) * (w : ℂ) + (δ i 1 : ℤ) =
        (if i = 0 then (M : ℂ) else 1) * ((γ i 0 : ℤ) * (z : ℂ) + (γ i 1 : ℤ)) / b := by
    have h0 := congrArg (fun r : Matrix (Fin 2) (Fin 2) ℤ => (r i 0 : ℂ)) hmat
    have h1 := congrArg (fun r : Matrix (Fin 2) (Fin 2) ℤ => (r i 1 : ℂ)) hmat
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [hw]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] at h0 h1 ⊢ <;>
      field_simp <;> linear_combination -(z : ℂ) * h0 - h1
  have hd : denom δ w = denom γ z / b := by
    simpa [ModularGroup.denom_apply] using hrow 1
  have hz : heckeDiagMatrix M • (γ • z) = δ • w := by
    apply UpperHalfPlane.ext
    rw [coe_heckeDiagMatrix_smul (NeZero.ne _), coe_specialLinearGroup_apply,
      coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast,
      hrow, one_ne_zero, ite_true, ite_false, one_mul]
    rw [div_div_div_cancel_right₀ (by exact_mod_cast hb.ne' : (b : ℂ) ≠ 0), mul_div_assoc]
  have hd0 := denom_ne_zero γ z
  rw [SL_slash_apply, ratio, hz, disc_transform, disc_transform, hd,
    mul_sub, mul_one, zpow_neg, zpow_sub₀ hd0, zpow_mul, zpow_natCast, zpow_ofNat, div_pow,
    mul_pow, ← pow_mul]
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

private theorem ratio_invariant (M : ℕ) [NeZero M] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    ratio M ∣[(12 * ((M : ℤ) - 1))] γ = ratio M := by
  obtain ⟨δ, _, hδ⟩ := CuspForm.exists_cocycle_rescale (show M * 1 ∣ M by simp) hγ
  funext z
  have hm : !![(M : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(M : ℤ), (↑(0 : ℕ) : ℤ); 0, ↑(1 : ℕ)] := by
    simpa using hδ
  rw [transform_of_factor (a := M) (b := 1) (v := 0) one_pos γ δ hm z (heckeDiagMatrix M • z)
    (by simp [coe_heckeDiagMatrix_smul (NeZero.ne M)]), Nat.cast_one, one_pow, one_mul]
  rfl

private noncomputable def argMap (a b v : ℕ) (ha : 0 < a) (hb : 0 < b) (z : ℍ) : ℍ :=
  ⟨(a * (z : ℂ) + v) / b, by
    rw [show (b : ℂ) = ↑(b : ℝ) by simp, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_im, Complex.natCast_re,
      zero_mul, add_zero, coe_im]
    exact div_pos (mul_pos (by exact_mod_cast ha) z.im_pos) (by exact_mod_cast hb)⟩

private theorem argMap_tendsto {a b : ℕ} (v : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (argMap a b v ha hb) atImInfty atImInfty := by
  intro s hs
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hs
  refine (atImInfty_mem _).mpr ⟨A * b / a, fun z hz => hA _ ?_⟩
  change A ≤ ((a * (z : ℂ) + v) / b).im
  rw [show (b : ℂ) = ↑(b : ℝ) by simp, Complex.div_ofReal_im, le_div_iff₀ (by positivity)]
  simpa [Complex.mul_im, mul_comm] using (div_le_iff₀ (by positivity : 0 < (a : ℝ))).mp hz

private noncomputable def discUnit (z : ℍ) : ℂ := Δ z / 𝕢 1 z

private theorem unit_tendsto : Tendsto discUnit atImInfty (𝓝 1) := by
  refine tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr (fun z => ?_)
  rw [discUnit, discriminant_eq_q_prod, mul_div_cancel_left₀ _ (Function.Periodic.qParam_ne_zero _)]

private theorem unit_eq (z : ℍ) : Δ z = 𝕢 1 z * discUnit z := by
  rw [discUnit, mul_div_cancel₀ _ (Function.Periodic.qParam_ne_zero _)]

private theorem qParam_pow (M : ℕ) [NeZero M] (z : ℂ) :
    𝕢 M z ^ M = 𝕢 1 z := by
  have h : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem qParam_argMap {M a b : ℕ} [NeZero M] (v : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hm : a * b = M) (z : ℍ) :
    𝕢 1 (argMap a b v ha hb z) = (𝕢 M 1) ^ (a * v) * 𝕢 M z ^ (a ^ 2) := by
  subst M
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [argMap, UpperHalfPlane.coe_mk, Function.Periodic.qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private theorem ratio_slash {M a b v : ℕ} [NeZero M] (ha : 0 < a) (hb : 0 < b) (hm : a * b = M)
    (γ δ : SL(2, ℤ)) (hmat : !![(M : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), v; 0, b]) (z : ℍ) :
    (ratio M ∣[(12 * ((M : ℤ) - 1))] γ) z =
      (b : ℂ) ^ 12 / (𝕢 M 1) ^ (a * v) * 𝕢 M z ^ (M ^ 2 - a ^ 2) *
      discUnit z ^ M / discUnit (argMap a b v ha hb z) := by
  have hle : a ^ 2 ≤ M ^ 2 :=
    Nat.pow_le_pow_left (by rw [← hm]; exact Nat.le_mul_of_pos_right a hb) _
  have hq := Function.Periodic.qParam_ne_zero (h := M) z
  rw [transform_of_factor hb γ δ hmat z (argMap a b v ha hb z) rfl, unit_eq, unit_eq,
    qParam_argMap v ha hb hm, ← qParam_pow M z, mul_pow, ← pow_mul, ← sq,
    pow_sub₀ _ hq hle]
  field_simp

private theorem ratio_bounded (M : ℕ) [NeZero M] (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (ratio M ∣[(12 * ((M : ℤ) - 1))] γ) := by
  obtain ⟨a, b, v, δ, ha, hb, hm, hmat⟩ := factor_matrix M γ
  have hh : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h := (((tendsto_const_nhds (x := (b : ℂ) ^ 12 / (𝕢 M 1) ^ (a * v))).mul
    ((qParam_tendsto_atImInfty hh).pow (M ^ 2 - a ^ 2))).mul (unit_tendsto.pow M)).div
      (unit_tendsto.comp (argMap_tendsto v ha hb)) one_ne_zero
  exact (h.congr (fun z =>
    (ratio_slash ha hb hm γ δ hmat z).symm)).isBigO_one ℝ

private noncomputable def ratioForm (M : ℕ) [NeZero M] :
    ModularForm (Gamma0 M) (12 * ((M : ℤ) - 1)) where
  toFun := ratio M
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact ratio_invariant _ hγ
  holo' := by
    have hd : MDiff Δ := ModularFormClass.holo CuspForm.discriminant
    exact (hd.pow M).div (hd.comp (mdifferentiable_smul (det_heckeDiagMatrix_pos M)))
      fun z => discriminant_ne_zero _
  bdd_at_cusps' hc :=
    (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range ..))).mpr
      (fun γ _ => ratio_bounded _ γ)

/-- Two series converging to the same function on the upper half-plane in the parameter
of positive period `h` agree, by `UpperHalfPlane.qExpansion_coeff_unique` applied to zero. -/
public theorem sums_unique {h : ℝ} (hh : 0 < h) {P Q : PowerSeries ℂ} {f : ℍ → ℂ}
    (hP : ∀ z : ℍ, HasSum (fun n => coeff n P * 𝕢 h z ^ n) (f z))
    (hQ : ∀ z : ℍ, HasSum (fun n => coeff n Q * 𝕢 h z ^ n) (f z)) : P = Q := by
  have hs : ∀ z : ℍ, HasSum (fun n => (coeff n P - coeff n Q) • 𝕢 h z ^ n)
      ((0 : ModularForm (Gamma0 1) 0) z) := by
    intro z
    simpa only [sub_self, sub_mul, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] using
      (hP z).sub (hQ z)
  ext n
  have hz : AnalyticAt ℂ (cuspFunction h (0 : ℍ → ℂ)) 0 := by
    change AnalyticAt ℂ (Function.Periodic.cuspFunction h (0 : ℂ → ℂ)) 0
    rw [Function.Periodic.cuspFunction_zero]
    exact analyticAt_const
  have he := UpperHalfPlane.qExpansion_coeff_unique (0 : ModularForm (Gamma0 1) 0) hh hz hs n
  simpa only [FunLike.coe_zero, qExpansion_zero, map_zero, sub_eq_zero] using he

private theorem sum_unit (z : ℍ) :
    HasSum (fun n => coeff n (liftQ dedekindEtaUnit) * 𝕢 1 z ^ n) (discUnit z) := by
  have h := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z
  rw [CuspForm.coe_discriminant, qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit,
    map_mul, map_X, ← hasSum_nat_add_iff' 1, Finset.sum_range_one, coeff_zero_eq_constantCoeff,
    map_mul, constantCoeff_X, zero_mul, zero_mul, sub_zero] at h
  refine (h.div_const (𝕢 1 z)).congr_fun fun n => ?_
  rw [coeff_succ_X_mul, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _
    (Function.Periodic.qParam_ne_zero _)]

private theorem sum_rescaled_unit {a : ℕ} (ha : a ≠ 0) {q ξ : ℂ} {z : ℍ}
    (hz : 𝕢 1 z = ξ * q ^ a) :
    HasSum (fun n => coeff n (expand a ha (rescale ξ (liftQ dedekindEtaUnit))) * q ^ n)
      (discUnit z) := by
  apply sum_expand
  refine (sum_unit z).congr_fun fun n => ?_
  rw [hz, coeff_rescale, mul_pow]
  ring

private theorem ratio_at_infty (M : ℕ) [NeZero M] :
    qExpansion 1 (ratio M) = liftQ
      (dedekindEtaUnit ^ M * expand M (NeZero.ne _) dedekindEtaUnitInv) := by
  let A := expand M (NeZero.ne M) (liftQ dedekindEtaUnit)
  have hA (z : ℍ) : HasSum (fun n => coeff n A * 𝕢 1 z ^ n)
      (discUnit (heckeDiagMatrix M • z)) := by
    have he : 𝕢 1 ↑(heckeDiagMatrix M • z : ℍ) = 1 * 𝕢 1 z ^ M := by
      rw [coe_heckeDiagMatrix_smul (NeZero.ne _), one_mul, Function.Periodic.qParam,
        Function.Periodic.qParam, ← Complex.exp_nat_mul]
      congr 1
      ring
    simpa only [rescale_one, RingHom.id_apply] using sum_rescaled_unit (NeZero.ne M) he
  have hmul : qExpansion 1 (ratio M) * A = (liftQ dedekindEtaUnit) ^ M := by
    refine sums_unique one_pos (f := fun z => discUnit z ^ M) ?_
      (sum_power one_pos _ discUnit sum_unit M)
    intro z
    have he : ratio M z * discUnit (heckeDiagMatrix M • z) = discUnit z ^ M := by
      have hq : 𝕢 1 ↑(heckeDiagMatrix M • z : ℍ) = 𝕢 1 z ^ M := by
        rw [coe_heckeDiagMatrix_smul (NeZero.ne _), Function.Periodic.qParam,
          Function.Periodic.qParam, ← Complex.exp_nat_mul]
        congr 1
        ring
      have hd := discriminant_ne_zero (heckeDiagMatrix M • z)
      rw [ratio, discUnit, discUnit, hq, div_pow]
      field_simp
    rw [← he]
    exact ModularCurve.hasSum_qParam_mul 1 one_pos _ _ (ratio M)
      (fun w => discUnit (heckeDiagMatrix M • w))
      (ModularForm.hasSum_qExpansion (ratioForm M) one_pos (one_mem_strictPeriods_Gamma0 M)) hA z
  rw [map_mul, map_pow, map_expand, ← hmul, mul_assoc]
  dsimp only [A]
  rw [← map_mul, ← map_mul, dedekindEtaUnit_mul_inv, map_one, map_one, mul_one]

private theorem ratio_binary {M : ℕ} [NeZero M] (ht : ∃ t : ℕ, M = 2 ^ t) :
    red (dedekindEtaUnit ^ M * expand M (NeZero.ne _) dedekindEtaUnitInv) = 1 := by
  obtain ⟨t, rfl⟩ := ht
  have hf : iterateFrobenius (ZMod 2) 2 t = RingHom.id _ := Subsingleton.elim _ _
  rw [map_mul, map_pow, map_expand, ← map_iterateFrobenius_expand 2 two_ne_zero, hf,
    PowerSeries.map_id, id_eq, ← map_mul, ← map_mul, dedekindEtaUnit_mul_inv, map_one, map_one]

/-- Widening a convergent expansion of period one to a positive integral period `M`
amounts to applying `PowerSeries.expand`. -/
public theorem sums_widen {M : ℕ} [NeZero M] {P : PowerSeries ℂ} {f : ℍ → ℂ}
    (hp : ∀ z : ℍ, HasSum (fun n => coeff n P * 𝕢 1 z ^ n) (f z)) (z : ℍ) :
    HasSum (fun n => coeff n (expand M (NeZero.ne _) P) * 𝕢 M z ^ n) (f z) := by
  apply sum_expand
  rw [qParam_pow]
  exact hp z

private theorem slash_sums (M : ℕ) [NeZero M] (γ : SL(2, ℤ)) (z : ℍ) :
    let g := ratio M ∣[(12 * ((M : ℤ) - 1))] γ
    HasSum (fun n => coeff n (qExpansion M g) * 𝕢 M z ^ n) (g z) := by
  have hT : ModularGroup.T ^ (M : ℤ) ∈ Gamma M := by
    simpa using ModularGroup_T_pow_mem_Gamma (M : ℤ) (M : ℤ) dvd_rfl
  have hmem := (Gamma_normal M).conj_mem _ hT γ
  have hp := periodic_slash_T (n := M) γ (ratio_invariant M
    (Gamma0_mem.mpr (Gamma_mem.mp hmem).2.2.1))
  have hh : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hs := UpperHalfPlane.hasSum_qExpansion hh (by rwa [Complex.ofReal_natCast])
    ((ratioForm M).holo'.slash _ γ) (ratio_bounded M γ) z
  simpa only [smul_eq_mul] using! hs

private theorem slash_series {M a b v : ℕ} [NeZero M] (ha : 0 < a) (hb : 0 < b) (hm : a * b = M)
    (γ δ : SL(2, ℤ)) (hmat : !![(M : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), v; 0, b]) :
    let ξ := (𝕢 M 1) ^ (a * v)
    qExpansion M (ratio M ∣[(12 * ((M : ℤ) - 1))] γ) =
      C ((b : ℂ) ^ 12 / ξ) * X ^ (M ^ 2 - a ^ 2) *
      expand M (NeZero.ne M) (liftQ dedekindEtaUnit) ^ M *
      expand (a ^ 2) (by positivity) (rescale ξ (liftQ dedekindEtaUnitInv)) := by
  intro ξ
  let t := (b : ℂ) ^ 12 / ξ
  let r := M ^ 2 - a ^ 2
  let B := expand (a ^ 2) (by positivity) (rescale ξ (liftQ dedekindEtaUnit))
  let A := expand M (NeZero.ne M) (liftQ dedekindEtaUnit)
  let g := ratio M ∣[(12 * ((M : ℤ) - 1))] γ
  let w := argMap a b v ha hb
  have hh : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hs (z : ℍ) : HasSum (fun n => coeff n B * 𝕢 M z ^ n) (discUnit (w z)) :=
    sum_rescaled_unit _ (qParam_argMap v ha hb hm z)
  have hC (z : ℍ) : HasSum (fun n => coeff n (C t * X ^ r) * 𝕢 M z ^ n) (t * 𝕢 M z ^ r) := by
    refine (hasSum_ite_eq r (t * 𝕢 M z ^ r)).congr_fun fun n => ?_
    by_cases hn : n = r <;> simp [coeff_C_mul, coeff_X_pow, hn]
  have hmul : qExpansion M g * B = C t * X ^ r * A ^ M := by
    refine sums_unique hh (f := fun z => t * 𝕢 M z ^ r * discUnit z ^ M) ?_
      (ModularCurve.hasSum_qParam_mul M hh _ _ (fun z => t * 𝕢 M z ^ r)
        (fun z => discUnit z ^ M) hC (sum_power hh A discUnit (sums_widen sum_unit) M))
    intro z
    have he : g z * discUnit (w z) = t * 𝕢 M z ^ r * discUnit z ^ M := by
      have hd : discUnit (w z) ≠ 0 :=
        div_ne_zero (discriminant_ne_zero _) (Function.Periodic.qParam_ne_zero _)
      exact (eq_div_iff hd).mp (ratio_slash ha hb hm γ δ hmat z)
    rw [← he]
    exact ModularCurve.hasSum_qParam_mul M hh _ B g (discUnit ∘ w) (slash_sums M γ) hs z
  change qExpansion M g = C t * X ^ r * A ^ M * _
  rw [← hmul, mul_assoc]
  dsimp only [B]
  rw [← map_mul, ← map_mul, ← map_mul, dedekindEtaUnit_mul_inv, map_one, map_one, map_one, mul_one]

private theorem even_factor {M a b v : ℕ} (ht : ∃ t : ℕ, M = 2 ^ t) (hm : a * b = M)
    (γ δ : SL(2, ℤ)) (hγ : γ ∉ Gamma0 M)
    (hmat : !![(M : ℤ), 0; 0, 1] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![(a : ℤ), v; 0, b]) : 2 ∣ b := by
  have hn : b ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    have hc := congrArg (fun r : Matrix (Fin 2) (Fin 2) ℤ => r 1 0) hmat
    have hcc : γ 1 0 = δ 1 0 * M := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hm] using hc
    apply hγ
    rw [Gamma0_mem, hcc]
    simp
  obtain ⟨t, h⟩ := ht
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show b ∣ 2 ^ t by rw [← h, ← hm]; exact dvd_mul_left _ _)
  exact dvd_pow_self _ (by rintro rfl; exact hn (pow_zero _))

private theorem lift_even {O : Subalgebra ℤ ℂ} {ξ : ℂ} (hx : ξ ∈ O) (hi : ξ⁻¹ ∈ O)
    (a b M : ℕ) (ha : 0 < a) (hM : M ≠ 0) (hb : 2 ∣ b) :
    ∃ P : PowerSeries O,
      C ((b : ℂ) ^ 12 / ξ) * X ^ (M ^ 2 - a ^ 2) *
      expand M hM (liftQ dedekindEtaUnit) ^ M *
      expand (a ^ 2) (by positivity) (rescale ξ (liftQ dedekindEtaUnitInv)) =
      2 * PowerSeries.map (algebraMap O ℂ) P := by
  let ι := algebraMap O ℂ
  let j := PowerSeries.map (Int.castRingHom O)
  have hj (P : PowerSeries ℤ) : PowerSeries.map ι (j P) = liftQ P := by
    ext i
    simp [j, coeff_map]
  obtain ⟨n, hn⟩ := hb.trans (dvd_pow_self b (by decide : 12 ≠ 0))
  have hc : (b : ℂ) ^ 12 / ξ = 2 * ι ((n : O) * (⟨ξ⁻¹, hi⟩ : O)) := by
    rw [div_eq_mul_inv, map_mul, map_natCast, ← mul_assoc, ← Nat.cast_pow, hn, Nat.cast_mul,
      Nat.cast_ofNat]
    rfl
  let x : O := ⟨ξ, hx⟩
  refine ⟨C ((n : O) * (⟨ξ⁻¹, hi⟩ : O)) * X ^ (M ^ 2 - a ^ 2) *
    expand M hM (j dedekindEtaUnit) ^ M *
    expand (a ^ 2) (by positivity) (rescale x (j dedekindEtaUnitInv)), ?_⟩
  change _ = 2 * PowerSeries.map ι _
  rw [hc, map_mul, map_ofNat]
  simp only [map_mul, map_pow, map_C, map_X, map_expand, ← rescale_map, hj, mul_assoc]
  rfl

private theorem root_pow (M : ℕ) [NeZero M] : 𝕢 M 1 ^ M = 1 := by
  rw [qParam_pow, Function.Periodic.qParam]
  simp

/-- Suppose `M` is a power of two and `N` is divisible by `M`. There is
a form of weight `12(M-1)` on `Γ₀(N)` with an integral expansion reducing to one modulo
two. For every integral determinant-one matrix outside `Γ₀(M)`, its slash has an
expansion at period `M` in twice a single subalgebra of ℂ finite over ℤ. -/
public theorem descent_factor {M N : ℕ} [NeZero M] (ht : ∃ t : ℕ, M = 2 ^ t)
    (hN : M ∣ N) :
    ∃ (H : ModularForm (Gamma0 N) (12 * ((M : ℤ) - 1))) (u : PowerSeries ℤ)
      (O : Subalgebra ℤ ℂ), Module.Finite ℤ O ∧ qExpansion 1 H = liftQ u ∧ red u = 1 ∧
      ∀ γ : SL(2, ℤ), γ ∉ Gamma0 M → ∃ P : PowerSeries O, ∀ z : ℍ,
        HasSum (fun n => coeff n (PowerSeries.map (algebraMap O ℂ) P) * 𝕢 M z ^ n)
          (((H : ℍ → ℂ) ∣[(12 * ((M : ℤ) - 1))] γ) z / 2) := by
  let O := Algebra.adjoin ℤ ({𝕢 M 1} : Set ℂ)
  have hm := Nat.pos_of_ne_zero (NeZero.ne M)
  have hz : 𝕢 M 1 ∈ O := Algebra.subset_adjoin (Set.mem_singleton _)
  have hz' : IsIntegral ℤ (𝕢 M 1) := IsIntegral.of_pow hm (by rw [root_pow]; exact isIntegral_one)
  let H : ModularForm (Gamma0 N) (12 * ((M : ℤ) - 1)) := {
    toFun := ratio M
    slash_action_eq' := by
      rintro _ ⟨γ, hγ, rfl⟩
      exact ratio_invariant _ (CuspForm.Gamma0_le_Gamma0_of_dvd hN hγ)
    holo' := (ratioForm M).holo'
    bdd_at_cusps' := fun hc =>
      (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range ..))).mpr
        (fun γ _ => ratio_bounded _ γ) }
  refine ⟨H, _, O, Algebra.finite_adjoin_simple_of_isIntegral hz', ratio_at_infty M,
    ratio_binary ht, fun γ hγ => ?_⟩
  obtain ⟨a, b, v, δ, ha, hb, h, hmat⟩ := factor_matrix M γ
  have hx : (𝕢 M 1) ^ (a * v) ∈ O := O.pow_mem hz _
  have hi : ((𝕢 M 1) ^ (a * v))⁻¹ ∈ O := by
    have eq : (𝕢 M 1)⁻¹ = (𝕢 M 1) ^ (M - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hm, root_pow]
    rw [← inv_pow, eq]
    exact O.pow_mem (O.pow_mem hz _) _
  obtain ⟨P, hP⟩ := lift_even hx hi a b M ha hm.ne' (even_factor ht h γ δ hγ hmat)
  refine ⟨P, fun z => ?_⟩
  have hs := (slash_sums M γ z).div_const 2
  rw [slash_series ha hb h γ δ hmat, hP] at hs
  refine hs.congr_fun fun n => ?_
  rw [show (2 : PowerSeries ℂ) = C 2 by exact (map_ofNat C 2).symm, coeff_C_mul]
  ring

end MetaMathlibExt.RegularOverpartitionDyadicDensity
