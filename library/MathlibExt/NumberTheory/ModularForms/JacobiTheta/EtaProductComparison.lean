/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
import Mathlib.NumberTheory.ModularForms.Discriminant
import MathlibExt.NumberTheory.ModularForms.HeckeOperator
public import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Comparing products of dilated eta functions

This generalizes the level-40 comparison of
`MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein` to levels divisible
by four, for the level-60 theta product. That module provides the multiplier of `η²`, the q-series
lemmas and the coefficient bounds used here.

* For levels divisible by four, we construct forms from even eta powers and
  balanced sums of dilates of `E₂`. The multiplier of `η²` depends only on the
  matrix modulo three and four.
* `HasPack` certifies a finite initial segment of a convergent q-series by an
  integer evaluation and a bound on the absolute values of its coefficients.
  We use 193 coefficients, enough to include the Sturm bound at weight 32 and
  level 40. The bound on coefficients prevents carries from hiding a difference.
* `HasPack.eq_of_square` also applies when only the difference of squares is
  known to be modular. Testing the sum of the two series resolves the sign.
-/

open scoped MatrixGroups ModularForm Real UpperHalfPlane BigOperators Manifold
open Complex Matrix.SpecialLinearGroup ModularGroup ModularForm
open UpperHalfPlane hiding I

open PeriodMapPort.Internal.Regularity.M4cP1W2 (qParam_heckeDiagMatrix_smul)

namespace MetaMathlibExt

open phi_sq_mul_phi_sq_ten_eisenstein

/-- `f_k = (x;x)_∞` at `x = q^k`. -/
local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
/-- The weight-two Eisenstein series `P(x) = 1 - 24 ∑_{m ≥ 1} m x^m / (1 - x^m)`. -/
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

local notation "𝕢" => Function.Periodic.qParam 1

namespace EtaProducts

/-- A family of positive divisors of a level `N` divisible by four. -/
public structure Scales (m N : ℕ) where
  /-- The dilation at each index. -/
  level : Fin m → ℕ
  /-- Each dilation is positive. -/
  level_pos : ∀ i, 0 < level i
  /-- Each dilation divides the level. -/
  level_dvd : ∀ i, level i ∣ N
  /-- The level is a multiple of four. -/
  four_dvd : 4 ∣ N

variable {m N : ℕ} (L : Scales m N)

private def colevel (i : Fin m) : ℕ := N / L.level i

private noncomputable def dilate (i : Fin m) : GL (Fin 2) ℝ := heckeDiagMatrix (L.level i)

private lemma dilate_apply (i : Fin m) (z : ℍ) :
    ((dilate L i • z : ℍ) : ℂ) = (L.level i : ℂ) * (z : ℂ) :=
  coe_heckeDiagMatrix_smul (L.level_pos i).ne' z

private def rescale (i : Fin m) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = N * k) : SL(2, ℤ) :=
  ⟨!![γ 0 0, (L.level i : ℤ) * γ 0 1; ((colevel L i : ℕ) : ℤ) * k, γ 1 1], by
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    have hm : (L.level i : ℤ) * ((colevel L i : ℕ) : ℤ) = N := by
      exact_mod_cast (Nat.mul_div_cancel' (L.level_dvd i) : L.level i * colevel L i = N)
    rw [hc] at hdet
    rw [Matrix.det_fin_two_of]
    linear_combination hdet - γ 0 1 * k * hm⟩

private lemma rescale_denom (i : Fin m) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = N * k) (z : ℍ) :
    denom (rescale L i γ k hc) ((dilate L i • z : ℍ) : ℂ) = denom γ z := by
  have hm : (L.level i : ℂ) * ((colevel L i : ℕ) : ℂ) = N := by
    exact_mod_cast (Nat.mul_div_cancel' (L.level_dvd i) : L.level i * colevel L i = N)
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, dilate_apply, hc]
  change (↑(((colevel L i : ℕ) : ℤ) * k) : ℂ) * (↑(L.level i) * z) + ↑(γ 1 1) =
    ↑((N : ℤ) * k : ℤ) * z + ↑(γ 1 1)
  push_cast
  linear_combination (k : ℂ) * (z : ℂ) * hm

private lemma rescale_smul (i : Fin m) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = N * k) (z : ℍ) :
    rescale L i γ k hc • (dilate L i • z) = dilate L i • (γ • z) := by
  apply UpperHalfPlane.ext
  rw [dilate_apply, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  change ((γ 0 0 : ℂ) * ((dilate L i • z : ℍ) : ℂ) + ↑((L.level i : ℤ) * γ 0 1)) /
    denom (rescale L i γ k hc) ((dilate L i • z : ℍ) : ℂ) =
    (L.level i : ℂ) * (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / denom γ z)
  rw [rescale_denom, dilate_apply]
  push_cast
  ring

include L in
private lemma mod4_first (γ : SL(2, ℤ)) {k : ℤ} (hc : γ 1 0 = N * k) :
    (γ 0 0 : ZMod 4) = 1 ∨ (γ 0 0 : ZMod 4) = -1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  have hdet4 := congrArg (fun n : ℤ => (n : ZMod 4)) hdet
  rw [hc] at hdet4
  push_cast at hdet4
  rw [show (N : ZMod 4) = 0 from
    (ZMod.natCast_eq_zero_iff ..).mpr L.four_dvd, zero_mul, mul_zero, sub_zero] at hdet4
  exact (by decide : ∀ a d : ZMod 4, a * d = 1 → a = 1 ∨ a = -1) _ _ hdet4

private lemma phase_rescale_snd (i : Fin m) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = N * k) :
    (phase (rescale L i γ k hc)).2 =
      (γ 0 0 : ZMod 4) * ((L.level i : ZMod 4) * (γ 0 1 : ZMod 4) -
        ((colevel L i : ℕ) : ZMod 4) * (k : ZMod 4)) + ((γ 0 0 : ZMod 4) - 1) := by
  change phase4 (γ 0 0) (↑((L.level i : ℤ) * γ 0 1)) (↑(((colevel L i : ℕ) : ℤ) * k))
    (γ 1 1) = _
  simp only [phase4, mod4_first L γ hc, ite_true]
  push_cast
  rfl

private lemma multiplier_sum_pow (r : Fin m → ℕ) (p : Fin m → ZMod 3 × ZMod 4) :
    multiplier (∑ i, r i • p i) = ∏ i, multiplier (p i) ^ r i := by
  have hp (n : ℕ) (x : ZMod 3 × ZMod 4) : multiplier (n • x) = multiplier x ^ n := by
    induction n with
    | zero => simp [multiplier_zero]
    | succ n ih => rw [succ_nsmul, multiplier_add, ih, pow_succ]
  have h : ∀ s : Finset (Fin m),
      multiplier (∑ i ∈ s, r i • p i) = ∏ i ∈ s, multiplier (p i) ^ r i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [multiplier_zero]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi, multiplier_add, hp, ih]
  exact h Finset.univ

-- With both congruences modulo 12 the first component cancels even when 3 divides N.
private lemma phases_cancel (r : Fin m → ℕ) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = N * k) (hT : 12 ∣ ∑ i, L.level i * r i)
    (hS : 12 ∣ ∑ i, (colevel L i) * r i)
    (hW : 2 ∣ ∑ i, r i) :
    ∑ i, r i • phase (rescale L i γ k hc) = 0 := by
  have castT (t : ℕ) (hm : t ∣ 12) : (↑(∑ i, L.level i * r i) : ZMod t) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hm hT)
  have castS (t : ℕ) (ht : t ∣ 12) : (↑(∑ i, colevel L i * r i) : ZMod t) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans ht hS)
  have hW' : (↑(∑ i, r i) : ZMod 4) * ((γ 0 0 : ZMod 4) - 1) = 0 := by
    obtain ⟨x, hx⟩ := hW
    rw [hx, Nat.cast_mul]
    rcases mod4_first L γ hc with ha | ha
    · simp [ha]
    · rw [ha, mul_comm, ← mul_assoc]
      have hz : (-(1 : ZMod 4) - 1) * ((2 : ℕ) : ZMod 4) = 0 := by decide
      rw [hz, zero_mul]
  apply Prod.ext
  · have ht := castT 3 (by decide)
    have hs := castS 3 (by decide)
    push_cast at ht hs
    simp only [Prod.fst_sum, nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast, Prod.fst_zero]
    have he (i : Fin m) : (phase (rescale L i γ k hc)).1 =
        phase3 (γ 0 0) ((L.level i : ZMod 3) * (γ 0 1 : ZMod 3))
          ((colevel L i : ZMod 3) * (k : ZMod 3)) (γ 1 1) := by
      change phase3 _ (↑((L.level i : ℤ) * γ 0 1)) (↑((colevel L i : ℤ) * k)) _ = _
      push_cast
      rfl
    by_cases ha : (γ 0 0 : ZMod 3) = 0
    · simp only [he, phase3, ha, ite_true]
      convert congrArg (fun y : ZMod 3 => y * k * ((γ 1 1 : ZMod 3) + 0)) hs using 1
      · simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      · ring
    · simp only [he, phase3, ha, ite_false]
      calc
        _ = (γ 0 0 : ZMod 3) *
            ((∑ i, (L.level i : ZMod 3) * r i) * (γ 0 1 : ZMod 3) -
            (∑ i, (colevel L i : ZMod 3) * r i) * (k : ZMod 3)) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = 0 := by rw [ht, hs]; ring
  · have ht := castT 4 (by decide)
    have hs := castS 4 (by decide)
    push_cast at ht hs hW'
    simp only [Prod.snd_sum, nsmul_eq_mul, Prod.snd_mul, Prod.snd_natCast,
      phase_rescale_snd, Prod.snd_zero]
    calc
      _ = (γ 0 0 : ZMod 4) *
        (((∑ i, (L.level i : ZMod 4) * (r i : ZMod 4))) * (γ 0 1 : ZMod 4) -
         ((∑ i, ((colevel L i : ℕ) : ZMod 4) * (r i : ZMod 4))) * (k : ZMod 4)) +
        (∑ i, (r i : ZMod 4)) * ((γ 0 0 : ZMod 4) - 1) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by rw [ht, hs, hW']; ring

-- The products only use nonnegative powers of eta squared. This lets
-- us verify boundedness at all cusps using the boundedness of Δ.
private noncomputable def etaProduct (r : Fin m → ℕ) (z : ℍ) : ℂ :=
  ∏ i, etaSquare (dilate L i • z) ^ r i

private lemma etaProduct_slash (r : Fin m → ℕ) (hT : 12 ∣ ∑ i, L.level i * r i)
    (hS : 12 ∣ ∑ i, (colevel L i) * r i) (hW : 2 ∣ ∑ i, r i)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) :
    etaProduct L r ∣[((∑ i, r i : ℕ) : ℤ)] γ = etaProduct L r := by
  have hc : (N : ℤ) ∣ γ 1 0 := by
    have h := CongruenceSubgroup.Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  obtain ⟨k, hk⟩ := hc
  ext z
  rw [SL_slash_apply]
  have he (i : Fin m) : etaSquare (dilate L i • (γ • z)) =
      multiplier (phase (rescale L i γ k hk)) * etaSquare (dilate L i • z) * denom γ z := by
    have h := congrFun (etaSquare_slash (rescale L i γ k hk)) (dilate L i • z)
    rw [SL_slash_apply, rescale_smul, rescale_denom, zpow_neg_one, Pi.smul_apply,
      smul_eq_mul, mul_inv_eq_iff_eq_mul₀ (denom_ne_zero γ z)] at h
    exact h
  simp only [etaProduct, he, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
    zpow_neg, zpow_natCast,
    ← multiplier_sum_pow, phases_cancel L r γ k hk hT hS hW, multiplier_zero, one_mul]
  have hprod : (∏ i, denom γ z ^ r i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (denom_ne_zero γ z)
  rw [mul_assoc, mul_inv_cancel₀ hprod, mul_one]

open Filter
open EisensteinSeries

private lemma dilate_rat (i : Fin m) :
    (CuspForm.heckeDiagMatrixQ (L.level_pos i).ne').map (Rat.castHom ℝ) = dilate L i := by
  apply Units.ext
  rw [dilate, val_heckeDiagMatrix (L.level_pos i).ne']
  unfold CuspForm.heckeDiagMatrixQ
  ext j k
  fin_cases j <;> fin_cases k <;> simp

private lemma bounded_dilate (i : Fin m) (w : ℤ) {f : ℍ → ℂ}
    (hf : ∀ {c}, IsCusp c 𝒮ℒ → OnePoint.IsBoundedAt c f w)
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (f ∣[w] dilate L i) w :=
  OnePoint.IsBoundedAt.smul_iff.mp
    (hf (CuspForm.isCusp_smul_of_rat hc _ (dilate_rat L i)))

private noncomputable def etaAt (i : Fin m) : ℍ → ℂ :=
  fun z => etaSquare (dilate L i • z)

private lemma etaAt_holo (i : Fin m) : MDiff (etaAt L i) := by
  rw [show etaAt L i = etaSquare ∣[(1 : ℤ)] dilate L i by
    ext z; simp [dilate, slash_heckeDiagMatrix_apply _ (L.level_pos i).ne', etaAt]]
  apply MDifferentiable.slash
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z => η z ^ 2) upperHalfPlaneSet :=
    fun z hz => ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 2).differentiableWithinAt
  exact h.congr (fun z hz => by simp [etaSquare, ofComplex_apply_of_im_pos hz])

private lemma etaAt_bdd (i : Fin m) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (etaAt L i) 1 := by
  have hΔ := bounded_dilate L i 12 (f := ModularForm.discriminant)
    (fun {d} hd => ModularFormClass.bdd_at_cusps CuspForm.discriminant hd) hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ hγ
  have hb := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp hΔ γ hγ
  have he : (etaAt L i) ^ 12 = ((L.level i : ℂ) ^ 11)⁻¹ •
      (ModularForm.discriminant ∣[(12 : ℤ)] dilate L i) := by
    ext z
    simp only [etaAt, etaSquare, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul, ← pow_mul, dilate]
    rw [slash_heckeDiagMatrix_apply _ (L.level_pos i).ne']
    have hd : (L.level i : ℂ) ≠ 0 := by exact_mod_cast (L.level_pos i).ne'
    norm_num
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd), one_mul]
    rfl
  have hb' : IsBoundedAtImInfty ((etaAt L i ∣[(1 : ℤ)] γ) ^ 12) := by
    rw [← ModularForm.pow_slash_SL2, he, ModularForm.SL_smul_slash]
    exact Filter.BoundedAtFilter.smul _ hb
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp hb'
  refine isBoundedAtImInfty_iff.mpr ⟨max 1 M, A, fun z hz => ?_⟩
  have h := hMA z hz
  rw [Pi.pow_apply, norm_pow] at h
  by_cases hn : ‖(etaAt L i ∣[(1 : ℤ)] γ) z‖ ≤ 1
  · exact hn.trans (le_max_left ..)
  · calc
      _ ≤ ‖(etaAt L i ∣[(1 : ℤ)] γ) z‖ ^ 12 := by
        simpa only [pow_one] using pow_le_pow_right₀ (le_of_not_ge hn)
          (show 1 ≤ (12 : ℕ) by decide)
      _ ≤ _ := h.trans (le_max_right ..)

private lemma etaProduct_bdd (r : Fin m → ℕ) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (etaProduct L r) ((∑ i, r i : ℕ) : ℤ) := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ hγ
  have he : etaProduct L r ∣[((∑ i, r i : ℕ) : ℤ)] γ =
      ∏ i, (etaAt L i ∣[(1 : ℤ)] γ) ^ r i := by
    ext z
    simp only [SL_slash_apply, etaProduct, Finset.prod_apply, Pi.pow_apply, etaAt,
      mul_pow, Finset.prod_mul_distrib, zpow_neg, zpow_one, zpow_natCast,
      inv_pow, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [he]
  refine Filter.BoundedAtFilter.prod _ fun i _ => ?_
  exact (UpperHalfPlane.boundedAtImInftySubalgebra ℂ).pow_mem
    ((OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp (etaAt_bdd L i hc) γ hγ) _

private noncomputable def etaForm (r : Fin m → ℕ) (w : ℤ) (hw : ((∑ i, r i : ℕ) : ℤ) = w)
    (hT : 12 ∣ ∑ i, L.level i * r i) (hS : 12 ∣ ∑ i, colevel L i * r i)
    (hW : 2 ∣ ∑ i, r i) : ModularForm (CongruenceSubgroup.Gamma0 N) w where
  toFun := etaProduct L r
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    rw [← hw]
    exact etaProduct_slash L r hT hS hW hγ
  holo' := by
    change MDiff (etaProduct L r)
    rw [show etaProduct L r = ∏ i, etaAt L i ^ r i by ext z; simp [etaProduct, etaAt]]
    exact MDifferentiable.prod fun i _ => (etaAt_holo L i).pow _
  bdd_at_cusps' hc := hw ▸ etaProduct_bdd L r (hc.mono (by
    rintro _ ⟨γ, _, rfl⟩
    exact ⟨γ, rfl⟩))

variable (wts : Fin m → ℤ)

private noncomputable def eCoeff (i : Fin m) : ℂ := wts i

private noncomputable def eWeight (i : Fin m) : ℂ := eCoeff wts i / (L.level i : ℂ)

private noncomputable def eAt (i : Fin m) : ℍ → ℂ := E2 ∣[(2 : ℤ)] dilate L i

private lemma eAt_apply (i : Fin m) (z : ℍ) :
    eAt L i z = (L.level i : ℂ) * E2 (dilate L i • z) := by
  simp [eAt, dilate, slash_heckeDiagMatrix_apply _ (L.level_pos i).ne']

private lemma eAt_slash (i : Fin m) (γ : SL(2, ℤ)) (k : ℤ) (hc : γ 1 0 = N * k) :
    eAt L i ∣[(2 : ℤ)] γ = eAt L i - (1 / (2 * riemannZeta 2)) • D2 γ := by
  ext z
  rw [SL_slash_apply, eAt_apply, ← rescale_smul L i γ k hc, ← rescale_denom L i γ k hc z,
    mul_assoc, ← SL_slash_apply, E2_slash_action]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eAt_apply]
  rw [mul_sub]
  congr 1
  rw [D2, D2, rescale_denom]
  change _ * (_ * ((2 * π * I * ↑((colevel L i : ℤ) * k)) / denom γ z)) =
    _ * ((2 * π * I * (γ 1 0 : ℂ)) / denom γ z)
  have hm : (L.level i : ℂ) * (colevel L i : ℂ) = N := by
    exact_mod_cast (Nat.mul_div_cancel' (L.level_dvd i) : L.level i * colevel L i = N)
  rw [hc]
  push_cast
  linear_combination (((1 / (2 * riemannZeta 2)) * 2 * π * I * (k : ℂ)) / denom γ z) * hm

variable (hsumZero : ∑ i, (wts i : ℂ) / (L.level i : ℂ) = 0)

/-- For positive divisors `Lᵢ` of a level `N` divisible by four and integer weights with
`∑ wᵢ/Lᵢ = 0`, the modular form `∑ wᵢ E₂(Lᵢ z)` of weight two on `Γ₀(N)`. -/
public noncomputable def eisensteinForm (hsumZero : ∑ i, (wts i : ℂ) / (L.level i : ℂ) = 0) :
    ModularForm (CongruenceSubgroup.Gamma0 N) 2 where
  toFun := ∑ i, eWeight L wts i • eAt L i
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp hγ)
    obtain ⟨k, hk⟩ := hc
    change (∑ i, eWeight L wts i • eAt L i) ∣[(2 : ℤ)] γ = _
    rw [SlashAction.sum_slash]
    simp only [SL_smul_slash, eAt_slash L _ γ k hk, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul]
    have hz : ∑ i, eWeight L wts i = 0 := hsumZero
    rw [hz, zero_smul, sub_zero]
  holo' := by
    change MDiff (∑ i, eWeight L wts i • eAt L i)
    exact MDifferentiable.sum fun i _ =>
      (E2_mdifferentiable.slash 2 (dilate L i)).const_smul _
  bdd_at_cusps' hc g hg := by
    have hSL : IsCusp _ 𝒮ℒ := hc.mono (by
      rintro _ ⟨γ, _, rfl⟩
      exact ⟨γ, rfl⟩)
    rw [SlashAction.sum_slash]
    refine (boundedFilterSubmodule ℂ atImInfty).sum_mem fun i _ => ?_
    rw [ModularForm.smul_slash]
    exact Filter.BoundedAtFilter.smul _ (bounded_dilate L i 2 E2_bdd_cusp hSL g hg)

open scoped ArithmeticFunction.sigma

local notation "𝐗" => (PowerSeries.X : PowerSeries ℂ)
local notation "𝐂" => (PowerSeries.C : ℂ →+* PowerSeries ℂ)

private noncomputable def eulerSeries (i : Fin m) : PowerSeries ℂ :=
  (PowerSeries.pentagonalSeries ℂ).expand (L.level i) (L.level_pos i).ne'

private lemma eulerSeries_spec (i : Fin m) :
    HasQSeries (eulerSeries L i) (fun z => eulerFunction (𝕢 (z : ℂ) ^ L.level i)) := by
  have h : HasQSeries (PowerSeries.pentagonalSeries ℂ) (eulerFunction ∘ (𝕢 ∘ ((↑) : ℍ → ℂ))) :=
    fun z => hasSum_eulerFunction_pentagonalSeries
      (Function.Periodic.norm_qParam_lt_one one_pos z.2)
  simpa only [eulerSeries, Function.comp_def, qParam_heckeDiagMatrix_smul (L.level_pos i).ne']
    using h.expand (L.level_pos i).ne'

private noncomputable def eisensteinSeries : PowerSeries ℂ :=
  ∑ i, 𝐂 (eCoeff wts i) * eisensteinBase.expand (L.level i) (L.level_pos i).ne'

private lemma eisensteinSeries_spec :
    HasQSeries (eisensteinSeries L wts) (eisensteinForm L wts hsumZero) := by
  intro z
  have h : HasQSeries eisensteinBase E2 := fun w => by
    simpa [eisensteinBase, smul_eq_mul, Function.Periodic.qParam] using hasSum_qExpansion_E2 w
  have hsum := hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
    ((h.expand (L.level_pos i).ne').smul (eCoeff wts i)) z)
  convert hsum using 1
  · ext n
    simp [eisensteinSeries, Finset.sum_mul, map_sum]
  · change (∑ i, eWeight L wts i • eAt L i) z = ∑ i, eCoeff wts i * E2 (dilate L i • z)
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, eWeight, eAt_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hd : (L.level i : ℂ) ≠ 0 := by exact_mod_cast (L.level_pos i).ne'
    field_simp

private noncomputable def etaSeries (s : Fin m → ℕ) : PowerSeries ℂ :=
  𝐗 ^ ((∑ i, L.level i * s i) / 24) * ∏ i, eulerSeries L i ^ s i

/-- Product of the powers `sᵢ` of Dedekind eta at the dilations `Lᵢ z`. -/
public noncomputable def etaPowers (s : Fin m → ℕ) (z : ℍ) : ℂ :=
  ∏ i, η (dilate L i • z : ℍ) ^ s i

private lemma etaPowers_even (r : Fin m → ℕ) :
    etaPowers L (fun i => 2 * r i) = etaProduct L r := by
  ext z
  simp only [etaPowers, etaProduct, etaSquare, pow_mul]

private lemma etaPowers_sq (s : Fin m → ℕ) :
    etaPowers L s * etaPowers L s = etaProduct L s := by
  ext z
  simp only [Pi.mul_apply, etaPowers, etaProduct, etaSquare, ← pow_two, ← Finset.prod_pow,
    ← pow_mul, Nat.mul_comm]

private lemma etaPowers_eq (s : Fin m → ℕ) (hs : 24 ∣ ∑ i, L.level i * s i) (z : ℍ) :
    etaPowers L s z = 𝕢 (z : ℂ) ^ ((∑ i, L.level i * s i) / 24) *
      ∏ i, eulerFunction (𝕢 (z : ℂ) ^ L.level i) ^ s i := by
  have h (i : Fin m) : ‖𝕢 (z : ℂ) ^ L.level i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Function.Periodic.norm_qParam_lt_one one_pos z.2)
      (L.level_pos i).ne'
  have he (i : Fin m) : η (dilate L i • z : ℍ) =
      Function.Periodic.qParam 24 (dilate L i • z : ℍ) *
        eulerFunction (𝕢 (z : ℂ) ^ L.level i) := by
    rw [ModularForm.eta, eulerFunction_eq_tprod (h i)]
    simp only [eta_q, dilate, qParam_heckeDiagMatrix_smul (L.level_pos i).ne']
  simp only [etaPowers, he, mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp only [Function.Periodic.qParam, ofReal_ofNat, ofReal_one, div_one, dilate_apply,
    ← exp_nat_mul, ← exp_sum]
  congr 1
  have ht : ((↑((∑ i, L.level i * s i) / 24) : ℂ)) * 24 = ∑ i, (L.level i : ℂ) * s i := by
    exact_mod_cast Nat.div_mul_cancel hs
  calc
    _ = (2 * π * I * z / 24) * ∑ i, (L.level i : ℂ) * s i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← ht]; ring

private lemma etaSeries_spec (s : Fin m → ℕ) (hs : 24 ∣ ∑ i, L.level i * s i) :
    HasQSeries (etaSeries L s) (etaPowers L s) := by
  have hh := (HasQSeries.monomial ((∑ i, L.level i * s i) / 24) 1).mul
    (HasQSeries.prod Finset.univ (fun i _ => (eulerSeries_spec L i).pow (s i)))
  convert hh using 1
  · simp [etaSeries]
  · ext z
    simp only [etaPowers_eq L s hs, Pi.mul_apply, one_mul, Finset.prod_apply, Pi.pow_apply]

-- Include the weight-32, level-40 Sturm bound (degree 192).
private def cutoff : ℕ := 193

private lemma eisensteinBase_coeff (n : ℕ) :
    eisensteinBase.coeff n = eisensteinCoefficient n := by
  by_cases h : n = 0 <;> simp [eisensteinBase, eisensteinCoefficient_eq, h]

section CoefficientComputation

variable {R : Type*} [CommRing R]

private def eisensteinApprox (x : R) : R :=
  ∑ i, (wts i : R) * ∑ n ∈ Finset.range (cutoff / L.level i + 1),
    (eisensteinCoefficient n : R) * cutMonomial cutoff x (L.level i * n)

end CoefficientComputation

private lemma pentagonal_small {k : ℤ} (h : pentagonal k < cutoff) :
    -11 ≤ k ∧ k ≤ 11 := by
  constructor
  · by_contra! hk
    have hmono := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic 0 from by simpa using (show k ≤ 0 by omega))
      (show (-12 : ℤ) ∈ Set.Iic 0 from by decide) (show k ≤ -12 by omega)
    exact (not_le_of_gt h)
      ((by norm_num [cutoff, pentagonal_def] : cutoff ≤ pentagonal (-12)).trans hmono)
  · by_contra! hk
    have hmono := pentagonal_strictMonoOn.monotoneOn
      (show (12 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici 0 from by simpa using (show 0 ≤ k by omega)) (show 12 ≤ k by omega)
    exact (not_le_of_gt h)
      ((by norm_num [cutoff, pentagonal_def] : cutoff ≤ pentagonal 12).trans hmono)

private lemma eisensteinApprox_coeff {n : ℕ} (hn : n < cutoff) :
    (eisensteinApprox L wts 𝐗).coeff n = (eisensteinSeries L wts).coeff n := by
  simp only [eisensteinApprox, eisensteinSeries, map_sum, PowerSeries.coeff_intCast_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_expand, eisensteinBase_coeff, eCoeff]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [coeff_cutMonomial hn, mul_ite, mul_one, mul_zero]
  by_cases hd : L.level i ∣ n
  · rw [ite_eq_left hd, Finset.sum_eq_single_of_mem (n / L.level i) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hn.le)))]
    · simp [Nat.mul_div_cancel' hd]
    · intro j _ hj
      have he : n ≠ L.level i * j := by
        intro h
        apply hj
        rw [h, Nat.mul_div_cancel_left _ (L.level_pos i)]
      rw [ite_eq_right he]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => hd ⟨j, hj⟩

private lemma CoeffBound.prod {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℤ) (b : ι → ℤ)
    (h : ∀ i ∈ s, CoeffBound cutoff (p i) (b i)) :
    CoeffBound cutoff (∏ i ∈ s, p i) ((cutoff : ℤ) ^ s.card * ∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffBound.X_pow (L := cutoff) 0
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self ..)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, mul_assoc,
      mul_comm, mul_left_comm] using h1.mul h2

private lemma eisensteinCoefficient_bdd {n : ℕ} (hn : n ≤ cutoff) :
    |eisensteinCoefficient n| ≤ 1000000 := by
  have hc : (σ 1 n : ℕ) ≤ 193 ^ 2 := (ArithmeticFunction.sigma_le_pow_succ 1 n).trans
    (Nat.pow_le_pow_left hn 2)
  have hc' : ((σ 1 n : ℕ) : ℤ) ≤ 37249 := by exact_mod_cast hc
  by_cases h : n = 0
  · norm_num [eisensteinCoefficient, h]
  · rw [eisensteinCoefficient_eq, ite_eq_right h, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    norm_num
    omega

private lemma eisensteinApprox_bdd (hm : m ≤ 12) (hw : ∀ i, |wts i| ≤ 60) :
    CoeffBound cutoff (eisensteinApprox L wts (Polynomial.X : Polynomial ℤ)) 140000000000 := by
  unfold eisensteinApprox
  refine (CoeffBound.sum Finset.univ _ 11640000000 (fun i _ => ?_)).weaken (by
    simp only [Finset.card_univ, Fintype.card_fin]; omega)
  have h1 : cutoff / L.level i + 1 ≤ 194 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have h2 : |wts i| ≤ 60 := hw i
  refine ((CoeffBound.sum (Finset.range (cutoff / L.level i + 1)) _ 1000000 (fun n hn => ?_)).scale
    (wts i)).weaken ?_
  · have hn' := Finset.mem_range.mp hn
    exact ((cutMonomial_bdd cutoff (L.level i * n)).scale (eisensteinCoefficient n)).weaken (by
      simpa only [mul_one] using eisensteinCoefficient_bdd (n := n) (by
        have := Nat.div_le_self cutoff (L.level i)
        omega))
  · simp only [Finset.card_range]
    have h1' : ((cutoff / L.level i + 1 : ℕ) : ℤ) ≤ 194 := by exact_mod_cast h1
    nlinarith [mul_le_mul h2 h1' (Int.natCast_nonneg _) (by decide : (0 : ℤ) ≤ 60)]

private def etaBound (r : Fin m → ℕ) : ℤ :=
  (cutoff : ℤ) ^ m * ∏ i, ((cutoff : ℤ) * 23) ^ r i

private lemma etaApprox_bdd (r : Fin m → ℕ) :
    CoeffBound cutoff (∏ i, eulerApprox cutoff 11 (Polynomial.X : Polynomial ℤ) (L.level i) ^ r i)
      (etaBound (m := m) r) := by
  simpa only [etaBound, Finset.card_univ, Fintype.card_fin,
    show (2 : ℤ) * (↑(11 : ℕ)) + 1 = 23 by decide] using
    CoeffBound.prod Finset.univ _ _ fun i _ => (eulerApprox_bdd cutoff 11 (L.level i)).pow (r i)

private noncomputable def truncIdeal : Ideal (PowerSeries ℂ) := Ideal.span {𝐗 ^ cutoff}

private lemma trunc_eq {p q : PowerSeries ℂ} :
    Ideal.Quotient.mk truncIdeal p = Ideal.Quotient.mk truncIdeal q ↔
      ∀ n < cutoff, p.coeff n = q.coeff n := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

/-- For `q = exp(2πiz)` of norm less than one and `z` in the upper half-plane,
if `24 ∣ ∑ Lᵢ sᵢ`, then the eta product equals `q^((∑ Lᵢ sᵢ)/24) · ∏ f_{Lᵢ}^sᵢ`
where `fₖ = ∏_{m ≥ 1} (1 - q^(km))`. -/
public lemma etaPowers_at (s : Fin m → ℕ) (hs : 24 ∣ ∑ i, L.level i * s i)
    (z : ℍ) {q : ℂ} (hQ : 𝕢 (z : ℂ) = q) (hq : ‖q‖ < 1) :
    etaPowers L s z = q ^ ((∑ i, L.level i * s i) / 24) * ∏ i, (𝔣 (q ^ L.level i)) ^ s i := by
  rw [etaPowers_eq L s hs z, hQ]
  have hn (i : Fin m) : ‖q ^ L.level i‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (L.level_pos i).ne'
  simp_rw [← QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hn _)]

/-! ### Comparing small-weight eta identities by integer arithmetic

Products, sums and differences can be assembled before the packed integer equality
is checked. No numerical approximation is involved.
-/

/-- The eta product has no zeros in the upper half-plane. -/
public theorem etaPowers_ne_zero (s : Fin m → ℕ) (z : ℍ) : etaPowers L s z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (eta_ne_zero (dilate L i • z : ℍ).2)

/-- The square of a product of eta powers is the product with doubled exponents. -/
public theorem etaPowers_mul_self (s : Fin m → ℕ) :
    etaPowers L s * etaPowers L s = etaPowers L (fun i => 2 * s i) := by
  rw [etaPowers_sq, etaPowers_even]

/-- For positive divisors `Lᵢ` of a level `N` divisible by four, if `∑ rᵢ` is even and
the sums of the natural exponents `rᵢ` weighted by `Lᵢ` and by `N/Lᵢ`
are multiples of 12, the product of `η(Lᵢ z)^(2rᵢ)` is a form of weight `∑ rᵢ` on `Γ₀(N)`. -/
public theorem etaPowers_modular (r : Fin m → ℕ) (w : ℤ) (hw : ((∑ i, r i : ℕ) : ℤ) = w)
    (hT : 12 ∣ ∑ i, L.level i * r i) (hS : 12 ∣ ∑ i, N / L.level i * r i)
    (hW : 2 ∣ ∑ i, r i) :
    ∃ f : ModularForm (CongruenceSubgroup.Gamma0 N) w, ⇑f = etaPowers L (fun i => 2 * r i) :=
  ⟨etaForm L r w hw hT hS hW, (etaPowers_even L r).symm⟩

/-- For `∑ wᵢ/Lᵢ = 0`, the balanced Eisenstein form at `z` equals `∑ wᵢ P(q^Lᵢ)`
with `P(x) = 1 - 24 ∑_{n ≥ 1} n xⁿ / (1 - xⁿ)` and `q = exp(2πiz)`. -/
public theorem eisensteinForm_apply (z : ℍ) :
    eisensteinForm L wts hsumZero z = ∑ i, (wts i : ℂ) * 𝐏 (𝕢 (z : ℂ) ^ L.level i) := by
  change (∑ i, eWeight L wts i • eAt L i) z = _
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul, eWeight, eAt_apply, ← lambert_eq_e2, dilate,
    qParam_heckeDiagMatrix_smul (L.level_pos i).ne', eCoeff]
  have hd : (L.level i : ℂ) ≠ 0 := by exact_mod_cast (L.level_pos i).ne'
  field_simp

private noncomputable def liftSeries : Polynomial ℤ →+* PowerSeries ℂ :=
  (PowerSeries.map (Int.castRingHom ℂ)).comp Polynomial.coeToPowerSeries.ringHom

private noncomputable def reduceSeries := Ideal.Quotient.mk truncIdeal

/-- `HasPack f v b` means that `f` has a convergent unit-period q-series whose first 193
coefficients agree with an integer polynomial having those coefficients bounded in absolute
value by `b` and taking the value `v` at `2^768`. -/
public def HasPack (f : ℍ → ℂ) (v b : ℤ) : Prop :=
  ∃ (P : PowerSeries ℂ) (p : Polynomial ℤ), HasQSeries P f ∧ CoeffBound cutoff p b ∧
    reduceSeries (liftSeries p) = reduceSeries P ∧ p.eval (2 ^ 768) = v

variable {f g : ℍ → ℂ} {v u b a : ℤ}

/-- Packed certificates add, with the sum of the coefficient bounds. -/
public theorem HasPack.add (hf : HasPack f v b) (hg : HasPack g u a) :
    HasPack (f + g) (v + u) (b + a) := by
  obtain ⟨P, p, hP, hp, h, e⟩ := hf
  obtain ⟨Q, q, hQ, hq, j, d⟩ := hg
  exact ⟨_, _, hP.add hQ, hp.add hq, by rw [map_add, map_add, map_add, h, j], by
    rw [Polynomial.eval_add, e, d]⟩

/-- Packed certificates subtract, with the sum of the coefficient bounds. -/
public theorem HasPack.sub (hf : HasPack f v b) (hg : HasPack g u a) :
    HasPack (f - g) (v - u) (b + a) := by
  obtain ⟨P, p, hP, hp, h, e⟩ := hf
  obtain ⟨Q, q, hQ, hq, j, d⟩ := hg
  exact ⟨_, _, hP.sub hQ, hp.sub hq, by rw [map_sub, map_sub, map_sub, h, j], by
    rw [Polynomial.eval_sub, e, d]⟩

/-- Multiplying packed certificates with values `v, u` and bounds `b, a` gives a certificate
for the product with value `v u` and bound `193 b a`. -/
public theorem HasPack.mul (hf : HasPack f v b) (hg : HasPack g u a) :
    HasPack (f * g) (v * u) (193 * (b * a)) := by
  obtain ⟨P, p, hP, hp, h, e⟩ := hf
  obtain ⟨Q, q, hQ, hq, j, d⟩ := hg
  exact ⟨_, _, hP.mul hQ, hp.mul hq, by rw [map_mul, map_mul, map_mul, h, j], by
    rw [Polynomial.eval_mul, e, d]⟩

/-- Scaling a packed certificate by an integer scales the bound by its absolute value. -/
public theorem HasPack.scale (c : ℤ) (hf : HasPack f v b) :
    HasPack ((c : ℂ) • f) (c * v) (|c| * b) := by
  obtain ⟨P, p, hP, hp, h, e⟩ := hf
  exact ⟨_, _, hP.smul c, hp.scale c, by simp only [map_mul, map_intCast, h], by
    rw [Polynomial.eval_mul, e, Polynomial.eval_intCast, Int.cast_id]⟩

/-- Value at `2^768` of the product of Euler polynomials with exponents `sᵢ`,
multiplied by the monomial of degree `⌊(∑ Lᵢ sᵢ) / 24⌋`.
Each Euler factor keeps the pentagonal terms of degrees below 193 for indices `-11` to `11`. -/
@[expose] public def packedEta (s : Fin m → ℕ) : ℤ :=
  let x : ℤ := 2 ^ 768
  x ^ ((∑ i, L.level i * s i) / 24) * ∏ i,
    (∑ j ∈ Finset.range 23, let k : ℤ := (j : ℤ) - 11
      let d := L.level i * (k * (3 * k - 1) / 2).toNat
      (-1 : ℤ) ^ k.natAbs * (if d < 193 then x ^ d else 0)) ^ s i

/-- The eta product admits the packed Euler-product certificate when its leading q-power
is integral, with coefficient bound `193^(m+1) · (193 · 23)^(∑ sᵢ)`. -/
public theorem hasPack_eta (s : Fin m → ℕ) (hs : 24 ∣ ∑ i, L.level i * s i) :
    HasPack (etaPowers L s) (packedEta L s) (193 * (193 ^ m * ∏ i, (193 * 23 : ℤ) ^ s i)) := by
  let t := (∑ i, L.level i * s i) / 24
  have bound := (CoeffBound.X_pow (L := cutoff) t).mul (etaApprox_bdd L s)
  rw [one_mul] at bound
  refine ⟨_, _, etaSeries_spec L s hs, bound, ?_, ?_⟩
  · have he (i : Fin m) :
        reduceSeries (eulerApprox cutoff 11 𝐗 (L.level i)) = reduceSeries (eulerSeries L i) :=
      trunc_eq.mpr fun _ hn => eulerApprox_coeff (L.level_pos i).ne' pentagonal_small hn
    have hx : liftSeries Polynomial.X = 𝐗 := by simp [liftSeries]
    have hm (i : Fin m) : liftSeries (eulerApprox cutoff 11 Polynomial.X (L.level i)) =
        eulerApprox cutoff 11 𝐗 (L.level i) := by
      simp only [eulerApprox, cutMonomial, map_sum, map_mul, map_pow, map_neg, map_one,
        apply_ite liftSeries, hx, map_zero]
    simp only [etaSeries, t, map_mul, map_pow, map_prod, hm, he, hx]
  · let e := Polynomial.evalRingHom (2 ^ 768 : ℤ)
    have ex : e Polynomial.X = 2 ^ 768 := Polynomial.eval_X
    have hc (d : ℕ) : e (cutMonomial cutoff Polynomial.X d) = cutMonomial cutoff (2 ^ 768) d := by
      unfold cutMonomial
      split <;> simp only [map_zero, map_pow, ex]
    change e _ = _
    simp only [eulerApprox, map_mul, map_pow, map_prod, map_sum, map_neg, map_one, hc, ex]
    rfl

/-- Packed value at `2^768` of the weighted sum of dilated `E₂` series, retaining degrees
below 193 in each summand. -/
@[expose] public def packedEisenstein : ℤ :=
  ∑ i, wts i * ∑ n ∈ Finset.range (193 / L.level i + 1),
    (if n = 0 then 1 else -24 * ((σ 1 n : ℕ) : ℤ)) *
      (if L.level i * n < 193 then (2 ^ 768 : ℤ) ^ (L.level i * n) else 0)

/-- For at most twelve terms with `∑ wᵢ/Lᵢ = 0` and `|wᵢ| ≤ 60`, the balanced
Eisenstein form has packed value `packedEisenstein L wts` and bound `140000000000`. -/
public theorem hasPack_eisenstein (hm : m ≤ 12) (hw : ∀ i, |wts i| ≤ 60) :
    HasPack (eisensteinForm L wts hsumZero) (packedEisenstein L wts) 140000000000 := by
  refine ⟨_, _, eisensteinSeries_spec L wts hsumZero, eisensteinApprox_bdd L wts hm hw, ?_, ?_⟩
  · have hx : liftSeries Polynomial.X = 𝐗 := by simp [liftSeries]
    have he : liftSeries (eisensteinApprox L wts Polynomial.X) = eisensteinApprox L wts 𝐗 := by
      simp only [eisensteinApprox, cutMonomial, map_sum, map_mul, map_intCast,
        apply_ite liftSeries, map_pow, hx, map_zero]
    rw [he]
    exact trunc_eq.mpr fun _ hn => eisensteinApprox_coeff L wts hn
  · let e := Polynomial.evalRingHom (2 ^ 768 : ℤ)
    have ex : e Polynomial.X = 2 ^ 768 := Polynomial.eval_X
    have hc (d : ℕ) : e (cutMonomial cutoff Polynomial.X d) = cutMonomial cutoff (2 ^ 768) d := by
      unfold cutMonomial
      split <;> simp only [map_zero, map_pow, ex]
    change e _ = _
    simp only [eisensteinApprox, map_sum, map_mul, map_intCast, hc, Int.cast_id,
      eisensteinCoefficient_eq]
    rfl

private lemma packed_dvd (hf : HasPack f v b) (hb : b < 2 ^ 768)
    (hv : v % (2 ^ 768) ^ 193 = 0) : ∃ P, HasQSeries P f ∧ 𝐗 ^ cutoff ∣ P := by
  obtain ⟨P, p, hP, hp, h, e⟩ := hf
  have hz := polynomial_coeff_eq_zero_of_eval_dvd (2 ^ 768) (pow_pos (by decide) _) cutoff p
    (by rw [e]; exact Int.dvd_of_emod_eq_zero hv) fun i hi => (hp i hi).trans_lt hb
  refine ⟨P, hP, PowerSeries.X_pow_dvd_iff.mpr fun i hi => ?_⟩
  rw [← trunc_eq.mp h i hi]
  simp only [liftSeries, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    PowerSeries.coeff_map, Polynomial.coeff_coe, hz i hi, map_zero]

private lemma zero_series [NeZero N] {k : ℤ} {P : PowerSeries ℂ}
    (hP : HasQSeries P f) (hd : 𝐗 ^ cutoff ∣ P)
    (hm : ∃ F : ModularForm (CongruenceSubgroup.Gamma0 N) k, ⇑F = f)
    (hk : (k * ((CongruenceSubgroup.Gamma0 N).index : ℤ)).toNat < 12 * 193) : P = 0 := by
  obtain ⟨F, rfl⟩ := hm
  have hper : (1 : ℝ) ∈
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [CongruenceSubgroup.strictPeriods_Gamma0]
  have he := ModularFormClass.qExpansion_coeff_unique (f := F) (c := fun n => P.coeff n)
    one_pos hper (fun z => by simpa only [smul_eq_mul] using hP z)
  have hF : F = 0 := by
    apply ModularForm.sturm_bound_Gamma0 N
    intro i hi
    rw [← he i]
    exact PowerSeries.X_pow_dvd_iff.mp hd i (by unfold cutoff; omega)
  ext i
  rw [he i, hF]
  simp [qExpansion_zero]

/-- A form on `Γ₀(N)` with `N ≠ 0` and Sturm bound below 193 vanishes if its packed
integer is divisible by `(2^768)^193` and the coefficient bound is below `2^768`. -/
public theorem HasPack.zero [NeZero N] {k : ℤ} (hf : HasPack f v b)
    (hm : ∃ F : ModularForm (CongruenceSubgroup.Gamma0 N) k, ⇑F = f)
    (hk : (k * ((CongruenceSubgroup.Gamma0 N).index : ℤ)).toNat < 12 * 193)
    (hb : b < 2 ^ 768) (hv : v % (2 ^ 768) ^ 193 = 0) : f = 0 := by
  obtain ⟨P, hP, hd⟩ := packed_dvd hf hb hv
  rw [zero_series hP hd hm hk] at hP
  ext z
  simpa using (hP z).tsum_eq.symm

/-- Suppose `f² - g²` is a form on `Γ₀(N)` with `N ≠ 0` and Sturm bound below 193.
For packed certificates of `f` and `g` with sum of bounds below `2^768`, if the packed
values are equal but not opposite modulo `(2^768)^193`, then `f = g`. -/
public theorem HasPack.eq_of_square [NeZero N] {k : ℤ} (hf : HasPack f v b) (hg : HasPack g u a)
    (hm : ∃ F : ModularForm (CongruenceSubgroup.Gamma0 N) k, ⇑F = f * f - g * g)
    (hk : (k * ((CongruenceSubgroup.Gamma0 N).index : ℤ)).toNat < 12 * 193)
    (hb : b + a < 2 ^ 768)
    (hv : (v - u) % (2 ^ 768) ^ 193 = 0 ∧ (v + u) % (2 ^ 768) ^ 193 ≠ 0) : f = g := by
  obtain ⟨P, hP, hd⟩ := packed_dvd (hf.sub hg) hb hv.1
  obtain ⟨Q, q, hQ, _, he, hq⟩ := hf.add hg
  rw [show f * f - g * g = (f - g) * (f + g) by ring] at hm
  rcases mul_eq_zero.mp (zero_series (hP.mul hQ) (dvd_mul_of_dvd_left hd _) hm hk) with h | h
  · rw [h] at hP
    apply sub_eq_zero.mp
    ext z
    simpa using (hP z).tsum_eq.symm
  -- A zero sum would force the packed values to be opposite.
  · exfalso
    apply hv.2
    have hdiv : Polynomial.X ^ cutoff ∣ q := by
      apply Polynomial.X_pow_dvd_iff.mpr
      intro i hi
      have hcoeff := trunc_eq.mp he i hi
      rw [h] at hcoeff
      simpa [liftSeries] using hcoeff
    have hdq := Polynomial.eval_dvd (x := (2 ^ 768 : ℤ)) hdiv
    rw [Polynomial.eval_pow, Polynomial.eval_X, hq] at hdq
    exact Int.emod_eq_zero_of_dvd hdq

end EtaProducts

end MetaMathlibExt
