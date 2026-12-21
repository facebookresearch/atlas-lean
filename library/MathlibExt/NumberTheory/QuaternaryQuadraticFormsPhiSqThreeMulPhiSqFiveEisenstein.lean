/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
public import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import MathlibExt.NumberTheory.ModularForms.OldForms
import MathlibExt.NumberTheory.ModularForms.Gamma0Index
import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import MathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Eisenstein-series formula for `φ(q³)²φ(q⁵)²`

* `MetaMathlibExt.phi_sq_three_mul_phi_sq_five_eisenstein`
-/

open scoped MatrixGroups ModularForm Real UpperHalfPlane BigOperators Manifold
open Complex Matrix.SpecialLinearGroup ModularGroup ModularForm
open UpperHalfPlane hiding I

open scoped ArithmeticFunction.sigma

namespace MetaMathlibExt

@[expose] public section

/-- `f_k = (x;x)_∞` at `x = q^k`. -/
local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
/-- Ramanujan's `φ(x) = f(x,x) = ∑_{n ∈ ℤ} x^{n²}`. -/
local notation "φ" x:max => ramanujanThetaRaw x x
/-- The weight-two Eisenstein series `P(x) = 1 - 24 ∑_{m ≥ 1} m x^m / (1 - x^m)`. -/
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

local notation "𝕢" => Function.Periodic.qParam 1
local notation "𝐗" => (PowerSeries.X : PowerSeries ℂ)
local notation "𝐂" => (PowerSeries.C : ℂ →+* PowerSeries ℂ)

section Helpers

-- The two components of the eta-squared multiplier are determined by
-- the reductions of the matrix modulo 3 and modulo 4.
private def phase3 (a b c d : ZMod 3) : ZMod 3 :=
  if a = 0 then c * (d + a) else a * (b - c)

private def phase4 (a b c d : ZMod 4) : ZMod 4 :=
  if a = 1 ∨ a = -1 then a * (b - c) + (a - 1) else c * (d + a + 1)

private lemma phase3_mulT : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    phase3 a (a + b) c (c + d) = phase3 a b c d + 1 := by decide

private lemma phase3_mulS : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    phase3 b (-a) d (-c) = phase3 a b c d := by decide

private lemma phase4_mulT : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    phase4 a (a + b) c (c + d) = phase4 a b c d + 1 := by decide

private lemma phase4_mulS : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    phase4 b (-a) d (-c) = phase4 a b c d + 1 := by decide

private def phase (γ : SL(2, ℤ)) : ZMod 3 × ZMod 4 :=
  (phase3 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1), phase4 (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1))

private lemma phase_one : phase 1 = 0 := by
  norm_num [phase, phase3, phase4]

private lemma phase_T (γ : SL(2, ℤ)) : phase (γ * T) = phase γ + (1, 1) := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  have h3 := congrArg (fun x : ℤ => (x : ZMod 3)) hd
  have h4 := congrArg (fun x : ℤ => (x : ZMod 4)) hd
  push_cast at h3 h4
  exact Prod.ext
    (by simpa [phase, T, Matrix.mul_apply, Fin.sum_univ_two] using phase3_mulT _ _ _ _ h3)
    (by simpa [phase, T, Matrix.mul_apply, Fin.sum_univ_two] using phase4_mulT _ _ _ _ h4)

private lemma phase_S (γ : SL(2, ℤ)) : phase (γ * S) = phase γ + (0, 1) := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  have h3 := congrArg (fun x : ℤ => (x : ZMod 3)) hd
  have h4 := congrArg (fun x : ℤ => (x : ZMod 4)) hd
  push_cast at h3 h4
  exact Prod.ext
    (by simpa [phase, S, Matrix.mul_apply, Fin.sum_univ_two] using phase3_mulS _ _ _ _ h3)
    (by simpa [phase, S, Matrix.mul_apply, Fin.sum_univ_two] using phase4_mulS _ _ _ _ h4)

private lemma phase_mul (γ δ : SL(2, ℤ)) : phase (γ * δ) = phase γ + phase δ := by
  have hδ : δ ∈ Subgroup.closure {S, T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction hδ using Subgroup.closure_induction_right with
  | one => simp [phase_one]
  | mul_right a _ b hbmem hb =>
    rcases (by simpa using hbmem : b = S ∨ b = T) with rfl | rfl
    · rw [← mul_assoc, phase_S, phase_S, hb, add_assoc]
    · rw [← mul_assoc, phase_T, phase_T, hb, add_assoc]
  | mul_inv_cancel a _ b hbmem hb =>
    rcases (by simpa using hbmem : b = S ∨ b = T) with rfl | rfl
    · apply add_right_cancel (b := (0, 1))
      rw [← phase_S, mul_assoc, inv_mul_cancel_right,
        add_assoc, ← phase_S, inv_mul_cancel_right]
      exact hb
    · apply add_right_cancel (b := (1, 1))
      rw [← phase_T, mul_assoc, inv_mul_cancel_right,
        add_assoc, ← phase_T, inv_mul_cancel_right]
      exact hb

private noncomputable def multiplier (x : ZMod 3 × ZMod 4) : ℂ :=
  ZMod.stdAddChar x.1 * ZMod.stdAddChar (-x.2)

private lemma multiplier_zero : multiplier 0 = 1 := by simp [multiplier]

private lemma multiplier_add (x y : ZMod 3 × ZMod 4) :
    multiplier (x + y) = multiplier x * multiplier y := by
  simp only [multiplier, Prod.fst_add, Prod.snd_add, neg_add,
    AddChar.map_add_eq_mul]
  ring

private lemma multiplier_T : multiplier (1, 1) = exp (π * I / 6) := by
  simp only [multiplier]
  rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) by rfl,
      show -(1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by simp,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← exp_add]
  congr 1
  push_cast
  ring

private lemma multiplier_S : multiplier (0, 1) = -I := by
  simp only [multiplier, AddChar.map_zero_eq_one, one_mul]
  rw [show -(1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by simp, ZMod.stdAddChar_coe]
  norm_num only [Int.cast_ofNat]
  rw [show 2 * π * I * (-1 : ℂ) / 4 = -(π / 2 * I) by ring, exp_neg]
  simp [exp_pi_div_two_mul_I, inv_I]

private noncomputable def etaSquare (z : ℍ) : ℂ := η z ^ 2

private lemma etaSquare_T : etaSquare ∣[(1 : ℤ)] T = multiplier (phase T) • etaSquare := by
  ext z
  have h := phase_T 1
  rw [one_mul, phase_one, zero_add] at h
  rw [h, multiplier_T]
  simp only [SL_slash_apply, modular_T_smul, coe_vadd, Complex.ofReal_one,
    Pi.smul_apply, smul_eq_mul, etaSquare, ModularForm.eta]
  have hdenom : denom T z = 1 := by simp [ModularGroup.denom_apply, T]
  rw [hdenom, one_zpow, mul_one, add_comm (1 : ℂ), show Function.Periodic.qParam 24 ((z : ℂ) + 1) =
    exp (π * I / 12) * Function.Periodic.qParam 24 z by
      simp only [Function.Periodic.qParam, ofReal_ofNat]
      rw [show 2 * π * I * ((z : ℂ) + 1) / 24 = π * I / 12 + 2 * π * I * z / 24 by ring]
      rw [exp_add]]
  have hper : Function.Periodic (Function.Periodic.qParam 1 : ℂ → ℂ) 1 := by
    intro z
    simp [Function.Periodic.qParam, mul_add, exp_add]
  simp only [eta_q, show ∀ w, Function.Periodic.qParam 1 (w + 1) =
    Function.Periodic.qParam 1 w from hper, mul_pow, ← exp_nat_mul]
  push_cast
  ring_nf

private lemma etaSquare_S : etaSquare ∣[(1 : ℤ)] S = multiplier (phase S) • etaSquare := by
  ext z
  have h := phase_S 1
  rw [one_mul, phase_one, zero_add] at h
  rw [h, multiplier_S]
  simp only [SL_slash_apply, ModularGroup.denom_S, zpow_neg_one, modular_S_smul,
    Pi.smul_apply, smul_eq_mul, etaSquare]
  have he := eta_comp_eq_csqrt_I_inv z.2
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, neg_div, one_div] at he
  rw [inv_neg, he]
  have hs (w : ℂ) : w.sqrt ^ 2 = w := by
    exact Complex.cpow_nat_inv_pow w two_ne_zero
  rw [mul_pow, mul_pow, inv_pow, hs, hs, inv_I]
  field_simp [z.ne_zero]

private lemma etaSquare_slash (γ : SL(2, ℤ)) :
    etaSquare ∣[(1 : ℤ)] γ = multiplier (phase γ) • etaSquare := by
  have hγ : γ ∈ Subgroup.closure {S, T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction hγ using Subgroup.closure_induction with
  | mem a ha =>
    rcases (by simpa using ha : a = S ∨ a = T) with rfl | rfl
    · exact etaSquare_S
    · exact etaSquare_T
  | one => simp [phase_one, multiplier_zero, SlashAction.slash_one]
  | mul a b _ _ ha hb =>
    rw [SlashAction.slash_mul, ha, phase_mul, multiplier_add, SL_smul_slash, hb, smul_smul]
  | inv a _ ha =>
    have h := congrArg (fun f : ℍ → ℂ => f ∣[(1 : ℤ)] a⁻¹) ha
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one, SL_smul_slash] at h
    have hm : multiplier (phase a⁻¹) * multiplier (phase a) = 1 := by
      rw [← multiplier_add, ← phase_mul, inv_mul_cancel, phase_one, multiplier_zero]
    have h' := congrArg (multiplier (phase a⁻¹) • ·) h
    rwa [smul_smul, hm, one_smul, eq_comm] at h'

-- Rescale by the twelve positive divisors of 60.
private def level (i : Fin 12) : ℕ := ![1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60] i

private def colevel (i : Fin 12) : ℕ := 60 / level i

private lemma level_pos (i : Fin 12) : 0 < level i := by
  fin_cases i <;> decide

private lemma level_dvd (i : Fin 12) : level i ∣ 60 := by
  fin_cases i <;> decide

private noncomputable def dilate (i : Fin 12) : GL (Fin 2) ℝ := heckeDiagMatrix (level i)

private lemma dilate_apply (i : Fin 12) (z : ℍ) :
    ((dilate i • z : ℍ) : ℂ) = (level i : ℂ) * (z : ℂ) :=
  coe_heckeDiagMatrix_smul (level_pos i).ne' z

private def rescale (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) : SL(2, ℤ) :=
  ⟨!![γ 0 0, (level i : ℤ) * γ 0 1; ((colevel i : ℕ) : ℤ) * k, γ 1 1], by
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    have hm : (level i : ℤ) * ((colevel i : ℕ) : ℤ) = 60 := by
      exact_mod_cast (Nat.mul_div_cancel' (level_dvd i) : level i * colevel i = 60)
    rw [hc] at hdet
    rw [Matrix.det_fin_two_of]
    linear_combination hdet - γ 0 1 * k * hm⟩

private lemma rescale_denom (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) (z : ℍ) :
    denom (rescale i γ k hc) ((dilate i • z : ℍ) : ℂ) = denom γ z := by
  have hm : (level i : ℂ) * ((colevel i : ℕ) : ℂ) = 60 := by
    exact_mod_cast (Nat.mul_div_cancel' (level_dvd i) : level i * colevel i = 60)
  rw [ModularGroup.denom_apply, ModularGroup.denom_apply, dilate_apply, hc]
  change (↑(((colevel i : ℕ) : ℤ) * k) : ℂ) * (↑(level i) * z) + ↑(γ 1 1) =
    ↑(60 * k : ℤ) * z + ↑(γ 1 1)
  push_cast
  linear_combination (k : ℂ) * (z : ℂ) * hm

private lemma rescale_smul (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) (z : ℍ) :
    rescale i γ k hc • (dilate i • z) = dilate i • (γ • z) := by
  apply UpperHalfPlane.ext
  rw [dilate_apply, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  change ((γ 0 0 : ℂ) * ((dilate i • z : ℍ) : ℂ) + ↑((level i : ℤ) * γ 0 1)) /
    denom (rescale i γ k hc) ((dilate i • z : ℍ) : ℂ) =
    (level i : ℂ) * (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / denom γ z)
  rw [rescale_denom, dilate_apply]
  push_cast
  ring

private lemma mod4_first (γ : SL(2, ℤ)) {k : ℤ} (hc : γ 1 0 = 60 * k) :
    (γ 0 0 : ZMod 4) = 1 ∨ (γ 0 0 : ZMod 4) = -1 := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact γ.2
  have hdet4 := congrArg (fun n : ℤ => (n : ZMod 4)) hdet
  rw [hc] at hdet4
  push_cast at hdet4
  rw [show (60 : ZMod 4) = 0 by decide, zero_mul, mul_zero, sub_zero] at hdet4
  exact (by decide : ∀ a d : ZMod 4, a * d = 1 → a = 1 ∨ a = -1) _ _ hdet4

private lemma phase_rescale_snd (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) :
    (phase (rescale i γ k hc)).2 =
      (γ 0 0 : ZMod 4) * ((level i : ZMod 4) * (γ 0 1 : ZMod 4) -
        ((colevel i : ℕ) : ZMod 4) * (k : ZMod 4)) + ((γ 0 0 : ZMod 4) - 1) := by
  change phase4 (γ 0 0) (↑((level i : ℤ) * γ 0 1)) (↑(((colevel i : ℕ) : ℤ) * k))
    (γ 1 1) = _
  simp only [phase4, mod4_first γ hc, ite_true]
  push_cast
  rfl

private lemma multiplier_sum_pow (r : Fin 12 → ℕ) (p : Fin 12 → ZMod 3 × ZMod 4) :
    multiplier (∑ i, r i • p i) = ∏ i, multiplier (p i) ^ r i := by
  have hp (n : ℕ) (x : ZMod 3 × ZMod 4) : multiplier (n • x) = multiplier x ^ n := by
    induction n with
    | zero => simp [multiplier_zero]
    | succ n ih => rw [succ_nsmul, multiplier_add, ih, pow_succ]
  have h : ∀ s : Finset (Fin 12),
      multiplier (∑ i ∈ s, r i • p i) = ∏ i ∈ s, multiplier (p i) ^ r i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [multiplier_zero]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi, multiplier_add, hp, ih]
  exact h Finset.univ

private lemma phases_cancel (r : Fin 12 → ℕ) (γ : SL(2, ℤ)) (k : ℤ)
    (hc : γ 1 0 = 60 * k) (hT : 12 ∣ ∑ i, level i * r i)
    (hS : 12 ∣ ∑ i, (colevel i) * r i)
    (hW : 2 ∣ ∑ i, r i) :
    ∑ i, r i • phase (rescale i γ k hc) = 0 := by
  have castT (m : ℕ) (hm : m ∣ 12) : (↑(∑ i, level i * r i) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hm hT)
  have castS : (↑(∑ i, (colevel i) * r i) : ZMod 4) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (by decide : 4 ∣ 12) hS)
  have hW' : (↑(∑ i, r i) : ZMod 4) * ((γ 0 0 : ZMod 4) - 1) = 0 := by
    obtain ⟨x, hx⟩ := hW
    rw [hx, Nat.cast_mul]
    rcases mod4_first γ hc with ha | ha
    · simp [ha]
    · rw [ha, mul_comm, ← mul_assoc]
      have hz : (-(1 : ZMod 4) - 1) * ((2 : ℕ) : ZMod 4) = 0 := by decide
      rw [hz, zero_mul]
  apply Prod.ext
  · have ha : (γ 0 0 : ZMod 3) ≠ 0 := by
      have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact γ.2
      have hd' := congrArg (fun n : ℤ => (n : ZMod 3)) hd
      rw [hc] at hd'
      push_cast at hd'
      intro hz
      simp [hz, show (60 : ZMod 3) = 0 by decide] at hd'
    have hp (i : Fin 12) : (phase (rescale i γ k hc)).1 =
        (γ 0 0 : ZMod 3) * ((level i : ZMod 3) * (γ 0 1 : ZMod 3) -
          (colevel i : ZMod 3) * (k : ZMod 3)) := by
      change phase3 (γ 0 0) (↑((level i : ℤ) * γ 0 1))
        (↑(((colevel i : ℕ) : ℤ) * k)) (γ 1 1) = _
      simp only [phase3, ha, ite_false, Int.cast_mul, Int.cast_natCast]
    have ht := castT 3 (by decide)
    have hs : (↑(∑ i, colevel i * r i) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (by decide : 3 ∣ 12) hS)
    push_cast at ht hs
    simp only [Prod.fst_sum, nsmul_eq_mul, Prod.fst_mul, Prod.fst_natCast, hp, Prod.fst_zero]
    calc
      _ = (γ 0 0 : ZMod 3) * (((∑ i, (level i : ZMod 3) * (r i : ZMod 3))) *
          (γ 0 1 : ZMod 3) - ((∑ i, (colevel i : ZMod 3) * (r i : ZMod 3))) *
          (k : ZMod 3)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [ht, hs]; ring
  · have ht := castT 4 (by decide)
    push_cast at ht castS hW'
    simp only [Prod.snd_sum, nsmul_eq_mul, Prod.snd_mul, Prod.snd_natCast,
      phase_rescale_snd, Prod.snd_zero]
    calc
      _ = (γ 0 0 : ZMod 4) *
        (((∑ i, (level i : ZMod 4) * (r i : ZMod 4))) * (γ 0 1 : ZMod 4) -
         ((∑ i, ((colevel i : ℕ) : ZMod 4) * (r i : ZMod 4))) * (k : ZMod 4)) +
        (∑ i, (r i : ZMod 4)) * ((γ 0 0 : ZMod 4) - 1) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by rw [ht, castS, hW']; ring

-- The products only use nonnegative powers of eta squared. This lets
-- us verify boundedness at all cusps using the boundedness of Δ.
private noncomputable def etaProduct (r : Fin 12 → ℕ) (z : ℍ) : ℂ :=
  ∏ i, etaSquare (dilate i • z) ^ r i

private lemma etaProduct_slash (r : Fin 12 → ℕ) (hT : 12 ∣ ∑ i, level i * r i)
    (hS : 12 ∣ ∑ i, (colevel i) * r i) (hW : 2 ∣ ∑ i, r i)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 60) :
    etaProduct r ∣[((∑ i, r i : ℕ) : ℤ)] γ = etaProduct r := by
  have hc : (60 : ℤ) ∣ γ 1 0 := by
    have h := CongruenceSubgroup.Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  obtain ⟨k, hk⟩ := hc
  ext z
  rw [SL_slash_apply]
  have he (i : Fin 12) : etaSquare (dilate i • (γ • z)) =
      multiplier (phase (rescale i γ k hk)) * etaSquare (dilate i • z) * denom γ z := by
    have h := congrFun (etaSquare_slash (rescale i γ k hk)) (dilate i • z)
    rw [SL_slash_apply, rescale_smul, rescale_denom, zpow_neg_one, Pi.smul_apply,
      smul_eq_mul, mul_inv_eq_iff_eq_mul₀ (denom_ne_zero γ z)] at h
    exact h
  simp only [etaProduct, he, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
    zpow_neg, zpow_natCast,
    ← multiplier_sum_pow, phases_cancel r γ k hk hT hS hW, multiplier_zero, one_mul]
  have hprod : (∏ i, denom γ z ^ r i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (denom_ne_zero γ z)
  rw [mul_assoc, mul_inv_cancel₀ hprod, mul_one]

open Filter
open EisensteinSeries

private lemma dilate_rat (i : Fin 12) :
    (CuspForm.heckeDiagMatrixQ (level_pos i).ne').map (Rat.castHom ℝ) = dilate i := by
  apply Units.ext
  rw [dilate, val_heckeDiagMatrix (level_pos i).ne']
  unfold CuspForm.heckeDiagMatrixQ
  ext j k
  fin_cases j <;> fin_cases k <;> simp

private lemma bounded_dilate (i : Fin 12) (w : ℤ) {f : ℍ → ℂ}
    (hf : ∀ {c}, IsCusp c 𝒮ℒ → OnePoint.IsBoundedAt c f w)
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (f ∣[w] dilate i) w :=
  OnePoint.IsBoundedAt.smul_iff.mp
    (hf (CuspForm.isCusp_smul_of_rat hc _ (dilate_rat i)))

private noncomputable def etaAt (i : Fin 12) : ℍ → ℂ :=
  fun z => etaSquare (dilate i • z)

private lemma etaAt_holo (i : Fin 12) : MDiff (etaAt i) := by
  rw [show etaAt i = etaSquare ∣[(1 : ℤ)] dilate i by
    ext z; simp [dilate, slash_heckeDiagMatrix_apply _ (level_pos i).ne', etaAt]]
  apply MDifferentiable.slash
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : DifferentiableOn ℂ (fun z => η z ^ 2) upperHalfPlaneSet :=
    fun z hz => ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 2).differentiableWithinAt
  exact h.congr (fun z hz => by simp [etaSquare, ofComplex_apply_of_im_pos hz])

private lemma etaAt_bdd (i : Fin 12) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (etaAt i) 1 := by
  have hΔ := bounded_dilate i 12 (f := ModularForm.discriminant)
    (fun {d} hd => ModularFormClass.bdd_at_cusps CuspForm.discriminant hd) hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ hγ
  have hb := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp hΔ γ hγ
  have he : (etaAt i) ^ 12 = ((level i : ℂ) ^ 11)⁻¹ •
      (ModularForm.discriminant ∣[(12 : ℤ)] dilate i) := by
    ext z
    simp only [etaAt, etaSquare, Pi.pow_apply, Pi.smul_apply,
      smul_eq_mul, ← pow_mul, dilate]
    rw [slash_heckeDiagMatrix_apply _ (level_pos i).ne']
    have hd : (level i : ℂ) ≠ 0 := by exact_mod_cast (level_pos i).ne'
    norm_num
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd), one_mul]
    rfl
  have hb' : IsBoundedAtImInfty ((etaAt i ∣[(1 : ℤ)] γ) ^ 12) := by
    rw [← ModularForm.pow_slash_SL2, he, ModularForm.SL_smul_slash]
    exact Filter.BoundedAtFilter.smul _ hb
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp hb'
  refine isBoundedAtImInfty_iff.mpr ⟨max 1 M, A, fun z hz => ?_⟩
  have h := hMA z hz
  rw [Pi.pow_apply, norm_pow] at h
  by_cases hn : ‖(etaAt i ∣[(1 : ℤ)] γ) z‖ ≤ 1
  · exact hn.trans (le_max_left ..)
  · calc
      _ ≤ ‖(etaAt i ∣[(1 : ℤ)] γ) z‖ ^ 12 := by
        simpa only [pow_one] using pow_le_pow_right₀ (le_of_not_ge hn)
          (show 1 ≤ (12 : ℕ) by decide)
      _ ≤ _ := h.trans (le_max_right ..)

private lemma etaProduct_bdd (r : Fin 12 → ℕ) {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c (etaProduct r) ((∑ i, r i : ℕ) : ℤ) := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ hγ
  have he : etaProduct r ∣[((∑ i, r i : ℕ) : ℤ)] γ =
      ∏ i, (etaAt i ∣[(1 : ℤ)] γ) ^ r i := by
    ext z
    simp only [SL_slash_apply, etaProduct, Finset.prod_apply, Pi.pow_apply, etaAt,
      mul_pow, Finset.prod_mul_distrib, zpow_neg, zpow_one, zpow_natCast,
      inv_pow, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [he]
  refine Filter.BoundedAtFilter.prod _ fun i _ => ?_
  exact (UpperHalfPlane.boundedAtImInftySubalgebra ℂ).pow_mem
    ((OnePoint.isBoundedAt_iff_forall_SL2Z hc).mp (etaAt_bdd i hc) γ hγ) _

private noncomputable def etaForm (r : Fin 12 → ℕ) (w : ℤ) (hw : ((∑ i, r i : ℕ) : ℤ) = w)
    (hT : 12 ∣ ∑ i, level i * r i) (hS : 12 ∣ ∑ i, colevel i * r i)
    (hW : 2 ∣ ∑ i, r i) : ModularForm (CongruenceSubgroup.Gamma0 60) w where
  toFun := etaProduct r
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    rw [← hw]
    exact etaProduct_slash r hT hS hW hγ
  holo' := by
    change MDiff (etaProduct r)
    rw [show etaProduct r = ∏ i, etaAt i ^ r i by ext z; simp [etaProduct, etaAt]]
    exact MDifferentiable.prod fun i _ => (etaAt_holo i).pow _
  bdd_at_cusps' hc := hw ▸ etaProduct_bdd r (hc.mono (by
    rintro _ ⟨γ, _, rfl⟩
    exact ⟨γ, rfl⟩))

private def eisensteinWeights : Fin 12 → ℤ := ![1, -2, -3, 4, 5, 6, -10, -12, -15, 20, 30, -60]

private noncomputable def eCoeff (i : Fin 12) : ℂ := eisensteinWeights i

private noncomputable def eWeight (i : Fin 12) : ℂ := eCoeff i / (level i : ℂ)

private noncomputable def eAt (i : Fin 12) : ℍ → ℂ := E2 ∣[(2 : ℤ)] dilate i

private lemma eAt_apply (i : Fin 12) (z : ℍ) :
    eAt i z = (level i : ℂ) * E2 (dilate i • z) := by
  simp [eAt, dilate, slash_heckeDiagMatrix_apply _ (level_pos i).ne']

private lemma eAt_slash (i : Fin 12) (γ : SL(2, ℤ)) (k : ℤ) (hc : γ 1 0 = 60 * k) :
    eAt i ∣[(2 : ℤ)] γ = eAt i - (1 / (2 * riemannZeta 2)) • D2 γ := by
  ext z
  rw [SL_slash_apply, eAt_apply, ← rescale_smul i γ k hc, ← rescale_denom i γ k hc z,
    mul_assoc, ← SL_slash_apply, E2_slash_action]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eAt_apply]
  rw [mul_sub]
  congr 1
  rw [D2, D2, rescale_denom]
  change _ * (_ * ((2 * π * I * ↑((colevel i : ℤ) * k)) / denom γ z)) =
    _ * ((2 * π * I * (γ 1 0 : ℂ)) / denom γ z)
  have hm : (level i : ℂ) * (colevel i : ℂ) = 60 := by
    exact_mod_cast (Nat.mul_div_cancel' (level_dvd i) : level i * colevel i = 60)
  rw [hc]
  push_cast
  linear_combination (((1 / (2 * riemannZeta 2)) * 2 * π * I * (k : ℂ)) / denom γ z) * hm

private lemma D2_bdd (γ : SL(2, ℤ)) : IsBoundedAtImInfty (D2 γ) := by
  by_cases hγ : γ 1 0 = 0
  · rw [show D2 γ = 0 by ext z; simp [D2, hγ]]
    exact zero_form_isBoundedAtImInfty
  refine isBoundedAtImInfty_iff.mpr ⟨2 * π, 1, fun z hz => ?_⟩
  rw [D2, norm_div, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_ofNat,
    norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    div_le_iff₀ (norm_pos_iff.mpr (denom_ne_zero γ z))]
  have hden : ‖(γ 1 0 : ℂ)‖ ≤ ‖denom γ z‖ := by
    calc
      _ = |(γ 1 0 : ℝ)| := by rw [← ofReal_intCast, norm_real, Real.norm_eq_abs]
      _ ≤ |(γ 1 0 : ℝ)| * z.im := le_mul_of_one_le_right (abs_nonneg _) hz
      _ = |(denom γ z).im| := by
        simp [ModularGroup.denom_apply, ← ofReal_intCast, mul_im, abs_mul,
          abs_of_pos z.im_pos]
      _ ≤ _ := abs_im_le_norm _
  gcongr

private lemma E2_bdd_cusp {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    OnePoint.IsBoundedAt c E2 2 := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  rw [E2_slash_action]
  exact Asymptotics.IsBigO.sub isBoundedAtImInfty_E2
    (Filter.BoundedAtFilter.smul _ (D2_bdd γ))

private noncomputable def eForm : ModularForm (CongruenceSubgroup.Gamma0 60) 2 where
  toFun := ∑ i, eWeight i • eAt i
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp hγ)
    obtain ⟨k, hk⟩ := hc
    change (∑ i, eWeight i • eAt i) ∣[(2 : ℤ)] γ = _
    rw [SlashAction.sum_slash]
    simp only [SL_smul_slash, eAt_slash _ γ k hk, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul]
    have hz : ∑ i, eWeight i = 0 := by
      norm_num [eWeight, eCoeff, eisensteinWeights, level, Fin.sum_univ_succ]
    rw [hz, zero_smul, sub_zero]
  holo' := by
    change MDiff (∑ i, eWeight i • eAt i)
    exact MDifferentiable.sum fun i _ =>
      (E2_mdifferentiable.slash 2 (dilate i)).const_smul _
  bdd_at_cusps' hc g hg := by
    have hSL : IsCusp _ 𝒮ℒ := hc.mono (by
      rintro _ ⟨γ, _, rfl⟩
      exact ⟨γ, rfl⟩)
    rw [SlashAction.sum_slash]
    refine (boundedFilterSubmodule ℂ atImInfty).sum_mem fun i _ => ?_
    rw [ModularForm.smul_slash]
    exact Filter.BoundedAtFilter.smul _ (bounded_dilate i 2 E2_bdd_cusp hSL g hg)

private lemma euler_eq_raw (q : ℂ) (hq : ‖q‖ < 1) :
    eulerFunction q = 𝔣 q := by
  rw [eulerFunction_eq_tprod hq, QPochhammer.qPochhammerInfRaw]
  simp only [pow_succ']

private lemma euler_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod hq]
  simp_rw [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(q ^ (n + 1))) ?_ ?_
  · intro n
    rw [← sub_eq_add_neg, sub_ne_zero]
    have hn : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero _)
    intro h
    simp [← h] at hn
  · have hs : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_norm_lt_one hq
    exact ((summable_nat_add_iff (f := fun n : ℕ => q ^ n) 1).mpr hs).neg.norm

private lemma qparam_dilate (i : Fin 12) (z : ℍ) :
    𝕢 ((dilate i • z : ℍ) : ℂ) = 𝕢 (z : ℂ) ^ level i := by
  rw [dilate_apply]
  simp only [Function.Periodic.qParam, ofReal_one, div_one, ← exp_nat_mul]
  congr 1
  ring

private lemma norm_qparam (z : ℍ) : ‖𝕢 (z : ℂ)‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.2

private lemma lambert_eq_e2 (z : ℍ) : 𝐏 (𝕢 (z : ℂ)) = E2 z := by
  rw [E2_eq_tsum_cexp]
  have h := tsum_pow_div_one_sub_eq_tsum_sigma (norm_qparam z) 1
  rw [tsum_pnat_eq_tsum_succ (f := fun m : ℕ =>
    (m : ℂ) ^ 1 * 𝕢 (z : ℂ) ^ m / (1 - 𝕢 (z : ℂ) ^ m))] at h
  have he : (∑' m : ℕ+, σ 1 m * cexp (2 * π * I * z) ^ (m : ℕ)) =
      ∑' m : ℕ+, ((σ 1 m : ℕ) : ℂ) * 𝕢 (z : ℂ) ^ (m : ℕ) := by
    simp [Function.Periodic.qParam]
  rw [he, ← h]
  simp only [pow_one]

private def HasQSeries (P : PowerSeries ℂ) (F : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℕ => P.coeff n * 𝕢 (z : ℂ) ^ n) (F z)

private lemma HasQSeries.mul {P Q : PowerSeries ℂ} {F G : ℍ → ℂ}
    (hP : HasQSeries P F) (hQ : HasQSeries Q G) :
    HasQSeries (P * Q) (F * G) :=
  ModularCurve.hasSum_qParam_mul 1 one_pos P Q F G hP hQ

private lemma HasQSeries.add {P Q : PowerSeries ℂ} {F G : ℍ → ℂ}
    (hP : HasQSeries P F) (hQ : HasQSeries Q G) :
    HasQSeries (P + Q) (F + G) := fun z => by simpa [add_mul] using (hP z).add (hQ z)

private lemma HasQSeries.monomial (m : ℕ) (c : ℂ) :
    HasQSeries (𝐂 c * 𝐗 ^ m) (fun z => c * 𝕢 (z : ℂ) ^ m) := fun z => by
  refine (hasSum_ite_eq m (c * 𝕢 (z : ℂ) ^ m)).congr_fun fun n => ?_
  by_cases h : n = m <;> simp [PowerSeries.coeff_X_pow, h]

private lemma HasQSeries.one : HasQSeries 1 (1 : ℍ → ℂ) := by
  change HasQSeries 1 (fun _ => (1 : ℂ))
  simpa only [pow_zero, map_one, mul_one] using HasQSeries.monomial 0 1

private lemma HasQSeries.smul (c : ℂ) {P : PowerSeries ℂ} {F : ℍ → ℂ}
    (hP : HasQSeries P F) : HasQSeries (𝐂 c * P) (c • F) := by
  have h := (HasQSeries.monomial 0 c).mul hP
  rw [show (fun z : ℍ => c * 𝕢 (z : ℂ) ^ 0) * F = c • F by ext z; simp] at h
  simpa only [pow_zero, mul_one] using h

private lemma HasQSeries.pow {P : PowerSeries ℂ} {F : ℍ → ℂ}
    (hP : HasQSeries P F) (n : ℕ) : HasQSeries (P ^ n) (F ^ n) := by
  induction n with
  | zero => simpa using HasQSeries.one
  | succ n ih => simpa only [pow_succ] using ih.mul hP

private lemma HasQSeries.prod {ι : Type*} (s : Finset ι)
    {P : ι → PowerSeries ℂ} {F : ι → ℍ → ℂ}
    (hP : ∀ i ∈ s, HasQSeries (P i) (F i)) :
    HasQSeries (∏ i ∈ s, P i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasQSeries.one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hP i (Finset.mem_insert_self _ _)).mul (ih
      fun j hj => hP j (Finset.mem_insert_of_mem hj))

private lemma HasQSeries.expand (i : Fin 12) {P : PowerSeries ℂ} {F : ℍ → ℂ}
    (hP : HasQSeries P F) :
    HasQSeries (P.expand (level i) (level_pos i).ne') (F ∘ (dilate i • ·)) := by
  intro z
  have hinj : Function.Injective (fun n : ℕ => level i * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (level_pos i) h
  refine (hinj.hasSum_iff fun n hn => ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩), zero_mul]
  · simpa only [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul, qparam_dilate]
      using hP (dilate i • z)

private noncomputable def eulerSeries (i : Fin 12) : PowerSeries ℂ :=
  (PowerSeries.pentagonalSeries ℂ).expand (level i) (level_pos i).ne'

private lemma eulerSeries_spec (i : Fin 12) :
    HasQSeries (eulerSeries i) (fun z => eulerFunction (𝕢 (z : ℂ) ^ level i)) := by
  have h : HasQSeries (PowerSeries.pentagonalSeries ℂ) (eulerFunction ∘ (𝕢 ∘ ((↑) : ℍ → ℂ))) :=
    fun z => hasSum_eulerFunction_pentagonalSeries (norm_qparam z)
  simpa only [eulerSeries, Function.comp_def, qparam_dilate] using h.expand i

private noncomputable def eisensteinBase : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * σ 1 n

private noncomputable def eisensteinSeries : PowerSeries ℂ :=
  ∑ i, 𝐂 (eCoeff i) * eisensteinBase.expand (level i) (level_pos i).ne'

private lemma eisensteinSeries_spec : HasQSeries eisensteinSeries eForm := by
  intro z
  have h : HasQSeries eisensteinBase E2 := fun w => by
    simpa [eisensteinBase, smul_eq_mul, Function.Periodic.qParam] using hasSum_qExpansion_E2 w
  have hsum := hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin 12))) =>
    ((h.expand i).smul (eCoeff i)) z)
  convert hsum using 1
  · ext n
    simp [eisensteinSeries, Finset.sum_mul, map_sum]
  · change (∑ i, (eWeight i • eAt i) z) = ∑ i, eCoeff i * E2 (dilate i • z)
    simp only [Pi.smul_apply, smul_eq_mul, eWeight, eAt_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hd : (level i : ℂ) ≠ 0 := by exact_mod_cast (level_pos i).ne'
    field_simp

private noncomputable def etaSeries (s : Fin 12 → ℕ) : PowerSeries ℂ :=
  𝐗 ^ ((∑ i, level i * s i) / 24) * ∏ i, eulerSeries i ^ s i

private noncomputable def etaPowers (s : Fin 12 → ℕ) (z : ℍ) : ℂ :=
  ∏ i, η (dilate i • z : ℍ) ^ s i

private lemma etaPowers_even (r : Fin 12 → ℕ) :
    etaPowers (fun i => 2 * r i) = etaProduct r := by
  ext z
  simp only [etaPowers, etaProduct, etaSquare, pow_mul]

private lemma etaPowers_sq (s : Fin 12 → ℕ) :
    etaPowers s * etaPowers s = etaProduct s := by
  ext z
  simp only [Pi.mul_apply, etaPowers, etaProduct, etaSquare, ← pow_two, ← Finset.prod_pow,
    ← pow_mul, Nat.mul_comm]

private lemma etaPowers_eq (s : Fin 12 → ℕ) (hs : 24 ∣ ∑ i, level i * s i) (z : ℍ) :
    etaPowers s z = 𝕢 (z : ℂ) ^ ((∑ i, level i * s i) / 24) *
      ∏ i, eulerFunction (𝕢 (z : ℂ) ^ level i) ^ s i := by
  have h (i : Fin 12) : ‖𝕢 (z : ℂ) ^ level i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (norm_qparam z) (level_pos i).ne'
  have he (i : Fin 12) : η (dilate i • z : ℍ) =
      Function.Periodic.qParam 24 (dilate i • z : ℍ) *
        eulerFunction (𝕢 (z : ℂ) ^ level i) := by
    rw [ModularForm.eta, eulerFunction_eq_tprod (h i)]
    simp only [eta_q, qparam_dilate]
  simp only [etaPowers, he, mul_pow, Finset.prod_mul_distrib]
  congr 1
  simp only [Function.Periodic.qParam, ofReal_ofNat, ofReal_one, div_one, dilate_apply,
    ← exp_nat_mul, ← exp_sum]
  congr 1
  have ht : ((↑((∑ i, level i * s i) / 24) : ℂ)) * 24 = ∑ i, (level i : ℂ) * s i := by
    exact_mod_cast Nat.div_mul_cancel hs
  calc
    _ = (2 * π * I * z / 24) * ∑ i, (level i : ℂ) * s i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← ht]; ring

private lemma etaSeries_spec (s : Fin 12 → ℕ) (hs : 24 ∣ ∑ i, level i * s i) :
    HasQSeries (etaSeries s) (etaPowers s) := by
  have hh := (HasQSeries.monomial ((∑ i, level i * s i) / 24) 1).mul
    (HasQSeries.prod Finset.univ (fun i _ => (eulerSeries_spec i).pow (s i)))
  convert hh using 1
  · simp [etaSeries]
  · ext z
    simp only [etaPowers_eq s hs, Pi.mul_apply, one_mul, Finset.prod_apply, Pi.pow_apply]

private lemma raw_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : 𝔣 q ≠ 0 :=
  euler_eq_raw q hq ▸ euler_ne_zero q hq

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hn

private lemma square_term (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm q q n = q ^ (n * n).toNat := by
  rw [ramanujanThetaTerm, ← pow_add]
  congr 1
  have hp : 0 ≤ n * (n + 1) := by
    rcases le_or_gt 0 n with hn | hn
    · exact mul_nonneg hn (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hn.le (by omega)
  have hm : 0 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with hn | hn
    · exact mul_nonneg_of_nonpos_of_nonpos hn (by omega)
    · exact mul_nonneg hn.le (by omega)
  have hp' := Int.ediv_mul_cancel (Int.even_mul_succ_self n).two_dvd
  have hm' := Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, Int.toNat_of_nonneg (Int.ediv_nonneg hp (by decide)),
    Int.toNat_of_nonneg (Int.ediv_nonneg hm (by decide)), Int.toNat_of_nonneg (mul_self_nonneg _)]
  linarith only [hp', hm']

private lemma phi_eq_products (q : ℂ) (hq : ‖q‖ < 1) :
    φ q = (𝔣 (q ^ 2)) ^ 5 / ((𝔣 q) ^ 2 * (𝔣 (q ^ 4)) ^ 2) := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hq4 := norm_pow_lt_one hq (by decide : (4 : ℕ) ≠ 0)
  have hTheta : φ q = 𝔣 (q ^ 2) * (QPochhammer.qPochhammerInfRaw (-q) (q ^ 2)) ^ 2 := by
    obtain ⟨_, _, h⟩ :=
      Analysis.SpecialFunctions.JacobiTripleProduct.jacobi_triple_product 1 q one_ne_zero hq
    simp only [one_zpow, one_mul, inv_one] at h
    simp only [ramanujanThetaRaw, square_term, h]
    have h1 := QPochhammer.hasProd_qPochhammerInf (q ^ 2) (q ^ 2) hq2
    have h2 := QPochhammer.hasProd_qPochhammerInf (-q) (q ^ 2) hq2
    have hp := (h1.mul h2).mul h2
    rw [pow_two (QPochhammer.qPochhammerInfRaw (-q) (q ^ 2)), ← mul_assoc]
    refine HasProd.tprod_eq (hp.congr_fun fun n => ?_)
    simp only [pow_mul, pow_add, neg_mul, sub_neg_eq_add]
    ring
  rw [hTheta, (ramanujan_psi_f_chi_eq_qPochhammer q hq).2.2.1]
  field_simp [raw_ne_zero q hq, raw_ne_zero _ hq4]

private lemma etaPowers_at (s : Fin 12 → ℕ) (hs : 24 ∣ ∑ i, level i * s i)
    (z : ℍ) {q : ℂ} (hQ : 𝕢 (z : ℂ) = q) (hq : ‖q‖ < 1) :
    etaPowers s z = q ^ ((∑ i, level i * s i) / 24) * ∏ i, (𝔣 (q ^ level i)) ^ s i := by
  rw [etaPowers_eq s hs z, hQ]
  simp_rw [euler_eq_raw _ (norm_pow_lt_one hq (level_pos _).ne')]

-- Clearing the theta denominator makes the eta exponents nonnegative.
-- The factors at 6 and 10 enforce the divisibility conditions for the multiplier.
private def denominatorPowers : Fin 12 → ℕ := ![0, 0, 2, 0, 2, 1, 1, 2, 0, 2, 0, 0]

private def thetaPowers : Fin 12 → ℕ := ![0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0]

private def cuspPowers : Fin 5 → Fin 12 → ℕ :=
  ![![1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1],
    ![0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0]]

private def cuspOrder (i : Fin 5) : ℕ := ![1, 2, 4, 1, 2] i

private def cuspWeights : Fin 5 → ℤ := ![120, 336, 480, -96, -192]

private def clearedPowers (i : Fin 5) (j : Fin 12) : ℕ :=
  2 * denominatorPowers j + cuspPowers i j

private noncomputable def denominatorForm :
    ModularForm (CongruenceSubgroup.Gamma0 60) 10 :=
  etaForm denominatorPowers 10 (by decide) (by decide) (by decide) (by decide)

private noncomputable def thetaForm :
    ModularForm (CongruenceSubgroup.Gamma0 60) 12 :=
  etaForm thetaPowers 12 (by decide) (by decide) (by decide) (by decide)

private noncomputable def evenForm :
    ModularForm (CongruenceSubgroup.Gamma0 60) 12 :=
  (36 : ℂ) • thetaForm + (denominatorForm.mul eForm).mcast (by norm_num) rfl

private noncomputable def oddTerm (i : Fin 5) : ℍ → ℂ :=
  (cuspWeights i : ℂ) • etaPowers (clearedPowers i)

private noncomputable def oddSquare (i : Fin 5) :
    ModularForm (CongruenceSubgroup.Gamma0 60) 24 :=
  ((cuspWeights i : ℂ) ^ 2) • etaForm (clearedPowers i) 24
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)

private lemma oddSquare_apply (i : Fin 5) (z : ℍ) : oddSquare i z = oddTerm i z ^ 2 := by
  have h := congrFun (etaPowers_sq (clearedPowers i)) z
  simp only [Pi.mul_apply, ← pow_two] at h
  change (cuspWeights i : ℂ) ^ 2 * etaProduct (clearedPowers i) z =
    ((cuspWeights i : ℂ) * etaPowers (clearedPowers i) z) ^ 2
  rw [mul_pow, h]

private lemma oddTerm_holo (i : Fin 5) : MDiff (oddTerm i) := by
  have heta (j : Fin 12) : MDiff (fun z : ℍ => η ((dilate j • z : ℍ) : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h (w : ℂ) (hw : w ∈ upperHalfPlaneSet) :
        DifferentiableAt ℂ (fun w => η ((level j : ℂ) * w)) w := by
      have hd : (level j : ℂ) * w ∈ upperHalfPlaneSet := by
        change 0 < ((level j : ℂ) * w).im
        have hj : 0 < (level j : ℝ) := by exact_mod_cast level_pos j
        simpa [Complex.mul_im] using mul_pos hj (show 0 < w.im from hw)
      exact (differentiableAt_eta_of_mem_upperHalfPlaneSet hd).comp w (by fun_prop)
    have hh : DifferentiableOn ℂ (fun w => η ((level j : ℂ) * w)) upperHalfPlaneSet :=
      fun w hw => (h w hw).differentiableWithinAt
    exact hh.congr (fun z hz => by simp [dilate_apply, ofComplex_apply_of_im_pos hz])
  have hprod : MDiff (etaPowers (clearedPowers i)) := by
    rw [show etaPowers (clearedPowers i) =
      ∏ j, (fun z : ℍ => η ((dilate j • z : ℍ) : ℂ)) ^ clearedPowers i j by
        ext z
        simp [etaPowers]]
    exact MDifferentiable.prod fun j _ => (heta j).pow _
  exact hprod.const_smul (cuspWeights i : ℂ)

private lemma oddTerm_slash_square (i : Fin 5) (γ : SL(2, ℤ)) :
    ((oddTerm i ∣[(12 : ℤ)] γ) ^ 2) = ((oddSquare i : ℍ → ℂ) ∣[(24 : ℤ)] γ) := by
  rw [← ModularForm.pow_slash_SL2]
  congr 1
  ext z
  exact (oddSquare_apply i z).symm

private lemma oddTerm_bdd (i : Fin 5) {c : OnePoint ℝ}
    (hc : IsCusp c (CongruenceSubgroup.Gamma0 60 : Subgroup (GL (Fin 2) ℝ)))
    (γ : SL(2, ℤ))
    (hγ : (Matrix.SpecialLinearGroup.mapGL ℝ γ) • (OnePoint.infty : OnePoint ℝ) = c) :
    IsBoundedAtImInfty (oddTerm i ∣[(12 : ℤ)] γ) := by
  have hb := ModularFormClass.bdd_at_cusps (oddSquare i) hc γ hγ
  change IsBoundedAtImInfty ((oddSquare i : ℍ → ℂ) ∣[(24 : ℤ)] γ) at hb
  rw [← oddTerm_slash_square] at hb
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp hb
  refine isBoundedAtImInfty_iff.mpr ⟨max 1 M, A, fun z hz => ?_⟩
  have hh := hMA z hz
  rw [Pi.pow_apply, norm_pow] at hh
  by_cases hn : ‖(oddTerm i ∣[(12 : ℤ)] γ) z‖ ≤ 1
  · exact hn.trans (le_max_left ..)
  · nlinarith [le_max_right 1 M]

private noncomputable def sign (b : Bool) : ℂ := if b then -1 else 1

private lemma sign_xor (b c : Bool) : sign (b ^^ c) = sign b * sign c := by
  cases b <;> cases c <;> norm_num [sign]

private def flipSigns (a : Fin 5 → Bool) : (Fin 5 → Bool) ≃ (Fin 5 → Bool) where
  toFun b i := a i ^^ b i
  invFun b i := a i ^^ b i
  left_inv b := funext fun i => by
    change (a i ^^ (a i ^^ b i)) = b i
    cases a i <;> cases b i <;> rfl
  right_inv b := funext fun i => by
    change (a i ^^ (a i ^^ b i)) = b i
    cases a i <;> cases b i <;> rfl

private noncomputable def signedFactor (b : Fin 5 → Bool) : ℍ → ℂ :=
  evenForm + ∑ i, sign (b i) • oddTerm i

private lemma signedFactor_slash (γ : SL(2, ℤ)) (z : ℍ)
    (b : Fin 5 → Bool) :
    (signedFactor b ∣[(12 : ℤ)] γ) z =
      ((evenForm : ℍ → ℂ) ∣[(12 : ℤ)] γ) z + ∑ i, sign (b i) * (oddTerm i ∣[(12 : ℤ)] γ) z := by
  unfold signedFactor
  rw [SlashAction.add_slash, SlashAction.sum_slash]
  simp [SL_smul_slash, Finset.sum_apply]

private lemma product_slash (γ : SL(2, ℤ)) (z : ℍ) :
    ((∏ b, signedFactor b) ∣[(384 : ℤ)] γ) z =
      ∏ b, (signedFactor b ∣[(12 : ℤ)] γ) z := by
  simp only [SL_slash_apply, Finset.prod_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

-- Each odd term changes by a sign, since its square is modular. Slashing the
-- product over all sign choices permutes its factors.
private noncomputable def normForm : ModularForm (CongruenceSubgroup.Gamma0 60) 384 where
  toFun := ∏ b, signedFactor b
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    ext z
    change ((∏ b, signedFactor b) ∣[(384 : ℤ)] γ) z = _
    rw [product_slash, Finset.prod_apply]
    have he : ((evenForm : ℍ → ℂ) ∣[(12 : ℤ)] γ) = evenForm :=
      evenForm.slash_action_eq' _ ⟨γ, hγ, rfl⟩
    have hs (i : Fin 5) : ∃ b : Bool,
        (oddTerm i ∣[(12 : ℤ)] γ) z = sign b * oddTerm i z := by
      have h := congrFun ((oddSquare i).slash_action_eq' _ ⟨γ, hγ, rfl⟩) z
      change ((oddSquare i : ℍ → ℂ) ∣[(24 : ℤ)] γ) z = oddSquare i z at h
      rw [← oddTerm_slash_square, Pi.pow_apply, oddSquare_apply] at h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hh | hh
      · exact ⟨false, by simpa [sign] using hh⟩
      · exact ⟨true, by simpa [sign] using hh⟩
    choose a ha using hs
    refine Finset.prod_equiv (flipSigns a) (by simp) ?_
    intro b _
    rw [signedFactor_slash, he]
    simp only [signedFactor, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change _ = sign (a i ^^ b i) * _
    rw [ha i, sign_xor]
    ring
  holo' := MDifferentiable.prod fun b _ =>
    (ModularFormClass.holo evenForm).add
      (MDifferentiable.sum fun i _ => (oddTerm_holo i).const_smul _)
  bdd_at_cusps' hc := by
    have hSL : IsCusp _ 𝒮ℒ := hc.mono (by
      rintro _ ⟨γ, _, rfl⟩
      exact ⟨γ, rfl⟩)
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hSL]
    intro γ hγ
    have hprod : ((∏ b, signedFactor b) ∣[(384 : ℤ)] γ) =
        ∏ b, (signedFactor b ∣[(12 : ℤ)] γ) := funext (product_slash γ)
    rw [hprod]
    refine Filter.BoundedAtFilter.prod _ fun b _ => ?_
    have he := (OnePoint.isBoundedAt_iff_forall_SL2Z hSL).mp
      (ModularFormClass.bdd_at_cusps evenForm hc) γ hγ
    have hodd (i : Fin 5) : IsBoundedAtImInfty (oddTerm i ∣[(12 : ℤ)] γ) :=
      oddTerm_bdd i hc γ hγ
    have hsum : IsBoundedAtImInfty (∑ i, sign (b i) • (oddTerm i ∣[(12 : ℤ)] γ)) :=
      (boundedFilterSubmodule ℂ atImInfty).sum_mem fun i _ =>
        Filter.BoundedAtFilter.smul _ (hodd i)
    have heq : signedFactor b ∣[(12 : ℤ)] γ =
        ((evenForm : ℍ → ℂ) ∣[(12 : ℤ)] γ) +
          ∑ i, sign (b i) • (oddTerm i ∣[(12 : ℤ)] γ) := by
      ext z
      simp only [signedFactor_slash, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact he.add hsum

-- The Sturm bound is 4608, and the 32 factors each contain a common q^8.
private def cutoff : ℕ := 4353

private def eisensteinCoefficient (n : ℕ) : ℤ :=
  if n = 0 then 1 else (-24 : ℤ) *
    Int.ofNat (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j)

private lemma eisensteinCoefficient_eq (n : ℕ) :
    eisensteinCoefficient n = if n = 0 then 1 else (-24 : ℤ) * ((σ 1 n : ℕ) : ℤ) := by
  by_cases hn : n = 0
  · simp [eisensteinCoefficient, hn]
  · simp only [eisensteinCoefficient, hn, ite_false]
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp

private lemma eisensteinBase_coeff (n : ℕ) :
    eisensteinBase.coeff n = eisensteinCoefficient n := by
  by_cases h : n = 0 <;> simp [eisensteinBase, eisensteinCoefficient_eq, h]

section CoefficientComputation

variable {R : Type*} [CommRing R]

private def cutMonomial (x : R) (n : ℕ) : R := if n < cutoff then x ^ n else 0

private def eulerApprox (x : R) (d : ℕ) : R :=
  ∑ j ∈ Finset.range 109, let k : ℤ := (j : ℤ) - 54
    (-1 : R) ^ k.natAbs * cutMonomial x (d * pentagonal k)

private def eisensteinApprox (x : R) : R :=
  ∑ i, (eisensteinWeights i : R) * ∑ n ∈ Finset.range (cutoff / level i + 1),
    (eisensteinCoefficient n : R) * cutMonomial x (level i * n)

private def productFactors (F : Fin 12 → R) (p : Fin 12 → ℕ) : R := ∏ i, F i ^ p i

private def normalized (x : R) (F : Fin 12 → R) (E : R) : R :=
  36 * productFactors F (fun i => 2 * thetaPowers i) +
    productFactors F (fun i => 2 * denominatorPowers i) * E +
    ∑ i, (cuspWeights i : R) * (x ^ cuspOrder i * productFactors F (clearedPowers i))

private lemma normalized_factored (x : R) (F : Fin 12 → R) (E : R) :
    normalized x F E = 36 * productFactors F (fun i => 2 * thetaPowers i) +
      productFactors F (fun i => 2 * denominatorPowers i) *
        (E + ∑ i, (cuspWeights i : R) * (x ^ cuspOrder i * productFactors F (cuspPowers i))) := by
  rw [normalized, mul_add, Finset.mul_sum, ← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [productFactors, clearedPowers, pow_add, Finset.prod_mul_distrib]
  ring

private def differenceApprox (x : R) : R :=
  normalized x (fun i => eulerApprox x (level i)) (eisensteinApprox x)

private lemma map_differenceApprox {S : Type*} [CommRing S] (f : R →+* S) (x : R) :
    f (differenceApprox x) = differenceApprox (f x) := by
  simp only [differenceApprox, normalized, productFactors, eulerApprox, eisensteinApprox,
    cutMonomial, map_add, map_mul, map_pow, map_sum, map_prod, map_ofNat, map_intCast,
    map_neg, map_one, apply_ite f, map_zero]

end CoefficientComputation

private def radix : ℤ := 2 ^ 224

private def packedPower (n : ℕ) : ℤ := (Nat.shiftLeft 1 (224 * n) : ℕ)

private lemma packedPower_eq (n : ℕ) : packedPower n = radix ^ n := by
  simp [packedPower, Nat.shiftLeft_eq, radix, pow_mul]

-- Split the evaluated coefficient sum into equal blocks to keep the
-- intermediate integers small during kernel evaluation.
private def packedSum (d : ℕ) (c : ℕ → ℤ) (a : ℕ) : ℕ → ℤ
  | 0 => c a
  | k + 1 => packedSum d c a k + packedPower (d * 2 ^ k) * packedSum d c (a + 2 ^ k) k

private lemma packedSum_eq (d : ℕ) (c : ℕ → ℤ) (a k : ℕ) :
    packedSum d c a k = ∑ n ∈ Finset.range (2 ^ k), c (a + n) * radix ^ (d * n) := by
  induction k generalizing a with
  | zero => simp [packedSum]
  | succ k ih =>
    rw [packedSum, ih, ih, packedPower_eq, pow_succ, Nat.mul_two, Finset.sum_range_add,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [← Nat.add_assoc, Nat.mul_add, pow_add]
    ring

private def packedDepth : Fin 12 → ℕ := ![13, 12, 11, 11, 10, 10, 9, 9, 9, 8, 8, 7]

private def packedEisenstein : ℤ :=
  ∑ i, eisensteinWeights i * packedSum (level i)
    (fun n => if level i * n < cutoff then eisensteinCoefficient n else 0) 0 (packedDepth i)

private lemma packedEisenstein_eq : packedEisenstein = eisensteinApprox radix := by
  unfold packedEisenstein eisensteinApprox
  apply Finset.sum_congr rfl
  intro i _
  rw [packedSum_eq]
  congr 1
  have hlen : cutoff / level i + 1 ≤ 2 ^ packedDepth i := by fin_cases i <;> decide
  rw [← Finset.sum_subset (Finset.range_mono hlen)]
  · apply Finset.sum_congr rfl
    intro n _
    by_cases hn : level i * n < cutoff <;> simp [cutMonomial, hn]
  · intro n _ hn
    have hnd : cutoff / level i < n := by simp only [Finset.mem_range] at hn; omega
    have hp := (Nat.div_lt_iff_lt_mul (level_pos i)).mp hnd
    rw [mul_comm] at hp
    simp [not_lt.mpr hp.le]

private def packedEuler (d : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 109, let k : ℤ := (j : ℤ) - 54
    let n := (k * (3 * k - 1) / 2).toNat
    (-1 : ℤ) ^ k.natAbs * if d * n < cutoff then packedPower (d * n) else 0

private lemma packedEuler_eq (d : ℕ) : packedEuler d = eulerApprox radix d := by
  simp only [packedEuler, eulerApprox, cutMonomial, packedPower_eq, pentagonal_def]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
-- Kernel evaluation of the packed coefficients needs a larger heartbeat budget.
private lemma packed_coefficients : differenceApprox radix % radix ^ cutoff = 0 := by
  unfold differenceApprox
  simp_rw [← packedEisenstein_eq, ← packedEuler_eq, ← packedPower_eq]
  rw [normalized_factored]
  decide +kernel

private lemma coeff_cutMonomial {n : ℕ} (hn : n < cutoff) (m : ℕ) :
    (cutMonomial 𝐗 m).coeff n = if n = m then 1 else 0 := by
  by_cases hm : m < cutoff
  · simp [cutMonomial, hm, PowerSeries.coeff_X_pow]
  · have hne : n ≠ m := by omega
    simp [cutMonomial, hm, hne]

private lemma pentagonal_small {k : ℤ} (h : pentagonal k < cutoff) :
    -54 ≤ k ∧ k ≤ 54 := by
  constructor
  · by_contra! hk
    have hmono := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic 0 from by simpa using (show k ≤ 0 by omega))
      (show (-55 : ℤ) ∈ Set.Iic 0 from by decide) (show k ≤ -55 by omega)
    exact (not_le_of_gt h) ((by rw [pentagonal_def]; decide : cutoff ≤ pentagonal (-55)).trans hmono)
  · by_contra! hk
    have hmono := pentagonal_strictMonoOn.monotoneOn
      (show (55 : ℤ) ∈ Set.Ici 0 from by decide)
      (show k ∈ Set.Ici 0 from by simpa using (show 0 ≤ k by omega)) (show 55 ≤ k by omega)
    exact (not_le_of_gt h) ((by rw [pentagonal_def]; decide : cutoff ≤ pentagonal 55).trans hmono)

private lemma eulerApprox_coeff (i : Fin 12) {n : ℕ} (hn : n < cutoff) :
    (eulerApprox 𝐗 (level i)).coeff n = (eulerSeries i).coeff n := by
  have hc (k : ℤ) : (PowerSeries.coeff n)
      ((-1 : PowerSeries ℂ) ^ k.natAbs * cutMonomial 𝐗 (level i * pentagonal k)) =
      if n = level i * pentagonal k then (-1 : ℂ) ^ k.natAbs else 0 := by
    rw [show (-1 : PowerSeries ℂ) ^ k.natAbs = 𝐂 ((-1 : ℂ) ^ k.natAbs) by simp]
    rw [PowerSeries.coeff_C_mul, coeff_cutMonomial hn]
    split_ifs <;> simp
  simp only [eulerApprox, map_sum, hc]
  by_cases h : ∃ k : ℤ, n = level i * pentagonal k
  · obtain ⟨k, rfl⟩ := h
    have hk := pentagonal_small ((Nat.le_mul_of_pos_left _ (level_pos i)).trans_lt hn)
    let j : ℕ := (k + 54).toNat
    have hj : (j : ℤ) - 54 = k := by omega
    have hj' : j ∈ Finset.range 109 := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem j hj']
    · rw [hj, ite_eq_left rfl, eulerSeries, PowerSeries.coeff_expand_mul,
        PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · intro l hl hlj
      have hne : level i * pentagonal k ≠ level i * pentagonal ((l : ℤ) - 54) := by
        intro he
        have he' := pentagonal_injective (Nat.eq_of_mul_eq_mul_left (level_pos i) he)
        omega
      rw [ite_eq_right hne]
  · rw [Finset.sum_eq_zero]
    · symm
      rw [eulerSeries, PowerSeries.coeff_expand]
      split_ifs with hd
      · apply PowerSeries.coeff_pentagonalSeries_eq_zero
        rintro ⟨k, hk⟩
        exact h ⟨k, by rw [hk, Nat.mul_div_cancel' hd]⟩
      · rfl
    · intro j _
      exact ite_eq_right fun hj => h ⟨_, hj⟩

private lemma constant_mul_coeff (c : ℤ) (p : PowerSeries ℂ) (n : ℕ) :
    ((c : PowerSeries ℂ) * p).coeff n = (c : ℂ) * p.coeff n := by
  rw [show (c : PowerSeries ℂ) = 𝐂 (c : ℂ) by simp, PowerSeries.coeff_C_mul]

private lemma eisensteinApprox_coeff {n : ℕ} (hn : n < cutoff) :
    (eisensteinApprox 𝐗).coeff n = eisensteinSeries.coeff n := by
  simp only [eisensteinApprox, eisensteinSeries, map_sum, constant_mul_coeff,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_expand, eisensteinBase_coeff, eCoeff]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [coeff_cutMonomial hn, mul_ite, mul_one, mul_zero]
  by_cases hd : level i ∣ n
  · rw [ite_eq_left hd, Finset.sum_eq_single_of_mem (n / level i) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hn.le)))]
    · simp [Nat.mul_div_cancel' hd]
    · intro j _ hj
      have he : n ≠ level i * j := by
        intro h
        apply hj
        rw [h, Nat.mul_div_cancel_left _ (level_pos i)]
      rw [ite_eq_right he]
  · rw [ite_eq_right hd]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun hj => hd ⟨j, hj⟩

private def CoeffBound (p : Polynomial ℤ) (b : ℤ) : Prop :=
  ∀ n < cutoff, |p.coeff n| ≤ b

private lemma CoeffBound.nonneg {p : Polynomial ℤ} {b : ℤ} (h : CoeffBound p b) : 0 ≤ b :=
  (abs_nonneg _).trans (h 0 (by decide))

private lemma CoeffBound.weaken {p : Polynomial ℤ} {a b : ℤ}
    (h : CoeffBound p a) (hab : a ≤ b) : CoeffBound p b :=
  fun n hn => (h n hn).trans hab

private lemma CoeffBound.add {p q : Polynomial ℤ} {a b : ℤ}
    (hp : CoeffBound p a) (hq : CoeffBound q b) : CoeffBound (p + q) (a + b) := by
  intro n hn
  rw [Polynomial.coeff_add]
  exact (abs_add_le ..).trans (add_le_add (hp n hn) (hq n hn))

private lemma CoeffBound.scale (c : ℤ) {p : Polynomial ℤ} {b : ℤ} (h : CoeffBound p b) :
    CoeffBound ((c : Polynomial ℤ) * p) (|c| * b) := by
  intro n hn
  rw [Polynomial.coeff_intCast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)

private lemma CoeffBound.mul {p q : Polynomial ℤ} {a b : ℤ}
    (hp : CoeffBound p a) (hq : CoeffBound q b) :
    CoeffBound (p * q) ((cutoff : ℤ) * (a * b)) := by
  intro n hn
  rw [Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.antidiagonal n, a * b := by
      refine Finset.sum_le_sum fun ij hij => ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      rw [abs_mul]
      exact mul_le_mul (hp _ (by omega)) (hq _ (by omega)) (abs_nonneg _) hp.nonneg
    _ = ((n + 1 : ℕ) : ℤ) * (a * b) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hp.nonneg hq.nonneg)
      exact_mod_cast Nat.succ_le_of_lt hn

private lemma CoeffBound.sum {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℤ) (b : ℤ)
    (h : ∀ i ∈ s, CoeffBound (p i) b) : CoeffBound (∑ i ∈ s, p i) (s.card * b) := by
  intro n hn
  rw [Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun i hi => h i hi n hn)

private lemma CoeffBound.X_pow (d : ℕ) : CoeffBound ((Polynomial.X : Polynomial ℤ) ^ d) 1 := by
  intro n _
  by_cases h : n = d <;> simp [Polynomial.coeff_X_pow, h]

private lemma CoeffBound.one : CoeffBound (1 : Polynomial ℤ) 1 := by
  simpa only [pow_zero] using CoeffBound.X_pow 0

private lemma cutMonomial_bdd (m : ℕ) :
    CoeffBound (cutMonomial (Polynomial.X : Polynomial ℤ) m) 1 := by
  by_cases hm : m < cutoff
  · simpa only [cutMonomial, ite_eq_left hm] using CoeffBound.X_pow m
  · simp [cutMonomial, hm, CoeffBound]

private lemma eisensteinCoefficient_bdd {n : ℕ} (hn : n ≤ cutoff) :
    |eisensteinCoefficient n| ≤ 500000000 := by
  have hc : (σ 1 n : ℕ) ≤ 4353 ^ 2 := (ArithmeticFunction.sigma_le_pow_succ 1 n).trans
    (Nat.pow_le_pow_left hn 2)
  have hc' : ((σ 1 n : ℕ) : ℤ) ≤ 18948609 := by exact_mod_cast hc
  by_cases h : n = 0
  · norm_num [eisensteinCoefficient_eq, h]
  · rw [eisensteinCoefficient_eq, ite_eq_right h, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    norm_num
    omega

private lemma eisensteinApprox_bdd :
    CoeffBound (eisensteinApprox (Polynomial.X : Polynomial ℤ)) 2000000000000000 := by
  unfold eisensteinApprox
  refine (CoeffBound.sum Finset.univ _ 150000000000000 (fun i _ => ?_)).weaken (by decide)
  have h1 : cutoff / level i + 1 ≤ 4354 := Nat.succ_le_succ (Nat.div_le_self _ _)
  have h2 : |eisensteinWeights i| ≤ 60 := by fin_cases i <;> decide
  refine ((CoeffBound.sum (Finset.range (cutoff / level i + 1)) _ 500000000 (fun n hn => ?_)).scale
    (eisensteinWeights i)).weaken ?_
  · have hn' := Finset.mem_range.mp hn
    exact ((cutMonomial_bdd (level i * n)).scale (eisensteinCoefficient n)).weaken (by
      simpa only [mul_one] using eisensteinCoefficient_bdd (n := n) (by
        have hd := Nat.div_le_self cutoff (level i)
        omega))
  · simp only [Finset.card_range]
    have h1' : ((cutoff / level i + 1 : ℕ) : ℤ) ≤ 4354 := by exact_mod_cast h1
    have hm := mul_le_mul h2 h1'
      (Int.natCast_nonneg (cutoff / level i + 1)) (by decide : (0 : ℤ) ≤ 60)
    calc
      _ = (|eisensteinWeights i| * ((cutoff / level i + 1 : ℕ) : ℤ)) * 500000000 := by ring
      _ ≤ (60 * 4354) * 500000000 := mul_le_mul_of_nonneg_right hm (by decide)
      _ ≤ _ := by decide

private lemma CoeffBound.shift {p : Polynomial ℤ} {b : ℤ}
    (h : CoeffBound p b) (k : ℕ) : CoeffBound (Polynomial.X ^ k * p) b := by
  intro n hn
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs
  · apply h
    omega
  · simpa using h.nonneg

private lemma CoeffBound.eulerMul {p : Polynomial ℤ} {b : ℤ}
    (h : CoeffBound p b) (d : ℕ) :
    CoeffBound (p * eulerApprox Polynomial.X d) (109 * b) := by
  rw [eulerApprox, Finset.mul_sum]
  have hh := CoeffBound.sum (Finset.range 109)
    (fun j => p * ((-1 : Polynomial ℤ) ^ ((j : ℤ) - 54).natAbs *
      cutMonomial Polynomial.X (d * pentagonal ((j : ℤ) - 54)))) b
    (fun j _ => by
      let k : ℤ := (j : ℤ) - 54
      change CoeffBound (p * ((-1 : Polynomial ℤ) ^ k.natAbs *
        cutMonomial Polynomial.X (d * pentagonal k))) b
      by_cases hk : d * pentagonal k < cutoff
      · rw [cutMonomial, ite_eq_left hk,
          show (-1 : Polynomial ℤ) ^ k.natAbs = (((-1 : ℤ) ^ k.natAbs : ℤ) : Polynomial ℤ)
            by simp]
        simpa only [mul_comm, mul_left_comm, mul_assoc, abs_pow, abs_neg, abs_one, one_pow,
          mul_one, one_mul] using (h.shift (d * pentagonal k)).scale ((-1 : ℤ) ^ k.natAbs)
      · simp [cutMonomial, hk, CoeffBound, h.nonneg])
  simpa using hh

private lemma CoeffBound.eulerPowMul {p : Polynomial ℤ} {b : ℤ}
    (h : CoeffBound p b) (d k : ℕ) :
    CoeffBound (p * eulerApprox Polynomial.X d ^ k) (b * 109 ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using ih.eulerMul d

private def etaBound (r : Fin 12 → ℕ) : ℤ := 109 ^ ∑ i, r i

private lemma etaApprox_bdd (r : Fin 12 → ℕ) :
    CoeffBound (productFactors (fun i => eulerApprox (Polynomial.X : Polynomial ℤ) (level i)) r)
      (etaBound r) := by
  unfold productFactors etaBound
  have h (s : Finset (Fin 12)) :
      CoeffBound (∏ i ∈ s, eulerApprox Polynomial.X (level i) ^ r i)
        (109 ^ ∑ i ∈ s, r i) := by
    induction s using Finset.induction_on with
    | empty => simpa using CoeffBound.one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
      simpa only [mul_comm] using ih.eulerPowMul (level i) (r i)
  exact h Finset.univ

set_option maxRecDepth 10000 in
private lemma differenceApprox_bdd (n : ℕ) (hn : n < cutoff) :
    |(differenceApprox (Polynomial.X : Polynomial ℤ)).coeff n| < radix := by
  have hA := (etaApprox_bdd (fun i => 2 * thetaPowers i)).scale 36
  have hD := (etaApprox_bdd (fun i => 2 * denominatorPowers i)).mul eisensteinApprox_bdd
  have hC := CoeffBound.sum Finset.univ
    (fun i => (cuspWeights i : Polynomial ℤ) *
      ((Polynomial.X : Polynomial ℤ) ^ cuspOrder i *
        productFactors (fun j => eulerApprox Polynomial.X (level j)) (clearedPowers i)))
    (2 ^ 175) (fun i _ => by
      refine (((etaApprox_bdd (clearedPowers i)).shift (cuspOrder i)).scale
        (cuspWeights i)).weaken ?_
      fin_cases i <;> decide +kernel)
  have hh := (hA.add hD).add hC
  have hval := (hh n hn).trans_lt (by decide +kernel : _ < radix)
  simpa only [differenceApprox, normalized, Int.cast_ofNat] using hval

private lemma polynomial_coeff_eq_zero_of_eval_dvd (x : ℤ) (hx : 0 < x) (m : ℕ)
    (p : Polynomial ℤ) (hdiv : x ^ m ∣ p.eval x)
    (hb : ∀ n < m, |p.coeff n| < x) :
    ∀ n < m, p.coeff n = 0 := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    have he : p.eval x = x * p.divX.eval x + p.coeff 0 := by
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        using congrArg (Polynomial.eval x) (Polynomial.X_mul_divX_add p).symm
    have hd : x ∣ p.coeff 0 := by
      have h := (dvd_pow_self x (Nat.succ_ne_zero m)).trans hdiv
      rw [he] at h
      exact (dvd_add_left (dvd_mul_right x (p.divX.eval x))).mp (by rwa [add_comm])
    have hc : p.coeff 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      have h := hb 0 (Nat.zero_lt_succ _)
      exact_mod_cast (show ((p.coeff 0).natAbs : ℤ) < (x.natAbs : ℤ) from by
        simpa [Int.natCast_natAbs, abs_of_pos hx] using h)
    intro n hn
    cases n with
    | zero => exact hc
    | succ n =>
      rw [← Polynomial.coeff_divX]
      apply ih p.divX _ (fun i hi => by simpa using hb (i + 1) (Nat.succ_lt_succ hi))
        n (Nat.lt_of_succ_lt_succ hn)
      rw [he, hc, add_zero, pow_succ', mul_dvd_mul_iff_left (ne_of_gt hx)] at hdiv
      exact hdiv

private lemma differenceApprox_zero (n : ℕ) (hn : n < cutoff) :
    (differenceApprox 𝐗).coeff n = 0 := by
  let f : Polynomial ℤ →+* PowerSeries ℂ :=
    (PowerSeries.map (Int.castRingHom ℂ)).comp Polynomial.coeToPowerSeries.ringHom
  have he : (differenceApprox (Polynomial.X : Polynomial ℤ)).eval radix =
      differenceApprox radix := by
    simpa using map_differenceApprox (Polynomial.evalRingHom radix) Polynomial.X
  have hd : radix ^ cutoff ∣ (differenceApprox (Polynomial.X : Polynomial ℤ)).eval radix := by
    rw [he]
    exact @Int.dvd_of_emod_eq_zero (radix ^ cutoff) (differenceApprox radix) packed_coefficients
  have hr : 0 < radix := by
    unfold radix
    exact pow_pos (by decide) _
  have h := polynomial_coeff_eq_zero_of_eval_dvd radix hr cutoff
    (differenceApprox (Polynomial.X : Polynomial ℤ)) hd differenceApprox_bdd n hn
  have hf : f Polynomial.X = 𝐗 := by
    simp only [f, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, PowerSeries.map_X]
  have hm := map_differenceApprox f Polynomial.X
  rw [hf] at hm
  rw [← hm]
  simp only [f, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    PowerSeries.coeff_map, Polynomial.coeff_coe, h, map_zero]

private noncomputable def truncIdeal : Ideal (PowerSeries ℂ) := Ideal.span {𝐗 ^ cutoff}

private lemma trunc_eq {p q : PowerSeries ℂ} :
    Ideal.Quotient.mk truncIdeal p = Ideal.Quotient.mk truncIdeal q ↔
      ∀ n < cutoff, p.coeff n = q.coeff n := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private lemma normalized_dvd :
    𝐗 ^ cutoff ∣ normalized 𝐗 eulerSeries eisensteinSeries := by
  rw [← Ideal.mem_span_singleton]
  change normalized 𝐗 eulerSeries eisensteinSeries ∈ truncIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hA (i : Fin 12) :
      Ideal.Quotient.mk truncIdeal (eulerApprox 𝐗 (level i)) =
        Ideal.Quotient.mk truncIdeal (eulerSeries i) :=
    trunc_eq.mpr fun _ hn => eulerApprox_coeff i hn
  have hE : Ideal.Quotient.mk truncIdeal (eisensteinApprox 𝐗) =
      Ideal.Quotient.mk truncIdeal eisensteinSeries :=
    trunc_eq.mpr fun _ hn => eisensteinApprox_coeff hn
  have hZ : Ideal.Quotient.mk truncIdeal (differenceApprox 𝐗) = 0 := by
    rw [← map_zero (Ideal.Quotient.mk truncIdeal)]
    exact trunc_eq.mpr fun n hn => by simpa using differenceApprox_zero n hn
  simpa only [differenceApprox, normalized, productFactors, map_add, map_sum, map_pow,
    map_mul, map_prod, hA, hE] using hZ

private lemma HasQSeries.sum {ι : Type*} (s : Finset ι)
    {P : ι → PowerSeries ℂ} {F : ι → ℍ → ℂ}
    (hP : ∀ i ∈ s, HasQSeries (P i) (F i)) :
    HasQSeries (∑ i ∈ s, P i) (∑ i ∈ s, F i) := fun z => by
  simpa only [Finset.sum_apply, map_sum, Finset.sum_mul] using
    hasSum_sum (fun i hi => hP i hi z)

private noncomputable def cuspSeries (i : Fin 5) : PowerSeries ℂ :=
  𝐗 ^ cuspOrder i * productFactors eulerSeries (clearedPowers i)

private noncomputable def evenSeries : PowerSeries ℂ :=
  36 * productFactors eulerSeries (fun i => 2 * thetaPowers i) +
    productFactors eulerSeries (fun i => 2 * denominatorPowers i) * eisensteinSeries

private noncomputable def signedSeries (b : Fin 5 → Bool) : PowerSeries ℂ :=
  evenSeries + ∑ i, 𝐂 (sign (b i) * (cuspWeights i : ℂ)) * cuspSeries i

private lemma signedSeries_default :
    signedSeries (fun _ => false) = normalized 𝐗 eulerSeries eisensteinSeries := by
  simp [signedSeries, normalized, evenSeries, cuspSeries, sign]

private lemma evenSeries_spec : HasQSeries (𝐗 ^ 8 * evenSeries) evenForm := by
  have hA := (etaSeries_spec (fun i => 2 * thetaPowers i) (by decide)).smul 36
  have hD := (etaSeries_spec (fun i => 2 * denominatorPowers i) (by decide)).mul
    eisensteinSeries_spec
  convert hA.add hD using 1
  · simp only [evenSeries, productFactors, etaSeries,
      show (∑ i, level i * (2 * thetaPowers i)) / 24 = 8 by decide,
      show (∑ i, level i * (2 * denominatorPowers i)) / 24 = 8 by decide,
      map_ofNat]
    ring
  · rw [etaPowers_even, etaPowers_even]
    ext z
    rfl

private lemma cuspSeries_spec (i : Fin 5) :
    HasQSeries (𝐗 ^ 8 * cuspSeries i) (etaPowers (clearedPowers i)) := by
  have hd : 24 ∣ ∑ j, level j * clearedPowers i j := by fin_cases i <;> decide
  have ho : (∑ j, level j * clearedPowers i j) / 24 = 8 + cuspOrder i := by
    fin_cases i <;> decide
  rw [cuspSeries, ← mul_assoc, ← pow_add, ← ho]
  exact etaSeries_spec _ hd

private lemma signedSeries_spec (b : Fin 5 → Bool) :
    HasQSeries (𝐗 ^ 8 * signedSeries b) (signedFactor b) := by
  have h (i : Fin 5) := (cuspSeries_spec i).smul (sign (b i) * (cuspWeights i : ℂ))
  convert evenSeries_spec.add (HasQSeries.sum Finset.univ (fun i _ => h i)) using 1
  · simp [signedSeries, mul_add, Finset.mul_sum, mul_left_comm]
  · simp [signedFactor, oddTerm, mul_smul]

private lemma gamma0_index_sixty : (CongruenceSubgroup.Gamma0 60).index = 144 := by
  rw [ModularCurve.Gamma0_index, show (60 : ℕ) = (2 ^ 2 * 3) * 5 by decide,
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide :
      Nat.Coprime (2 ^ 2 * 3) 5),
    ArithmeticFunction.isMultiplicative_dedekindPsi.map_mul_of_coprime (by decide :
      Nat.Coprime (2 ^ 2) 3),
    ArithmeticFunction.dedekindPsi_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 2),
    ArithmeticFunction.dedekindPsi_prime (by decide : Nat.Prime 3),
    ArithmeticFunction.dedekindPsi_prime (by decide : Nat.Prime 5)]
  rfl

private lemma period_one : (1 : ℝ) ∈
    (CongruenceSubgroup.Gamma0 60 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp [CongruenceSubgroup.strictPeriods_Gamma0]

private noncomputable def normSeries : PowerSeries ℂ := ∏ b, (𝐗 ^ 8 * signedSeries b)

private lemma normSeries_spec : HasQSeries normSeries normForm :=
  HasQSeries.prod Finset.univ fun b _ => signedSeries_spec b

private lemma normSeries_dvd : 𝐗 ^ 4609 ∣ normSeries := by
  classical
  have hd : 𝐗 ^ cutoff ∣ ∏ b, signedSeries b := by
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (fun _ => false)))
    simpa only [signedSeries_default] using normalized_dvd
  rw [normSeries, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  rw [show (4609 : ℕ) = 8 * 2 ^ 5 + cutoff by decide, pow_add]
  exact mul_dvd_mul_left _ hd

private lemma normForm_zero : normForm = 0 := by
  apply ModularForm.sturm_bound_Gamma0 60
  intro n hn
  rw [gamma0_index_sixty] at hn
  have hn' : n < 4609 := Nat.lt_succ_of_le hn
  rw [← ModularFormClass.qExpansion_coeff_unique one_pos period_one
    (fun z => by simpa only [smul_eq_mul] using normSeries_spec z) n]
  exact PowerSeries.X_pow_dvd_iff.mp normSeries_dvd n hn'

private lemma signedSeries_exists_zero : ∃ b, signedSeries b = 0 := by
  have hzero : normSeries = 0 := by
    apply PowerSeries.ext
    intro n
    have he := ModularFormClass.qExpansion_coeff_unique (f := normForm)
      (c := fun m => normSeries.coeff m) one_pos period_one
      (fun z => by simpa only [smul_eq_mul] using normSeries_spec z) n
    rw [he]
    simp [normForm_zero, qExpansion_zero]
  obtain ⟨b, _, hb⟩ := (Finset.prod_eq_zero_iff.mp hzero)
  exact ⟨b, (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)⟩

private lemma cuspSeries_leading (i : Fin 5) : (cuspSeries i).coeff (cuspOrder i) = 1 := by
  rw [cuspSeries, PowerSeries.coeff_X_pow_mul']
  have he : (PowerSeries.pentagonalSeries ℂ).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [← show pentagonal 0 = 0 by norm_num [pentagonal_def],
      PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  simp [productFactors, eulerSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply, he]

private lemma cuspSeries_below (i : Fin 5) {n : ℕ} (hn : n < cuspOrder i) :
    (cuspSeries i).coeff n = 0 :=
  PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) n hn

private lemma flip_coefficient (b : Fin 5 → Bool) (hb : signedSeries b = 0) (n : ℕ)
    (hn : n < cutoff) :
    ∑ i, ((sign (b i) - 1) * (cuspWeights i : ℂ)) * (cuspSeries i).coeff n = 0 := by
  have hd := PowerSeries.X_pow_dvd_iff.mp normalized_dvd n hn
  rw [← signedSeries_default] at hd
  have he := congrArg (fun p : PowerSeries ℂ => p.coeff n) hb
  simp only [signedSeries, map_add, map_sum, PowerSeries.coeff_C_mul, sign,
    Bool.false_eq_true, ↓reduceIte, one_mul] at hd
  simp only [signedSeries, map_add, map_zero, map_sum, PowerSeries.coeff_C_mul] at he
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  linear_combination he - hd

private lemma sum_fin_five {A : Type*} [AddCommMonoid A] (f : Fin 5 → A) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

-- The terms beginning at orders 1, 2 and 4 determine the signs in turn.
private lemma signedSeries_default_zero : signedSeries (fun _ => false) = 0 := by
  obtain ⟨b, hb⟩ := signedSeries_exists_zero
  have h1 := flip_coefficient b hb 1 (by decide)
  have h01 : (cuspSeries 0).coeff 1 = 1 := cuspSeries_leading 0
  have h31 : (cuspSeries 3).coeff 1 = 1 := cuspSeries_leading 3
  have h11 := cuspSeries_below 1 (show 1 < cuspOrder 1 by decide)
  have h21 := cuspSeries_below 2 (show 1 < cuspOrder 2 by decide)
  have h41 := cuspSeries_below 4 (show 1 < cuspOrder 4 by decide)
  rw [sum_fin_five] at h1
  rw [h01, h11, h21, h31, h41] at h1
  have h03 : b 0 = false ∧ b 3 = false := by
    cases h0 : b 0 <;> cases h3 : b 3 <;> norm_num [h0, h3, cuspWeights, sign] at h1
    exact ⟨rfl, rfl⟩
  have h2 := flip_coefficient b hb 2 (by decide)
  have h12 : (cuspSeries 1).coeff 2 = 1 := cuspSeries_leading 1
  have h22 := cuspSeries_below 2 (show 2 < cuspOrder 2 by decide)
  have h42 : (cuspSeries 4).coeff 2 = 1 := cuspSeries_leading 4
  rw [sum_fin_five] at h2
  rw [h12, h22, h42] at h2
  have h14 : b 1 = false ∧ b 4 = false := by
    cases h1 : b 1 <;> cases h4 : b 4 <;>
      norm_num [h03.1, h03.2, h1, h4, cuspWeights, sign] at h2
    exact ⟨rfl, rfl⟩
  have h4 := flip_coefficient b hb 4 (by decide)
  have h24 : (cuspSeries 2).coeff 4 = 1 := cuspSeries_leading 2
  rw [sum_fin_five] at h4
  rw [h24] at h4
  have h2 : b 2 = false := by
    cases h2 : b 2 <;>
      norm_num [h03.1, h03.2, h14.1, h14.2, h2, cuspWeights, sign] at h4
    rfl
  have he : b = fun _ => false := by
    funext i
    fin_cases i
    · exact h03.1
    · exact h14.1
    · exact h2
    · exact h03.2
    · exact h14.2
  rwa [← he]

private lemma signedFactor_default_zero (z : ℍ) : signedFactor (fun _ => false) z = 0 := by
  have h := signedSeries_spec (fun _ => false) z
  simp only [signedSeries_default_zero, mul_zero, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

private lemma eisenstein_eq (z : ℍ) {q : ℂ} (hQ : 𝕢 (z : ℂ) = q) :
    eForm z = 𝐏 q - 2 * 𝐏 (q ^ 2) - 3 * 𝐏 (q ^ 3) + 4 * 𝐏 (q ^ 4) + 5 * 𝐏 (q ^ 5)
          + 6 * 𝐏 (q ^ 6) - 10 * 𝐏 (q ^ 10) - 12 * 𝐏 (q ^ 12) - 15 * 𝐏 (q ^ 15)
          + 20 * 𝐏 (q ^ 20) + 30 * 𝐏 (q ^ 30) - 60 * 𝐏 (q ^ 60) := by
  change (∑ i, (eWeight i • eAt i) z) = _
  have he (i : Fin 12) : (eWeight i • eAt i) z = eCoeff i * 𝐏 (q ^ level i) := by
    simp only [Pi.smul_apply, smul_eq_mul, eWeight, eAt_apply, ← lambert_eq_e2, qparam_dilate, hQ]
    have hd : (level i : ℂ) ≠ 0 := by exact_mod_cast (level_pos i).ne'
    field_simp
  simp only [he, Fin.sum_univ_succ, eCoeff, eisensteinWeights, level, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Finset.univ_eq_empty,
    Finset.sum_empty, pow_one, one_mul, neg_mul, add_zero]
  ring

private lemma etaPowers_add (r s : Fin 12 → ℕ) (z : ℍ) :
    etaPowers (fun j => r j + s j) z = etaPowers r z * etaPowers s z := by
  simp only [etaPowers, pow_add, Finset.prod_mul_distrib]

private lemma thetaForm_eval (z : ℍ) {q : ℂ} (hQ : 𝕢 (z : ℂ) = q) (hq : ‖q‖ < 1) :
    thetaForm z = denominatorForm z * ((φ (q ^ 3)) ^ 2 * (φ (q ^ 5)) ^ 2) := by
  change etaProduct thetaPowers z =
    etaProduct denominatorPowers z * ((φ (q ^ 3)) ^ 2 * (φ (q ^ 5)) ^ 2)
  rw [← etaPowers_even thetaPowers, ← etaPowers_even denominatorPowers,
    etaPowers_at _ (by decide) z hQ hq, etaPowers_at _ (by decide) z hQ hq,
    phi_eq_products _ (norm_pow_lt_one hq (by decide : (3 : ℕ) ≠ 0)),
    phi_eq_products _ (norm_pow_lt_one hq (by decide : (5 : ℕ) ≠ 0))]
  simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, level, thetaPowers, denominatorPowers,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_empty, ← pow_mul]
  norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, pow_zero, one_mul, mul_one]
  have hpow (n : ℕ) (hn : n ≠ 0) : 𝔣 (q ^ n) ≠ 0 := raw_ne_zero _ (norm_pow_lt_one hq hn)
  field_simp [hpow 3 (by decide), hpow 5 (by decide), hpow 12 (by decide), hpow 20 (by decide)]

private lemma cuspTerms_eval (z : ℍ) {q : ℂ} (hQ : 𝕢 (z : ℂ) = q) (hq : ‖q‖ < 1) :
    (∑ i, oddTerm i z) = denominatorForm z *
      (120 * q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
        + 336 * q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
        + 480 * q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60)
        - 96 * q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10)
        - 192 * q ^ 2 * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20)) := by
  have he (i : Fin 5) : oddTerm i z =
      denominatorForm z * ((cuspWeights i : ℂ) * etaPowers (cuspPowers i) z) := by
    change (cuspWeights i : ℂ) * etaPowers (clearedPowers i) z =
      etaProduct denominatorPowers z * ((cuspWeights i : ℂ) * etaPowers (cuspPowers i) z)
    change (cuspWeights i : ℂ) * etaPowers (fun j =>
      2 * denominatorPowers j + cuspPowers i j) z = _
    rw [etaPowers_add, etaPowers_even]
    ring
  have hd (i : Fin 5) : 24 ∣ ∑ j, level j * cuspPowers i j := by fin_cases i <;> decide
  simp only [he, etaPowers_at _ (hd _) z hQ hq, ← Finset.mul_sum]
  congr 1
  simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, level, cuspPowers, cuspWeights,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.sum_empty]
  norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, pow_zero, pow_one, one_mul, mul_one,
    add_zero, Int.cast_ofNat, Int.cast_neg]
  ring

end Helpers

/-- **Eisenstein-series formula for $\varphi(q^3)^2\varphi(q^5)^2$.** Let $q$ be
a complex number with $|q| < 1$. Write $\varphi(x) = \sum_{n \in \mathbb{Z}} x^{n^2}$ for
Ramanujan's theta function, $f_k = \prod_{m \ge 1} (1 - q^{km})$, and $P_k = P(q^k)$, where
$P(x) = 1 - 24 \sum_{m \ge 1} m x^m / (1 - x^m)$ is the weight-two Eisenstein series. Then
$$
\varphi(q^3)^2\varphi(q^5)^2 = -\tfrac{1}{36}(P_1 - 2P_2 - 3P_3 + 4P_4 + 5P_5 + 6P_6 - 10P_{10} -
12P_{12} - 15P_{15} + 20P_{20} + 30P_{30} - 60P_{60}) - \tfrac{2}{3}(5q f_1 f_3 f_5 f_{15} +
14q^2 f_2 f_6 f_{10} f_{30} + 20q^4 f_4 f_{12} f_{20} f_{60} - 4q f_3 f_5 f_6 f_{10} -
8q^2 f_6 f_{10} f_{12} f_{20}).
$$

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Lemma 4.4. -/
public theorem phi_sq_three_mul_phi_sq_five_eisenstein (q : ℂ) (hq : ‖q‖ < 1) :
    (φ (q ^ 3)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      -(1 / 36) * (𝐏 q - 2 * 𝐏 (q ^ 2) - 3 * 𝐏 (q ^ 3) + 4 * 𝐏 (q ^ 4) + 5 * 𝐏 (q ^ 5)
          + 6 * 𝐏 (q ^ 6) - 10 * 𝐏 (q ^ 10) - 12 * 𝐏 (q ^ 12) - 15 * 𝐏 (q ^ 15)
          + 20 * 𝐏 (q ^ 20) + 30 * 𝐏 (q ^ 30) - 60 * 𝐏 (q ^ 60))
        - 2 / 3 * (5 * q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
          + 14 * q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
          + 20 * q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60)
          - 4 * q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10)
          - 8 * q ^ 2 * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20))
    := by
  by_cases hq0 : q = 0
  · subst q
    have hφ : φ (0 : ℂ) = 1 := by
      rw [phi_eq_products 0 hq]
      simp [QPochhammer.qPochhammerInfRaw]
    norm_num [hφ, zero_pow (Nat.succ_ne_zero _)]
  · let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hq0⟩
    have hz : 𝕢 (z : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq0
    have hD : denominatorForm z ≠ 0 := by
      change (∏ i, (η (dilate i • z : ℍ) ^ 2) ^ denominatorPowers i) ≠ 0
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (pow_ne_zero _ (eta_ne_zero (dilate i • z : ℍ).2))
    have h := signedFactor_default_zero z
    simp only [signedFactor, Pi.add_apply, Finset.sum_apply, sign,
      Bool.false_eq_true, ↓reduceIte, one_smul] at h
    simp only [evenForm, FunLike.coe_add, FunLike.coe_smul, ModularForm.mcast_apply,
      ModularForm.coe_mul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [thetaForm_eval z hz hq, eisenstein_eq z hz, cuspTerms_eval z hz hq] at h
    apply mul_left_cancel₀ hD
    linear_combination h / 36

end

end MetaMathlibExt
