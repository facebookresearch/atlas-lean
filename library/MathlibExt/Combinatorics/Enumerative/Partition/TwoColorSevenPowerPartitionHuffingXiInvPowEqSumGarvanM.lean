/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat
public import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartition
public import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionSevenPowDvdGarvanYEven
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.RingTheory.PowerSeries.Expand
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import MathlibExt.NumberTheory.ModularForms.Gamma0Index
import MathlibExt.NumberTheory.ModularForms.OldForms
import MathlibExt.NumberTheory.ModularForms.SturmBoundGamma0
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.IntervalCases

/-!
# Garvan's matrix and huffing

`MetaMathlibExt.huffing_xi_inv_pow_eq_sum_garvanM` expresses the huffed powers of
$\xi^{-1}$ as finite sums with coefficients from Garvan's matrix.

Source: D. S. Gireesh, C. Shivashankar, and B. Hemanthkumar, *On 2-Color Partitions in Which
the Parts of One Color Are Restricted to Multiples of 7^k*, INTEGERS 26 (2026), Article A94,
Lemma 1.
-/

namespace MetaMathlibExt

private theorem garvanM_eq_zero_of_outside (i j : ℕ)
    (h : j = 0 ∨ 2 * i < j ∨ 7 * j < 2 * i) : garvanM i j = 0 := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    by_cases hi : i < 8
    · by_cases hj : j < 15
      · have table : ∀ r : Fin 8, ∀ c : Fin 15,
            (c.val = 0 ∨ 2 * r.val < c.val ∨ 7 * c.val < 2 * r.val) →
              garvanM r.val c.val = 0 := by decide
        exact table ⟨i, hi⟩ ⟨j, hj⟩ h
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 15 := ⟨j - 15, by omega⟩
        interval_cases i <;> rfl
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 8 := ⟨i - 8, by omega⟩
    by_cases hj : j < 3
    · interval_cases j <;> rfl
    obtain ⟨c, rfl⟩ : ∃ c, j = c + 3 := ⟨j - 3, by omega⟩
    rw [garvanM_rec]
    have zero (a b : ℕ) (ha : a < r + 8)
        (hout : 2 * (r + 8) < c + 3 → 2 * a < b)
        (hsmall : 7 * (c + 3) < 2 * (r + 8) → 7 * b < 2 * a) :
        garvanM a b = 0 := ih a ha b (by omega)
    simp only [zero (r + 5) (c + 2) (by omega) (by omega) (by omega),
      zero (r + 6) (c + 2) (by omega) (by omega) (by omega),
      zero (r + 7) (c + 2) (by omega) (by omega) (by omega),
      zero (r + 1) (c + 1) (by omega) (by omega) (by omega),
      zero (r + 2) (c + 1) (by omega) (by omega) (by omega),
      zero (r + 3) (c + 1) (by omega) (by omega) (by omega),
      zero (r + 4) (c + 1) (by omega) (by omega) (by omega),
      zero (r + 5) (c + 1) (by omega) (by omega) (by omega),
      zero (r + 6) (c + 1) (by omega) (by omega) (by omega),
      zero (r + 7) (c + 1) (by omega) (by omega) (by omega),
      mul_zero, add_zero]

open ModularForm UpperHalfPlane Complex
open scoped MatrixGroups ModularForm UpperHalfPlane Real Manifold

-- The residues modulo 3 and 4 determine the exponent of the eta-squared multiplier modulo 12.
private def etaCode {n : ℕ} (s a b c d : ZMod n) : ZMod n :=
  if a = 1 ∨ a = -1 then
    a * (b - c) + if a = -1 then 2 * s else 0
  else
    c * (d + a) + (if c = 1 then 2 * s else 0) - s

private theorem etaCode_three_steps :
    ∀ a b c d : ZMod 3, a * d - b * c = 1 →
      etaCode 0 b (-a) d (-c) = etaCode 0 a b c d ∧
      etaCode 0 a (a + b) c (c + d) = etaCode 0 a b c d + 1 := by decide

private theorem etaCode_four_steps :
    ∀ a b c d : ZMod 4, a * d - b * c = 1 →
      etaCode 1 b (-a) d (-c) = etaCode 1 a b c d + 1 ∧
      etaCode 1 a (a + b) c (c + d) = etaCode 1 a b c d + 1 := by decide

private def matrixCode (A : SL(2, ℤ)) : ZMod 12 :=
  4 * (etaCode (0 : ZMod 3) (A 0 0) (A 0 1) (A 1 0) (A 1 1)).val +
    9 * (etaCode (1 : ZMod 4) (A 0 0) (A 0 1) (A 1 0) (A 1 1)).val

private theorem matrixCode_one : matrixCode 1 = 0 := by decide

private theorem matrixCode_steps (A : SL(2, ℤ)) :
    matrixCode (A * ModularGroup.S) = matrixCode A + 9 ∧
    matrixCode (A * ModularGroup.T) = matrixCode A + 1 := by
  have det : A 0 0 * A 1 1 - A 0 1 * A 1 0 = (1 : ℤ) := by
    rw [← Matrix.det_fin_two, A.det_coe]
  have h₃ := etaCode_three_steps (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using
      congrArg (Int.cast : ℤ → ZMod 3) det)
  have h₄ := etaCode_four_steps (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one] using
      congrArg (Int.cast : ℤ → ZMod 4) det)
  have add₃ (x : ZMod 3) :
      4 * ((x + 1).val : ZMod 12) = 4 * (x.val : ZMod 12) + 4 := by decide +revert
  have add₄ (x : ZMod 4) :
      9 * ((x + 1).val : ZMod 12) = 9 * (x.val : ZMod 12) + 9 := by decide +revert
  constructor
  · unfold matrixCode
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add, add_zero,
      mul_neg, Int.cast_neg]
    rw [h₃.1, h₄.1, add₄]
    ring
  · unfold matrixCode
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero,
      Int.cast_add]
    rw [h₃.2, h₄.2, add₃, add₄]
    ring_nf
    rw [show (13 : ZMod 12) = 1 by decide]

private theorem matrixCode_mul (A B : SL(2, ℤ)) :
    matrixCode (A * B) = matrixCode A + matrixCode B := by
  have h : B ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  revert A
  induction h using Subgroup.closure_induction with
  | mem B hB =>
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hB :
        B = ModularGroup.S ∨ B = ModularGroup.T) with rfl | rfl
    · intro A
      have hS : matrixCode ModularGroup.S = 9 := by
        simpa [matrixCode_one] using (matrixCode_steps 1).1
      rw [(matrixCode_steps A).1, hS]
    · intro A
      have hT : matrixCode ModularGroup.T = 1 := by
        simpa [matrixCode_one] using (matrixCode_steps 1).2
      rw [(matrixCode_steps A).2, hT]
  | one => simp [matrixCode_one]
  | mul B C _ _ hB hC => intro A; rw [← mul_assoc, hC, hB, hC, add_assoc]
  | inv B _ hB =>
    intro A
    have ha := hB (A * B⁻¹)
    have hb := hB B⁻¹
    simp only [inv_mul_cancel, matrixCode_one] at ha hb
    apply add_right_cancel (b := matrixCode B)
    rw [← ha, add_assoc, ← hb, add_zero, mul_assoc, inv_mul_cancel, mul_one]

private noncomputable def etaRoot : ℂ := Complex.exp (2 * π * Complex.I / 12)

private theorem etaRoot_pow_twelve : etaRoot ^ 12 = 1 := by
  rw [etaRoot, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  ring

private noncomputable def etaPhase (n : ZMod 12) : ℂ := etaRoot ^ n.val

private theorem etaPhase_add (m n : ZMod 12) : etaPhase (m + n) = etaPhase m * etaPhase n := by
  unfold etaPhase
  rw [ZMod.val_add, ← pow_add]
  nth_rw 2 [← Nat.mod_add_div (m.val + n.val) 12]
  rw [pow_add, pow_mul, etaRoot_pow_twelve, one_pow, mul_one]

private theorem etaPhase_zero : etaPhase 0 = 1 := by simp [etaPhase]

private noncomputable def etaSquared (z : ℍ) : ℂ := ModularForm.eta z ^ 2

private theorem etaSquared_slash_S :
    etaSquared ∣[(1 : ℤ)] ModularGroup.S = (-Complex.I) • etaSquared := by
  funext z
  have he : ModularForm.eta (-(z : ℂ)⁻¹) =
      (Complex.sqrt Complex.I)⁻¹ * (Complex.sqrt (z : ℂ) * ModularForm.eta z) := by
    simpa [neg_div] using ModularForm.eta_comp_eq_csqrt_I_inv z.2
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_S_smul]
  have hs (w : ℂ) : w.sqrt ^ 2 = w := Complex.cpow_nat_inv_pow w two_ne_zero
  simp only [etaSquared, inv_neg, he, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hs,
    zpow_neg, zpow_one]
  have hd : UpperHalfPlane.denom ModularGroup.S z = (z : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.S]
  rw [hd, Complex.inv_I]
  field_simp [z.ne_zero]

private theorem etaSquared_slash_T :
    etaSquared ∣[(1 : ℤ)] ModularGroup.T = etaRoot • etaSquared := by
  funext z
  have hperiod (n : ℕ) : ModularForm.eta_q n ((z : ℂ) + 1) = ModularForm.eta_q n z := by
    simp only [ModularForm.eta_q_eq_pow, mul_add, mul_one, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hq : Function.Periodic.qParam 24 ((z : ℂ) + 1) =
      Complex.exp (2 * π * Complex.I / 24) * Function.Periodic.qParam 24 z := by
    unfold Function.Periodic.qParam
    rw [mul_add, add_div, Complex.exp_add, mul_one, mul_comm]
    norm_num
  have hd : UpperHalfPlane.denom ModularGroup.T z = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.T]
  rw [ModularForm.SL_slash_apply, hd]
  simp only [etaSquared, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    Complex.ofReal_one, Pi.smul_apply, smul_eq_mul, one_zpow, mul_one]
  rw [add_comm (1 : ℂ)]
  simp only [ModularForm.eta, hq, hperiod, mul_pow]
  have hs : Complex.exp (2 * π * Complex.I / 24) ^ 2 = etaRoot := by
    rw [← Complex.exp_nat_mul, etaRoot]
    congr 1
    ring
  rw [hs]
  ring

private theorem etaPhase_nine : etaPhase 9 = -Complex.I := by
  change etaRoot ^ 9 = -Complex.I
  rw [etaRoot, ← Complex.exp_nat_mul]
  have h : ((9 : ℕ) : ℂ) * (2 * π * Complex.I / 12) =
      2 * π * Complex.I - π / 2 * Complex.I := by ring
  rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, Complex.exp_pi_div_two_mul_I,
    one_div, Complex.inv_I]

private theorem etaSquared_slash (A : SL(2, ℤ)) :
    etaSquared ∣[(1 : ℤ)] A = etaPhase (matrixCode A) • etaSquared := by
  have h : A ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  induction h using Subgroup.closure_induction with
  | mem A hA =>
    rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hA :
        A = ModularGroup.S ∨ A = ModularGroup.T) with rfl | rfl
    · have hS : matrixCode ModularGroup.S = 9 := by
        simpa [matrixCode_one] using (matrixCode_steps 1).1
      rw [hS, etaPhase_nine, etaSquared_slash_S]
    · have hT : matrixCode ModularGroup.T = 1 := by
        simpa [matrixCode_one] using (matrixCode_steps 1).2
      rw [hT, etaSquared_slash_T]
      change etaRoot • etaSquared = etaRoot ^ 1 • etaSquared
      rw [pow_one]
  | one => simp [matrixCode_one, etaPhase_zero]
  | mul A B _ _ hA hB =>
    rw [SlashAction.slash_mul, hA, ModularForm.SL_smul_slash, hB, smul_smul,
      matrixCode_mul, etaPhase_add]
  | inv A _ hA =>
    have h := congrArg (fun f : ℍ → ℂ => f ∣[(1 : ℤ)] A⁻¹) hA
    simp only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one,
      ModularForm.SL_smul_slash] at h
    have hc : etaPhase (matrixCode A⁻¹) * etaPhase (matrixCode A) = 1 := by
      rw [← etaPhase_add, ← matrixCode_mul, inv_mul_cancel, matrixCode_one, etaPhase_zero]
    nth_rw 2 [h]
    rw [smul_smul, hc, one_smul]

open CongruenceSubgroup

private theorem phase_for_rescale (A B : SL(2, ℤ)) (d : ℕ)
    (ha : B 0 0 = A 0 0) (hb : B 0 1 = (d : ℤ) * A 0 1)
    (hc : (d : ℤ) * B 1 0 = A 1 0) (he : B 1 1 = A 1 1)
    (hd : d = 1 ∨ d = 7 ∨ d = 49) :
    etaPhase (matrixCode B) ^ (if d = 7 then 2 else 1) =
      etaPhase (matrixCode A) ^ (if d = 7 then 2 else 1) := by
  have mul₃ : (d : ZMod 3) = 1 := by rcases hd with rfl | rfl | rfl <;> decide
  have h₃b : (B 0 1 : ZMod 3) = (A 0 1 : ZMod 3) := by
    simp [hb, mul₃]
  have h₃c : (B 1 0 : ZMod 3) = (A 1 0 : ZMod 3) := by
    simpa only [Int.cast_mul, Int.cast_natCast, mul₃, one_mul] using
      congrArg (Int.cast : ℤ → ZMod 3) hc
  have h₃ : etaCode (0 : ZMod 3) (B 0 0) (B 0 1) (B 1 0) (B 1 1) =
      etaCode 0 (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by rw [ha, he, h₃b, h₃c]
  rcases eq_or_ne d 7 with rfl | h7
  · have h₄b : (B 0 1 : ZMod 4) = -(A 0 1 : ZMod 4) := by
      rw [hb, Int.cast_mul]
      change (7 : ZMod 4) * _ = _
      rw [(by decide : (7 : ZMod 4) = -1), neg_one_mul]
    have h₄c : (B 1 0 : ZMod 4) = -(A 1 0 : ZMod 4) := by
      have h := congrArg (Int.cast : ℤ → ZMod 4) hc
      change (((7 : ℤ) * B 1 0 : ℤ) : ZMod 4) = _ at h
      rw [Int.cast_mul, (by decide : ((7 : ℤ) : ZMod 4) = -1), neg_one_mul] at h
      rw [← h, neg_neg]
    have h₄ : ∀ a b c e : ZMod 4,
        2 * (9 * ((etaCode 1 a (-b) (-c) e).val : ZMod 12)) =
          2 * (9 * ((etaCode 1 a b c e).val : ZMod 12)) := by decide
    simp only [ite_true, pow_two, ← etaPhase_add]
    unfold matrixCode
    rw [ha, he, h₃b, h₃c, h₄b, h₄c]
    congr 1
    rw [← two_mul, ← two_mul, mul_add, mul_add, h₄]
  · have mul₄ : (d : ZMod 4) = 1 := by
      rcases hd with rfl | rfl | rfl
      · decide
      · contradiction
      · decide
    have h₄b : (B 0 1 : ZMod 4) = (A 0 1 : ZMod 4) := by simp [hb, mul₄]
    have h₄c : (B 1 0 : ZMod 4) = (A 1 0 : ZMod 4) := by
      simpa only [Int.cast_mul, Int.cast_natCast, mul₄, one_mul] using
        congrArg (Int.cast : ℤ → ZMod 4) hc
    simp only [h7, ite_false, pow_one, matrixCode]
    rw [ha, he, h₃b, h₃c, h₄b, h₄c]

private theorem eta_scaled_transform (d : ℕ) (hd : d = 1 ∨ d = 7 ∨ d = 49)
    (A : SL(2, ℤ)) (hA : A ∈ Gamma0 49) (z : ℍ) :
    etaSquared (heckeDiagMatrix d • (A • z)) ^ (if d = 7 then 2 else 1) =
      (etaPhase (matrixCode A) * UpperHalfPlane.denom A z) ^ (if d = 7 then 2 else 1) *
        etaSquared (heckeDiagMatrix d • z) ^ (if d = 7 then 2 else 1) := by
  have hd₀ : d ≠ 0 := by rcases hd with rfl | rfl | rfl <;> decide
  have hdiv : d * 1 ∣ 49 := by rcases hd with rfl | rfl | rfl <;> decide
  obtain ⟨B, _, hB⟩ := CuspForm.exists_cocycle_rescale hdiv hA
  have entry (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i j) hB
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at entry
  have ha : B 0 0 = A 0 0 := by
    apply mul_left_cancel₀ (by exact_mod_cast hd₀ : (d : ℤ) ≠ 0)
    simpa [mul_comm] using (entry 0 0).symm
  have hb : B 0 1 = (d : ℤ) * A 0 1 := by simpa using (entry 0 1).symm
  have hc : (d : ℤ) * B 1 0 = A 1 0 := by simpa [mul_comm] using (entry 1 0).symm
  have he : B 1 1 = A 1 1 := by simpa using (entry 1 1).symm
  have hconj : heckeDiagMatrix d * Matrix.SpecialLinearGroup.mapGL ℝ A =
      Matrix.SpecialLinearGroup.mapGL ℝ B * heckeDiagMatrix d := by
    apply Units.ext
    change (heckeDiagMatrix d).val * _ = _ * (heckeDiagMatrix d).val
    rw [val_heckeDiagMatrix hd₀]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
        ha, hb, he, ← hc, mul_comm]
  have hsmul : heckeDiagMatrix d • (A • z) = B • (heckeDiagMatrix d • z) := by
    change heckeDiagMatrix d • (Matrix.SpecialLinearGroup.mapGL ℝ A • z) =
      Matrix.SpecialLinearGroup.mapGL ℝ B • (heckeDiagMatrix d • z)
    rw [← mul_smul, ← mul_smul, hconj]
  have hdenom : UpperHalfPlane.denom B ((heckeDiagMatrix d • z : ℍ) : ℂ) =
      UpperHalfPlane.denom A z := by
    rw [UpperHalfPlane.denom, UpperHalfPlane.denom, coe_heckeDiagMatrix_smul hd₀]
    change (((B 1 0 : ℤ) : ℝ) : ℂ) * _ + (((B 1 1 : ℤ) : ℝ) : ℂ) =
      (((A 1 0 : ℤ) : ℝ) : ℂ) * _ + (((A 1 1 : ℤ) : ℝ) : ℂ)
    rw [he, ← hc]
    push_cast
    ring
  have hf := congrFun (etaSquared_slash B) (heckeDiagMatrix d • z)
  rw [ModularForm.SL_slash_apply, hdenom, zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul] at hf
  have ht := (mul_inv_eq_iff_eq_mul₀ (UpperHalfPlane.denom_ne_zero _ _)).mp hf
  rw [hsmul, ht, mul_pow, mul_pow, phase_for_rescale A B d ha hb hc he hd]
  ring

private def etaEven {R : Type*} [CommRing R] (a b c : R) : R :=
  b ^ 2 - 35 * a * b * c - 7 * a ^ 3 * c - 49 * a ^ 2 * c ^ 2 - 343 * a * c ^ 3

private def etaOdd {R : Type*} [CommRing R] (a b c : R) : R :=
  7 * a * b + 49 * b * c + a ^ 3 + 21 * a ^ 2 * c + 147 * a * c ^ 2 + 343 * c ^ 3

-- Taking a difference of squares and cubing it gives weight 24 and kills the multiplier.
private def etaNorm {R : Type*} [CommRing R] (a b c : R) : R :=
  (etaEven a b c ^ 2 - a * c * etaOdd a b c ^ 2) ^ 3

private theorem etaNorm_scale {R : Type*} [CommRing R] (a b c u : R) :
    etaNorm (u * a) (u ^ 2 * b) (u * c) = u ^ 24 * etaNorm a b c := by
  unfold etaNorm etaEven etaOdd
  ring

private noncomputable def etaIdentity (z : ℍ) : ℂ :=
  etaNorm (etaSquared z) (etaSquared (heckeDiagMatrix 7 • z) ^ 2)
    (etaSquared (heckeDiagMatrix 49 • z))

private theorem etaPhase_pow (x : ZMod 12) : etaPhase x ^ 24 = 1 := by
  have h : etaRoot ^ 24 = 1 := by
    rw [show (24 : ℕ) = 12 * 2 by decide, pow_mul, etaRoot_pow_twelve, one_pow]
  rw [etaPhase, ← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]

private theorem etaIdentity_slash (A : SL(2, ℤ)) (hA : A ∈ Gamma0 49) :
    etaIdentity ∣[(24 : ℤ)] A = etaIdentity := by
  funext z
  have h₁ := eta_scaled_transform 1 (Or.inl rfl) A hA z
  have h₇ := eta_scaled_transform 7 (Or.inr (Or.inl rfl)) A hA z
  have h₄₉ := eta_scaled_transform 49 (Or.inr (Or.inr rfl)) A hA z
  simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 7), pow_one, heckeDiagMatrix_one, one_smul] at h₁
  simp only [ite_true] at h₇
  simp only [ite_eq_right (by decide : (49 : ℕ) ≠ 7), pow_one] at h₄₉
  rw [ModularForm.SL_slash_apply]
  conv_lhs => arg 1; unfold etaIdentity; rw [h₁, h₇, h₄₉, etaNorm_scale]
  simp only [mul_pow, etaPhase_pow, one_mul, zpow_neg, zpow_ofNat]
  change _ * etaIdentity z * _ = etaIdentity z
  field_simp [UpperHalfPlane.denom_ne_zero]

-- The twelfth powers of the rescaled eta-squared factors are rescaled discriminants.
private noncomputable def deltaOne : CuspForm (Gamma0 1) 12 where
  toFun := CuspForm.discriminant
  holo' := CuspForm.discriminant.holo'
  slash_action_eq' := by
    rintro _ ⟨A, _, rfl⟩
    exact CuspForm.discriminant.slash_action_eq' _ ⟨A, rfl⟩
  zero_at_cusps' hr := CuspForm.discriminant.zero_at_cusps' (hr.mono (by
    rintro _ ⟨A, _, rfl⟩
    exact ⟨A, rfl⟩))

private noncomputable def deltaAtLevel (d : ℕ) (hd : d * 1 ∣ 49) :
    CuspForm (Gamma0 49) 12 :=
  ((d : ℂ) ^ 11)⁻¹ • CuspForm.rescaleLin hd 12 deltaOne

private theorem deltaAtLevel_apply (d : ℕ) (hd : d * 1 ∣ 49) (z : ℍ) :
    deltaAtLevel d hd z = etaSquared (heckeDiagMatrix d • z) ^ 12 := by
  have hd₀ : d ≠ 0 := by rintro rfl; norm_num at hd
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd₀
  simp only [deltaAtLevel, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    CuspForm.coe_rescaleLin_apply, slash_heckeDiagMatrix_apply _ hd₀]
  change ((d : ℂ) ^ 11)⁻¹ * ((d : ℂ) ^ 11 * ModularForm.eta _ ^ 24) = _
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hdc), one_mul]
  simp only [etaSquared, ← pow_mul]

private noncomputable def cuspVariable (d : ℕ) (g : GL (Fin 2) ℝ) (z : ℍ) : ℂ :=
  UpperHalfPlane.σ g (etaSquared (heckeDiagMatrix d • (g • z))) *
    ((|g.det.val| : ℝ) : ℂ) / UpperHalfPlane.denom g z

private theorem cuspVariable_bounded (d : ℕ) (hd : d * 1 ∣ 49) (g : GL (Fin 2) ℝ)
    {r : OnePoint ℝ} (hr : IsCusp r ((Gamma0 49 : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ))) (hg : g • OnePoint.infty = r) :
    UpperHalfPlane.IsBoundedAtImInfty (cuspVariable d g) := by
  have h := ((deltaAtLevel d hd).zero_at_cusps' hr g hg).isBoundedAtImInfty
  have heq (z : ℍ) : cuspVariable d g z ^ 12 =
      (((deltaAtLevel d hd : ℍ → ℂ) ∣[(12 : ℤ)] g) z) * ((|g.det.val| : ℝ) : ℂ) := by
    rw [cuspVariable, ModularForm.slash_apply, deltaAtLevel_apply, div_pow, mul_pow, ← map_pow]
    norm_num [zpow_neg, div_eq_mul_inv]
    ring
  obtain ⟨M, A, hA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp h
  refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨max 1 (M * ‖((|g.det.val| : ℝ) : ℂ)‖),
    A, fun z hz => ?_⟩
  have hpow : ‖cuspVariable d g z‖ ^ 12 ≤ max 1 (M * ‖((|g.det.val| : ℝ) : ℂ)‖) := by
    rw [← norm_pow, heq, norm_mul]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_right (hA z hz) (norm_nonneg _))
  by_cases hz₁ : ‖cuspVariable d g z‖ ≤ 1
  · exact hz₁.trans (le_max_left ..)
  · exact (le_self_pow₀ (le_of_not_ge hz₁) (by decide : (12 : ℕ) ≠ 0)).trans hpow

private theorem map_etaNorm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b c : R) :
    f (etaNorm a b c) = etaNorm (f a) (f b) (f c) := by
  simp only [etaNorm, etaEven, etaOdd, map_pow, map_mul, map_add, map_sub, map_ofNat]

private theorem cusp_slash_value (g : GL (Fin 2) ℝ) (z : ℍ) :
    (etaIdentity ∣[(24 : ℤ)] g) z =
      etaNorm (cuspVariable 1 g z) (cuspVariable 7 g z ^ 2) (cuspVariable 49 g z) *
        ((|g.det.val| : ℝ) : ℂ)⁻¹ := by
  let D : ℂ := ((|g.det.val| : ℝ) : ℂ)
  let u := D / UpperHalfPlane.denom g z
  have hv (d : ℕ) : cuspVariable d g z =
      u * UpperHalfPlane.σ g (etaSquared (heckeDiagMatrix d • (g • z))) := by
    unfold cuspVariable u D
    ring
  rw [hv, hv, hv, mul_pow, etaNorm_scale, ModularForm.slash_apply]
  simp only [etaIdentity, heckeDiagMatrix_one, one_smul]
  have scale (w : ℂ) : w * D ^ (23 : ℕ) * (UpperHalfPlane.denom g z ^ 24)⁻¹ =
      u ^ 24 * w * D⁻¹ := by
    have hd : D ≠ 0 := by dsimp [D]; exact_mod_cast abs_ne_zero.mpr g.det.ne_zero
    dsimp only [u]
    field_simp [hd, UpperHalfPlane.denom_ne_zero]
  have hm (a b c : ℂ) : (UpperHalfPlane.σ g) (etaNorm a b c) =
      etaNorm ((UpperHalfPlane.σ g) a) ((UpperHalfPlane.σ g) b) ((UpperHalfPlane.σ g) c) :=
    map_etaNorm (UpperHalfPlane.σ g).toRingHom a b c
  rw [hm, map_pow]
  exact scale _

private theorem etaIdentity_bounded {r : OnePoint ℝ}
    (hr : IsCusp r ((Gamma0 49 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :
    r.IsBoundedAt etaIdentity 24 := by
  intro g hg
  let S := UpperHalfPlane.boundedAtImInftySubalgebra ℂ
  let v (d : ℕ) (hd : d * 1 ∣ 49) : S :=
    ⟨cuspVariable d g, cuspVariable_bounded d hd g hr hg⟩
  let D : ℂ := ((|g.det.val| : ℝ) : ℂ)
  let w := etaNorm (v 1 (by decide)) (v 7 (by decide) ^ 2) (v 49 (by decide))
  have h := S.mul_mem w.property (S.algebraMap_mem D⁻¹)
  apply Eq.subst (motive := UpperHalfPlane.IsBoundedAtImInfty) _ h
  funext z
  rw [cusp_slash_value]
  let ev := (Pi.evalRingHom _ z).comp S.val.toRingHom
  change ev w * D⁻¹ = _
  rw [show ev w = _ from map_etaNorm ev _ _ _, map_pow]
  rfl

private theorem etaIdentity_holo : MDiff etaIdentity := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have he (d : ℕ) (hd : 0 < d) :
      DifferentiableOn ℂ (fun z : ℂ => ModularForm.eta ((d : ℂ) * z))
        {z | 0 < z.im} := by
    intro z hz
    have hp : (d : ℂ) * z ∈ upperHalfPlaneSet := by
      change 0 < ((d : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos (by exact_mod_cast hd : 0 < (d : ℝ)) hz
    exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hp).comp z
      (by fun_prop)).differentiableWithinAt
  have hv : Set.EqOn (etaIdentity ∘ UpperHalfPlane.ofComplex)
      (fun z => etaNorm (ModularForm.eta ((1 : ℕ) * z) ^ 2)
        ((ModularForm.eta ((7 : ℕ) * z) ^ 2) ^ 2) (ModularForm.eta ((49 : ℕ) * z) ^ 2))
      {z | 0 < z.im} := by
    intro z hz
    simp only [Function.comp_apply, etaIdentity, etaSquared,
      coe_heckeDiagMatrix_smul (by decide : (7 : ℕ) ≠ 0),
      coe_heckeDiagMatrix_smul (by decide : (49 : ℕ) ≠ 0),
      UpperHalfPlane.ofComplex_apply_of_im_pos hz, Nat.cast_one, one_mul]
  refine DifferentiableOn.congr ?_ hv
  unfold etaNorm etaEven etaOdd
  have h₁ := he 1 (by decide)
  have h₇ := he 7 (by decide)
  have h₄₉ := he 49 (by decide)
  fun_prop

private noncomputable def etaModularForm : ModularForm (Gamma0 49) 24 where
  toFun := etaIdentity
  slash_action_eq' := by rintro _ ⟨A, hA, rfl⟩; exact etaIdentity_slash A hA
  holo' := etaIdentity_holo
  bdd_at_cusps' := etaIdentity_bounded

open PowerSeries
open PowerSeries.WithPiTopology

private noncomputable def eulerSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) : R⟦X⟧ :=
  expand k hk (pentagonalSeries R)

private theorem eulerSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) (hk : k ≠ 0) :
    eulerSeries R k hk = ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (k * (n + 1))) := by
  have hcont : Continuous (expand k hk (R := R)) := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    intro n
    simp only [coeff_expand]
    split_ifs
    · exact (continuous_coeff R _).continuousAt
    · exact tendsto_const_nhds
  rw [eulerSeries, ← tprod_one_sub_X_pow R,
    (multipliable_one_sub_X_pow R).map_tprod _ hcont]
  simp only [map_sub, map_one, map_pow, expand_X, pow_mul]

private theorem eulerSeries_constant (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    (eulerSeries R k hk).constantCoeff = 1 := by
  rw [eulerSeries, constantCoeff_expand, ← coeff_zero_eq_constantCoeff]
  simpa only [show pentagonal 0 = 0 by norm_num [pentagonal_def], Int.negOnePow_zero, Units.val_one,
    Int.cast_one] using (coeff_pentagonalSeries_pentagonal R (0 : ℤ))

private def clearedEven {R : Type*} [CommRing R] (x a b c : R) : R :=
  x ^ 2 * b ^ 8 - 35 * x ^ 5 * a ^ 2 * b ^ 4 * c ^ 2 - 7 * x ^ 4 * a ^ 6 * c ^ 2 -
    49 * x ^ 8 * a ^ 4 * c ^ 4 - 343 * x ^ 12 * a ^ 2 * c ^ 6

private def clearedOdd {R : Type*} [CommRing R] (x a b c : R) : R :=
  7 * x ^ 3 * a ^ 3 * b ^ 4 * c + 49 * x ^ 7 * a * b ^ 4 * c ^ 3 + x ^ 2 * a ^ 7 * c +
    21 * x ^ 6 * a ^ 5 * c ^ 3 + 147 * x ^ 10 * a ^ 3 * c ^ 5 + 343 * x ^ 14 * a * c ^ 7

private noncomputable def evenSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  clearedEven X (eulerSeries R 1 (by decide)) (eulerSeries R 7 (by decide))
    (eulerSeries R 49 (by decide))

private noncomputable def oddSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  clearedOdd X (eulerSeries R 1 (by decide)) (eulerSeries R 7 (by decide))
    (eulerSeries R 49 (by decide))

private noncomputable def etaSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  X ^ 2 * ((evenSeries R - oddSeries R) * (evenSeries R + oddSeries R)) ^ 3

local notation "q" => Function.Periodic.qParam 1

private def HasQ (A : ℂ⟦X⟧) (f : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℕ => coeff n A * q (z : ℂ) ^ n) (f z)

private theorem HasQ.mul {A B : ℂ⟦X⟧} {f g : ℍ → ℂ} (hA : HasQ A f) (hB : HasQ B g) :
    HasQ (A * B) (f * g) :=
  ModularCurve.hasSum_qParam_mul 1 one_pos A B f g hA hB

private theorem HasQ.add {A B : ℂ⟦X⟧} {f g : ℍ → ℂ} (hA : HasQ A f) (hB : HasQ B g) :
    HasQ (A + B) (f + g) := by
  intro z
  simpa only [map_add, add_mul, Pi.add_apply] using (hA z).add (hB z)

private theorem HasQ.sub {A B : ℂ⟦X⟧} {f g : ℍ → ℂ} (hA : HasQ A f) (hB : HasQ B g) :
    HasQ (A - B) (f - g) := by
  intro z
  simpa only [map_sub, sub_mul, Pi.sub_apply] using (hA z).sub (hB z)

private theorem HasQ.natCast (c : ℕ) : HasQ (c : ℂ⟦X⟧) (c : ℍ → ℂ) := by
  intro z
  change HasSum (fun n => coeff n (C (c : ℂ)) * _ ^ n) (c : ℂ)
  simpa +contextual only [coeff_C, ite_mul, zero_mul, pow_zero, mul_one] using
    (hasSum_ite_eq (0 : ℕ) (c : ℂ))

private theorem HasQ.pow {A : ℂ⟦X⟧} {f : ℍ → ℂ} (hA : HasQ A f) (n : ℕ) :
    HasQ (A ^ n) (f ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.cast_one] using HasQ.natCast 1
  | succ n ih => simpa only [pow_succ] using ih.mul hA

private theorem hasQ_X : HasQ X (q ∘ ((↑) : ℍ → ℂ)) := by
  intro z
  simpa +contextual [coeff_X] using (hasSum_ite_eq (1 : ℕ) (q (z : ℂ)))

private noncomputable def analyticEuler (k : ℕ) (z : ℍ) : ℂ :=
  eulerFunction (q (z : ℂ) ^ k)

private theorem qParam_pow_small (z : ℍ) {k : ℕ} (hk : k ≠ 0) :
    ‖q (z : ℂ) ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (Function.Periodic.norm_qParam_lt_one one_pos z.im_pos) hk

private theorem eulerSeries_hasQ (k : ℕ) (hk : k ≠ 0) :
    HasQ (eulerSeries ℂ k hk) (analyticEuler k) := by
  intro z
  have hn := qParam_pow_small z hk
  have hinj : Function.Injective (k * ·) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.hasSum_iff (fun j hj => ?_)).mp ?_
  · have hnd : ¬ k ∣ j := fun ⟨m, hm⟩ => hj ⟨m, hm.symm⟩
    simp [eulerSeries, coeff_expand_of_not_dvd _ _ _ hnd]
  · simpa only [Function.comp_def, eulerSeries, coeff_expand_mul, pow_mul, analyticEuler] using
      hasSum_eulerFunction_pentagonalSeries hn

private theorem eta_partial_q (k : ℕ) (hk : k ≠ 0) (z : ℍ) :
    etaSquared (heckeDiagMatrix k • z) =
      Function.Periodic.qParam 24 (z : ℂ) ^ (2 * k) * analyticEuler k z ^ 2 := by
  have qpow (h : ℝ) : Function.Periodic.qParam h ((k : ℂ) * z) =
      Function.Periodic.qParam h (z : ℂ) ^ k := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [etaSquared, ModularForm.eta, coe_heckeDiagMatrix_smul hk, qpow, mul_pow, ← pow_mul,
    mul_comm k 2, analyticEuler]
  congr 2
  have hn := qParam_pow_small z hk
  rw [← (hasProd_eulerFunction hn).tprod_eq]
  congr 1
  funext n
  rw [eta_q_eq_pow]
  rw [← qpow 1]
  simp [Function.Periodic.qParam]

private theorem etaSeries_hasQ : HasQ (etaSeries ℂ) etaIdentity := by
  let x : ℍ → ℂ := q ∘ ((↑) : ℍ → ℂ)
  let a := analyticEuler 1
  let b := analyticEuler 7
  let c := analyticEuler 49
  have ha := eulerSeries_hasQ 1 (by decide)
  have hb := eulerSeries_hasQ 7 (by decide)
  have hc := eulerSeries_hasQ 49 (by decide)
  have hE : HasQ (evenSeries ℂ) (clearedEven x a b c) :=
    have h₁ := (hasQ_X.pow 2).mul (hb.pow 8)
    have h₂ := ((((HasQ.natCast 35).mul (hasQ_X.pow 5)).mul (ha.pow 2)).mul (hb.pow 4)).mul
      (hc.pow 2)
    have h₃ := (((HasQ.natCast 7).mul (hasQ_X.pow 4)).mul (ha.pow 6)).mul (hc.pow 2)
    have h₄ := (((HasQ.natCast 49).mul (hasQ_X.pow 8)).mul (ha.pow 4)).mul (hc.pow 4)
    have h₅ := (((HasQ.natCast 343).mul (hasQ_X.pow 12)).mul (ha.pow 2)).mul (hc.pow 6)
    (((h₁.sub h₂).sub h₃).sub h₄).sub h₅
  have hO : HasQ (oddSeries ℂ) (clearedOdd x a b c) :=
    have h₁ := ((((HasQ.natCast 7).mul (hasQ_X.pow 3)).mul (ha.pow 3)).mul (hb.pow 4)).mul hc
    have h₂ := ((((HasQ.natCast 49).mul (hasQ_X.pow 7)).mul ha).mul (hb.pow 4)).mul (hc.pow 3)
    have h₃ := ((hasQ_X.pow 2).mul (ha.pow 7)).mul hc
    have h₄ := (((HasQ.natCast 21).mul (hasQ_X.pow 6)).mul (ha.pow 5)).mul (hc.pow 3)
    have h₅ := (((HasQ.natCast 147).mul (hasQ_X.pow 10)).mul (ha.pow 3)).mul (hc.pow 5)
    have h₆ := (((HasQ.natCast 343).mul (hasQ_X.pow 14)).mul ha).mul (hc.pow 7)
    ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆
  have h := (hasQ_X.pow 2).mul (((hE.sub hO).mul (hE.add hO)).pow 3)
  intro z
  unfold etaSeries
  convert h z using 1
  let u := Function.Periodic.qParam 24 (z : ℂ)
  have hx : x z = u ^ 24 := by
    change q (z : ℂ) = _
    unfold u Function.Periodic.qParam
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have h₁ := eta_partial_q 1 (by decide) z
  rw [heckeDiagMatrix_one, one_smul] at h₁
  have h₇ := eta_partial_q 7 (by decide) z
  have h₄₉ := eta_partial_q 49 (by decide) z
  change etaIdentity z = x z ^ 2 *
    ((clearedEven (x z) (a z) (b z) (c z) - clearedOdd (x z) (a z) (b z) (c z)) *
      (clearedEven (x z) (a z) (b z) (c z) + clearedOdd (x z) (a z) (b z) (c z))) ^ 3
  rw [etaIdentity, h₁, h₇, h₄₉]
  change etaNorm (u ^ 2 * a z ^ 2) ((u ^ 14 * b z ^ 2) ^ 2) (u ^ 98 * c z ^ 2) = _
  have he : etaEven (u ^ 2 * a z ^ 2) ((u ^ 14 * b z ^ 2) ^ 2) (u ^ 98 * c z ^ 2) =
      u ^ 8 * clearedEven (x z) (a z) (b z) (c z) := by
    rw [hx]
    unfold etaEven clearedEven
    ring
  have ho : ((u ^ 2 * a z ^ 2) * (u ^ 98 * c z ^ 2)) *
      etaOdd (u ^ 2 * a z ^ 2) ((u ^ 14 * b z ^ 2) ^ 2) (u ^ 98 * c z ^ 2) ^ 2 =
        (u ^ 8 * clearedOdd (x z) (a z) (b z) (c z)) ^ 2 := by
    rw [hx]
    unfold etaOdd clearedOdd
    ring
  rw [etaNorm, he, ho]
  generalize clearedEven (x z) (a z) (b z) (c z) = e
  generalize clearedOdd (x z) (a z) (b z) (c z) = o
  rw [hx]
  ring

private theorem eta_qExpansion :
    qExpansion 1 etaModularForm = etaSeries ℂ := by
  ext n
  exact (ModularFormClass.qExpansion_coeff_unique (f := etaModularForm) one_pos
    (by simp [strictPeriods_Gamma0]) (fun z => by
      change HasSum _ (etaIdentity z)
      exact etaSeries_hasQ z) n).symm

private def initialEuler {R : Type*} [CommRing R] (x : R) : R :=
  1 - x - x ^ 2 + x ^ 5 + x ^ 7 - x ^ 12 - x ^ 15 + x ^ 22 + x ^ 26 - x ^ 35

private theorem initialEuler_dvd :
    (X : ℂ⟦X⟧) ^ 38 ∣ pentagonalSeries ℂ - initialEuler X := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, sub_eq_zero]
  by_cases hn' : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn'
    have h := two_mul_natCast_pentagonal k
    have bound : (pentagonal k : ℤ) < 38 := by exact_mod_cast hn
    have hlo : -4 ≤ k := by
      by_contra! hk
      nlinarith [mul_nonneg (show 0 ≤ -5 - k by omega) (show 0 ≤ -k by omega)]
    have hhi : k ≤ 5 := by
      by_contra! hk
      nlinarith [mul_nonneg (show 0 ≤ k - 6 by omega) (show 0 ≤ k by omega)]
    rw [coeff_pentagonalSeries_pentagonal]
    interval_cases k <;>
      norm_num [initialEuler, pentagonal_def, coeff_X_pow, coeff_X, coeff_one, Int.negOnePow]
  · rw [coeff_pentagonalSeries_eq_zero _ hn']
    have h0 : n ≠ 0 := fun h => hn' ⟨0, by rw [h]; norm_num [pentagonal_def]⟩
    have h1 : n ≠ 1 := fun h => hn' ⟨1, by rw [h]; norm_num [pentagonal_def]⟩
    have h2 : n ≠ 2 := fun h => hn' ⟨-1, by rw [h]; norm_num [pentagonal_def]⟩
    have h5 : n ≠ 5 := fun h => hn' ⟨2, by rw [h]; norm_num [pentagonal_def]⟩
    have h7 : n ≠ 7 := fun h => hn' ⟨-2, by rw [h]; norm_num [pentagonal_def]⟩
    have h12 : n ≠ 12 := fun h => hn' ⟨3, by rw [h]; norm_num [pentagonal_def]⟩
    have h15 : n ≠ 15 := fun h => hn' ⟨-3, by rw [h]; norm_num [pentagonal_def]⟩
    have h22 : n ≠ 22 := fun h => hn' ⟨4, by rw [h]; norm_num [pentagonal_def]⟩
    have h26 : n ≠ 26 := fun h => hn' ⟨-4, by rw [h]; norm_num [pentagonal_def]⟩
    have h35 : n ≠ 35 := fun h => hn' ⟨5, by rw [h]; norm_num [pentagonal_def]⟩
    simp [initialEuler, coeff_one, coeff_X, coeff_X_pow, h0, h1, h2, h5, h7, h12, h15, h22, h26,
      h35]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
-- Normalize the truncated Euler polynomials in the quotient by the 38th power of X.
private theorem short_modular_equation :
    (X : ℂ⟦X⟧) ^ 38 ∣ evenSeries ℂ - oddSeries ℂ := by
  let I := Ideal.span ({(X : ℂ⟦X⟧) ^ 38} : Set ℂ⟦X⟧)
  let φ := Ideal.Quotient.mk I
  let x := φ X
  have zero_pow (n : ℕ) (hn : 38 ≤ n) : x ^ n = 0 := by
    rw [show n = 38 + (n - 38) by omega, pow_add]
    have hz : x ^ 38 = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hz, zero_mul]
  have evalEuler (k : ℕ) (hk : k ≠ 0) :
      φ (eulerSeries ℂ k hk) = initialEuler (x ^ k) := by
    obtain ⟨w, hw⟩ := initialEuler_dvd
    have h := congrArg (fun s => φ (expand k hk s)) hw
    simp only [map_sub, map_mul, map_pow, expand_X] at h
    rw [← pow_mul, zero_pow (k * 38) (by omega), zero_mul, sub_eq_zero] at h
    simpa only [eulerSeries, initialEuler, map_add, map_sub, map_one, map_pow, expand_X, x]
      using h
  change _ ∣ _
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem (I := I)]
  change φ (evenSeries ℂ - oddSeries ℂ) = 0
  have ha := evalEuler 1 (by decide)
  have hb := evalEuler 7 (by decide)
  have hc := evalEuler 49 (by decide)
  simp only [pow_one] at ha
  have hb' : φ (eulerSeries ℂ 7 (by decide)) = 1 - x ^ 7 - x ^ 14 + x ^ 35 := by
    rw [hb]
    norm_num [initialEuler, ← pow_mul, zero_pow]
  have hc' : φ (eulerSeries ℂ 49 (by decide)) = 1 := by
    rw [hc, zero_pow 49 (by decide)]
    norm_num [initialEuler]
  simp only [evenSeries, oddSeries, clearedEven, clearedOdd, map_add, map_sub, map_pow,
    map_mul, map_ofNat, ha, hb', hc', ← show φ X = x from rfl]
  change clearedEven x (initialEuler x) (1 - x ^ 7 - x ^ 14 + x ^ 35) 1 -
    clearedOdd x (initialEuler x) (1 - x ^ 7 - x ^ 14 + x ^ 35) 1 = 0
  unfold clearedEven clearedOdd initialEuler
  ring_nf
  simp (disch := decide) only [zero_pow, zero_mul, add_zero, sub_zero, neg_zero]

-- The index is 56, so Sturm's bound at weight 24 is 112. Cubing gives order at least 114.
private theorem etaSeries_zero : etaSeries ℂ = 0 := by
  have h := ModularForm.sturm_bound_Gamma0 49 etaModularForm
  have hi : (Gamma0 49).index = 56 := by
    rw [ModularCurve.Gamma0_index, show (49 : ℕ) = 7 ^ 2 by decide,
      ArithmeticFunction.dedekindPsi_prime_pow (by decide) (by decide)]
    decide
  have hz : etaModularForm = 0 := by
    apply h
    intro n hn
    rw [hi] at hn
    rw [eta_qExpansion]
    apply ((X_pow_dvd_iff (n := 114)).mp ?_) n (by norm_num at hn; omega)
    obtain ⟨w, hw⟩ := short_modular_equation
    refine ⟨X ^ 2 * (w * (evenSeries ℂ + oddSeries ℂ)) ^ 3, ?_⟩
    rw [etaSeries, hw]
    ring
  rw [← eta_qExpansion, hz, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]

private def leadingEven {R : Type*} [CommRing R] (x a b c : R) : R :=
  b ^ 8 - 35 * x ^ 3 * a ^ 2 * b ^ 4 * c ^ 2 - 7 * x ^ 2 * a ^ 6 * c ^ 2 -
    49 * x ^ 6 * a ^ 4 * c ^ 4 - 343 * x ^ 10 * a ^ 2 * c ^ 6

private def leadingOdd {R : Type*} [CommRing R] (x a b c : R) : R :=
  7 * x * a ^ 3 * b ^ 4 * c + 49 * x ^ 5 * a * b ^ 4 * c ^ 3 + a ^ 7 * c +
    21 * x ^ 4 * a ^ 5 * c ^ 3 + 147 * x ^ 8 * a ^ 3 * c ^ 5 + 343 * x ^ 12 * a * c ^ 7

-- Both summands have leading term X². Their sum cannot be the vanishing factor.
private theorem modular_equation : evenSeries ℂ = oddSeries ℂ := by
  have hz := etaSeries_zero
  rw [etaSeries, mul_eq_zero, pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)] at hz
  rcases hz with hx | h
  · exact (pow_ne_zero _ X_ne_zero hx).elim
  rcases mul_eq_zero.mp h with he | ho
  · exact sub_eq_zero.mp he
  let a := eulerSeries ℂ 1 (by decide)
  let b := eulerSeries ℂ 7 (by decide)
  let c := eulerSeries ℂ 49 (by decide)
  have hf : evenSeries ℂ + oddSeries ℂ = X ^ 2 *
      (leadingEven X a b c + leadingOdd X a b c) := by
    unfold evenSeries oddSeries clearedEven clearedOdd leadingEven leadingOdd a b c
    ring
  rw [hf] at ho
  have hh := congrArg constantCoeff ((mul_eq_zero.mp ho).resolve_left (pow_ne_zero _ X_ne_zero))
  simp [leadingEven, leadingOdd, a, b, c, eulerSeries_constant] at hh

private def charRhs {R : Type*} [CommRing R] (t y : R) : R :=
  (49 * t + 343 * t ^ 2) * y ^ 6 + (35 * t + 343 * t ^ 2) * y ^ 5 +
    (7 * t + 147 * t ^ 2) * y ^ 4 + 49 * t ^ 2 * y ^ 3 + 21 * t ^ 2 * y ^ 2 +
    7 * t ^ 2 * y + t ^ 2

private noncomputable def xiSeries (K : Type*) [Field K] : K⟦X⟧ :=
  X ^ 2 * eulerSeries K 49 (by decide) * (eulerSeries K 1 (by decide))⁻¹

private noncomputable def tSeries (K : Type*) [Field K] : K⟦X⟧ :=
  X ^ 7 * eulerSeries K 49 (by decide) ^ 4 * ((eulerSeries K 7 (by decide))⁻¹) ^ 4

private theorem field_equation {K : Type*} [Field K] (x a b c : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : clearedEven x a b c = clearedOdd x a b c) :
    (x ^ 2 * c * a⁻¹) ^ 7 = charRhs (x ^ 7 * c ^ 4 * b⁻¹ ^ 4) (x ^ 2 * c * a⁻¹) := by
  unfold charRhs
  field_simp
  unfold clearedEven clearedOdd at h
  linear_combination x ^ 12 * c ^ 7 * h

private theorem xiEquation : xiSeries ℂ ^ 7 = charRhs (tSeries ℂ) (xiSeries ℂ) := by
  let φ := algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧)
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  have unit (k : ℕ) (hk : k ≠ 0) :
      eulerSeries ℂ k hk * (eulerSeries ℂ k hk)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [eulerSeries_constant])
  have nz (k : ℕ) (hk : k ≠ 0) : φ (eulerSeries ℂ k hk) ≠ 0 := by
    have h := congrArg φ (unit k hk)
    rw [map_mul, map_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have inv (k : ℕ) (hk : k ≠ 0) :
      φ ((eulerSeries ℂ k hk)⁻¹) = (φ (eulerSeries ℂ k hk))⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (by simp only [← map_mul, unit, map_one])
  apply inj
  have h := congrArg φ modular_equation
  simp only [evenSeries, oddSeries, clearedEven, clearedOdd, map_add, map_sub, map_mul,
    map_pow, map_ofNat] at h
  simpa only [xiSeries, tSeries, charRhs, map_pow, map_mul, map_add, map_ofNat, inv] using
    field_equation (φ X) _ _ _ (nz 1 (by decide)) (nz 7 (by decide)) h

private noncomputable def huff {R : Type*} [Semiring R] (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => if 7 ∣ n then coeff n F else 0

private theorem sum_rescale (F : ℂ⟦X⟧) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    ∑ j : Fin 7, rescale (ζ ^ (j : ℕ)) F = 7 * huff F := by
  ext n
  have hsum : ∑ j : Fin 7, (ζ ^ n) ^ (j : ℕ) = if 7 ∣ n then 7 else 0 := by
    split_ifs with hn
    · simp [(hζ.pow_eq_one_iff_dvd n).mpr hn]
    · rw [Fin.sum_univ_eq_sum_range]
      exact (hζ.pow_of_coprime n ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hn).symm
        ).geom_sum_eq_zero (by decide)
  simp only [map_sum, coeff_rescale, ← Finset.sum_mul, pow_right_comm ζ _ n, hsum]
  change _ = coeff n (((7 : ℕ) : ℂ⟦X⟧) * huff F)
  rw [coeff_natCast_mul, huff, coeff_mk]
  split_ifs <;> simp

private theorem rescale_tSeries {w : ℂ} (hw : w ^ 7 = 1) :
    rescale w (tSeries ℂ) = tSeries ℂ := by
  have hE (k : ℕ) (hk : k ≠ 0) (hd : 7 ∣ k) :
      rescale w (eulerSeries ℂ k hk) = eulerSeries ℂ k hk := by
    ext n
    rw [coeff_rescale, eulerSeries, coeff_expand]
    split_ifs with hn
    · obtain ⟨l, rfl⟩ := hd.trans hn
      rw [pow_mul, hw, one_pow, one_mul]
    · rw [mul_zero]
  have hi : rescale w (eulerSeries ℂ 7 (by decide))⁻¹ =
      (eulerSeries ℂ 7 (by decide))⁻¹ := by
    apply (eq_inv_iff_mul_eq_one (by simp [eulerSeries_constant])).mpr
    nth_rw 2 [← hE 7 (by decide) (by decide)]
    rw [← map_mul, PowerSeries.inv_mul_cancel _ (by simp [eulerSeries_constant]), map_one]
  have hx : rescale w (X ^ 7) = X ^ 7 := by
    rw [map_pow, rescale_X, mul_pow, ← map_pow, hw, map_one, one_mul]
  rw [tSeries, map_mul, map_mul, hx, map_pow, map_pow, hi, hE 49 (by decide) (by decide)]

private theorem conjugate_injective {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    Function.Injective (fun j : Fin 7 => rescale (ζ ^ (j : ℕ)) (xiSeries ℂ)) := by
  have h2 : coeff 2 (xiSeries ℂ) = 1 := by
    rw [xiSeries, mul_assoc, show (2 : ℕ) = 0 + 2 by decide, coeff_X_pow_mul,
      coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv]
    simp [eulerSeries_constant]
  intro i j hij
  have h := congrArg (coeff 2) hij
  simp only [coeff_rescale, h2, mul_one, pow_right_comm ζ _ 2] at h
  exact Fin.ext ((hζ.pow_of_coprime 2 (by decide)).pow_inj i.isLt j.isLt h)

private def rowStep {R : Type*} [CommRing R] (t a b c d e f g : R) : R :=
  (7 * e + 35 * f + 49 * g) * t +
    (a + 7 * b + 21 * c + 49 * d + 147 * e + 343 * f + 343 * g) * t ^ 2

private theorem power_step {R : Type*} [CommRing R] {t y : R} (hy : y ^ 7 = charRhs t y)
    (n : ℕ) : y ^ (n + 7) = rowStep t (y ^ n) (y ^ (n + 1)) (y ^ (n + 2)) (y ^ (n + 3))
      (y ^ (n + 4)) (y ^ (n + 5)) (y ^ (n + 6)) := by
  rw [pow_add, hy]
  simp only [pow_add, charRhs, rowStep]
  ring

-- These are the coefficients of the remainder of Yⁿ modulo Y⁷ − charRhs(t, Y).
private def reducedPower {R : Type*} [CommRing R] (t : R) : ℕ → Fin 7 → R
  | n + 7, j => rowStep t (reducedPower t n j) (reducedPower t (n + 1) j)
      (reducedPower t (n + 2) j) (reducedPower t (n + 3) j) (reducedPower t (n + 4) j)
      (reducedPower t (n + 5) j) (reducedPower t (n + 6) j)
  | n, j => if (j : ℕ) = n then 1 else 0

private theorem reducedPower_eval {R : Type*} [CommRing R] {t y : R}
    (hy : y ^ 7 = charRhs t y) (n : ℕ) :
    ∑ j : Fin 7, y ^ (j : ℕ) * reducedPower t n j = y ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 7
    · have hbase (j : Fin 7) : reducedPower t n j = if (j : ℕ) = n then 1 else 0 := by
        interval_cases n <;> rfl
      simp only [hbase, mul_ite, mul_one, mul_zero, ← Fin.ext_iff (b := (⟨n, hn⟩ : Fin 7)),
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    rw [power_step hy k]
    simp only [reducedPower, rowStep, mul_add, Finset.sum_add_distrib, ← mul_assoc,
      ← Finset.sum_mul]
    simp only [mul_right_comm _ (7 : R), mul_right_comm _ (21 : R), mul_right_comm _ (35 : R),
      mul_right_comm _ (49 : R), mul_right_comm _ (147 : R), mul_right_comm _ (343 : R),
      ← Finset.sum_mul]
    simp only [ih k (by omega),
      ih (k + 1) (by omega),
      ih (k + 2) (by omega),
      ih (k + 3) (by omega),
      ih (k + 4) (by omega),
      ih (k + 5) (by omega),
      ih (k + 6) (by omega)]
    ring

-- Evaluation at the seven roots intertwines multiplication by Yⁱ with a diagonal matrix.
-- The Vandermonde determinant is nonzero, so the traces agree.
private theorem trace_powers {R : Type*} [CommRing R] [IsDomain R] {t : R} (v : Fin 7 → R)
    (hv : Function.Injective v) (heq : ∀ j, v j ^ 7 = charRhs t (v j)) (i : ℕ) :
    ∑ j, v j ^ i = ∑ j : Fin 7, reducedPower t (i + j.val) j := by
  let V := Matrix.vandermonde v
  let B : Matrix (Fin 7) (Fin 7) R := Matrix.of fun a b => reducedPower t (i + b.val) a
  let D := Matrix.diagonal (fun j => v j ^ i)
  have h : D * V = V * B := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simpa only [V, B, Matrix.of_apply, Matrix.vandermonde_apply, ← pow_add] using
      (reducedPower_eval (heq a) (i + b.val)).symm
  have he : (V.det • D).trace = (V.det • B).trace := calc
    _ = (D * (V * V.adjugate)).trace := by simp [Matrix.mul_adjugate]
    _ = (V.adjugate * (D * V)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = ((V.adjugate * V) * B).trace := by rw [h, Matrix.mul_assoc]
    _ = _ := by simp [Matrix.adjugate_mul]
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at he
  simpa only [D, Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, B, Matrix.of_apply] using
    mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr hv) he

private noncomputable def rowPoly (R : Type*) [CommRing R] (i : ℕ) : Polynomial R :=
  trunc (2 * i + 1) (PowerSeries.mk fun j => (garvanM i j : R))

private theorem rowPoly_coeff {R : Type*} [CommRing R] (i j : ℕ) :
    (rowPoly R i).coeff j = (garvanM i j : R) := by
  rw [rowPoly, coeff_trunc, coeff_mk]
  split_ifs with h
  · rfl
  · rw [garvanM_eq_zero_of_outside i j (by omega), Nat.cast_zero]

private theorem rowPoly_step {R : Type*} [CommRing R] (k : ℕ) :
    rowPoly R (k + 8) = rowStep Polynomial.X (rowPoly R (k + 1)) (rowPoly R (k + 2))
      (rowPoly R (k + 3)) (rowPoly R (k + 4)) (rowPoly R (k + 5)) (rowPoly R (k + 6))
      (rowPoly R (k + 7)) := by
  ext j
  have zero (i : ℕ) : garvanM i 0 = 0 := garvanM_eq_zero_of_outside i 0 (Or.inl rfl)
  have small (i : ℕ) (hi : 4 ≤ i) : garvanM i 1 = 0 :=
    garvanM_eq_zero_of_outside i 1 (by omega)
  by_cases hj : j < 3
  · interval_cases j <;>
      simp [rowStep, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X, rowPoly_coeff,
        zero, small, garvanM]
  obtain ⟨j, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by omega⟩
  simp only [rowStep, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_pow,
    Polynomial.coeff_ofNat_mul, rowPoly_coeff, garvanM_rec, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

private theorem rowPoly_eval {R : Type*} [CommRing R] (t : R) (i : ℕ) :
    (rowPoly R i).eval t = ∑ j ∈ Finset.range (2 * i + 1), (garvanM i j : R) * t ^ j := by
  simp [rowPoly, trunc_apply, Nat.Ico_zero_eq_range, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]

private theorem sum_rowStep {R J : Type*} [CommRing R] [Fintype J] (t : R)
    (a b c d e f g : J → R) :
    ∑ j, rowStep t (a j) (b j) (c j) (d j) (e j) (f j) (g j) =
      rowStep t (∑ j, a j) (∑ j, b j) (∑ j, c j) (∑ j, d j) (∑ j, e j)
        (∑ j, f j) (∑ j, g j) := by
  simp only [rowStep, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

set_option maxHeartbeats 1600000 in
-- Compare the traces of the first seven powers with the seven tabulated Garvan rows.
private theorem initial_trace {R : Type*} [CommRing R] (t : R) (i : ℕ)
    (hi : 0 < i) (hlt : i < 8) :
    ∑ j : Fin 7, reducedPower t (i + j.val) j = 7 * (rowPoly R i).eval t := by
  rw [rowPoly_eval]
  interval_cases i <;>
    norm_num [Fin.sum_univ_succ, Finset.sum_range_succ, reducedPower, rowStep,
      garvanM, garvanMTable] <;> ring

private theorem sum_powers_row {R : Type*} [CommRing R] [IsDomain R]
    (t : R) (v : Fin 7 → R) (hv : Function.Injective v)
    (heq : ∀ j, v j ^ 7 = charRhs t (v j)) (i : ℕ) (hi : 0 < i) :
    ∑ j, v j ^ i = 7 * (rowPoly R i).eval t := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hlt : i < 8
    · exact (trace_powers v hv heq i).trans (initial_trace t i hi hlt)
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 8 := ⟨i - 8, by omega⟩
    have hs (j : Fin 7) := power_step (heq j) (k + 1)
    change ∀ j, v j ^ (k + 8) = _ at hs
    simp_rw [hs]
    rw [sum_rowStep, rowPoly_step]
    simp only [ih (k + 1) (by omega) (by omega),
      ih (k + 2) (by omega) (by omega),
      ih (k + 3) (by omega) (by omega),
      ih (k + 4) (by omega) (by omega),
      ih (k + 5) (by omega) (by omega),
      ih (k + 6) (by omega) (by omega),
      ih (k + 7) (by omega) (by omega), rowStep, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_pow]
    ring

private theorem complex_huff (i : ℕ) (hi : 0 < i) :
    huff (xiSeries ℂ ^ i) = (rowPoly ℂ⟦X⟧ i).eval (tSeries ℂ) := by
  let ζ := Complex.exp (2 * π * Complex.I / 7)
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by decide)
  let v (j : Fin 7) := rescale (ζ ^ (j : ℕ)) (xiSeries ℂ)
  have heq (j : Fin 7) : v j ^ 7 = charRhs (tSeries ℂ) (v j) := by
    have hw : (ζ ^ (j : ℕ)) ^ 7 = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
    simpa only [v, charRhs, map_add, map_mul, map_pow, map_ofNat, rescale_tSeries hw] using
      congrArg (rescale (ζ ^ (j : ℕ))) xiEquation
  apply mul_left_cancel₀ (show (7 : ℂ⟦X⟧) ≠ 0 by
    intro hz
    have h := congrArg (constantCoeff (R := ℂ)) hz
    rw [map_ofNat, map_zero] at h
    norm_num at h)
  rw [← sum_rescale _ hζ]
  simpa only [map_pow] using sum_powers_row _ v (conjugate_injective hζ) heq i hi

private theorem rat_huff (i : ℕ) (hi : 0 < i) :
    huff (xiSeries ℚ ^ i) =
      ∑ j ∈ Finset.range (2 * i + 1), (garvanM i j : ℚ⟦X⟧) * tSeries ℚ ^ j := by
  let ι := algebraMap ℚ ℂ
  let φ := PowerSeries.map ι
  have hp : φ (pentagonalSeries ℚ) = pentagonalSeries ℂ := by
    ext n
    rw [coeff_map]
    by_cases hm : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hm
      simp only [coeff_pentagonalSeries_pentagonal, map_intCast]
    · rw [coeff_pentagonalSeries_eq_zero _ hm, coeff_pentagonalSeries_eq_zero _ hm, map_zero]
  have hE (k : ℕ) (hk : k ≠ 0) : φ (eulerSeries ℚ k hk) = eulerSeries ℂ k hk := by
    ext n
    by_cases hn : k ∣ n <;>
      simp only [eulerSeries, ← hp, φ, coeff_map, coeff_expand, hn, ite_true, ite_false, map_zero]
  have hInv (k : ℕ) (hk : k ≠ 0) : φ (eulerSeries ℚ k hk)⁻¹ = (eulerSeries ℂ k hk)⁻¹ := by
    apply (eq_inv_iff_mul_eq_one (by simp [eulerSeries_constant])).mpr
    rw [← hE k hk, ← map_mul, PowerSeries.inv_mul_cancel _ (by simp [eulerSeries_constant]),
      map_one]
  have hX : φ (xiSeries ℚ) = xiSeries ℂ := by
    simp only [xiSeries, map_mul, map_pow, hE, hInv, φ, map_X]
  have hT : φ (tSeries ℚ) = tSeries ℂ := by
    simp only [tSeries, map_mul, map_pow, hE, hInv, φ, map_X]
  have hh (s : ℚ⟦X⟧) : φ (huff s) = huff (φ s) := by
    ext n
    by_cases hn : 7 ∣ n <;>
      simp only [φ, huff, coeff_map, coeff_mk, hn, ite_true, ite_false, map_zero]
  apply PowerSeries.map_injective ι (algebraMap ℚ ℂ).injective
  change φ _ = φ _
  simp only [hh, map_pow, hX, map_sum, map_mul, map_natCast, hT]
  rw [complex_huff i hi, rowPoly_eval]

/-- **Garvan's huffing identities for powers of $\xi$.** Let
$f_k = \prod_{n \ge 1} (1 - q^{kn})$ in $\mathbb{Q}[[q]]$, let $H$ be the huffing operator
$H\bigl(\sum_n p_n q^n\bigr) = \sum_n p_{7n} q^{7n}$, and let $m_{i,j}$ be Garvan's matrix. Write
$\xi^{-a} = q^{2a} f_{49}^a / f_1^a$ and $T^{-b} = q^{7b} f_{49}^{4b} / f_7^{4b}$ for the
negative powers of $\xi = f_1 / (q^2 f_{49})$ and $T = f_7^4 / (q^7 f_{49}^4)$, which are formal
power series. For every $i \ge 1$,
$$H(\xi^{-i}) = \sum_{j=1}^{2i} m_{i,j}\, T^{-j}$$
and
$$H(\xi^{-4i}) = \sum_{j=1}^{7i} m_{4i,i+j}\, T^{-i-j}.$$
These are identities of formal power series over $\mathbb{Q}$. The sums stop at $j = 2i$,
resp. $j = 7i$, beyond which the coefficients $m$ vanish.

Source: D. S. Gireesh, C. Shivashankar, and B. Hemanthkumar, *On 2-Color Partitions in Which
the Parts of One Color Are Restricted to Multiples of 7^k*, INTEGERS 26 (2026), Article A94,
Lemma 1 (`integers-2026-A94-lem-1`). -/
public theorem huffing_xi_inv_pow_eq_sum_garvanM (i : ℕ) (hi : 1 ≤ i) :
    let f : ℕ → ℚ⟦X⟧ := fun k => ∏' n : ℕ, (1 - X ^ (k * (n + 1)))
    let H : ℚ⟦X⟧ → ℚ⟦X⟧ := fun F => PowerSeries.mk fun n => if 7 ∣ n then coeff n F else 0
    let ξinv : ℕ → ℚ⟦X⟧ := fun a => X ^ (2 * a) * f 49 ^ a * (f 1 ^ a)⁻¹
    let Tinv : ℕ → ℚ⟦X⟧ := fun b => X ^ (7 * b) * f 49 ^ (4 * b) * (f 7 ^ (4 * b))⁻¹
    H (ξinv i) = ∑ j ∈ Finset.Icc 1 (2 * i), (garvanM i j : ℚ⟦X⟧) * Tinv j ∧
      H (ξinv (4 * i)) = ∑ j ∈ Finset.Icc 1 (7 * i), (garvanM (4 * i) (i + j) : ℚ⟦X⟧) * Tinv (i + j)
    := by
  let f : ℕ → ℚ⟦X⟧ := fun k => ∏' n : ℕ, (1 - X ^ (k * (n + 1)))
  have hxi (a : ℕ) : xiSeries ℚ ^ a = X ^ (2 * a) * f 49 ^ a * (f 1 ^ a)⁻¹ := by
    simp only [xiSeries, mul_pow, ← pow_mul, PowerSeries.inv_pow, eulerSeries_eq_tprod, f]
  have ht (b : ℕ) : tSeries ℚ ^ b = X ^ (7 * b) * f 49 ^ (4 * b) * (f 7 ^ (4 * b))⁻¹ := by
    simp only [tSeries, mul_pow, ← pow_mul, PowerSeries.inv_pow, eulerSeries_eq_tprod, f]
  suffices h : huff (xiSeries ℚ ^ i) =
      ∑ j ∈ Finset.Icc 1 (2 * i), (garvanM i j : ℚ⟦X⟧) * tSeries ℚ ^ j ∧
      huff (xiSeries ℚ ^ (4 * i)) =
      ∑ j ∈ Finset.Icc 1 (7 * i), (garvanM (4 * i) (i + j) : ℚ⟦X⟧) * tSeries ℚ ^ (i + j) by
    simpa only [huff, hxi, ht, f] using h
  constructor
  · rw [rat_huff i hi]
    symm
    apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
    · intro j hj hnot
      have hzero : j = 0 := by
        simp only [Finset.mem_range, Finset.mem_Icc] at hj hnot
        omega
      rw [garvanM_eq_zero_of_outside i j (Or.inl hzero), Nat.cast_zero, zero_mul]
  · rw [rat_huff (4 * i) (by omega)]
    symm
    refine Finset.sum_of_injOn (i + ·) (fun _ _ _ _ h => Nat.add_left_cancel h) ?_ ?_
      (fun _ _ => rfl)
    · intro j hj
      have h := (Finset.mem_Icc.mp hj).2
      exact Finset.mem_range.mpr (show i + j < 2 * (4 * i) + 1 by omega)
    · intro j hj hnot
      have hsmall : j ≤ i := by
        by_contra! hgt
        apply hnot
        refine ⟨j - i, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, show i + (j - i) = j by omega⟩
        have := Finset.mem_range.mp hj
        omega
      rw [garvanM_eq_zero_of_outside (4 * i) j (by omega), Nat.cast_zero, zero_mul]

end MetaMathlibExt
