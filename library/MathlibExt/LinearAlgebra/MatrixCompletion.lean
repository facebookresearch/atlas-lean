/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Complex.ExponentialBounds
public import MathlibExt.Probability.Concentration.Bernstein
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.MatrixConcentration
import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.HermitianDilation

/-!
# Exact matrix completion by nuclear norm minimization

In entry coordinates the tangent projection is `I - (I - UUᵀ) ⊗ (I - VVᵀ)`.
Its idempotence controls the variance of a sampled entry; its largest diagonal
entry controls individual summands. Independent batches construct a supported certificate by
halving the entrywise error while spending a summable operator-norm budget. The counting
argument transfers recovery from independent draws to a uniform set of prescribed size.
-/

@[expose] public section

open Matrix Finset MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
open scoped Kronecker

namespace MathlibExt.LinearAlgebra.MatrixCompletionWanted

variable {a b r : ℕ}

private def gram {s : ℕ} (U : Matrix (Fin s) (Fin r) ℝ) := U * Uᵀ

private theorem gram_mul_self {s : ℕ} {U : Matrix (Fin s) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    gram U * gram U = gram U := by
  unfold gram
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]

private theorem gram_transpose {s : ℕ} (U : Matrix (Fin s) (Fin r) ℝ) : (gram U)ᵀ = gram U := by
  simp [gram, Matrix.transpose_mul]

private theorem gram_diag {s : ℕ} (U : Matrix (Fin s) (Fin r) ℝ) (i : Fin s) :
    gram U i i = ∑ k, U i k ^ 2 := by simp [gram, Matrix.mul_apply, pow_two]

private theorem complement_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P :=
  IsIdempotentElem.one_sub hP

private def tangent (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ := 1 - (1 - gram U) ⊗ₖ (1 - gram V)

private theorem tangent_mul_self {U : Matrix (Fin a) (Fin r) ℝ} {V : Matrix (Fin b) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : tangent U V * tangent U V = tangent U V := by
  apply complement_idempotent
  rw [← Matrix.mul_kronecker_mul, complement_idempotent (gram_mul_self hU),
    complement_idempotent (gram_mul_self hV)]

private theorem tangent_transpose (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ) :
    (tangent U V)ᵀ = tangent U V := by
  have ht (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
      (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl
  unfold tangent
  rw [Matrix.transpose_sub, Matrix.transpose_one, ht (1 - gram U) (1 - gram V),
    Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_one,
    gram_transpose, gram_transpose]

private theorem tangent_diag_le {U : Matrix (Fin a) (Fin r) ℝ} {V : Matrix (Fin b) (Fin r) ℝ}
    {μ : ℝ} (hU : ∀ i, (a : ℝ) / r * ∑ k, U i k ^ 2 ≤ μ)
    (hV : ∀ j, (b : ℝ) / r * ∑ k, V j k ^ 2 ≤ μ) (hr : 0 < r) (p : Fin a × Fin b) :
    tangent U V p p ≤ μ * r / a + μ * r / b := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast (Nat.zero_le p.1.val).trans_lt p.1.isLt
  have hb : 0 < (b : ℝ) := by exact_mod_cast (Nat.zero_le p.2.val).trans_lt p.2.isLt
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h₁ := hU p.1
  have h₂ := hV p.2
  rw [div_mul_eq_mul_div, div_le_iff₀ hr'] at h₁ h₂
  have h₃ : gram U p.1 p.1 ≤ μ * r / a := by
    rw [le_div_iff₀ ha, gram_diag, mul_comm]
    exact h₁
  have h₄ : gram V p.2 p.2 ≤ μ * r / b := by
    rw [le_div_iff₀ hb, gram_diag, mul_comm]
    exact h₂
  have hn {s : ℕ} (A : Matrix (Fin s) (Fin r) ℝ) (i : Fin s) : 0 ≤ gram A i i := by
    rw [gram_diag]
    exact sum_nonneg fun k _ => sq_nonneg _
  simp only [tangent, Matrix.sub_apply, Matrix.one_apply_eq]
  change 1 - ((1 - gram U) p.1 p.1 * (1 - gram V) p.2 p.2) ≤ _
  simp only [Matrix.sub_apply, Matrix.one_apply_eq]
  linarith [mul_nonneg (hn U p.1) (hn V p.2)]

private def flatten {i j : Type*} (W : Matrix i j ℝ) (p : i × j) := W p.1 p.2

private theorem kronecker_flatten (A : Matrix (Fin a) (Fin a) ℝ)
    (B : Matrix (Fin b) (Fin b) ℝ) (W : Matrix (Fin a) (Fin b) ℝ) :
    (A ⊗ₖ B) *ᵥ flatten W = flatten (A * W * Bᵀ) := by
  change (A ⊗ₖ B) *ᵥ Wᵀ.vec = (A * W * Bᵀ)ᵀ.vec
  rw [Matrix.kronecker_mulVec_vec]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem projection_row_sq {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hS : Pᵀ = P) (hP : P * P = P) (i : ι) : ∑ j, P i j ^ 2 = P i i := by
  have hs (j : ι) : P j i = P i j := congrFun (congrFun hS i) j
  simpa only [Matrix.mul_apply, hs, sq] using congrFun (congrFun hP i) i

private theorem projection_entry_le {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hS : Pᵀ = P) (hP : P * P = P) {d : ℝ} (h : ∀ i, P i i ≤ d) (i j : ι) :
    |P i j| ≤ d := by
  have h₁ := projection_row_sq hS hP i
  have h₂ := projection_row_sq hS hP j
  have hs (k : ι) : P k j = P j k := congrFun (congrFun hS j) k
  have h₃ : ∑ k, P i k * P j k = P i j := by
    calc
      _ = (P * P) i j := by simp only [Matrix.mul_apply, hs]
      _ = _ := congrFun (congrFun hP i) j
  have h₄ := Finset.sum_mul_sq_le_sq_mul_sq univ (P i) (P j)
  rw [h₁, h₂, h₃] at h₄
  have hn (k : ι) : 0 ≤ P k k := (projection_row_sq hS hP k) ▸ sum_nonneg fun _ _ => sq_nonneg _
  have h₅ := mul_le_mul (h i) (h j) (hn j) ((hn i).trans (h i))
  exact abs_le_of_sq_le_sq' (h₄.trans (by simpa [sq] using h₅)) ((hn i).trans (h i)) |> abs_le.mpr

/-- For a fixed entry, centering the single uniform draw cannot increase its second moment. -/
private theorem centered_row_variance {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hS : Pᵀ = P) (hP : P * P = P) {W : ι → ℝ} (hW : P *ᵥ W = W)
    {B : ℝ} (hB : ∀ j, |W j| ≤ B) (i : ι) :
    ∑ j, ((Fintype.card ι : ℝ) * P i j * W j - W i) ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * P i i * B ^ 2 := by
  let N : ℝ := Fintype.card ι
  have hsum : ∑ j, P i j * W j = W i := congrFun hW i
  have hmain : ∑ j, P i j ^ 2 * W j ^ 2 ≤ P i i * B ^ 2 := by
    rw [← projection_row_sq hS hP i, sum_mul]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB j) 2
  change ∑ j, (N * P i j * W j - W i) ^ 2 ≤ N ^ 2 * P i i * B ^ 2
  have hterm (j : ι) : (N * P i j * W j - W i) ^ 2 =
      N ^ 2 * (P i j ^ 2 * W j ^ 2) - (2 * N * W i) * (P i j * W j) + W i ^ 2 := by ring
  simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, sum_const, card_univ,
    nsmul_eq_mul]
  have hN : 0 ≤ N := Nat.cast_nonneg _
  dsimp only [N] at *
  nlinarith [mul_le_mul_of_nonneg_left hmain (sq_nonneg (Fintype.card ι : ℝ)),
    mul_nonneg hN (sq_nonneg (W i))]

open MeasureTheory ProbabilityTheory

section Sampling

variable {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private noncomputable abbrev draws (k : ℕ) : Measure (Fin k → ι) :=
  Measure.pi fun _ => (PMF.uniformFintype ι).toMeasure

private theorem draws_eq_uniform (k : ℕ) :
    draws (ι := ι) k = (PMF.uniformFintype (Fin k → ι)).toMeasure := by
  classical
  refine Measure.ext_of_singleton fun x => ?_
  rw [draws, Measure.pi_singleton]
  simp [ENNReal.inv_pow]

private theorem integral_draw {k : ℕ} (s : Fin k) (f : ι → ℝ) :
    ∫ x, f (x s) ∂draws k = (∑ j, f j) / Fintype.card ι := by
  let ν := (PMF.uniformFintype ι).toMeasure
  have hm : (draws (ι := ι) k).map (Function.eval s) = ν :=
    (measurePreserving_eval (fun _ : Fin k => ν) s).map_eq
  calc
    _ = ∫ j, f j ∂((draws k).map (Function.eval s)) :=
      (integral_map (measurable_pi_apply s).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable).symm
    _ = _ := by
      rw [hm, PMF.integral_eq_sum]
      simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul, ← mul_sum, div_eq_inv_mul]

private theorem row_tail {P : Matrix ι ι ℝ} (hS : Pᵀ = P) (hP : P * P = P)
    {d : ℝ} (hd : ∀ i, P i i ≤ d) {W : ι → ℝ} (hW : P *ᵥ W = W)
    {B : ℝ} (hB : ∀ j, |W j| ≤ B) (hB₀ : 0 < B) {k : ℕ} (hk : 0 < k) (i : ι) :
    (draws k) {x | (k : ℝ) * B / 2 ≤
      |∑ s, ((Fintype.card ι : ℝ) * P i (x s) * W (x s) - W i)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(3 * k / (28 * ((Fintype.card ι : ℝ) * d + 1))))) := by
  let N : ℝ := Fintype.card ι
  let D := N * d + 1
  let Z (j : ι) := N * P i j * W j - W i
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd₀ : 0 ≤ d := le_trans (by rw [← projection_row_sq hS hP i]; positivity) (hd i)
  have hD : 0 < D := by dsimp [D]; positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hind : iIndepFun (fun s (x : Fin k → ι) => Z (x s)) (draws k) :=
    iIndepFun_pi (X := fun _ : Fin k => Z) fun _ => (measurable_of_finite Z).aemeasurable
  have hmean (s : Fin k) : ∫ x, Z (x s) ∂draws k = 0 := by
    rw [integral_draw]
    have hs : ∑ j, P i j * W j = W i := congrFun hW i
    simp only [Z, mul_assoc, sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ, nsmul_eq_mul, N,
      sub_self, zero_div]
  have hbound (j : ι) : |Z j| ≤ D * B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hN]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (projection_entry_le hS hP hd i j) hN.le)
      (hB j) (abs_nonneg _) (mul_nonneg hN.le hd₀)
    dsimp [D]
    linarith [hB i]
  have hvar (s : Fin k) : ∫ x, Z (x s) ^ 2 ∂draws k ≤ D * B ^ 2 := by
    rw [integral_draw s (fun j => Z j ^ 2), div_le_iff₀ hN]
    have h := centered_row_variance hS hP hW hB i
    change ∑ j, Z j ^ 2 ≤ N ^ 2 * P i i * B ^ 2 at h
    refine h.trans ?_
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i) (sq_nonneg N))
      (sq_nonneg B)
    dsimp only [D]
    nlinarith [mul_nonneg hN.le (sq_nonneg B)]
  have h := bernstein_inequality (mul_nonneg hD.le hB₀.le)
    (show 0 ≤ (k : ℝ) * B / 2 by positivity) hind
    (fun s => (measurable_of_finite Z).comp (measurable_pi_apply s)) hmean
    (fun s => ae_of_all _ fun x => hbound (x s))
    ((sum_le_sum (fun s _ => hvar s)).trans_eq (by simp :
      (∑ _s : Fin k, D * B ^ 2) = (k : ℝ) * (D * B ^ 2)))
  have he : ((k : ℝ) * B / 2) ^ 2 / (2 * (k * (D * B ^ 2) + D * B * (k * B / 2) / 3)) =
      3 * k / (28 * D) := by
    have hn : (2 * ((k : ℝ) * (D * B ^ 2) + D * B * (k * B / 2) / 3)) ≠ 0 := by positivity
    field_simp
    ring
  rwa [he] at h

private theorem batch_tail {P : Matrix ι ι ℝ} (hS : Pᵀ = P) (hP : P * P = P)
    {d : ℝ} (hd : ∀ i, P i i ≤ d) {W : ι → ℝ} (hW : P *ᵥ W = W)
    {B : ℝ} (hB : ∀ j, |W j| ≤ B) (hB₀ : 0 < B) {k : ℕ} (hk : 0 < k) :
    (draws k) {x | ∃ i, (k : ℝ) * B / 2 ≤
      |∑ s, ((Fintype.card ι : ℝ) * P i (x s) * W (x s) - W i)|} ≤
      (Fintype.card ι : ENNReal) * ENNReal.ofReal
        (2 * Real.exp (-(3 * k / (28 * ((Fintype.card ι : ℝ) * d + 1))))) := by
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun i _ =>
    row_tail hS hP hd hW hB hB₀ hk i).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

end Sampling

section LowerIsometry

open MathlibExt.Probability.MatrixLaplaceTransform MathlibExt.Probability.MatrixConcentrationWanted
open scoped ComplexOrder MatrixOrder

variable {ι : Type*}

private def atom (P : Matrix ι ι ℂ) (q : ι) : Matrix ι ι ℂ :=
  let R : Matrix Unit ι ℂ := Matrix.of fun _ i => P q i
  Rᴴ * R

private theorem atom_psd (P : Matrix ι ι ℂ) (q : ι) : (atom P q).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

private theorem atom_apply {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (q i j : ι) :
    atom P q i j = P i q * P q j := by
  simp [atom, Matrix.mul_apply, hP.apply]

variable [Fintype ι]

private theorem sum_atoms {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P) :
    ∑ q, atom P q = P := by
  ext i j
  simpa only [Matrix.sum_apply, atom_apply hP, Matrix.mul_apply] using congrFun (congrFun hI i) j

private theorem trace_atom {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P) (q : ι) :
    (atom P q).trace = P q q := by
  simpa only [Matrix.trace, Matrix.diag, atom_apply hP, Matrix.mul_apply, mul_comm] using
    congrFun (congrFun hI q) q

private theorem hermitian_le_scalar_iff [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (t : ℝ) :
    A ≤ algebraMap ℝ _ t ↔ hA.lambdaMax ≤ t := by
  rw [le_algebraMap_iff_spectrum_le (a := A) hA.isSelfAdjoint]
  exact ⟨fun h => h _ hA.isGreatest_spectrum_lambdaMax.1,
    fun h _ hx => (hA.isGreatest_spectrum_lambdaMax.2 hx).trans h⟩

private theorem proj_psd {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P) :
    P.PosSemidef := by
  simpa only [hP.eq, hI] using Matrix.posSemidef_conjTranspose_mul_self P

variable [DecidableEq ι]

/-- On the orthogonal complement add the identity, so that the expected sensing operator
has no zero eigenvalues from the ambient coordinates. -/
private noncomputable def sensing (P : Matrix ι ι ℂ) (q : ι) : Matrix ι ι ℂ :=
  (Fintype.card ι : ℝ) • atom P q + (1 - P)

private theorem complement_psd {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P) :
    (1 - P).PosSemidef :=
  proj_psd (Matrix.isHermitian_one.sub hP) (IsIdempotentElem.one_sub hI)

private theorem sensing_psd {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P) (q : ι) :
    (sensing P q).PosSemidef :=
  ((atom_psd P q).smul (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (Fintype.card ι : ℝ))).add
    (complement_psd hP hI)

private theorem sensing_cap [Nonempty ι] {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P)
    {d : ℝ} (hd : ∀ q, (P q q).re ≤ d) (q : ι) :
    (sensing_psd hP hI q).isHermitian.lambdaMax ≤ (Fintype.card ι : ℝ) * d + 1 := by
  have hp := atom_psd P q
  have htr : hp.isHermitian.lambdaMax ≤ d := by
    obtain ⟨i, hi⟩ := hp.isHermitian.exists_eigenvalues_eq_lambdaMax
    rw [← hi]
    refine (hp.eigenvalues_le_re_trace i).trans ?_
    rw [trace_atom hP hI]
    exact hd q
  have hA := (hermitian_le_scalar_iff hp.isHermitian d).2 htr
  have hB : (1 : Matrix ι ι ℂ) - P ≤ 1 :=
    sub_le_self _ (Matrix.nonneg_iff_posSemidef.2 (proj_psd hP hI))
  apply (hermitian_le_scalar_iff (sensing_psd hP hI q).isHermitian _).1
  unfold sensing
  rw [map_add, map_one]
  refine add_le_add ?_ hB
  have hs := (Matrix.le_iff.mp hA).smul
    (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (Fintype.card ι : ℝ))
  rw [smul_sub] at hs
  convert Matrix.le_iff.mpr hs using 2
  rw [map_mul, Algebra.smul_def]

private theorem sum_sensing {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P) :
    ∑ q, sensing P q = (Fintype.card ι) • (1 : Matrix ι ι ℂ) := by
  simp only [sensing, sum_add_distrib, ← smul_sum, sum_atoms hP hI, sum_const, card_univ,
    Nat.cast_smul_eq_nsmul, ← nsmul_add, add_sub_cancel]

variable [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [DecidableEq ι] in
private theorem integral_draw_smul {k : ℕ} (s : Fin k) (f : ι → ℂ) :
    ∫ x, f (x s) ∂draws k = (Fintype.card ι : ℝ)⁻¹ • ∑ j, f j := by
  let ν := (PMF.uniformFintype ι).toMeasure
  have hm : (draws (ι := ι) k).map (Function.eval s) = ν :=
    (measurePreserving_eval (fun _ : Fin k => ν) s).map_eq
  calc
    _ = ∫ j, f j ∂((draws k).map (Function.eval s)) :=
      (integral_map (measurable_pi_apply s).aemeasurable
        (measurable_of_finite f).aestronglyMeasurable).symm
    _ = _ := by
      rw [hm, PMF.integral_eq_sum]
      simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_sum]

omit [DecidableEq ι] in
private theorem expect_draw_sum {δ : Type*} (A : ι → Matrix δ δ ℂ) (k : ℕ) :
    expect (draws k) (fun x => ∑ s, A (x s)) = k • ((Fintype.card ι : ℝ)⁻¹ • ∑ j, A j) := by
  classical
  ext i j
  change (∫ x, (∑ s, A (x s)) i j ∂draws k) = _
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  rw [integral_finsetSum]
  · simp only [integral_draw_smul _ (fun q => A q i j), sum_const, card_univ, Fintype.card_fin]
  · intro s _
    exact Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable
      (∑ q, ‖A q i j‖) (ae_of_all _ fun x =>
        single_le_sum (f := fun q => ‖A q i j‖) (fun q _ => norm_nonneg _) (mem_univ (x s)))

omit [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem sensing_sum_hermitian {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P)
    {k : ℕ} (x : Fin k → ι) : (∑ s, sensing P (x s)).IsHermitian :=
  isSelfAdjoint_sum univ fun s _ => (sensing_psd hP hI (x s)).isHermitian

private theorem lower_isometry_tail {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hI : P * P = P)
    {d : ℝ} (hd : ∀ q, (P q q).re ≤ d) (hd₀ : 0 ≤ d) (k : ℕ) :
    (draws k).real {x | (sensing_sum_hermitian hP hI x).lambdaMin ≤
      (k : ℝ) / 2} ≤ Fintype.card ι *
        (Real.exp (-(1 / 2)) / (1 - 1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ)) ^
          ((k : ℝ) / ((Fintype.card ι : ℝ) * d + 1)) := by
  let X (s : Fin k) (x : Fin k → ι) := sensing P (x s)
  have hi : iIndepFun X (draws k) :=
    iIndepFun_pi (X := fun _ : Fin k => sensing P) fun _ => (measurable_of_finite _).aemeasurable
  have hX (s : Fin k) (x : Fin k → ι) : (X s x).IsHermitian := (sensing_psd hP hI _).isHermitian
  have hY (x : Fin k → ι) : (∑ s, X s x).IsHermitian := isSelfAdjoint_sum _ fun s _ => hX s x
  have hEY : expect (draws k) (fun x => ∑ s, X s x) = algebraMap ℝ _ (k : ℝ) := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [expect_draw_sum (sensing P), sum_sensing hP hI,
      ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card ι) (1 : Matrix ι ι ℂ),
      smul_smul (Fintype.card ι : ℝ)⁻¹ (Fintype.card ι : ℝ), inv_mul_cancel₀ hn,
      one_smul, Algebra.algebraMap_eq_smul_one,
      Nat.cast_smul_eq_nsmul]
  have hh : (expect (draws k) (fun x => ∑ s, X s x)).IsHermitian := by
    rw [hEY, Algebra.algebraMap_eq_smul_one]
    exact (IsSelfAdjoint.all (k : ℝ)).smul Matrix.isHermitian_one
  have heig : hh.lambdaMin = k := by
    obtain ⟨i, hi'⟩ := hh.exists_eigenvalues_eq_lambdaMin
    have hs : hh.lambdaMin ∈ spectrum ℝ (expect (draws k) (fun x => ∑ s, X s x)) := by
      rw [hh.spectrum_real_eq_range_eigenvalues]
      exact ⟨i, hi'⟩
    simpa only [hEY, spectrum.scalar_eq, Set.mem_singleton_iff] using hs
  have hl (s : Fin k) (x : Fin k → ι) : 0 ≤ (hX s x).lambdaMin := by
    obtain ⟨i, h⟩ := (hX s x).exists_eigenvalues_eq_lambdaMin
    rw [← h]
    exact (sensing_psd hP hI _).eigenvalues_nonneg i
  have h := (matrix_chernoff (fun s => (measurable_of_finite (sensing P)).comp
      (measurable_pi_apply s)) hi hX (show (0 : ℝ) < Fintype.card ι * d + 1 by positivity) hl
    (fun _ _ => sensing_cap hP hI hd _) hY hh).2 (1 / 2) (by norm_num) (by norm_num)
  rw [heig, show (1 - 1 / 2) * (k : ℝ) = k / 2 by ring] at h
  exact h

private theorem scale_order {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    {c t : ℝ} (hc : 0 ≤ c) (hA : A ≤ algebraMap ℝ _ t) :
    c • A ≤ algebraMap ℝ _ (c * t) := by
  rw [map_mul, ← Algebra.smul_def, Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp hA).smul hc

end LowerIsometry

section EmpiricalBernstein

open MathlibExt.Probability.MatrixLaplaceTransform MathlibExt.Probability.MatrixConcentrationWanted
open scoped ComplexOrder MatrixOrder

variable {ι δ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype δ] [DecidableEq δ] [Nonempty δ]

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Fintype δ] [DecidableEq δ] [Nonempty δ] in
private theorem sampled_hermitian {Z : ι → Matrix δ δ ℂ} (hZ : ∀ i, (Z i).IsHermitian)
    {k : ℕ} (x : Fin k → ι) : (∑ s, Z (x s)).IsHermitian := isSelfAdjoint_sum _ fun s _ => hZ (x s)

private theorem empirical_bernstein {Z : ι → Matrix δ δ ℂ} (hZ : ∀ i, (Z i).IsHermitian)
    (hmean : ∑ i, Z i = 0) {L v t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hcap : ∀ i, (hZ i).lambdaMax ≤ L) (hv : (∑ i, Z i * Z i) ≤ algebraMap ℝ _ v) (k : ℕ) :
    (draws k).real {x | t ≤ (sampled_hermitian hZ x).lambdaMax} ≤
      Fintype.card δ * Real.exp (-(t ^ 2 / 2) / ((k : ℝ) / Fintype.card ι * v + L * t / 3)) := by
  classical
  let N : ℝ := Fintype.card ι
  let μ := draws (ι := ι) k
  let X (s : Fin k) (x : Fin k → ι) := Z (x s)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have he (F : ι → Matrix δ δ ℂ) (s : Fin k) :
      expect μ (fun x => F (x s)) = N⁻¹ • ∑ j, F j := by
    ext i j
    change (∫ x, F (x s) i j ∂μ) = _
    simpa only [Matrix.smul_apply, Matrix.sum_apply] using integral_draw_smul s (fun q => F q i j)
  have hint (F : ι → Matrix δ δ ℂ) (s : Fin k) (i j : δ) :
      Integrable (fun x : Fin k → ι => F (x s) i j) μ := by
    refine Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable (∑ q, ‖F q i j‖) ?_
    exact ae_of_all _ fun x =>
      single_le_sum (f := fun q => ‖F q i j‖) (fun q _ => norm_nonneg _) (mem_univ (x s))
  have hi : iIndepFun X μ :=
    iIndepFun_pi (X := fun _ : Fin k => Z) fun _ => (measurable_of_finite Z).aemeasurable
  have hc (s : Fin k) : expect μ (X s) = 0 := (he Z s).trans (by rw [hmean, smul_zero])
  let V := ∑ s, expect μ fun x => X s x * X s x
  have hV : V = ((k : ℝ) / N) • (∑ i, Z i * Z i) := by
    have h (s : Fin k) := he (fun i => Z i * Z i) s
    simp only [V, X, h, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, div_eq_mul_inv]
  have hps : V.PosSemidef := by
    rw [hV]
    refine (Matrix.posSemidef_sum _ fun i _ => ?_).smul (by positivity)
    simpa only [(hZ i).eq] using Matrix.posSemidef_conjTranspose_mul_self (Z i)
  have hVC : hps.isHermitian.lambdaMax ≤ ((k : ℝ) / N) * v := by
    apply (hermitian_le_scalar_iff hps.isHermitian _).mp
    rw [hV]
    exact scale_order (by positivity) hv
  have hmax₀ : 0 ≤ hps.isHermitian.lambdaMax :=
    (hps.eigenvalues_nonneg (Classical.arbitrary δ)).trans
      (hps.isHermitian.eigenvalues_le_lambdaMax _)
  have bound := matrix_bernstein (fun s => (measurable_of_finite Z).comp (measurable_pi_apply s))
    hi (fun s x => hZ (x s)) hL.le (fun s x => hcap (x s)) (hint Z)
    (hint fun i => Z i * Z i) hc (sampled_hermitian hZ) hps.isHermitian t ht.le
  refine bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  simp only [neg_div]
  apply neg_le_neg
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add hVC le_rfl)

end EmpiricalBernstein

section Rectangular

open MathlibExt.LinearAlgebra.Matrix.HermitianDilation
open scoped ComplexOrder MatrixOrder

private def rawDilation (W : Matrix (Fin a) (Fin b) ℝ) (q : Fin a × Fin b) :=
  dilation (Matrix.single q.1 q.2 (W q.1 q.2 : ℂ))

private theorem sum_rawDilation (W : Matrix (Fin a) (Fin b) ℝ) :
    ∑ q, rawDilation W q = dilation (W.map Complex.ofReal) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [rawDilation, dilation, Matrix.sum_apply]
  · suffices (∑ p, ∑ q, if p = i ∧ q = j then (W p q : ℂ) else 0) = (W i j : ℂ) by
      simpa [rawDilation, dilation, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.single_apply]
        using this
    rw [Fintype.sum_eq_single i]
    · simp
    · intro k hk
      simp [hk]
  · suffices (∑ p, ∑ q, if q = i ∧ p = j then (W p q : ℂ) else 0) = (W j i : ℂ) by
      simpa [rawDilation, dilation, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.single_apply]
        using this
    rw [Fintype.sum_eq_single j]
    · simp
    · intro k hk
      simp [hk]
  · simp [rawDilation, dilation, Matrix.sum_apply]

private def lineEnergy (W : Matrix (Fin a) (Fin b) ℝ) : Fin a ⊕ Fin b → ℝ
  | .inl i => ∑ j, W i j ^ 2
  | .inr j => ∑ i, W i j ^ 2

private theorem square_rawDilation (W : Matrix (Fin a) (Fin b) ℝ) (q : Fin a × Fin b) :
    rawDilation W q * rawDilation W q = Matrix.fromBlocks
      (Matrix.single q.1 q.1 ((W q.1 q.2 : ℂ) ^ 2)) 0 0
      (Matrix.single q.2 q.2 ((W q.1 q.2 : ℂ) ^ 2)) := by
  rw [rawDilation, dilation_mul_self]
  simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same, sq]

private theorem raw_second_moment (W : Matrix (Fin a) (Fin b) ℝ) :
    ∑ q, rawDilation W q * rawDilation W q = diagonal (fun s => (lineEnergy W s : ℂ)) := by
  simp only [square_rawDilation]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j
    · subst j
      simp [lineEnergy, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.single_apply]
    · have hn (x : Fin a) : ¬(x = i ∧ x = j) := fun hh => h (hh.1.symm.trans hh.2)
      simp [Matrix.sum_apply, h, hn]
  · simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply]
  · by_cases h : i = j
    · subst j
      simp [lineEnergy, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.single_apply]
    · have hn (x : Fin b) : ¬(x = i ∧ x = j) := fun hh => h (hh.1.symm.trans hh.2)
      simp [Matrix.sum_apply, h, hn]

private theorem lineEnergy_le {W : Matrix (Fin a) (Fin b) ℝ} {B : ℝ}
    (hB : ∀ i j, |W i j| ≤ B) (s : Fin a ⊕ Fin b) : lineEnergy W s ≤ max (a : ℝ) b * B ^ 2 := by
  have hsq (i j) : W i j ^ 2 ≤ B ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
  cases s with
  | inl i =>
    calc
      _ ≤ ∑ _j : Fin b, B ^ 2 := sum_le_sum fun j _ => hsq i j
      _ = (b : ℝ) * B ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right (a : ℝ) (b : ℝ)) (sq_nonneg _)
  | inr j =>
    calc
      _ ≤ ∑ _i : Fin a, B ^ 2 := sum_le_sum fun i _ => hsq i j
      _ = (a : ℝ) * B ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left (a : ℝ) (b : ℝ)) (sq_nonneg _)

private theorem raw_second_moment_cap {W : Matrix (Fin a) (Fin b) ℝ} {B : ℝ}
    (hB : ∀ i j, |W i j| ≤ B) :
    ∑ q, rawDilation W q * rawDilation W q ≤ algebraMap ℝ _ ((max (a : ℝ) b) * B ^ 2) := by
  rw [raw_second_moment, Matrix.algebraMap_eq_diagonal, Matrix.le_iff, Matrix.diagonal_sub]
  refine Matrix.PosSemidef.diagonal fun s => ?_
  change (0 : ℂ) ≤ (((max (a : ℝ) b) * B ^ 2 : ℝ) : ℂ) - (lineEnergy W s : ℂ)
  rw [← Complex.ofReal_sub, Complex.zero_le_real]
  exact sub_nonneg.mpr (lineEnergy_le hB s)

private theorem centered_square_sum {ι δ : Type*} [Fintype ι] [Fintype δ]
    (Z : ι → Matrix δ δ ℂ) (M : Matrix δ δ ℂ) (hM : ∑ q, Z q = Fintype.card ι • M) :
    ∑ q, (Z q - M) * (Z q - M) = (∑ q, Z q * Z q) - Fintype.card ι • (M * M) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, hM, Matrix.smul_mul, Matrix.mul_smul]
  abel

private theorem lambdaMax_sq_le_trace {δ : Type*} [Fintype δ] [Nonempty δ] [DecidableEq δ]
    {A : Matrix δ δ ℂ} (hA : A.IsHermitian) : hA.lambdaMax ^ 2 ≤ (A * A).trace.re := by
  have he := hA.trace_cfc_eq_sum (𝕜 := ℂ) fun x => x ^ 2
  rw [cfc_pow_id A 2 hA.isSelfAdjoint, sq] at he
  obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_lambdaMax
  rw [← hi, he]
  simpa [sq, Complex.mul_re] using single_le_sum (s := univ) (f := fun i => hA.eigenvalues i ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ i)

private noncomputable abbrev meanD (W : Matrix (Fin a) (Fin b) ℝ) :=
  (Fintype.card (Fin a × Fin b) : ℝ)⁻¹ • dilation (W.map Complex.ofReal)

private noncomputable abbrev centeredD (W : Matrix (Fin a) (Fin b) ℝ) (q : Fin a × Fin b) :=
  rawDilation W q - meanD W

private theorem centeredD_herm (W : Matrix (Fin a) (Fin b) ℝ) (q : Fin a × Fin b) :
    (centeredD W q).IsHermitian := (isHermitian_dilation _).sub
      ((IsSelfAdjoint.all (_ : ℝ)).smul (isHermitian_dilation _))

private theorem sum_eq_card_mean [NeZero a] [NeZero b] (W : Matrix (Fin a) (Fin b) ℝ) :
    ∑ q, rawDilation W q = Fintype.card (Fin a × Fin b) • meanD W := by
  rw [sum_rawDilation, meanD, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

private theorem centeredD_variance [NeZero a] [NeZero b] {W : Matrix (Fin a) (Fin b) ℝ}
    {B : ℝ} (hB : ∀ i j, |W i j| ≤ B) :
    ∑ q, centeredD W q * centeredD W q ≤ algebraMap ℝ _ (max (a : ℝ) b * B ^ 2) := by
  have hM : (meanD W).IsHermitian := (IsSelfAdjoint.all (_ : ℝ)).smul (isHermitian_dilation _)
  have hpos : 0 ≤ meanD W * meanD W := by
    apply Matrix.nonneg_iff_posSemidef.mpr
    simpa only [hM.eq] using Matrix.posSemidef_conjTranspose_mul_self (meanD W)
  rw [show (∑ q, centeredD W q * centeredD W q) = _ from
    centered_square_sum _ _ (sum_eq_card_mean W)]
  exact (sub_le_self _ (nsmul_nonneg hpos _)).trans (raw_second_moment_cap hB)

private theorem centeredD_cap [NeZero a] [NeZero b] {W : Matrix (Fin a) (Fin b) ℝ}
    {B : ℝ} (hB : ∀ i j, |W i j| ≤ B) (q : Fin a × Fin b) :
    (centeredD_herm W q).lambdaMax ≤ 4 * B := by
  let N : ℝ := Fintype.card (Fin a × Fin b)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hr (j : Fin a × Fin b) : (rawDilation W j).IsHermitian := isHermitian_dilation _
  have hraw (j : Fin a × Fin b) :
      rawDilation W j ≤ algebraMap ℝ _ (2 * B) ∧ -rawDilation W j ≤ algebraMap ℝ _ (2 * B) := by
    have he : (rawDilation W j * rawDilation W j).trace.re = 2 * W j.1 j.2 ^ 2 := by
      rw [square_rawDilation]
      simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.single_apply, two_mul,
        sq, Complex.mul_re]
    have hs : W j.1 j.2 ^ 2 ≤ B ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB j.1 j.2) 2
    have hb : 0 ≤ B := (abs_nonneg _).trans (hB j.1 j.2)
    constructor
    · apply (hermitian_le_scalar_iff (hr j) _).2
      have h := lambdaMax_sq_le_trace (hr j)
      rw [he] at h
      nlinarith [sq_nonneg B]
    · apply (hermitian_le_scalar_iff (hr j).neg _).2
      have h := lambdaMax_sq_le_trace (hr j).neg
      rw [neg_mul_neg, he] at h
      nlinarith [sq_nonneg B]
  have hsum := sum_le_sum (s := univ) fun j _ => (hraw j).2
  rw [sum_neg_distrib, sum_rawDilation, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    Algebra.smul_def, ← map_mul] at hsum
  have hmean := scale_order (inv_nonneg.mpr hN.le) hsum
  change N⁻¹ • -dilation (W.map Complex.ofReal) ≤ algebraMap ℝ _ (N⁻¹ * (N * (2 * B))) at hmean
  rw [smul_neg, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul] at hmean
  apply (hermitian_le_scalar_iff (centeredD_herm W q) _).1
  have h := add_le_add (hraw q).1 hmean
  rw [← map_add, show 2 * B + 2 * B = 4 * B by ring] at h
  simpa only [centeredD, meanD, sub_eq_add_neg, N] using h

private theorem rectangular_tail [NeZero a] [NeZero b] {W : Matrix (Fin a) (Fin b) ℝ}
    {B t : ℝ} (hB : ∀ i j, |W i j| ≤ B) (hb : 0 < B) (ht : 0 < t) (k : ℕ) :
    (draws k).real {x | t ≤ (sampled_hermitian (centeredD_herm W) x).lambdaMax} ≤
      (a + b : ℕ) * Real.exp (-(t ^ 2 / 2) /
        ((k : ℝ) / Fintype.card (Fin a × Fin b) * (max (a : ℝ) b * B ^ 2) + 4 * B * t / 3)) := by
  have hz : ∑ q, centeredD W q = 0 := by
    simp only [centeredD, sum_sub_distrib, sum_eq_card_mean, sum_const, card_univ, sub_self]
  simpa only [Fintype.card_sum, Fintype.card_fin] using
    empirical_bernstein (centeredD_herm W) hz (by positivity : 0 < 4 * B) ht
      (centeredD_cap hB) (centeredD_variance hB) k

end Rectangular

section SamplingComparison

variable {ι : Type*} {m : ℕ}

private abbrev level (ι : Type*) (m : ℕ) := {s : Finset ι // s.card = m}

private def relabel (π : Equiv.Perm ι) : level ι m ≃ level ι m where
  toFun s := ⟨s.val.map π.toEmbedding, by simp [s.property]⟩
  invFun s := ⟨s.val.map π.symm.toEmbedding, by simp [s.property]⟩
  left_inv s := by apply Subtype.ext; ext x; simp
  right_inv s := by apply Subtype.ext; ext x; simp

private theorem exists_relabel [Finite ι] (s t : level ι m) :
    ∃ π : Equiv.Perm ι, relabel π s = t := by
  classical
  let _ := Fintype.ofFinite ι
  have hc : s.val.card = t.val.card := s.property.trans t.property.symm
  let e : s.val ≃ t.val := Fintype.equivOfCardEq (by simpa using hc)
  let f : {i // i ∉ s.val} ≃ {i // i ∉ t.val} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hc])
  let π := ((Equiv.sumCompl (· ∈ s.val)).symm.trans (e.sumCongr f)).trans
    (Equiv.sumCompl (· ∈ t.val))
  have hπ (y : s.val) : π y = e y := by
    have hy : (Equiv.sumCompl (· ∈ s.val)).symm (y : ι) = Sum.inl y :=
      (Equiv.symm_apply_eq _).mpr rfl
    simp [π, hy]
  refine ⟨π, Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro q hq
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hq
    change π y ∈ t.val
    rw [hπ ⟨y, hy⟩]
    exact (e ⟨y, hy⟩).property
  · change t.val.card ≤ (s.val.map π.toEmbedding).card
    simp [hc]

private theorem relabel_mul (π ρ : Equiv.Perm ι) (s : level ι m) :
    relabel (π * ρ) s = relabel π (relabel ρ s) := by
  apply Subtype.ext
  change s.val.map _ = (s.val.map _).map _
  exact (Finset.map_map ρ.toEmbedding π.toEmbedding s.val).symm

variable [Fintype ι] [DecidableEq ι]

private theorem orbit_sum (f : level ι m → ℕ) (t : level ι m) :
    Fintype.card (level ι m) * (∑ π : Equiv.Perm ι, f (relabel π t)) =
      Fintype.card (Equiv.Perm ι) * ∑ s, f s := by
  classical
  have he (s : level ι m) : (∑ π : Equiv.Perm ι, f (relabel π s)) =
      ∑ π : Equiv.Perm ι, f (relabel π t) := by
    obtain ⟨ρ, rfl⟩ := exists_relabel t s
    simp only [← relabel_mul]
    exact Equiv.sum_comp (Equiv.mulRight ρ) fun π => f (relabel π t)
  calc
    _ = ∑ s : level ι m, ∑ π : Equiv.Perm ι, f (relabel π s) := by
      simp only [he, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    _ = ∑ π : Equiv.Perm ι, ∑ s : level ι m, f (relabel π s) := sum_comm
    _ = _ := by simp only [Equiv.sum_comp, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

/-- For `m ≤ Fintype.card ι` and any increasing reward on observation sets, sampling a uniform
set of size `m` dominates the distinct entries of `m` independent uniform draws from `ι` in
expected reward. Counts are cross-multiplied. -/
private theorem sample_domination (f : Finset ι → ℕ) (hf : Monotone f) (hm : m ≤ Fintype.card ι) :
    Fintype.card (level ι m) * (∑ x : Fin m → ι, f (univ.image x)) ≤
      Fintype.card (Fin m → ι) * ∑ t : level ι m, f t.val := by
  classical
  let T := Fin m → ι
  let G := Equiv.Perm ι
  have hext (x : T) : ∃ t : level ι m, univ.image x ⊆ t.val := by
    have hb : (univ.image x).card ≤ m := card_image_le.trans_eq (by simp)
    obtain ⟨t, hxt, _, ht⟩ := exists_subsuperset_card_eq (subset_univ (univ.image x)) hb
      (by simpa using hm : m ≤ (univ : Finset ι).card)
    exact ⟨⟨t, ht⟩, hxt⟩
  choose t ht using hext
  let g (x : T) := f (univ.image x)
  let tr (π : G) : T ≃ T := Equiv.arrowCongr (Equiv.refl (Fin m)) π
  have hg (π : G) (x : T) : g (tr π x) ≤ f (relabel π (t x)).val := by
    apply hf
    intro i hi
    obtain ⟨s, _, rfl⟩ := mem_image.mp hi
    exact mem_map.mpr ⟨x s, ht x (mem_image_of_mem x (mem_univ s)), rfl⟩
  have h (x : T) := Nat.mul_le_mul_left (Fintype.card (level ι m))
    (sum_le_sum (s := (univ : Finset G)) fun π _ => hg π x)
  have hh (x : T) : Fintype.card (level ι m) * (∑ π : G, g (tr π x)) ≤
      Fintype.card G * ∑ S : level ι m, f S.val :=
    (h x).trans_eq (orbit_sum (fun S : level ι m => f S.val) (t x))
  have hs : (∑ x : T, ∑ π : G, g (tr π x)) = Fintype.card G * ∑ x : T, g x := by
    rw [sum_comm]
    simp only [Equiv.sum_comp, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have hsum := sum_le_sum (s := (univ : Finset T)) fun x _ => hh x
  rw [← mul_sum, hs, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at hsum
  have h' : Fintype.card G * (Fintype.card (level ι m) * ∑ x : T, g x) ≤
      Fintype.card G * (Fintype.card T * ∑ t : level ι m, f t.val) := by
    simpa only [mul_left_comm (Fintype.card (level ι m)) (Fintype.card G),
      mul_left_comm (Fintype.card T) (Fintype.card G)] using hsum
  exact Nat.le_of_mul_le_mul_left h' Fintype.card_pos

open Classical in
private theorem count_domination (E : Finset ι → Prop) (hE : ∀ {S T}, S ⊆ T → E S → E T)
    (hm : m ≤ Fintype.card ι) :
    (Fintype.card ι).choose m * (univ.filter fun x : Fin m → ι => E (univ.image x)).card ≤
      (Fintype.card ι) ^ m * (univ.filter fun s : Finset ι => s.card = m ∧ E s).card := by
  let f (s : Finset ι) : ℕ := if E s then 1 else 0
  have hmono : Monotone f := by
    intro S T h
    by_cases hS : E S
    · simp [f, hS, hE h hS]
    · simp [f, hS]
  have hG : (∑ s : level ι m, f s.val) =
      (univ.filter fun s : Finset ι => s.card = m ∧ E s).card := by
    let e : {s : level ι m // E s.val} ≃ {s : Finset ι // s.card = m ∧ E s} :=
      ⟨fun s => ⟨s.val.val, s.val.property, s.property⟩,
        fun s => ⟨⟨s.val, s.property.1⟩, s.property.2⟩, fun _ => rfl, fun _ => rfl⟩
    have he := Fintype.card_congr e
    simpa [f, Fintype.card_subtype] using he
  have h := sample_domination f hmono hm
  rw [hG] at h
  simpa [f, level, Fintype.card_finset_len] using h

open Classical in
private theorem probability_domination [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (E : Finset ι → Prop) (hE : ∀ {S T}, S ⊆ T → E S → E T) (hm : m ≤ Fintype.card ι) :
    (draws m).real {x | E (univ.image x)} * ((Fintype.card ι).choose m : ℝ) ≤
      ((univ.filter fun s : Finset ι => s.card = m ∧ E s).card : ℝ) := by
  have hN : 0 < (Fintype.card ι : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  rw [draws_eq_uniform, measureReal_def,
    PMF.toMeasure_uniformFintype_apply _ (Set.toFinite _).measurableSet,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hc : Fintype.card {x : Fin m → ι // E (univ.image x)} =
      (univ.filter fun x : Fin m → ι => E (univ.image x)).card := Fintype.card_subtype _
  change ((Fintype.card {x : Fin m → ι // E (univ.image x)} : ℝ) /
    (Fintype.card (Fin m → ι) : ℝ)) * _ ≤ _
  rw [hc, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_mul_eq_mul_div, div_le_iff₀ hN]
  simpa only [mul_comm, Nat.cast_mul, Nat.cast_pow] using
    (Nat.cast_le (α := ℝ)).mpr (count_domination E hE hm)

end SamplingComparison

private theorem tangent_null_bound {ι : Type*} [Fintype ι] {k : ℕ} (hk : 0 < k)
    (x : Fin k → ι) (v u : ι → ℝ) (hz : ∀ s, v (x s) + u (x s) = 0)
    (hlocal : (k : ℝ) / 2 * (∑ i, v i ^ 2) ≤ (Fintype.card ι : ℝ) * ∑ s, v (x s) ^ 2) :
    ∑ i, v i ^ 2 ≤ 2 * (Fintype.card ι : ℝ) * ∑ i, u i ^ 2 := by
  have he (s : Fin k) : v (x s) ^ 2 = u (x s) ^ 2 := by
    rw [eq_neg_of_add_eq_zero_left (hz s), neg_sq]
  have hu (s : Fin k) : u (x s) ^ 2 ≤ ∑ i, u i ^ 2 :=
    single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (mem_univ _)
  have hsum : ∑ s, u (x s) ^ 2 ≤ (k : ℝ) * ∑ i, u i ^ 2 := by
    simpa using (sum_le_sum (s := univ) fun s _ => hu s)
  simp_rw [he] at hlocal
  have h := hlocal.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hk : 0 < (k : ℝ))).mp
  linarith only [h]

private def recovers (M : Matrix (Fin a) (Fin b) ℝ) (Ω : Finset (Fin a × Fin b)) : Prop :=
  ∀ X, (∀ p ∈ Ω, X p.1 p.2 = M p.1 p.2) → X ≠ M → nuclearNorm M < nuclearNorm X

private theorem recovers_mono {M : Matrix (Fin a) (Fin b) ℝ} {S T : Finset (Fin a × Fin b)}
    (h : S ⊆ T) (hS : recovers M S) : recovers M T :=
  fun X hX => hS X fun p hp => hX p (h hp)

private theorem recovers_univ (M : Matrix (Fin a) (Fin b) ℝ) : recovers M univ := by
  intro X h hne
  exact (hne (Matrix.ext fun i j => h (i,j) (mem_univ _))).elim

open Classical in
private theorem census_or_overdraw (M : Matrix (Fin a) (Fin b) ℝ) (m : ℕ) (hm : a * b ≤ m)
    {p : ℝ} (hp : p ≤ 1) :
    p * ((a * b).choose m : ℝ) ≤
      ((univ.filter fun S : Finset (Fin a × Fin b) => S.card = m ∧ recovers M S).card : ℝ) := by
  rcases hm.eq_or_lt with rfl | h
  · rw [Nat.choose_self, Nat.cast_one, mul_one]
    refine hp.trans ?_
    have hmem : (univ : Finset (Fin a × Fin b)) ∈
        univ.filter (fun S : Finset (Fin a × Fin b) => S.card = a * b ∧ recovers M S) :=
      mem_filter.mpr ⟨mem_univ _, by simp, recovers_univ M⟩
    exact_mod_cast (card_pos.mpr ⟨_, hmem⟩)
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]
    positivity

private theorem geometric_batch_budget {b t : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    b * (3 / 4 : ℝ) ^ j * (t * (2 / 3 : ℝ) ^ j) = b * t * (1 / 2 : ℝ) ^ j ∧
      b * t ^ 2 * (1 / 4 : ℝ) ^ j ≤ b * (3 / 4 : ℝ) ^ j * (t * (2 / 3 : ℝ) ^ j) ^ 2 := by
  have e : (3 / 4 : ℝ) ^ j * (2 / 3 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
    rw [← mul_pow]
    norm_num
  have e' : (3 / 4 : ℝ) ^ j * ((2 / 3 : ℝ) ^ j) ^ 2 = (1 / 3 : ℝ) ^ j := by
    rw [pow_right_comm, ← mul_pow]
    norm_num
  constructor
  · linear_combination b * t * e
  · calc
      _ ≤ b * t ^ 2 * (1 / 3 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
      _ = _ := by rw [← e']; ring

section RealSpectralBounds

open MathlibExt.LinearAlgebra.Matrix.HermitianDilation
open scoped ComplexOrder MatrixOrder

private abbrev liftReal {ι κ : Type*} (A : Matrix ι κ ℝ) := A.map Complex.ofReal

private theorem lift_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) :
    liftReal (t • (1 : Matrix ι ι ℝ)) = algebraMap ℝ _ t := by
  rw [Algebra.algebraMap_eq_smul_one]
  ext i j
  by_cases h : i = j <;> simp [liftReal, h]

private theorem real_quad_mono {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (h : liftReal A ≤ liftReal B) (v : ι → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  let z (i : ι) : ℂ := v i
  have eqQ (M : Matrix ι ι ℝ) : star z ⬝ᵥ (liftReal M *ᵥ z) = (v ⬝ᵥ (M *ᵥ v) : ℝ) := by
    simp [z, liftReal, dotProduct, Matrix.mulVec, Complex.ofReal_sum]
  have hh := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg z
  rw [Matrix.sub_mulVec, dotProduct_sub, eqQ, eqQ, ← Complex.ofReal_sub,
    Complex.zero_le_real] at hh
  exact sub_nonneg.mp hh

private theorem normDot {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private theorem op_bound_of_dilation [NeZero a] [NeZero b] (W : Matrix (Fin a) (Fin b) ℝ)
    {t : ℝ} (ht : 0 < t) (h : (isHermitian_dilation (liftReal W)).lambdaMax ≤ t)
    (y : EuclideanSpace ℝ (Fin b)) : ‖toEuclideanLin W y‖ ≤ t * ‖y‖ := by
  let D : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ := fromBlocks 0 W Wᵀ 0
  have he : liftReal D = dilation (liftReal W) := by
    ext i j
    cases i <;> cases j <;> simp [liftReal, D, dilation]
  have hd : liftReal D ≤ liftReal (t • 1) := by
    rw [he, lift_scalar]
    exact (hermitian_le_scalar_iff _ _).2 h
  let x := W *ᵥ y.ofLp
  let z := Sum.elim x (t • y.ofLp)
  have hh := real_quad_mono hd z
  have hx : x ⬝ᵥ x = ‖toEuclideanLin W y‖ ^ 2 := normDot (toEuclideanLin W y)
  have hxy : y.ofLp ⬝ᵥ (Wᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose]
  simp only [D, z, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    zero_mulVec, smul_zero, zero_add, add_zero, mulVec_smul, smul_mulVec, one_mulVec,
    sumElim_dotProduct_sumElim, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hh
  change t * (x ⬝ᵥ x) + t * (y.ofLp ⬝ᵥ (Wᵀ *ᵥ x)) ≤ _ at hh
  rw [hxy, hx, normDot y] at hh
  apply le_of_sq_le_sq _ (mul_nonneg ht.le (norm_nonneg _))
  apply (mul_le_mul_iff_of_pos_left ht).mp
  linarith only [hh]

private theorem scalar_le_of_lambdaMin {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {t : ℝ} (h : t ≤ hA.lambdaMin) :
    algebraMap ℝ _ t ≤ A := by
  rw [algebraMap_le_iff_le_spectrum (a := A) hA.isSelfAdjoint]
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact h.trans (hA.lambdaMin_le_eigenvalues i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def realSense (P : Matrix ι ι ℝ) (q : ι) : Matrix ι ι ℝ :=
  (Fintype.card ι : ℝ) • vecMulVec (P q) (P q) + (1 - P)

omit [DecidableEq ι] in
private theorem lift_projection {P : Matrix ι ι ℝ} (hs : Pᵀ = P) (hi : P * P = P) :
    (liftReal P).IsHermitian ∧ liftReal P * liftReal P = liftReal P := by
  constructor
  · ext i j
    have hh := congrFun (congrFun hs i) j
    simpa [liftReal, Matrix.conjTranspose_apply] using congrArg Complex.ofReal hh
  · ext i j
    simpa [liftReal, Matrix.mul_apply, Complex.ofReal_sum] using
      congrArg Complex.ofReal (congrFun (congrFun hi i) j)

private theorem lift_sense (P : Matrix ι ι ℝ) (q : ι) :
    liftReal (realSense P q) = sensing (liftReal P) q := by
  ext i j
  by_cases h : i = j <;>
    simp [liftReal, realSense, sensing, atom, Matrix.mul_apply, Matrix.vecMulVec_apply, h]

private theorem sense_quad {P : Matrix ι ι ℝ} {v : ι → ℝ} (hv : P *ᵥ v = v) (q : ι) :
    v ⬝ᵥ (realSense P q *ᵥ v) = (Fintype.card ι : ℝ) * v q ^ 2 := by
  have hq : P q ⬝ᵥ v = v q := congrFun hv q
  rw [realSense, add_mulVec, sub_mulVec, one_mulVec, hv, sub_self, add_zero,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hvec : vecMulVec (P q) (P q) *ᵥ v = v q • P q := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← mul_sum]
    change P q i * (P q ⬝ᵥ v) = v q * P q i
    rw [hq, mul_comm]
  rw [hvec, dotProduct_smul, dotProduct_comm v, hq, smul_eq_mul, sq]

private theorem local_of_lambdaMin [Nonempty ι] {P : Matrix ι ι ℝ} (hs : Pᵀ = P)
    (hi : P * P = P) {k : ℕ} (x : Fin k → ι)
    (h : (k : ℝ) / 2 ≤ (sensing_sum_hermitian (lift_projection hs hi).1
      (lift_projection hs hi).2 x).lambdaMin) (v : ι → ℝ) (hv : P *ᵥ v = v) :
    (k : ℝ) / 2 * (∑ i, v i ^ 2) ≤ (Fintype.card ι : ℝ) * ∑ s, v (x s) ^ 2 := by
  have he : liftReal (∑ s, realSense P (x s)) = ∑ s, sensing (liftReal P) (x s) := by
    simp_rw [← lift_sense P]
    ext i j
    simp [liftReal, Matrix.sum_apply, Complex.ofReal_sum]
  have hc : liftReal (((k : ℝ) / 2) • (1 : Matrix ι ι ℝ)) ≤
      liftReal (∑ s, realSense P (x s)) := by
    rw [he, lift_scalar]
    exact scalar_le_of_lambdaMin _ h
  have hh := real_quad_mono hc v
  simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec,
    dotProduct_sum, sense_quad hv, ← mul_sum] at hh
  simpa only [dotProduct, ← sq] using hh

end RealSpectralBounds

section Duality

open scoped Matrix.Norms.Frobenius

private abbrev pair (A B : Matrix (Fin a) (Fin b) ℝ) := flatten A ⬝ᵥ flatten B

private theorem pair_eq_trace (A B : Matrix (Fin a) (Fin b) ℝ) :
    pair A B = (Aᵀ * B).trace := by
  change Aᵀ.vec ⬝ᵥ Bᵀ.vec = (Aᵀ * B).trace
  rw [dotProduct_comm, Matrix.vec_dotProduct_vec, Matrix.transpose_transpose, Matrix.trace_mul_comm]

private theorem pair_in_basis (A B : Matrix (Fin a) (Fin b) ℝ)
    (e : OrthonormalBasis (Fin b) ℝ (EuclideanSpace ℝ (Fin b))) :
    pair A B = ∑ i, inner ℝ (toEuclideanLin A (e i)) (toEuclideanLin B (e i)) := by
  let T := (toEuclideanLin A).adjoint ∘ₗ toEuclideanLin B
  have hT : T = toEuclideanLin (Aᵀ * B) := by
    dsimp only [T]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.toLpLin_mul_same 2 Aᵀ B).symm
  have htr : LinearMap.trace ℝ _ T = (Aᵀ * B).trace := by
    rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin b) ℝ).toBasis,
      LinearMap.toMatrix_toLin]
  rw [pair_eq_trace, ← htr, LinearMap.trace_eq_sum_inner _ e]
  simp only [T, LinearMap.comp_apply, LinearMap.adjoint_inner_right]

private noncomputable abbrev vb (A : Matrix (Fin a) (Fin b) ℝ) :=
  (toEuclideanLin A).isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin

private noncomputable abbrev sv (A : Matrix (Fin a) (Fin b) ℝ) (i : Fin b) :=
  (toEuclideanLin A).singularValues i

private theorem nuclear_sum (A : Matrix (Fin a) (Fin b) ℝ) : nuclearNorm A = ∑ i, sv A i := by
  rw [nuclearNorm, Finsupp.sum, LinearMap.support_singularValues, Fin.sum_univ_eq_sum_range]
  apply sum_subset (range_mono ?_)
  · intro i _ hi
    exact ((toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range).2
      (not_lt.mp (fun h => hi (mem_range.mpr h)))
  · simpa only [finrank_euclideanSpace_fin] using (toEuclideanLin A).finrank_range_le

private theorem gram_on_vb (A : Matrix (Fin a) (Fin b) ℝ) (i : Fin b) :
    (Aᵀ * A) *ᵥ (vb A i).ofLp = sv A i ^ 2 • (vb A i).ofLp := by
  let T := toEuclideanLin A
  have he := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  rw [← T.sq_singularValues_fin finrank_euclideanSpace_fin i] at he
  have hh : T.adjoint ∘ₗ T = toEuclideanLin (Aᵀ * A) := by
    dsimp only [T]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.toLpLin_mul_same 2 Aᵀ A).symm
  change (T.adjoint ∘ₗ T) (vb A i) = sv A i ^ 2 • vb A i at he
  exact congrArg WithLp.ofLp ((LinearMap.congr_fun hh (vb A i)).symm.trans he)

private theorem norm_on_vb (A : Matrix (Fin a) (Fin b) ℝ) (i : Fin b) :
    ‖toEuclideanLin A (vb A i)‖ = sv A i := by
  let w := (vb A i).ofLp
  have eqn : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = sv A i ^ 2 * (w ⬝ᵥ w) := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, gram_on_vb, dotProduct_smul, smul_eq_mul]
  change (toEuclideanLin A (vb A i)).ofLp ⬝ᵥ (toEuclideanLin A (vb A i)).ofLp =
    sv A i ^ 2 * ((vb A i).ofLp ⬝ᵥ (vb A i).ofLp) at eqn
  rw [normDot (toEuclideanLin A (vb A i)), normDot (vb A i), (vb A).norm_eq_one i,
    one_pow, mul_one] at eqn
  exact (sq_eq_sq₀ (norm_nonneg _) ((toEuclideanLin A).singularValues_nonneg _)).mp eqn

private theorem pair_le_nuclear (A X : Matrix (Fin a) (Fin b) ℝ)
    (hc : ∀ x, ‖toEuclideanLin A x‖ ≤ ‖x‖) : pair A X ≤ nuclearNorm X := by
  rw [pair_in_basis A X (vb X), nuclear_sum]
  refine sum_le_sum fun i _ => (real_inner_le_norm _ _).trans ?_
  rw [norm_on_vb]
  exact mul_le_of_le_one_left ((toEuclideanLin X).singularValues_nonneg _)
    ((hc _).trans_eq ((vb X).norm_eq_one i))

private theorem polar_on_vb (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ j, 0 < s j) :
    let M := U * diagonal s * Vᵀ
    ∀ i : Fin b, M *ᵥ (vb M i).ofLp = sv M i • ((U * Vᵀ) *ᵥ (vb M i).ofLp) := by
  intro M i
  let z := (vb M i).ofLp
  have hg : Vᵀ * (Mᵀ * M) = diagonal s * diagonal s * Vᵀ := by
    simp only [M, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ V, ← Matrix.mul_assoc Uᵀ U, hV, hU, Matrix.one_mul]
  have he := congrArg (fun v => Vᵀ *ᵥ v) (gram_on_vb M i)
  change Vᵀ *ᵥ ((Mᵀ * M) *ᵥ z) = Vᵀ *ᵥ (sv M i ^ 2 • z) at he
  rw [mulVec_mulVec, hg, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul] at he
  have hv : diagonal s *ᵥ (Vᵀ *ᵥ z) = sv M i • (Vᵀ *ᵥ z) := by
    funext j
    have hj := congrFun he j
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hj ⊢
    have hs₀ := (toEuclideanLin M).singularValues_nonneg (i : ℕ)
    by_cases hz : (Vᵀ *ᵥ z) j = 0
    · simp [hz]
    · have he' : s j ^ 2 = sv M i ^ 2 := mul_right_cancel₀ hz (by nlinarith only [hj])
      rw [(sq_eq_sq₀ (hs j).le hs₀).mp he']
  change (U * diagonal s * Vᵀ) *ᵥ z = _
  simp only [← mulVec_mulVec, hv, mulVec_smul]
  rfl

private theorem polar_norms (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (s : Fin r → ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ j, 0 < s j) :
    pair (U * Vᵀ) (U * diagonal s * Vᵀ) = nuclearNorm (U * diagonal s * Vᵀ) := by
  let M := U * diagonal s * Vᵀ
  let F := U * Vᵀ
  change pair F M = nuclearNorm M
  rw [pair_in_basis F M (vb M), nuclear_sum]
  apply sum_congr rfl
  intro i _
  have hv : toEuclideanLin M (vb M i) = sv M i • toEuclideanLin F (vb M i) :=
    congrArg (WithLp.toLp 2) (polar_on_vb U V s hU hV hs i)
  have hp := norm_on_vb M i
  rw [hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg ((toEuclideanLin M).singularValues_nonneg _)]
    at hp
  rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hz : sv M i = 0
  · simp [hz]
  · have hone : ‖toEuclideanLin F (vb M i)‖ = 1 :=
      mul_left_cancel₀ hz (hp.trans (mul_one _).symm)
    simp [hone]

end Duality

section Certificate

open scoped Matrix.Norms.Frobenius

private def perp (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (Z : Matrix (Fin a) (Fin b) ℝ) := (1 - gram U) * Z * (1 - gram V)

private theorem flatten_tan (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (Z : Matrix (Fin a) (Fin b) ℝ) :
    flatten (Z - perp U V Z) = tangent U V *ᵥ flatten Z := by
  rw [tangent, sub_mulVec, one_mulVec, kronecker_flatten, transpose_sub, transpose_one,
    gram_transpose]
  rfl

private theorem perp_fixed (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (Z : Matrix (Fin a) (Fin b) ℝ) :
    perp U V (perp U V Z) = perp U V Z := by
  let A := 1 - gram U
  let B := 1 - gram V
  change A * (A * Z * B) * B = A * Z * B
  have ha : A * A = A := complement_idempotent (gram_mul_self hU)
  have hb : B * B = B := complement_idempotent (gram_mul_self hV)
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc A A, ha, hb]

private theorem pair_perp (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (A B : Matrix (Fin a) (Fin b) ℝ) : pair (perp U V A) B = pair A (perp U V B) := by
  have h (Z : Matrix (Fin a) (Fin b) ℝ) :
      flatten (perp U V Z) = ((1 - gram U) ⊗ₖ (1 - gram V)) *ᵥ flatten Z := by
    rw [kronecker_flatten, transpose_sub, transpose_one, gram_transpose]; rfl
  let K : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ := (1 - gram U) ⊗ₖ (1 - gram V)
  have hs : Kᵀ = K := by
    change (1 - gram U)ᵀ ⊗ₖ (1 - gram V)ᵀ = _
    rw [transpose_sub, transpose_sub, transpose_one, transpose_one, gram_transpose, gram_transpose]
  rw [pair, pair, h, h, dotProduct_mulVec, ← mulVec_transpose, hs]

private theorem frob_sq (Z : Matrix (Fin a) (Fin b) ℝ) : ‖Z‖ ^ 2 = pair Z Z := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [pair, flatten, dotProduct, Fintype.sum_prod_type, sq]

private theorem pair_abs (A B : Matrix (Fin a) (Fin b) ℝ) : |pair A B| ≤ ‖A‖ * ‖B‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [sq_abs, mul_pow, frob_sq, frob_sq]
  simpa only [pair, dotProduct, ← sq] using
    sum_mul_sq_le_sq_mul_sq univ (flatten A) (flatten B)

private theorem op_le_frob (A : Matrix (Fin a) (Fin b) ℝ) (y : EuclideanSpace ℝ (Fin b)) :
    ‖toEuclideanLin A y‖ ≤ ‖A‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, frob_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, pair, dotProduct, flatten, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun i _ => ?_
  simpa only [toLpLin_apply, Matrix.mulVec, dotProduct, ← sq, sum_mul] using
    sum_mul_sq_le_sq_mul_sq univ (A i) y.ofLp

private theorem augmented_contraction (U : Matrix (Fin a) (Fin r) ℝ)
    (V : Matrix (Fin b) (Fin r) ℝ) (K : Matrix (Fin a) (Fin b) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hL : Uᵀ * K = 0) (hR : K * V = 0)
    (hK : ∀ y, ‖toEuclideanLin K y‖ ≤ ‖y‖) (y : EuclideanSpace ℝ (Fin b)) :
    ‖toEuclideanLin (U * Vᵀ + K) y‖ ≤ ‖y‖ := by
  let w := Vᵀ *ᵥ y.ofLp
  let u := V *ᵥ w
  let z := y.ofLp - u
  have iso {d : ℕ} (A : Matrix (Fin d) (Fin r) ℝ) (hA : Aᵀ * A = 1) (q : Fin r → ℝ) :
      (A *ᵥ q) ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ q := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hA, one_mulVec]
  have orth : (U *ᵥ w) ⬝ᵥ (K *ᵥ y.ofLp) = 0 := by
    have hk : Kᵀ * U = 0 := by simpa [transpose_mul] using congrArg transpose hL
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hk, zero_mulVec, dotProduct_zero]
  have hz : Vᵀ *ᵥ z = 0 := by
    change Vᵀ *ᵥ (y.ofLp - V *ᵥ w) = 0
    rw [mulVec_sub, mulVec_mulVec, hV, one_mulVec]; exact sub_self _
  have orth' : u ⬝ᵥ z = 0 := by
    change (V *ᵥ w) ⬝ᵥ z = 0
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hz, dotProduct_zero]
  have addSq {d : ℕ} (v w : Fin d → ℝ) (h : v ⬝ᵥ w = 0) :
      (v + w) ⬝ᵥ (v + w) = v ⬝ᵥ v + w ⬝ᵥ w := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, h, dotProduct_comm w v, h, add_zero,
      zero_add]
  have hsplit : y.ofLp ⬝ᵥ y.ofLp = w ⬝ᵥ w + z ⬝ᵥ z := by
    have ha := addSq u z orth'
    rw [show u + z = y.ofLp by dsimp [z]; abel, iso V hV w] at ha
    exact ha
  have hKz : K *ᵥ z = K *ᵥ y.ofLp := by
    change K *ᵥ (y.ofLp - V *ᵥ w) = _
    rw [mulVec_sub, mulVec_mulVec, hR, zero_mulVec, sub_zero]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hK (WithLp.toLp 2 z)) 2
  rw [← normDot, ← normDot] at hh
  change (K *ᵥ z) ⬝ᵥ (K *ᵥ z) ≤ z ⬝ᵥ z at hh
  rw [hKz] at hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← normDot, ← normDot]
  change ((U * Vᵀ + K) *ᵥ y.ofLp) ⬝ᵥ ((U * Vᵀ + K) *ᵥ y.ofLp) ≤ _
  rw [add_mulVec, ← mulVec_mulVec, addSq _ _ orth, iso U hU, hsplit]
  exact add_le_add le_rfl hh

private theorem perp_kills (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (Z : Matrix (Fin a) (Fin b) ℝ) :
    Uᵀ * perp U V Z = 0 ∧ perp U V Z * V = 0 := by
  have hu : Uᵀ * (1 - gram U) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, gram, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have hv : (1 - gram V) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, gram, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
  constructor
  · rw [perp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.zero_mul, Matrix.zero_mul]
  · rw [perp, Matrix.mul_assoc, hv, Matrix.mul_zero]

private theorem pair_sub_left' (A B Z : Matrix (Fin a) (Fin b) ℝ) :
    pair (A - B) Z = pair A Z - pair B Z := sub_dotProduct ..

private theorem pair_add_left' (A B Z : Matrix (Fin a) (Fin b) ℝ) :
    pair (A + B) Z = pair A Z + pair B Z := add_dotProduct ..

private theorem pair_add_right' (A B Z : Matrix (Fin a) (Fin b) ℝ) :
    pair Z (A + B) = pair Z A + pair Z B := dotProduct_add ..

private theorem pair_smul_left' (t : ℝ) (A B : Matrix (Fin a) (Fin b) ℝ) :
    pair (t • A) B = t * pair A B :=
  smul_dotProduct t (flatten A) (flatten B)

/-- A supported certificate can be perturbed inside the perpendicular block in the direction
of the feasible error. The remaining half of the dual norm pays for this perturbation. -/
private theorem recovers_of_certificate (U : Matrix (Fin a) (Fin r) ℝ)
    (V : Matrix (Fin b) (Fin r) ℝ) (s : Fin r → ℝ) (Ω : Finset (Fin a × Fin b))
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ j, 0 < s j)
    (Y : Matrix (Fin a) (Fin b) ℝ) (hsupp : ∀ q ∉ Ω, flatten Y q = 0)
    {n : ℝ} (hn : 0 < n) (hclose : ‖U * Vᵀ - (Y - perp U V Y)‖ ≤ 1 / (4 * n))
    (hleak : ∀ y, ‖toEuclideanLin (perp U V Y) y‖ ≤ (1 / 2 : ℝ) * ‖y‖)
    (hnull : ∀ H : Matrix (Fin a) (Fin b) ℝ, (∀ q ∈ Ω, flatten H q = 0) →
      ‖H - perp U V H‖ ≤ (3 / 2 : ℝ) * n * ‖perp U V H‖) :
    recovers (U * diagonal s * Vᵀ) Ω := by
  let M := U * diagonal s * Vᵀ
  let F := U * Vᵀ
  intro X hag hne
  let H := X - M
  let N := perp U V H
  let T := H - N
  let D := F - (Y - perp U V Y)
  have hz (q) (hq : q ∈ Ω) : flatten H q = 0 := sub_eq_zero.mpr (hag q hq)
  have hsup : pair Y H = 0 := sum_eq_zero fun q _ => by
    by_cases hq : q ∈ Ω
    · rw [hz q hq, mul_zero]
    · rw [hsupp q hq, zero_mul]
  have hnul : ‖T‖ ≤ (3 / 2 : ℝ) * n * ‖N‖ := hnull H hz
  have hN : 0 < ‖N‖ := by
    apply lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_)
    intro he
    have ht : T = 0 := norm_eq_zero.mp (le_antisymm (by simpa [he] using hnul) (norm_nonneg _))
    have hN0 := norm_eq_zero.mp he
    exact hne (sub_eq_zero.mp ((sub_eq_zero.mp ht).trans hN0))
  let c := (2 * ‖N‖)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hcN : c * ‖N‖ = 1 / 2 := by dsimp [c]; field_simp
  let K := perp U V Y + c • N
  have hkY := perp_kills U V hU hV Y
  have hkH := perp_kills U V hU hV H
  have hK₁ : Uᵀ * K = 0 := by simp [K, N, Matrix.mul_add, Matrix.mul_smul, hkY.1, hkH.1]
  have hK₂ : K * V = 0 := by simp [K, N, Matrix.add_mul, Matrix.smul_mul, hkY.2, hkH.2]
  have hK (y : EuclideanSpace ℝ (Fin b)) : ‖toEuclideanLin K y‖ ≤ ‖y‖ := by
    change ‖toEuclideanLin (perp U V Y + c • N) y‖ ≤ _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have h' := mul_le_mul_of_nonneg_left (op_le_frob N y) hc.le
    rw [← mul_assoc, hcN] at h'
    linarith [hleak y]
  have hDM : pair K M = 0 := by
    have hk : Kᵀ * U = 0 := by simpa [transpose_mul] using congrArg transpose hK₁
    dsimp only [M]
    rw [pair_eq_trace, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hk,
      Matrix.zero_mul, Matrix.zero_mul, trace_zero]
  have hNN : pair N H = ‖N‖ ^ 2 := by
    have h := pair_perp U V (perp U V H) H
    rw [perp_fixed U V hU hV H] at h
    exact h.trans (frob_sq N).symm
  have hPN : perp U V F = 0 := by
    have hu : (1 - gram U) * U = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, gram, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
    dsimp only [F]
    rw [perp, ← Matrix.mul_assoc, hu, Matrix.zero_mul, Matrix.zero_mul]
  have hDN : pair D N = 0 := by
    dsimp only [D, N]
    rw [pair_sub_left', pair_sub_left', ← pair_perp U V F, ← pair_perp U V Y,
      ← pair_perp U V (perp U V Y), perp_fixed U V hU hV, hPN]
    simp [pair, flatten, dotProduct]
  have hErr : |pair D H| ≤ (3 / 8 : ℝ) * ‖N‖ := by
    have hsplit : T + N = H := sub_add_cancel ..
    rw [← hsplit, pair_add_right', hDN, add_zero]
    apply (pair_abs D T).trans
    have hb := mul_le_mul hclose hnul (norm_nonneg _) (by positivity)
    calc ‖D‖ * ‖T‖ ≤ (1 / (4 * n)) * (3 / 2 * n * ‖N‖) := hb
      _ = _ := by field_simp; ring
  have hpair : 0 < pair (F + K) H := by
    have hid : pair (F + K) H = pair D H + c * pair N H := by
      simp only [K, D, pair_add_left', pair_smul_left', pair_sub_left', hsup]; ring
    rw [hid, hNN, sq, ← mul_assoc, hcN]
    linarith [(abs_le.mp hErr).1]
  have hx : M + H = X := by dsimp [H]; abel
  have hl := pair_le_nuclear (F + K) X (augmented_contraction U V K hU hV hK₁ hK₂ hK)
  calc nuclearNorm M = pair (F + K) M := by
         rw [pair_add_left', hDM, add_zero]; exact (polar_norms U V s hU hV hs).symm
       _ < pair (F + K) X := by rw [← hx, pair_add_right']; linarith
       _ ≤ _ := hl

end Certificate

section Golfing

open MathlibExt.LinearAlgebra.Matrix.HermitianDilation
open scoped Matrix.Norms.Frobenius

private noncomputable def sampleSum (W : Matrix (Fin a) (Fin b) ℝ) {k : ℕ}
    (x : Fin k → Fin a × Fin b) := ∑ s, Matrix.single (x s).1 (x s).2 (flatten W (x s))

private noncomputable def empirical (W : Matrix (Fin a) (Fin b) ℝ) {k : ℕ}
    (x : Fin k → Fin a × Fin b) := (Fintype.card (Fin a × Fin b) / (k : ℝ)) • sampleSum W x

private noncomputable def noise (W : Matrix (Fin a) (Fin b) ℝ) {k : ℕ}
    (x : Fin k → Fin a × Fin b) := sampleSum W x -
      ((k : ℝ) / Fintype.card (Fin a × Fin b)) • W

private noncomputable def dilMap : Matrix (Fin a) (Fin b) ℝ →ₗ[ℝ]
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ where
  toFun Z := dilation (liftReal Z)
  map_add' A B := by rw [← dilation_add]; congr 1; ext i j; simp [liftReal]
  map_smul' t A := by rw [← dilation_smul]; congr 1; ext i j; simp [liftReal]

private theorem centered_sum_dil (W : Matrix (Fin a) (Fin b) ℝ) {k : ℕ}
    (x : Fin k → Fin a × Fin b) : ∑ s, centeredD W (x s) = dilMap (noise W x) := by
  have hsing (q : Fin a × Fin b) : rawDilation W q =
      dilMap (Matrix.single q.1 q.2 (flatten W q)) := by
    change dilation _ = dilation _
    congr 1
    ext i j
    by_cases h : q.1 = i ∧ q.2 = j <;> simp [liftReal, flatten, h]
  rw [noise, map_sub, map_smul, sampleSum, map_sum]
  simp only [centeredD, sum_sub_distrib, hsing, sum_const, card_univ, Fintype.card_fin,
    meanD, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]
  rfl

private theorem empirical_center [NeZero a] [NeZero b] {k : ℕ} (hk : 0 < k)
    (W : Matrix (Fin a) (Fin b) ℝ) (x : Fin k → Fin a × Fin b) :
    empirical W x - W = (Fintype.card (Fin a × Fin b) / (k : ℝ)) • noise W x := by
  rw [noise, smul_sub, smul_smul, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]; rfl

private theorem empirical_op [NeZero a] [NeZero b] {k : ℕ} (hk : 0 < k)
    (W : Matrix (Fin a) (Fin b) ℝ) (x : Fin k → Fin a × Fin b) {t : ℝ} (ht : 0 < t)
    (h : (sampled_hermitian (centeredD_herm W) x).lambdaMax ≤ t) (y : EuclideanSpace ℝ (Fin b)) :
    ‖toEuclideanLin (empirical W x - W) y‖ ≤
      (Fintype.card (Fin a × Fin b) / (k : ℝ) * t) * ‖y‖ := by
  have he := (sampled_hermitian (centeredD_herm W) x).lambdaMax_congr
    (isHermitian_dilation (liftReal (noise W x))) (centered_sum_dil W x)
  rw [he] at h
  rw [empirical_center hk, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (op_bound_of_dilation _ ht h y) (by positivity)

private theorem empirical_support (W : Matrix (Fin a) (Fin b) ℝ) {k : ℕ}
    (x : Fin k → Fin a × Fin b) {q : Fin a × Fin b} (h : q ∉ univ.image x) :
    flatten (empirical W x) q = 0 := by
  have hn (s : Fin k) : ¬((x s).1 = q.1 ∧ (x s).2 = q.2) := fun hh =>
    h (mem_image.mpr ⟨s, mem_univ _, Prod.ext hh.1 hh.2⟩)
  simp [flatten, empirical, sampleSum, Matrix.sum_apply, hn]

private theorem projected_sample (P : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ)
    (W : Matrix (Fin a) (Fin b) ℝ) {k : ℕ} (x : Fin k → Fin a × Fin b) (p : Fin a × Fin b) :
    (P *ᵥ flatten (empirical W x)) p = (Fintype.card (Fin a × Fin b) / (k : ℝ)) *
      ∑ s, P p (x s) * flatten W (x s) := by
  have he : flatten (empirical W x) = (Fintype.card (Fin a × Fin b) / (k : ℝ)) •
      ∑ s, Pi.single (x s) (flatten W (x s)) := by
    funext q
    simp only [empirical, flatten, sampleSum, Matrix.smul_apply, Matrix.sum_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hr : x i = q
    · simp [hr]
    · have hh : ¬((x i).1 = q.1 ∧ (x i).2 = q.2) := fun h => hr (Prod.ext h.1 h.2)
      simp [hh, Pi.single_eq_of_ne (Ne.symm hr)]
  rw [he, mulVec_smul, mulVec_sum]
  simp [mulVec_single, Matrix.col, mul_comm]

private theorem golf_halves {k : ℕ} (hk : 0 < k)
    (P : Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ) (W : Matrix (Fin a) (Fin b) ℝ)
    (x : Fin k → Fin a × Fin b) {B : ℝ} (p : Fin a × Fin b)
    (hh : |∑ s, ((Fintype.card (Fin a × Fin b) : ℝ) * P p (x s) * flatten W (x s) -
      flatten W p)| ≤ (k : ℝ) * B / 2) :
    |flatten W p - (P *ᵥ flatten (empirical W x)) p| ≤ B / 2 := by
  simp only [sum_sub_distrib, mul_assoc, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hh
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [projected_sample, abs_sub_comm]
  apply (mul_le_mul_iff_of_pos_left hk').mp
  rw [← abs_of_pos hk', ← abs_mul, abs_of_pos hk', mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hk'.ne']
  linarith only [hh]

private theorem complement_contract {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (hs : Qᵀ = Q) (hi : Q * Q = Q) (y : EuclideanSpace ℝ (Fin d)) :
    ‖toEuclideanLin Q y‖ ≤ ‖y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← normDot, ← normDot]
  let x := Q *ᵥ y.ofLp
  change x ⬝ᵥ x ≤ y.ofLp ⬝ᵥ y.ofLp
  have he : x ⬝ᵥ x = y.ofLp ⬝ᵥ x := by
    change (Q *ᵥ _) ⬝ᵥ (Q *ᵥ _) = _
    rw [← dotProduct_transpose_mulVec, hs, mulVec_mulVec, hi]
  have hn : 0 ≤ (y.ofLp - x) ⬝ᵥ (y.ofLp - x) :=
    sum_nonneg fun i _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x y.ofLp, ← he] at hn
  linarith

private theorem perp_op (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (A : Matrix (Fin a) (Fin b) ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ y, ‖toEuclideanLin A y‖ ≤ t * ‖y‖) (y : EuclideanSpace ℝ (Fin b)) :
    ‖toEuclideanLin (perp U V A) y‖ ≤ t * ‖y‖ := by
  have hc {d : ℕ} (Z : Matrix (Fin d) (Fin r) ℝ) (hz : Zᵀ * Z = 1) (v : EuclideanSpace ℝ (Fin d)) :
      ‖toEuclideanLin (1 - gram Z) v‖ ≤ ‖v‖ := complement_contract _
        (by rw [transpose_sub, transpose_one, gram_transpose])
        (complement_idempotent (gram_mul_self hz)) v
  simp only [perp, Matrix.toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  exact (hc U hU _).trans ((hh _).trans (mul_le_mul_of_nonneg_left (hc V hV _) ht))

end Golfing

section Rounds

open scoped Matrix.Norms.Frobenius

private abbrev residual (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (Y : Matrix (Fin a) (Fin b) ℝ) := U * Vᵀ - (Y - perp U V Y)

private def state (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ)
    (S : Finset (Fin a × Fin b)) (B t : ℝ) : Prop :=
  ∃ Y, (∀ p ∉ S, flatten Y p = 0) ∧ (∀ p, |flatten (residual U V Y) p| ≤ B) ∧
    ∀ y, ‖toEuclideanLin (perp U V Y) y‖ ≤ t * ‖y‖

private theorem residual_perp {U : Matrix (Fin a) (Fin r) ℝ} {V : Matrix (Fin b) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (Y : Matrix (Fin a) (Fin b) ℝ) :
    perp U V (residual U V Y) = 0 := by
  have sub (A B : Matrix (Fin a) (Fin b) ℝ) :
      perp U V (A - B) = perp U V A - perp U V B := by
    simp only [perp, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hz : (1 - gram U) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, gram, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  rw [residual, sub, sub, perp_fixed U V hU hV, sub_self, sub_zero, perp, ← Matrix.mul_assoc,
    hz, Matrix.zero_mul, Matrix.zero_mul]

private theorem grow_state [NeZero a] [NeZero b] {U : Matrix (Fin a) (Fin r) ℝ}
    {V : Matrix (Fin b) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (Y : Matrix (Fin a) (Fin b) ℝ) {S : Finset (Fin a × Fin b)} {B t g : ℝ}
    (hs : ∀ p ∉ S, flatten Y p = 0) (ho : ∀ y, ‖toEuclideanLin (perp U V Y) y‖ ≤ t * ‖y‖)
    {k : ℕ} (hk : 0 < k) (hg : 0 < g) (x : Fin k → Fin a × Fin b)
    (he : ∀ p, |∑ j, ((Fintype.card (Fin a × Fin b) : ℝ) * tangent U V p (x j) *
      flatten (residual U V Y) (x j) - flatten (residual U V Y) p)| ≤ k * B / 2)
    (hmax : (sampled_hermitian (centeredD_herm (residual U V Y)) x).lambdaMax ≤
      (k : ℝ) / Fintype.card (Fin a × Fin b) * g) :
    state U V (S ∪ univ.image x) (B / 2) (t + g) := by
  let W := residual U V Y
  let A := empirical W x
  have hpa : perp U V (Y + A) = perp U V Y + perp U V A := by
    simp only [perp, Matrix.mul_add, Matrix.add_mul]
  refine ⟨Y + A, ?_, ?_, ?_⟩
  · intro p hp
    change flatten Y p + flatten A p = 0
    rw [hs p (fun h => hp (mem_union_left _ h)), empirical_support _ _
      (fun h => hp (mem_union_right _ h)), add_zero]
  · intro p
    have hW : residual U V (Y + A) = W - (A - perp U V A) := by
      dsimp only [W, residual]; rw [hpa]; abel
    rw [hW]
    change |flatten W p - flatten (A - perp U V A) p| ≤ _
    rw [flatten_tan]
    exact golf_halves hk _ W x p (he p)
  · have hsc : Fintype.card (Fin a × Fin b) / (k : ℝ) *
        (k / Fintype.card (Fin a × Fin b) * g) = g := by
      field_simp [Nat.cast_ne_zero.mpr hk.ne', Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
    have hop (y) : ‖toEuclideanLin (A - W) y‖ ≤ g * ‖y‖ := by
      have hh := empirical_op hk W x (t := (k : ℝ) / Fintype.card (Fin a × Fin b) * g)
        (by positivity) hmax y
      rwa [hsc] at hh
    have hp : perp U V (A - W) = perp U V A := by
      have sub : perp U V (A - W) = perp U V A - perp U V W := by
        simp only [perp, Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [sub, residual_perp hU hV, sub_zero]
    intro y
    rw [hpa, map_add, LinearMap.add_apply, add_mul]
    apply (norm_add_le _ _).trans (add_le_add (ho y) ?_)
    rw [← hp]
    exact perp_op _ _ hU hV _ hg.le hop y

private theorem local_null [NeZero a] [NeZero b] {U : Matrix (Fin a) (Fin r) ℝ}
    {V : Matrix (Fin b) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {k : ℕ} (hk : 0 < k) (x : Fin k → Fin a × Fin b)
    (hl : ∀ v, tangent U V *ᵥ v = v → (k : ℝ) / 2 * (∑ i, v i ^ 2) ≤
      (Fintype.card (Fin a × Fin b) : ℝ) * ∑ j, v (x j) ^ 2)
    (H : Matrix (Fin a) (Fin b) ℝ) (hz : ∀ p ∈ univ.image x, flatten H p = 0) :
    ‖H - perp U V H‖ ≤ (3 / 2 : ℝ) * max (a : ℝ) b * ‖perp U V H‖ := by
  let N := perp U V H
  let T := H - N
  have hT : tangent U V *ᵥ flatten T = flatten T := by
    change tangent U V *ᵥ flatten (H - perp U V H) = _
    rw [flatten_tan, mulVec_mulVec, tangent_mul_self hU hV]
  have hsum (Z : Matrix (Fin a) (Fin b) ℝ) : (∑ i, flatten Z i ^ 2) = ‖Z‖ ^ 2 := by
    rw [frob_sq]; simp only [pair, dotProduct, sq]
  have h := tangent_null_bound hk x (flatten T) (flatten N) (fun j => by
    change (flatten H (x j) - flatten N (x j)) + flatten N (x j) = 0
    rw [sub_add_cancel, hz _ (mem_image_of_mem _ (mem_univ j))]) (hl _ hT)
  simp only [hsum, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  have hn : 0 ≤ max (a : ℝ) b := le_trans (Nat.cast_nonneg a) (le_max_left _ _)
  have hab := mul_le_mul (le_max_left (a : ℝ) b) (le_max_right (a : ℝ) b)
    (Nat.cast_nonneg _) hn
  apply le_of_sq_le_sq _ (by positivity)
  change ‖T‖ ^ 2 ≤ ((3 / 2 : ℝ) * max (a : ℝ) b * ‖N‖) ^ 2
  nlinarith only [h, mul_le_mul_of_nonneg_right hab (sq_nonneg ‖N‖),
    sq_nonneg (max (a : ℝ) b * ‖N‖)]

end Rounds

section AdaptiveRounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

private noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) :=
  (∑ x, f x) / Fintype.card α

open Classical in
private noncomputable def eventBit (p : Prop) : ℝ := if p then 1 else 0

omit [DecidableEq ι] in
open Classical in
private theorem draws_average (k : ℕ) (E : (Fin k → ι) → Prop) :
    (draws k).real {x | E x} = average (fun x => eventBit (E x)) := by
  rw [draws_eq_uniform, measureReal_def,
    PMF.toMeasure_uniformFintype_apply _ (Set.toFinite _).measurableSet,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  change (Fintype.card {x // E x} : ℝ) / _ = _
  simp [eventBit, average, Fintype.card_subtype]

private def join {ι : Type*} {k l : ℕ} : ((Fin k → ι) × (Fin l → ι)) ≃ (Fin (k + l) → ι) :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin l) ι).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl ι))

omit [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] in
private theorem join_image {k l : ℕ} (x : Fin k → ι) (y : Fin l → ι) :
    univ.image (join (x,y)) = univ.image x ∪ univ.image y := by
  ext q
  simp only [mem_image, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl i => exact Or.inl ⟨i, by simp [join]⟩
    | inr i => exact Or.inr ⟨i, by simp [join]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨finSumFinEquiv (Sum.inl i), by simp [join]⟩
    · exact ⟨finSumFinEquiv (Sum.inr i), by simp [join]⟩

private theorem average_equiv {α γ : Type*} [Fintype α] [Fintype γ] (e : α ≃ γ) (f : γ → ℝ) :
    average (fun x => f (e x)) = average f := by
  rw [average, average, e.sum_comp, Fintype.card_congr e]

private theorem average_prod {α γ : Type*} [Fintype α] [Fintype γ] (f : α × γ → ℝ) :
    average f = average fun x => average fun y => f (x,y) := by
  simp only [average, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  ring

omit [DecidableEq ι] in
private theorem failure_append {k l : ℕ} (G : (Fin k → ι) → Prop) (H : (Fin (k + l) → ι) → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, G x → (draws l).real {y | ¬H (join (x,y))} ≤ ε) :
    (draws (k + l)).real {z | ¬H z} ≤ (draws k).real {x | ¬G x} + ε := by
  classical
  rw [draws_average, ← average_equiv join, average_prod, draws_average]
  have hpoint (x : Fin k → ι) : average (fun y : Fin l → ι => eventBit (¬H (join (x,y)))) ≤
      eventBit (¬G x) + ε := by
    rw [← draws_average l (fun y => ¬H (join (x,y)))]
    by_cases hx : G x
    · simpa [eventBit, hx] using h x hx
    · have hh : (draws l).real {y | ¬H (join (x,y))} ≤ 1 := by
        rw [← probReal_univ (μ := draws (ι := ι) l)]
        exact measureReal_mono (Set.subset_univ _)
      simpa [eventBit, hx] using hh.trans (le_add_of_nonneg_right hε)
  simp only [average] at hpoint ⊢
  have hcard : (Fintype.card (Fin k → ι) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun x _ => hpoint x)
    (Nat.cast_nonneg (Fintype.card (Fin k → ι)))).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hcard]

private noncomputable def entryRisk (N d : ℝ) (k : ℕ) :=
  N * (2 * Real.exp (-(3 * k / (28 * (N * d + 1)))))

private noncomputable def specRisk (a b : ℕ) (N B g : ℝ) (k : ℕ) :=
  let t := k / N * g
  (a+b : ℕ) * Real.exp (-(t ^ 2 / 2) / (k / N * (max (a : ℝ) b * B ^ 2) + 4 * B * t / 3))

private theorem conditional_failure [NeZero a] [NeZero b] {U : Matrix (Fin a) (Fin r) ℝ}
    {V : Matrix (Fin b) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {d : ℝ} (hd : ∀ p, tangent U V p p ≤ d) {k : ℕ} (hk : 0 < k) (S : Finset (Fin a × Fin b))
    {B t g : ℝ} (hb : 0 < B) (hg : 0 < g) (h : state U V S B t) :
    (draws k).real {x | ¬state U V (S ∪ univ.image x) (B / 2) (t + g)} ≤
      entryRisk (Fintype.card (Fin a × Fin b)) d k +
        specRisk a b (Fintype.card (Fin a × Fin b)) B g k := by
  obtain ⟨Y, hs, he, ho⟩ := h
  let W := residual U V Y
  let P := tangent U V
  let N : ℝ := Fintype.card (Fin a × Fin b)
  have hW : P *ᵥ flatten W = flatten W := by
    rw [← flatten_tan, residual_perp hU hV, sub_zero]
  let bad₁ : Set (Fin k → Fin a × Fin b) := {x | ∃ p, (k : ℝ) * B / 2 ≤
    |∑ j, (N * P p (x j) * flatten W (x j) - flatten W p)|}
  let bad₂ : Set (Fin k → Fin a × Fin b) := {x | (k : ℝ) / N * g ≤
    (sampled_hermitian (centeredD_herm W) x).lambdaMax}
  have hh := batch_tail (tangent_transpose U V) (tangent_mul_self hU hV) hd hW he hb hk
  have h₁ : (draws k).real bad₁ ≤ entryRisk N d k := by
    simpa only [entryRisk, measureReal_def, N, bad₁, P, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.exp _)] using
        ENNReal.toReal_mono (by finiteness) hh
  have h₂ : (draws k).real bad₂ ≤ specRisk a b N B g k := rectangular_tail
    (W := W) (fun i j => he (i,j)) hb (by dsimp [N]; positivity) k
  apply (measureReal_mono (μ := draws k) (s₂ := bad₁ ∪ bad₂) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro x hbad
  by_contra hn
  have hno := not_or.mp hn
  apply hbad (grow_state hU hV Y hs ho hk hg x ?_ (le_of_not_ge hno.2))
  intro p
  exact le_of_not_ge fun hh => hno.1 ⟨p, hh⟩

private def totalSize (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | L+1 => totalSize k L + k L

private theorem sum_eq_totalSize (k : ℕ → ℕ) (L : ℕ) : ∑ j ∈ range L, k j = totalSize k L := by
  induction L with
  | zero => simp [totalSize]
  | succ L ih => rw [sum_range_succ, totalSize, ih]

private theorem rounds_failure [NeZero a] [NeZero b] {U : Matrix (Fin a) (Fin r) ℝ}
    {V : Matrix (Fin b) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {d B : ℝ}
    (hd : ∀ p, tangent U V p p ≤ d) (hb : 0 < B) (he : ∀ p, |flatten (U * Vᵀ) p| ≤ B)
    (k : ℕ → ℕ) (hk : ∀ j, 0 < k j) (g : ℕ → ℝ) (hg : ∀ j, 0 < g j)
    {ε : ℝ} (hε : 0 ≤ ε) (bound : ∀ j, let N : ℝ := Fintype.card (Fin a × Fin b)
      let Bj := B * (1 / 2 : ℝ) ^ j
      entryRisk N d (k j) + specRisk a b N Bj (g j) (k j) ≤ ε) (L : ℕ) :
    (draws (∑ j ∈ range L, k j)).real {x | ¬state U V (univ.image x)
      (B * (1 / 2 : ℝ) ^ L) (∑ j ∈ range L, g j)} ≤ L * ε := by
  rw [sum_eq_totalSize k L]
  induction L with
  | zero =>
    have base (m : ℕ) : (draws m).real
        {x | ¬state U V (univ.image x) B 0} = 0 := by
      have hst (x : Fin m → Fin a × Fin b) : state U V (univ.image x) B 0 := by
        refine ⟨0, fun _ _ => rfl, ?_, ?_⟩
        · simpa only [residual, perp, Matrix.mul_zero, Matrix.zero_mul, sub_zero] using he
        · simp [perp]
      rw [show {x | ¬state U V (univ.image x) B 0} = (∅ : Set (Fin m → Fin a × Fin b)) by
        ext x; exact iff_false_intro (not_not_intro (hst x)), measureReal_empty]
    simp only [range_zero, sum_empty, pow_zero, mul_one, Nat.cast_zero, zero_mul]
    exact (base (totalSize k 0)).le
  | succ L ih =>
    rw [sum_range_succ]
    let j := totalSize k L
    let BL := B * (1 / 2 : ℝ) ^ L
    let G (x : Fin j → Fin a × Fin b) := state U V (univ.image x) BL (∑ i ∈ range L, g i)
    have hh := failure_append G (fun z => state U V (univ.image z) (BL / 2)
      ((∑ i ∈ range L, g i) + g L)) (k := j) (l := k L) hε (by
        intro x hx
        simp_rw [join_image]
        exact (conditional_failure hU hV hd (hk L) _ (by dsimp [BL]; positivity) (hg L) hx).trans
          (bound L))
    have hB : B * (1 / 2 : ℝ) ^ (L+1) = BL / 2 := by dsimp [BL]; rw [pow_succ]; ring
    rw [hB, Nat.cast_succ, add_mul, one_mul]
    exact hh.trans (add_le_add ih le_rfl)

end AdaptiveRounds

section RateBounds

private noncomputable def batchSize (u D Z : ℝ) (j : ℕ) :=
  ⌈64 * u * D + 1024 * u * Z * (3 / 4 : ℝ) ^ j⌉₊

private noncomputable def leakBudget (j : ℕ) : ℝ := (1 / 8 : ℝ) * (2 / 3 : ℝ) ^ j

private theorem geometric_cap {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (L : ℕ) :
    (∑ j ∈ range L, q ^ j) ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (sub_pos.mpr hq')]
  have h := geom_sum_mul q L
  nlinarith only [h, pow_nonneg hq L]

private theorem round_risks {N d n B u Z : ℝ} {a b : ℕ} (hN : 0 < N)
    (hn : n = max (a : ℝ) b) (hb : 0 < B) (hu : 0 < u) (hd : 0 ≤ d)
    (hV : N * n * B ^ 2 ≤ Z) (hR : N * B ≤ Z) (j : ℕ) :
    let k := batchSize u (N*d+1) Z j
    entryRisk N d k + specRisk a b N (B * (1 / 2 : ℝ)^j) (leakBudget j) k ≤
      (2*N + (a+b : ℕ)) * Real.exp (-u) := by
  intro k
  let D := N*d+1
  let q := (3 / 4 : ℝ)^j
  let B' := B * (1 / 2 : ℝ)^j
  let g := leakBudget j
  have hD : 0 < D := by dsimp [D]; positivity
  have hZ : 0 < Z := (mul_pos hN hb).trans_le hR
  have hq : 0 < q := by dsimp [q]; positivity
  have hg : 0 < g := by dsimp [g, leakBudget]; positivity
  have hk : 64*u*D + 1024*u*Z*q ≤ (k : ℝ) := Nat.le_ceil _
  have hkr : 1024*u*Z*q ≤ (k : ℝ) := (le_add_of_nonneg_left (by positivity)).trans hk
  have hkD : 64*u*D ≤ (k : ℝ) := (le_add_of_nonneg_right (by positivity)).trans hk
  have hk₀ : 0 < (k : ℝ) := (by positivity : 0 < 64*u*D).trans_le hkD
  have hEntry : entryRisk N d k ≤ N * (2 * Real.exp (-u)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (by norm_num)) hN.le
    apply neg_le_neg
    apply (le_div_iff₀ (show 0 < 28 * D by positivity)).mpr
    nlinarith only [hkD, mul_pos hu hD]
  have budgets := geometric_batch_budget (b := 1024*u*Z) (t := 1/8) (by positivity) j
  have h₁ : 4*u*N*n*B'^2 ≤ k*g^2 := by
    have h := mul_le_mul_of_nonneg_right hkr (sq_nonneg g)
    have ev := budgets.2.trans h
    have hV' := mul_le_mul_of_nonneg_right hV (show 0 ≤ 4*u*(1/4 : ℝ)^j by positivity)
    have he : ((1 / 2 : ℝ)^j)^2 = (1/4 : ℝ)^j := by rw [pow_right_comm]; norm_num
    dsimp only [B']; rw [mul_pow, he]
    nlinarith only [ev, hV', mul_nonneg (mul_pos hu hZ).le (pow_nonneg (by norm_num : (0:ℝ)≤1/4) j)]
  have h₂ : 8*u*N*B' ≤ k*g := by
    have h := mul_le_mul_of_nonneg_right hkr hg.le
    change 1024*u*Z*(3/4 : ℝ)^j*((1/8)*(2/3 : ℝ)^j) ≤ _ at h
    rw [budgets.1] at h
    have hR' := mul_le_mul_of_nonneg_right hR (show 0 ≤ 8*u*(1/2 : ℝ)^j by positivity)
    dsimp only [B']; nlinarith only [h, hR', mul_nonneg (mul_pos hu hZ).le
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)]
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hn₀ : 0 ≤ n := hn ▸ (Nat.cast_nonneg a).trans (le_max_left _ _)
  have hden : 0 < (k : ℝ)/N*(n*B'^2) + 4*B'*((k:ℝ)/N*g)/3 := by positivity
  have hSpec : specRisk a b N B' g k ≤ (a+b : ℕ) * Real.exp (-u) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    rw [neg_div, neg_le_neg_iff, ← hn, le_div_iff₀ hden]
    field_simp [hN.ne']
    have h₂' := mul_le_mul_of_nonneg_right h₂ hg.le
    nlinarith only [h₁, h₂', mul_nonneg (mul_nonneg (mul_nonneg hu.le hN.le) hB'.le) hg.le]
  linarith only [hEntry, hSpec]

private theorem chernoff_rate {D u k : ℝ} (hD : 0 < D) (hu : 0 < u) (hk : 64 * u * D ≤ k) :
    (Real.exp (-(1 / 2)) / (1 - 1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ)) ^ (k / D) ≤ Real.exp (-u) := by
  have hhalf : (1-1/2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hbase : Real.exp (-(1/2)) / (1 - 1/2 : ℝ) ^ (1 - 1/2 : ℝ) =
      Real.exp (-1/2 + Real.log 2 / 2) := by
    rw [hhalf, Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ)⁻¹), Real.log_inv, ← Real.exp_sub]
    congr 1; ring
  rw [hbase, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.exp_le_exp]
  have hl := Real.log_two_lt_d9
  have hk' : 0 < k := (by positivity : 0 < 64*u*D).trans_le hk
  rw [← mul_div_assoc, div_le_iff₀ hD]
  nlinarith only [hk, mul_nonneg (sub_nonneg.mpr hl.le) hk'.le, mul_pos hu hD]

private theorem size_sum {u D Z : ℝ} (hu : 0 ≤ u) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (L : ℕ) :
    ((∑ j ∈ range L, batchSize u D Z j : ℕ) : ℝ) ≤ L*(64*u*D+1)+4096*u*Z := by
  push_cast
  have h (j : ℕ) : (batchSize u D Z j : ℝ) ≤ (64*u*D+1) + 1024*u*Z*(3/4 : ℝ)^j := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 64*u*D+1024*u*Z*(3/4 : ℝ)^j by positivity)
    dsimp only [batchSize]; linarith
  have hh := sum_le_sum (s := range L) fun j _ => h j
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hh
  have hg := geometric_cap (q := 3/4) (by norm_num) (by norm_num) L
  norm_num at hg
  linarith only [hh, mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1024*u*Z)]

private theorem rounds_length {n : ℝ} (hn : 2 ≤ n) :
    let L := ⌈2 * Real.log n / Real.log 2⌉₊
    n^2 ≤ (2 : ℝ)^L ∧ (L : ℝ) ≤ 17 * n ^ ((1 : ℝ)/4) := by
  intro L
  have hn' : 0 < n := by linarith
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h₂ : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : 0 < Real.log 2 := by linarith
  have h₁ : 2 * Real.log n / Real.log 2 ≤ L := Nat.le_ceil _
  have h₃ : (L : ℝ) < 2 * Real.log n / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h₄ : Real.log n / 4 ≤ n ^ ((1 : ℝ)/4) - 1 := by
    have he := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn' ((1:ℝ)/4))
    rw [Real.log_rpow hn'] at he; linarith
  have h₅ : 2*Real.log n / Real.log 2 ≤ 4*Real.log n := by
    rw [div_le_iff₀ hlog]; nlinarith [mul_nonneg hl (sub_nonneg.mpr h₂.le)]
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]; push_cast
    exact (div_le_iff₀ hlog).mp h₁
  · linarith [Real.rpow_pos_of_pos hn' ((1:ℝ)/4)]

end RateBounds

section Counting

open scoped Matrix.Norms.Frobenius

open Classical in
private theorem count_from_rounds [NeZero a] [NeZero b]
    (U : Matrix (Fin a) (Fin r) ℝ) (V : Matrix (Fin b) (Fin r) ℝ) (s : Fin r → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ i, 0 < s i) {d B u Z : ℝ}
    (hd : ∀ p, tangent U V p p ≤ d) (hd₀ : 0 ≤ d) (hb : 0 < B) (hB : B ≤ 1 / 4)
    (hcap : ∀ p, |flatten (U * Vᵀ) p| ≤ B) (hu : 0 < u)
    (hVZ : Fintype.card (Fin a × Fin b) * max (a : ℝ) b * B ^ 2 ≤ Z)
    (hRZ : Fintype.card (Fin a × Fin b) * B ≤ Z) (m L : ℕ)
    (hpow : (max (a : ℝ) b) ^ 2 ≤ (2 : ℝ) ^ L) (hm : m ≤ a * b)
    (hcount : ∑ j ∈ range L, batchSize u (Fintype.card (Fin a × Fin b) * d + 1) Z j ≤ m)
    (hsize : 64 * u * (Fintype.card (Fin a × Fin b) * d + 1) ≤ m) :
    let N : ℝ := Fintype.card (Fin a × Fin b)
    let M := U * diagonal s * Vᵀ
    (1 - (N + L * (2 * N + (a + b : ℕ))) * Real.exp (-u)) * ((a * b).choose m : ℝ) ≤
      ((univ.filter fun S : Finset (Fin a × Fin b) => S.card = m ∧ recovers M S).card : ℝ) := by
  classical
  intro N M
  let n := max (a : ℝ) b
  let D := N*d+1
  let k := batchSize u D Z
  let tot := ∑ j ∈ range L, k j
  let e := (2*N + (a+b : ℕ)) * Real.exp (-u)
  let B' := B*(1/2 : ℝ)^L
  let G := ∑ j ∈ range L, leakBudget j
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hn : 0 < n := (Nat.cast_pos.mpr (NeZero.pos a)).trans_le (le_max_left _ _)
  have hD : 0 < D := by dsimp [D]; positivity
  have hZ : 0 < Z := (mul_pos hN hb).trans_le hRZ
  have hk (j : ℕ) : 0 < k j := Nat.ceil_pos.mpr (by dsimp [D]; positivity)
  have hG : G ≤ 1/2 := by
    have hh := geometric_cap (q := 2/3) (by norm_num) (by norm_num) L
    dsimp [G, leakBudget]; rw [← mul_sum]; norm_num at hh; linarith
  have hround : (draws tot).real {x | ¬state U V (univ.image x) B' G} ≤ L*e :=
    rounds_failure (ε := e) hU hV hd hb hcap k hk leakBudget
      (fun _ => by dsimp [leakBudget]; positivity) (by dsimp only [e]; positivity)
      (fun j => round_risks hN rfl hb hu hd₀ hVZ hRZ j) L
  have hpad : (draws m).real {x | ¬state U V (univ.image x) B' G} ≤ L*e := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hcount
    change m = tot + l at hl
    subst m
    have hh := failure_append (k := tot) (l := l) (fun x => state U V (univ.image x) B' G)
      (fun z => state U V (univ.image z) B' G) (ε := 0) le_rfl (by
        rintro x ⟨Y, hY, hB', hG'⟩
        have hall (y : Fin l → Fin a × Fin b) : state U V (univ.image (join (x,y))) B' G := by
          rw [join_image]
          exact ⟨Y, fun p hp => hY p (fun h => hp (mem_union_left _ h)), hB', hG'⟩
        rw [show {y | ¬state U V (univ.image (join (x,y))) B' G} = ∅ by
          ext y; exact iff_false_intro (not_not_intro (hall y)), measureReal_empty])
    exact (hh.trans_eq (add_zero _)).trans hround
  have hP := lift_projection (tangent_transpose U V) (tangent_mul_self hU hV)
  let ev (x : Fin m → Fin a × Fin b) := (sensing_sum_hermitian hP.1 hP.2 x).lambdaMin
  have hloc : (draws m).real {x | ev x ≤ (m : ℝ)/2} ≤ N * Real.exp (-u) :=
    (lower_isometry_tail hP.1 hP.2 (d := d) (fun p => hd p) hd₀ m).trans
      (mul_le_mul_of_nonneg_left (chernoff_rate hD hu hsize) hN.le)
  have hmpos : 0 < m := Nat.cast_pos.mp ((by positivity : 0 < 64*u*D).trans_le hsize)
  have hnN : N ≤ n^2 := by
    simpa only [N, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq] using
      mul_le_mul (le_max_left (a : ℝ) b) (le_max_right (a : ℝ) b) (Nat.cast_nonneg _) hn.le
  have hres {Y : Matrix (Fin a) (Fin b) ℝ} (hc : ∀ p, |flatten Y p| ≤ B') : ‖Y‖ ≤ 1/(4*n) := by
    have hh : ‖Y‖ ^ 2 ≤ N * B'^2 := by
      rw [frob_sq]; change ∑ p, flatten Y p * flatten Y p ≤ _
      calc _ ≤ ∑ _p : Fin a × Fin b, B'^2 := sum_le_sum fun p _ => by
             simpa only [sq_abs, ← sq] using pow_le_pow_left₀ (abs_nonneg _) (hc p) 2
           _ = _ := by simp [N]
    have he : B' = B / (2 : ℝ) ^ L := by
      dsimp only [B']
      rw [one_div, inv_pow, div_eq_mul_inv]
    have hnB : n * B' ≤ 1 / (4*n) := by
      rw [he, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hpow, mul_nonneg (sub_nonneg.mpr hB) (sq_nonneg n)]
    apply le_trans ?_ hnB
    apply le_of_sq_le_sq _ (by dsimp [B']; positivity)
    rw [mul_pow]; exact hh.trans (mul_le_mul_of_nonneg_right hnN (sq_nonneg _))
  have hcover : {x | ¬recovers M (univ.image x)} ⊆
      {x | ¬state U V (univ.image x) B' G} ∪ {x | ev x ≤ (m:ℝ)/2} := by
    intro x hbad
    by_contra hn'
    obtain ⟨hgood, hmin⟩ := not_or.mp hn'
    obtain ⟨Y,hY,hB',hG'⟩ := not_not.mp hgood
    apply hbad (recovers_of_certificate U V s _ hU hV hs Y hY hn (hres hB')
      (fun y => (hG' y).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))) ?_)
    exact local_null hU hV hmpos x
      (local_of_lambdaMin (tangent_transpose U V) (tangent_mul_self hU hV) x (le_of_not_ge hmin))
  have hf := (measureReal_mono (μ := draws m) hcover).trans
    ((measureReal_union_le _ _).trans (add_le_add hpad hloc))
  have htot := measureReal_add_measureReal_compl (μ := draws m)
    ((Set.toFinite {x | recovers M (univ.image x)}).measurableSet)
  rw [probReal_univ] at htot
  have hprob : 1 - (N+L*(2*N+(a+b:ℕ)))*Real.exp (-u) ≤
      (draws m).real {x | recovers M (univ.image x)} := by
    change (draws m).real {x | recovers M (univ.image x)} +
      (draws m).real {x | ¬recovers M (univ.image x)} = 1 at htot
    dsimp only [e] at hf; linarith only [htot, hf]
  refine (mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)).trans ?_
  simpa only [Fintype.card_prod, Fintype.card_fin] using probability_domination (recovers M)
    (fun h => recovers_mono h) (by simpa using hm)

end Counting

set_option maxHeartbeats 1600000 in
-- The arithmetic assembling the rectangular batch budgets involves several products of bounds.
open Classical in
/-- **Exact matrix completion (Candès–Recht).** There are numerical constants `C, c > 0` such that
the following holds. Let `M = U diag(σ) Vᵀ` be an `n₁ × n₂` matrix of rank `r ≥ 1`, with `U`, `V`
having orthonormal columns and `σ > 0`, and put `n = max n₁ n₂`. Assume

* **A0**: the coherences of the column and row spaces obey `max (μ(U), μ(V)) ≤ μ₀`, where
  `μ(U) = (n₁ / r) maxᵢ ‖P_U eᵢ‖²` (Definition 1.2);
* **A1**: every entry of `U Vᵀ = ∑ₖ uₖ vₖ*` is at most `μ₁ √(r / (n₁ n₂))` in absolute value,
  with `μ₁ ≥ 1`.

If `m ≥ C max(μ₁², μ₀^{1/2} μ₁, μ₀ n^{1/4}) n r (β log n)` for some `β > 2` and `m ≤ n₁ n₂`,
draw `Ω` uniformly from the sets of `m` locations. With probability at least `1 - c n^{-β}`,
`M` is the unique minimizer of the nuclear norm over `{X : X_{ij} = M_{ij} for (i, j) ∈ Ω}`.
For `m > n₁ n₂` only the count inequality applies: both sides are zero, and there is no
uniform sample of that size.

Source: E. J. Candès and B. Recht, *Exact matrix completion via convex optimization*,
Found. Comput. Math. 9 (2009) 717-772, arXiv:0805.4471, Theorem 1.3 (first part), with
Definition 1.2 and assumptions A0, A1 of Section 1.2; the standing assumption `μ₁ ≥ 1` is stated
there just before the theorem. The improvement `m ≥ C μ₀ n^{6/5} r (β log n)` for
`r ≤ μ₀⁻¹ n^{1/5}` (second part) is not recorded. -/
theorem exists_card_filter_unique_nuclearNorm_min :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n₁ n₂ r : ℕ) (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ)
        (σ : Fin r → ℝ) (μ₀ μ₁ β : ℝ) (m : ℕ),
        1 ≤ r → Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ k, 0 < σ k) →
        (∀ i, (n₁ : ℝ) / r * ∑ k, U i k ^ 2 ≤ μ₀) →
        (∀ j, (n₂ : ℝ) / r * ∑ k, V j k ^ 2 ≤ μ₀) →
        1 ≤ μ₁ → (∀ i j, |(U * Vᵀ) i j| ≤ μ₁ * √((r : ℝ) / (n₁ * n₂))) →
        2 < β →
        C * max (max (μ₁ ^ 2) (√μ₀ * μ₁)) (μ₀ * ((max n₁ n₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
            ((max n₁ n₂ : ℕ) : ℝ) * r * (β * Real.log (max n₁ n₂ : ℕ)) ≤ m →
        (1 - c * ((max n₁ n₂ : ℕ) : ℝ) ^ (-β)) * ((n₁ * n₂).choose m : ℝ) ≤
          ((univ.filter fun Ω : Finset (Fin n₁ × Fin n₂) => Ω.card = m ∧
            ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
              (∀ p ∈ Ω, X p.1 p.2 = (U * diagonal σ * Vᵀ) p.1 p.2) →
              X ≠ U * diagonal σ * Vᵀ → nuclearNorm (U * diagonal σ * Vᵀ) < nuclearNorm X).card :
            ℝ) := by
  classical
  refine ⟨1000000, 100, by norm_num, by norm_num, ?_⟩
  intro a b r U V s μ₀ μ₁ β m hr hU hV hs hcu hcv hμ₁ he hβ hm
  rw [Nat.cast_max] at hm ⊢
  let n := max (a : ℝ) b
  let M := U * diagonal s * Vᵀ
  let f := n ^ ((1 : ℝ)/4)
  let A := max (max (μ₁ ^ 2) (√μ₀ * μ₁)) (μ₀ * f)
  let S := A * n * r
  change 1000000 * A * n * r * (β * Real.log n) ≤ m at hm
  change (1 - 100 * n ^ (-β)) * ((a*b).choose m : ℝ) ≤
    ((univ.filter fun Ω : Finset (Fin a × Fin b) => Ω.card = m ∧ recovers M Ω).card : ℝ)
  have hn₀ : 0 ≤ n := (Nat.cast_nonneg a).trans (le_max_left _ _)
  by_cases hfull : a*b ≤ m
  · exact census_or_overdraw M m hfull (by linarith [Real.rpow_nonneg hn₀ (-β)])
  have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hfull
  have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hfull
  let : NeZero a := ⟨ha.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  have hn : 0 < n := (Nat.cast_pos.mpr ha).trans_le (le_max_left _ _)
  by_cases hsmall : max a b ≤ 1
  · have h1 : max a b = 1 := le_antisymm hsmall (ha.trans_le (le_max_left _ _))
    have hn1 : n = 1 := by dsimp only [n]; exact_mod_cast h1
    rw [hn1, Real.one_rpow]
    exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)
  have hn2 : 2 ≤ n := by dsimp only [n]; exact_mod_cast (show 2 ≤ max a b by omega)
  let N : ℝ := Fintype.card (Fin a × Fin b)
  let B := μ₁ * √((r:ℝ)/N)
  let Z := μ₁^2 * n * r
  let d := μ₀*r/a + μ₀*r/b
  let D := N*d+1
  let u := (β+3)*Real.log n
  let L := ⌈2*Real.log n / Real.log 2⌉₊
  have hNab : N = (a : ℝ)*b := by simp [N]
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hB : 0 < B := by dsimp [B]; positivity
  have hco : 0 ≤ μ₀ := (show 0 ≤ (a:ℝ)/r * ∑ k, U 0 k ^ 2 by positivity).trans (hcu 0)
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hln2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hn2
  have hln : 1/2 < Real.log n := by linarith [Real.log_two_gt_d9]
  have ht : 1 ≤ β*Real.log n := by
    nlinarith [mul_pos (sub_pos.mpr hβ) (by linarith : 0 < Real.log n)]
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hu' : 0 < u := by linarith
  have hu4 : u ≤ 4*(β*Real.log n) := by
    dsimp only [u]
    nlinarith only [mul_nonneg (show 0 ≤ β-1 by linarith) (show 0 ≤ Real.log n by linarith)]
  have hf1 : 1 ≤ f := Real.one_le_rpow (by linarith only [hn2] : 1 ≤ n) (by norm_num)
  have hfn : f ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ n)
      (by norm_num : (1 : ℝ)/4 ≤ 1)
  have hμsq : 1 ≤ μ₁^2 := by nlinarith [sq_nonneg (μ₁-1)]
  have hA1 : μ₁^2 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA2 : μ₀*f ≤ A := le_max_right _ _
  have hμpos : 0 < μ₁ := zero_lt_one.trans_le hμ₁
  have hrpos : 0 < (r:ℝ) := zero_lt_one.trans_le hr'
  have hZ : 0 < Z := mul_pos (mul_pos (pow_pos hμpos 2) hn) hrpos
  have hZS : Z ≤ S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA1 hn.le)
    (Nat.cast_nonneg _)
  have hnZ : n ≤ Z := by
    dsimp only [Z]; nlinarith only [mul_le_mul_of_nonneg_right hμsq hn.le,
      mul_le_mul_of_nonneg_left hr' (mul_nonneg (sq_nonneg μ₁) hn.le)]
  have hS := hZ.trans_le hZS
  have hNS : n ≤ S := hnZ.trans hZS
  have hmn : (m:ℝ) < N := by rw [hNab]; exact_mod_cast (lt_of_not_ge hfull)
  have hms : 1000000*S*(β*Real.log n) ≤ m := by dsimp [S]; linarith only [hm]
  have hbsq : N*B^2 = μ₁^2*r := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc N * (μ₁^2 * ((r:ℝ)/N)) = μ₁^2 * (N*((r:ℝ)/N)) := by ring
         _ = _ := by rw [mul_div_cancel₀ _ hN.ne']
  have hNr : N*n*B^2 ≤ Z := le_of_eq (by
    calc N*n*B^2 = n*(N*B^2) := by ring
         _ = Z := by rw [hbsq]; dsimp only [Z]; ring)
  have hNn : N ≤ n*n := by
    rw [hNab]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (Nat.cast_nonneg _) hn.le
  have hRZ : N*B ≤ Z := by
    have hq : 1 ≤ μ₁^2*r := by
      nlinarith only [hμsq, mul_le_mul_of_nonneg_left hr' (sq_nonneg μ₁)]
    apply le_of_sq_le_sq _ hZ.le
    calc (N*B)^2 = N*(μ₁^2*r) := by rw [← hbsq]; ring
         _ ≤ (n*n)*(μ₁^2*r) := mul_le_mul_of_nonneg_right hNn (by positivity)
         _ ≤ Z^2 := by
           dsimp only [Z]
           have hnn : 0 ≤ (n*n)*(μ₁^2*r) := by positivity
           nlinarith only [mul_nonneg hnn (sub_nonneg.mpr hq)]
  have hBsmall : B ≤ 1/4 := by
    have hz : μ₁^2*r ≤ Z := by
      dsimp only [Z]
      have hn' : 0 ≤ n-1 := by linarith only [hn2]
      nlinarith only [mul_nonneg (sq_nonneg μ₁) (mul_nonneg hn' (Nat.cast_nonneg r))]
    have hst := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1000000*S by positivity)
    have hB2 : B^2 ≤ (1/4:ℝ)^2 := (mul_le_mul_iff_of_pos_left hN).mp (by
      rw [hbsq]; linarith only [hz,hZS,hms,hst,hmn,hS])
    exact le_of_sq_le_sq hB2 (by norm_num)
  have hDval : D = ((a:ℝ)+b)*(μ₀*r)+1 := by
    dsimp only [D, d]; rw [hNab]
    calc (a:ℝ)*b*(μ₀*r/a+μ₀*r/b)+1 = b*(a*(μ₀*r/a)) + a*(b*(μ₀*r/b)) + 1 := by ring
         _ = _ := by
           rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ha.ne'),
             mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')]
           ring
  have hab : (a : ℝ)+b ≤ 2*n := by
    dsimp only [n]; linarith only [le_max_left (a:ℝ) (b:ℝ), le_max_right (a:ℝ) (b:ℝ)]
  have hfD : f*D ≤ 3*S := by
    have hsum := mul_le_mul_of_nonneg_right hab (show 0 ≤ μ₀*r*f by positivity)
    have h' := mul_le_mul_of_nonneg_right hA2 (show 0 ≤ n*r by positivity)
    rw [hDval]; dsimp only [S] at hNS ⊢; nlinarith only [hsum,h',hfn,hNS]
  have hD3 : D ≤ 3*S := (le_mul_of_one_le_left hD.le hf1).trans hfD
  obtain ⟨hpow,hL⟩ := rounds_length hn2
  change n^2 ≤ (2:ℝ)^L at hpow
  change (L:ℝ) ≤ 17*f at hL
  have hLS : (L:ℝ) ≤ 17*S := hL.trans (by linarith only [hfn,hNS])
  have hLD : (L:ℝ)*D ≤ 51*S := by linarith only [mul_le_mul_of_nonneg_right hL hD.le, hfD]
  have hsize : 64*u*D ≤ m := by
    have hh := mul_le_mul_of_nonneg_left hD3 hu'.le
    linarith only [hh, mul_le_mul_of_nonneg_left hu4 hS.le, hms,
      mul_pos (by linarith : 0 < β*Real.log n) hS]
  have hcount : (∑ j ∈ range L, batchSize u D Z j) ≤ m := by
    apply (Nat.cast_le (α := ℝ)).mp
    have bound := size_sum hu'.le hD.le hZ.le L
    nlinarith only [bound, hS, mul_le_mul_of_nonneg_left hLD hu'.le, hLS,
      mul_le_mul_of_nonneg_left hZS hu'.le, mul_le_mul_of_nonneg_right hu4 hS.le,
      mul_le_mul_of_nonneg_right ht hS.le, hms]
  have hall := count_from_rounds U V s hU hV hs (tangent_diag_le hcu hcv hr) hd₀ hB hBsmall
    (fun p => by simpa only [B, hNab, flatten] using he p.1 p.2) hu' hNr hRZ m L hpow
    (le_of_lt (lt_of_not_ge hfull)) hcount hsize
  suffices rate : (N + L*(2*N+(a+b:ℕ))) * Real.exp (-u) ≤ 100*n^(-β) by
    apply le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hall
    change 1 - 100*n^(-β) ≤ 1 - (N + L*(2*N+(a+b:ℕ))) * Real.exp (-u)
    linarith only [rate]
  have hexp : Real.exp (-u) = n ^ (-β) / n^3 := by
    have hpow3 : n^3 = Real.exp (3 * Real.log n) := by
      change n^3 = Real.exp (((3:ℕ):ℝ) * Real.log n)
      rw [Real.exp_nat_mul, Real.exp_log hn]
    rw [Real.rpow_def_of_pos hn, hpow3, ← Real.exp_sub]
    congr 1; dsimp only [u]; ring
  rw [hexp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have hL' : (L:ℝ) ≤ 17*n := by linarith only [hL,hfn]
  have hn1 : n ≤ n*n := by nlinarith only [mul_nonneg hn.le (by linarith only [hn2] : 0 ≤ n-1)]
  have hp : 2*N+((a+b:ℕ):ℝ) ≤ 4*(n*n) := by push_cast; linarith only [hNn, hab, hn1]
  have hcoef : N + L*(2*N+((a+b:ℕ):ℝ)) ≤ 100*n^3 := by
    nlinarith only [mul_le_mul hL' hp (by positivity) (by positivity),hNn,
      mul_nonneg (mul_nonneg hn.le hn.le) (by linarith : 0 ≤ n-1), mul_pos (mul_pos hn hn) hn]
  linarith only [mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hn.le (-β))]

end MathlibExt.LinearAlgebra.MatrixCompletionWanted
