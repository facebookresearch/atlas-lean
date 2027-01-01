/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LinearBandit.RandomTargetError

/-!
# Tests for novelty measured by the error of predicting a fixed random function

On ten points with counting measure, the start error is supported on one point and the nine
noise coordinates on the other nine points, one each. Their squared $L^2$ norms are $\tau^2$ and
$\sigma^2$, and all distinct coordinates are orthogonal. For one situation visited nine times with
$\lambda = 1$, the integral of the squared error is $\tau^2/100$ without noise and $\tau^2/10$ when
$\sigma^2 = \tau^2$. A situation orthogonal to all the data keeps the integral $\tau^2 |x|^2$ of
the squared start error at $x$, whatever the noise, and so does every situation when there are no
data. Two fits whose starts are supported on distinct points have zero mixed second moment; with
no data and $\lambda = 2$, the integral of their squared disagreement is $2\tau^2$.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.LinearBandit.RandomTargetError

open Matrix MeasureTheory Finset Cslib.MachineLearning.LinearBandit.RandomTargetError

-- A start error supported on the point `0`, with squared norm `τ²` for the counting measure.
@[nolint docBlame]
def startErr (τ : ℝ) : Fin 10 → Unit → ℝ := fun ω _ => if ω = 0 then τ else 0

-- Nine noise coordinates, each supported on its own point `k + 1`, with squared norm `σ²`.
@[nolint docBlame]
def noises (σ : ℝ) : Fin 10 → Fin 9 → ℝ := fun ω k => if ω = k.succ then σ else 0

-- The squared norm of the start error for the counting measure.
theorem startErr_moment (τ : ℝ) (i j : Unit) :
    ∫ ω, (startErr τ ω i - 0) * (startErr τ ω j - 0) ∂Measure.count =
      if i = j then τ ^ 2 else 0 := by
  rw [integral_count, Fin.sum_univ_succ]
  simp [startErr, Fin.succ_ne_zero, sq]

-- The noise coordinates are orthogonal with squared norm `σ²` for the counting measure.
theorem noises_moment (σ : ℝ) (k l : Fin 9) :
    ∫ ω, noises σ ω k * noises σ ω l ∂Measure.count = if k = l then σ ^ 2 else 0 := by
  rw [integral_count, Fin.sum_univ_succ]
  simp only [noises, (Fin.succ_ne_zero _).symm, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj,
    mul_ite, ite_mul, zero_mul]
  by_cases h : k = l
  · subst h
    simp [sq]
  · simp [h, Finset.sum_ite_eq', Ne.symm h]

-- The start error and the noise coordinates are orthogonal.
theorem startErr_noises (τ σ : ℝ) (i : Unit) (k : Fin 9) :
    ∫ ω, (startErr τ ω i - 0) * noises σ ω k ∂Measure.count = 0 := by
  rw [integral_count, Fin.sum_univ_succ]
  simp [startErr, noises, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- One situation, `λ = 1` and `9` visits: the integral of the squared error is `τ²/100` without
noise. -/
example (τ : ℝ) :
    ∫ ω, (fitFrom (visitMatrix (fun _ : Fin 9 => ())) (visitMatrix (fun _ : Fin 9 => ()) *ᵥ
        (fun _ => 0) + noises 0 ω) 1 (startErr τ ω) () - 0) ^ 2 ∂Measure.count = τ ^ 2 / 100 := by
  have h := (integral_sq_error_visits (μ := Measure.count) (fun _ : Fin 9 => ()) (lam := 1)
    (w₀ := startErr τ) (wstar := fun _ _ => 0) (z := noises 0) (τ2 := τ ^ 2) (σ2 := 0 ^ 2)
    (fun _ => by positivity) (fun _ => MemLp.of_discrete) (startErr_moment τ)
    (fun _ => MemLp.of_discrete) (noises_moment 0) (startErr_noises τ 0) ()).2.1 (by norm_num)
  rw [h]
  simp
  norm_num
  ring

/-- One situation, `λ = 1` and `9` visits: the integral of the squared error is `τ²/10` when the
noise coordinates have squared norm `σ² = τ²`. -/
example (τ : ℝ) :
    ∫ ω, (fitFrom (visitMatrix (fun _ : Fin 9 => ())) (visitMatrix (fun _ : Fin 9 => ()) *ᵥ
        (fun _ => 0) + noises τ ω) 1 (startErr τ ω) () - 0) ^ 2 ∂Measure.count = τ ^ 2 / 10 := by
  have h := (integral_sq_error_visits (μ := Measure.count) (fun _ : Fin 9 => ()) (lam := 1)
    (w₀ := startErr τ) (wstar := fun _ _ => 0) (z := noises τ) (τ2 := τ ^ 2) (σ2 := τ ^ 2)
    (fun _ => by positivity) (fun _ => MemLp.of_discrete) (startErr_moment τ)
    (fun _ => MemLp.of_discrete) (noises_moment τ) (startErr_noises τ τ) ()).2.2 (by ring)
  rw [h]
  simp
  norm_num

-- A situation orthogonal to all the data: the inverse of the penalized matrix only divides it by
-- the penalty.
theorem inv_gram_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (X : Matrix (Fin m) ι ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hΛ : IsUnit (Xᵀ * X + lam • 1))
    {x : ι → ℝ} (hx : X *ᵥ x = 0) : (Xᵀ * X + lam • 1)⁻¹ *ᵥ x = lam⁻¹ • x := by
  have h1 : (Xᵀ * X + lam • 1) *ᵥ (lam⁻¹ • x) = x := by
    rw [mulVec_smul, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, smul_mulVec,
      one_mulVec, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  conv_lhs => rw [← h1]
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hΛ), one_mulVec]

/-- A situation orthogonal to all the data keeps the integral of the squared start error: if
`X x = 0`, `λ ≠ 0` and `XᵀX + λ I` is invertible, the integral of the squared error at `x` is
`τ² |x|²`, whatever the noise. The moment hypotheses are taken as hypotheses here. -/
example {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Matrix (Fin m) ι ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hΛ : IsUnit (Xᵀ * X + lam • 1))
    {w₀ wstar : Ω → ι → ℝ} {z : Ω → Fin m → ℝ} {τ2 σ2 : ℝ}
    (hu : ∀ i, MemLp (fun ω => w₀ ω i - wstar ω i) 2 μ)
    (huu : ∀ i j, ∫ ω, (w₀ ω i - wstar ω i) * (w₀ ω j - wstar ω j) ∂μ = if i = j then τ2 else 0)
    (hz : ∀ k, MemLp (fun ω => z ω k) 2 μ)
    (hzz : ∀ k l, ∫ ω, z ω k * z ω l ∂μ = if k = l then σ2 else 0)
    (huz : ∀ i k, ∫ ω, (w₀ ω i - wstar ω i) * z ω k ∂μ = 0) {x : ι → ℝ} (hx : X *ᵥ x = 0) :
    ∫ ω, (x ⬝ᵥ (fitFrom X (X *ᵥ wstar ω + z ω) lam (w₀ ω) - wstar ω)) ^ 2 ∂μ =
      τ2 * (x ⬝ᵥ x) := by
  rw [(integral_sq_error X hΛ hu huu hz hzz huz x).1, inv_gram_orthogonal X hlam hΛ hx]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp
  ring

/-- With no data the error keeps its integral of squares: for `m = 0` and `λ ≠ 0` the integral of
the squared error at `x` is `τ² |x|²`. The moment hypotheses of the start error are taken as
hypotheses here; there is no noise. -/
example {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {lam : ℝ} (hlam : lam ≠ 0) {w₀ wstar : Ω → ι → ℝ} {z : Ω → Fin 0 → ℝ} {τ2 : ℝ}
    (hu : ∀ i, MemLp (fun ω => w₀ ω i - wstar ω i) 2 μ)
    (huu : ∀ i j, ∫ ω, (w₀ ω i - wstar ω i) * (w₀ ω j - wstar ω j) ∂μ = if i = j then τ2 else 0)
    (x : ι → ℝ) :
    ∫ ω, (x ⬝ᵥ (fitFrom (0 : Matrix (Fin 0) ι ℝ) ((0 : Matrix (Fin 0) ι ℝ) *ᵥ wstar ω + z ω) lam
      (w₀ ω) - wstar ω)) ^ 2 ∂μ = τ2 * (x ⬝ᵥ x) := by
  have hunit : IsUnit ((0 : Matrix (Fin 0) ι ℝ)ᵀ * (0 : Matrix (Fin 0) ι ℝ) +
      lam • (1 : Matrix ι ι ℝ)) := by
    rw [isUnit_iff_isUnit_det, transpose_zero, Matrix.zero_mul, zero_add, det_smul, det_one,
      mul_one, isUnit_iff_ne_zero]
    exact pow_ne_zero _ hlam
  rw [(integral_sq_error (0 : Matrix (Fin 0) ι ℝ) hunit hu huu (σ2 := 0)
    (fun k => k.elim0) (fun k => k.elim0) (fun _ k => k.elim0) x).1,
    inv_gram_orthogonal _ hlam hunit (zero_mulVec x)]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp
  ring

-- Two starts supported on the points `0` and `1`, each with squared norm `τ²` around `0`.
@[nolint docBlame]
def twoStarts (τ : ℝ) (j : Fin 2) : Fin 2 → Unit → ℝ := fun ω _ => if ω = j then τ else 0

-- The mixed raw second moments of the two starts.
theorem twoStarts_moment (τ : ℝ) (j j' : Fin 2) (i i' : Unit) :
    ∫ ω, (twoStarts τ j ω i - 0) * (twoStarts τ j' ω i' - 0) ∂Measure.count =
      if j = j' then τ ^ 2 else 0 := by
  rw [integral_count]
  fin_cases j <;> fin_cases j' <;> simp [twoStarts, sq]

/-- Two fits whose starts are supported on distinct points have zero mixed second moment; with no
data (`m = 0`), `λ = 2` and one coordinate, the integral of their squared disagreement is
`2 τ²`. -/
example (τ : ℝ) :
    ∫ ω, ((fun _ : Unit => (1 : ℝ)) ⬝ᵥ (fitFrom (0 : Matrix (Fin 0) Unit ℝ) (0 + 0) 2
      (twoStarts τ 0 ω) - fitFrom (0 : Matrix (Fin 0) Unit ℝ) (0 + 0) 2 (twoStarts τ 1 ω))) ^ 2
        ∂Measure.count = 2 * τ ^ 2 := by
  have hunit : IsUnit ((0 : Matrix (Fin 0) Unit ℝ)ᵀ * (0 : Matrix (Fin 0) Unit ℝ) +
      (2 : ℝ) • (1 : Matrix Unit Unit ℝ)) := by
    rw [isUnit_iff_isUnit_det, transpose_zero, Matrix.zero_mul, zero_add, det_smul, det_one,
      mul_one, isUnit_iff_ne_zero]
    norm_num
  have h := (integral_sq_disagreement (μ := Measure.count) (0 : Matrix (Fin 0) Unit ℝ) hunit 0
    (fun _ => 0) (a := twoStarts τ 0) (b := twoStarts τ 1) (z := fun _ => 0) (z' := fun _ => 0)
    (τ2 := τ ^ 2) (σ2 := 0) (fun _ => MemLp.of_discrete) (fun _ => MemLp.of_discrete)
    (by simpa using twoStarts_moment τ 0 0) (by simpa using twoStarts_moment τ 1 1)
    (by simpa using twoStarts_moment τ 0 1) (fun k => k.elim0) (fun k => k.elim0)
    (fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0) (fun _ k => k.elim0)
    (fun _ k => k.elim0) (fun _ k => k.elim0) (fun _ k => k.elim0) (fun _ => 1)).1
  rw [h, inv_gram_orthogonal _ (by norm_num) hunit (zero_mulVec _)]
  simp [dotProduct]
  ring

end CSLibExtTest.MachineLearning.LinearBandit.RandomTargetError
