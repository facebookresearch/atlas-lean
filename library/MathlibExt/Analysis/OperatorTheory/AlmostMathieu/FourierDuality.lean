/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.GreenColumn
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.Chambers

/-!
# Duality of the Green functions of the almost Mathieu operator

For coupling `λ > 0` and energy `z` with `Im z > 0`, the Fourier coefficients in the phase of the
diagonal Green function are `1 / λ` times the phase averages of the corresponding Green function
entries at coupling `1 / λ` and energy `z / λ`.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- For an integer `n`, the integral of `x ↦ ex (n x)` over `[0, 1]` is `1` if `n = 0` and `0`
otherwise. -/
theorem integral_ex_int (n : ℤ) :
    ∫ x in (0 : ℝ)..1, ex (n * x) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [ex_zero]
  · have hc : 2 * Real.pi * I * (n : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast h
      simp [this, h2]
    have h1 : ∀ x : ℝ, ex (n * x) = Complex.exp (2 * Real.pi * I * (n : ℂ) * x) := by
      intro x
      rw [ex]
      congr 1
      push_cast
      ring
    simp only [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (2 * Real.pi * I * (n : ℂ) * (1 : ℝ)) = 1 := by
      have := ex_int n
      rw [ex] at this
      rw [← this]
      congr 1
      push_cast
      ring
    rw [h2]
    simp

section

variable {lam : ℝ} {α : ℝ} {z : ℂ}

/-- The Fourier coefficient of index `k` in the phase of the entry `n` of the column `greenCol` of
the almost Mathieu operator with coupling `lam`. -/
noncomputable def fcol (lam α : ℝ) (z : ℂ) (n k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ex (-(k * x)) * greenCol (amoV lam) α x z n

private theorem continuous_ex_mul (c : ℝ) : Continuous fun x : ℝ ↦ ex (-(c * x)) :=
  continuous_ex.comp (by fun_prop)

private theorem continuous_greenCol (lam α : ℝ) (hz : 0 < z.im) (n : ℤ) :
    Continuous fun x ↦ greenCol (amoV lam) α x z n :=
  continuous_of_continuousOn_prod (f := fun x z ↦ greenCol (amoV lam) α x z n)
    (continuousOn_greenCol_prod (continuous_amoV lam) (abs_amoV_le lam) α n) hz

private theorem norm_fcol_le {C : ℝ} {n : ℤ} (h : ∀ x, ‖greenCol (amoV lam) α x z n‖ ≤ C) (k : ℤ) :
    ‖fcol lam α z n k‖ ≤ C := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun x ↦ ex (-(k * x)) * greenCol (amoV lam) α x z n) (C := C) fun x _ ↦ by
      rw [norm_mul, norm_ex, one_mul]; exact h x
  simpa [fcol] using h1

/- The two-dimensional equation of the Fourier coefficients. -/
private theorem fcol_eq (hz : 0 < z.im) (n k : ℤ) :
    fcol lam α z (n + 1) k + fcol lam α z (n - 1) k +
      lam * (ex (n * α) * fcol lam α z n (k - 1) + ex (-(n * α)) * fcol lam α z n (k + 1)) -
      z * fcol lam α z n k = if n = 0 ∧ k = 0 then 1 else 0 := by
  have hc : ∀ (i j : ℤ), Continuous fun x : ℝ ↦ ex (-(j * x)) * greenCol (amoV lam) α x z i :=
    fun i j ↦ (continuous_ex_mul (j : ℝ)).mul (continuous_greenCol lam α hz i)
  have hi : ∀ (i j : ℤ), IntervalIntegrable
      (fun x : ℝ ↦ ex (-(j * x)) * greenCol (amoV lam) α x z i) volume 0 1 := fun i j ↦
    (hc i j).intervalIntegrable _ _
  have hpt : ∀ x : ℝ, (ex (-(k * x)) * greenCol (amoV lam) α x z (n + 1) +
      ex (-(k * x)) * greenCol (amoV lam) α x z (n - 1)) +
      (lam * ex (n * α) * (ex (-(((k - 1 : ℤ) : ℝ) * x)) * greenCol (amoV lam) α x z n) +
      lam * ex (-(n * α)) * (ex (-(((k + 1 : ℤ) : ℝ) * x)) * greenCol (amoV lam) α x z n)) -
      z * (ex (-(k * x)) * greenCol (amoV lam) α x z n) =
      (if n = 0 then 1 else 0) * ex (((-k : ℤ) : ℝ) * x) := by
    intro x
    have h1 := greenCol_eq (abs_amoV_le lam) α x hz n
    rw [ofReal_amoV] at h1
    have h2 : ex (-(((k - 1 : ℤ) : ℝ) * x)) = ex (-(k * x)) * ex x := by
      rw [← ex_add]; congr 1; push_cast; ring
    have h3 : ex (-(((k + 1 : ℤ) : ℝ) * x)) = ex (-(k * x)) * (ex x)⁻¹ := by
      rw [← ex_neg, ← ex_add]; congr 1; push_cast; ring
    have h4 : ex (((-k : ℤ) : ℝ) * x) = ex (-(k * x)) := by congr 1; push_cast; ring
    rw [h2, h3, h4, ← h1, ex_neg (n * α), ex_add, mul_inv]
    ring
  have h5 : ∫ x in (0 : ℝ)..1, ((ex (-(k * x)) * greenCol (amoV lam) α x z (n + 1) +
      ex (-(k * x)) * greenCol (amoV lam) α x z (n - 1)) +
      (lam * ex (n * α) * (ex (-(((k - 1 : ℤ) : ℝ) * x)) * greenCol (amoV lam) α x z n) +
      lam * ex (-(n * α)) * (ex (-(((k + 1 : ℤ) : ℝ) * x)) * greenCol (amoV lam) α x z n)) -
      z * (ex (-(k * x)) * greenCol (amoV lam) α x z n)) =
      ∫ x in (0 : ℝ)..1, (if n = 0 then (1 : ℂ) else 0) * ex (((-k : ℤ) : ℝ) * x) :=
    intervalIntegral.integral_congr fun x _ ↦ hpt x
  rw [intervalIntegral.integral_sub (((hi _ _).add (hi _ _)).add
      (((hi _ _).const_mul _).add ((hi _ _).const_mul _))) ((hi _ _).const_mul _),
    intervalIntegral.integral_add ((hi _ _).add (hi _ _))
      (((hi _ _).const_mul _).add ((hi _ _).const_mul _)),
    intervalIntegral.integral_add (hi _ _) (hi _ _),
    intervalIntegral.integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_ex_int] at h5
  unfold fcol
  have h6 : (if n = 0 then (1 : ℂ) else 0) * (if -k = 0 then 1 else 0) =
      if n = 0 ∧ k = 0 then 1 else 0 := by
    by_cases hn : n = 0 <;> by_cases hk : k = 0 <;> simp [hn, hk]
  rw [h6] at h5
  rw [← h5]
  ring

/-- The Fourier series `∑ₙ exp (-2 π i n (θ + k α)) * fcol lam α z n k` over `n ∈ ℤ`. -/
noncomputable def dualSol (lam α : ℝ) (z : ℂ) (θ : ℝ) (k : ℤ) : ℂ :=
  ∑' n : ℤ, ex (-(n * (θ + k * α))) * fcol lam α z n k

private theorem exists_fcol_decay (lam α : ℝ) (hz : 0 < z.im) : ∃ K r : ℝ, 0 ≤ K ∧ 0 ≤ r ∧ r < 1 ∧
    ∀ n k, ‖fcol lam α z n k‖ ≤ K * r ^ n.natAbs := by
  obtain ⟨K, r, hK, hr0, hr1, h⟩ := exists_norm_greenCol_le (abs_amoV_le lam) α hz
  exact ⟨K, r, hK, hr0, hr1, fun n k ↦ norm_fcol_le (fun x ↦ h x n) k⟩

private theorem summable_fcol (lam α : ℝ) (hz : 0 < z.im) (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    (i k : ℤ) : Summable fun n : ℤ ↦ f n * fcol lam α z (n + i) k := by
  obtain ⟨K, r, hK, hr0, hr1, h⟩ := exists_fcol_decay lam α hz
  have h1 : Summable fun n : ℤ ↦ K * r ^ (n + i).natAbs :=
    ((Equiv.addRight i).summable_iff.mpr (summable_pow_natAbs hr0 hr1)).mul_left K
  refine Summable.of_norm_bounded h1 fun n ↦ ?_
  rw [norm_mul, hf, one_mul]
  exact h _ _

/- The equation of the dual solution. -/
private theorem dualSol_eq (h0 : 0 < lam) (hz : 0 < z.im) (θ : ℝ) (k : ℤ) :
    dualSol lam α z θ (k + 1) + dualSol lam α z θ (k - 1) +
      ((amoV (1 / lam) (θ + k * α) : ℂ) - z / lam) * dualSol lam α z θ k =
      if k = 0 then 1 / (lam : ℂ) else 0 := by
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  set y : ℝ := θ + k * α with hy
  have hs : ∀ (f : ℤ → ℂ), (∀ n, ‖f n‖ = 1) → ∀ i j : ℤ,
      Summable fun n : ℤ ↦ f n * fcol lam α z (n + i) j := fun f hf i j ↦
    summable_fcol lam α hz f hf i j
  have s1 := hs (fun n ↦ ex (-(n * y))) (fun n ↦ norm_ex _) 1 k
  have s2 := hs (fun n ↦ ex (-(n * y))) (fun n ↦ norm_ex _) (-1) k
  have s3 := hs (fun n ↦ ex (-(n * (θ + ((k - 1 : ℤ) : ℝ) * α)))) (fun n ↦ norm_ex _) 0 (k - 1)
  have s4 := hs (fun n ↦ ex (-(n * (θ + ((k + 1 : ℤ) : ℝ) * α)))) (fun n ↦ norm_ex _) 0 (k + 1)
  have s5 := hs (fun n ↦ ex (-(n * y))) (fun n ↦ norm_ex _) 0 k
  have t1 : ∑' n : ℤ, ex (-(n * y)) * fcol lam α z (n + 1) k = ex y * dualSol lam α z θ k := by
    rw [dualSol, ← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq
      fun n : ℤ ↦ ex y * (ex (-(n * (θ + k * α))) * fcol lam α z n k)]
    refine tsum_congr fun n ↦ ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← ex_add]
    congr 2
    push_cast
    rw [hy]
    ring
  have t2 : ∑' n : ℤ, ex (-(n * y)) * fcol lam α z (n + -1) k =
      (ex y)⁻¹ * dualSol lam α z θ k := by
    rw [dualSol, ← tsum_mul_left, ← (Equiv.addRight (-1 : ℤ)).tsum_eq
      fun n : ℤ ↦ (ex y)⁻¹ * (ex (-(n * (θ + k * α))) * fcol lam α z n k)]
    refine tsum_congr fun n ↦ ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← ex_neg, ← ex_add]
    congr 2
    push_cast
    rw [hy]
    ring
  have key : ∑' n : ℤ, (ex (-(n * y)) * fcol lam α z (n + 1) k +
      ex (-(n * y)) * fcol lam α z (n + -1) k +
      lam * (ex (-(n * (θ + ((k - 1 : ℤ) : ℝ) * α))) * fcol lam α z (n + 0) (k - 1) +
        ex (-(n * (θ + ((k + 1 : ℤ) : ℝ) * α))) * fcol lam α z (n + 0) (k + 1)) -
      z * (ex (-(n * y)) * fcol lam α z (n + 0) k)) = if k = 0 then 1 else 0 := by
    have hpt : ∀ n : ℤ, (ex (-(n * y)) * fcol lam α z (n + 1) k +
        ex (-(n * y)) * fcol lam α z (n + -1) k +
        lam * (ex (-(n * (θ + ((k - 1 : ℤ) : ℝ) * α))) * fcol lam α z (n + 0) (k - 1) +
          ex (-(n * (θ + ((k + 1 : ℤ) : ℝ) * α))) * fcol lam α z (n + 0) (k + 1)) -
        z * (ex (-(n * y)) * fcol lam α z (n + 0) k)) =
        ex (-(n * y)) * if n = 0 ∧ k = 0 then 1 else 0 := by
      intro n
      have h1 := fcol_eq (lam := lam) (α := α) hz n k
      have h2 : ex (-(n * (θ + ((k - 1 : ℤ) : ℝ) * α))) = ex (-(n * y)) * ex (n * α) := by
        rw [← ex_add]; congr 1; push_cast; rw [hy]; ring
      have h3 : ex (-(n * (θ + ((k + 1 : ℤ) : ℝ) * α))) = ex (-(n * y)) * ex (-(n * α)) := by
        rw [← ex_add]; congr 1; push_cast; rw [hy]; ring
      rw [h2, h3, ← h1, add_zero, ← sub_eq_add_neg]
      ring
    rw [tsum_congr hpt, tsum_eq_single 0]
    · by_cases hk : k = 0 <;> simp [hk, ex_zero]
    · intro n hn
      simp [hn]
  rw [(((s1.add s2).add ((s3.add s4).mul_left _))).tsum_sub (s5.mul_left _),
    (s1.add s2).tsum_add ((s3.add s4).mul_left _), s1.tsum_add s2, tsum_mul_left,
    s3.tsum_add s4, tsum_mul_left, t1, t2] at key
  simp only [add_zero] at key
  have e3 : ∑' n : ℤ, ex (-(n * (θ + ((k - 1 : ℤ) : ℝ) * α))) * fcol lam α z n (k - 1) =
      dualSol lam α z θ (k - 1) := rfl
  have e4 : ∑' n : ℤ, ex (-(n * (θ + ((k + 1 : ℤ) : ℝ) * α))) * fcol lam α z n (k + 1) =
      dualSol lam α z θ (k + 1) := rfl
  have e5 : ∑' n : ℤ, ex (-(n * y)) * fcol lam α z n k = dualSol lam α z θ k := rfl
  rw [e3, e4, e5] at key
  rw [ofReal_amoV]
  have h7 : (if k = 0 then 1 / (lam : ℂ) else 0) = (1 / (lam : ℂ)) * if k = 0 then 1 else 0 := by
    split_ifs <;> simp
  rw [h7, ← key]
  push_cast
  field_simp
  ring

/-- If `λ > 0` and `Im z > 0`, then `Im (z / λ) > 0`. -/
theorem im_div_pos (h0 : 0 < lam) (hz : 0 < z.im) : 0 < (z / (lam : ℂ)).im := by
  rw [Complex.div_ofReal_im]; positivity

/- The dual solution is a column of the Green function at the inverse coupling. -/
private theorem dualSol_eq_greenCol (h0 : 0 < lam) (hz : 0 < z.im) (θ : ℝ) (k : ℤ) :
    dualSol lam α z θ k =
      1 / (lam : ℂ) * greenCol (amoV (1 / lam)) α (θ + k * α) (z / lam) (-k) := by
  have hz' := im_div_pos h0 hz
  obtain ⟨K, r, hK, hr0, hr1, h⟩ := exists_fcol_decay lam α hz
  obtain ⟨K', r', hK', hr0', hr1', h'⟩ :=
    exists_norm_greenCol_le (abs_amoV_le (1 / lam)) α hz'
  have hb : ∀ j, ‖dualSol lam α z θ j‖ ≤ ∑' n : ℤ, K * r ^ n.natAbs := by
    intro j
    have h1 : Summable fun n : ℤ ↦ K * r ^ n.natAbs := (summable_pow_natAbs hr0 hr1).mul_left K
    refine tsum_of_norm_bounded h1.hasSum fun n ↦ ?_
    rw [norm_mul, norm_ex, one_mul]
    exact h n j
  have h1 := eq_mul_of_bounded_solution
    (V := fun j : ℤ ↦ (amoV (1 / lam) (θ + k * α + j * α) : ℂ) - z / lam)
    (B := 2 * |1 / lam| + ‖z / (lam : ℂ)‖) (C := ∑' n : ℤ, K * r ^ n.natAbs)
    (D := greenCol (amoV (1 / lam)) α (θ + k * α) (z / lam))
    (h := fun j ↦ dualSol lam α z θ (k + j)) (s := 1 / (lam : ℂ)) (m := -k)
    (fun j ↦ ?_) ?_ (fun j ↦ ?_) (fun j ↦ hb _) (fun j ↦ ?_)
  · simpa using h1
  · refine (norm_sub_le _ _).trans ?_
    gcongr
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_amoV_le _ _
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ h' _ n)
      ((summable_pow_natAbs hr0' hr1').mul_left K')
  · exact greenCol_eq (abs_amoV_le (1 / lam)) α (θ + k * α) hz' j
  · have h2 := dualSol_eq (α := α) h0 hz θ (k + j)
    rw [show k + (j + 1) = k + j + 1 by ring, show k + (j - 1) = k + j - 1 by ring,
      show θ + k * α + j * α = θ + ((k + j : ℤ) : ℝ) * α by push_cast; ring, h2]
    by_cases hj : j = -k
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj, ite_eq_right (by omega)]

/-- **Duality of the Green functions.** Let `λ > 0` and `Im z > 0`. The Fourier coefficient of index
`k` in the phase of the diagonal Green function of the almost Mathieu operator with coupling `λ`
at the energy `z` is `1 / λ` times the mean over `θ ∈ [0, 1]` of the entry `-k` of the column
`greenCol` of the Green function with coupling `1 / λ`, the same frequency, the phase `θ + k α`
and the energy `z / λ`. -/
theorem fourier_greenG_eq (h0 : 0 < lam) (hz : 0 < z.im) (k : ℤ) :
    ∫ x in (0 : ℝ)..1, ex (-(k * x)) * greenG (amoV lam) α x z =
      1 / (lam : ℂ) * ∫ θ in (0 : ℝ)..1,
        greenCol (amoV (1 / lam)) α (θ + k * α) (z / lam) (-k) := by
  obtain ⟨K, r, hK, hr0, hr1, h⟩ := exists_fcol_decay lam α hz
  have hsumm : Summable fun n : ℤ ↦ K * r ^ n.natAbs := (summable_pow_natAbs hr0 hr1).mul_left K
  have h1 : HasSum (fun n : ℤ ↦ ∫ θ in (0 : ℝ)..1, ex (-(n * (θ + k * α))) * fcol lam α z n k)
      (∫ θ in (0 : ℝ)..1, dualSol lam α z θ k) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ K * r ^ n.natAbs) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
    · have hc : Continuous fun θ : ℝ ↦ ex (-(n * (θ + k * α))) * fcol lam α z n k :=
        (continuous_ex.comp (by fun_prop)).mul continuous_const
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ ↦ ?_
      rw [norm_mul, norm_ex, one_mul]
      exact h n k
    · exact Eventually.of_forall fun θ _ ↦ hsumm
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have h2 := summable_fcol lam α hz (fun n ↦ ex (-(n * (θ + k * α)))) (fun n ↦ norm_ex _) 0 k
      simp only [add_zero] at h2
      exact h2.hasSum
  have h2 : ∀ n : ℤ, ∫ θ in (0 : ℝ)..1, ex (-(n * (θ + k * α))) * fcol lam α z n k =
      if n = 0 then fcol lam α z 0 k else 0 := by
    intro n
    have h3 : ∀ θ : ℝ, ex (-(n * (θ + k * α))) * fcol lam α z n k =
        ex (((-n : ℤ) : ℝ) * θ) * (ex (-(n * (k * α))) * fcol lam α z n k) := by
      intro θ
      rw [← mul_assoc, ← ex_add]
      congr 2
      push_cast
      ring
    simp only [h3]
    rw [intervalIntegral.integral_mul_const, integral_ex_int]
    by_cases hn : n = 0
    · subst hn; simp [ex_zero]
    · simp [hn]
  simp only [h2] at h1
  have h3 := h1.unique (hasSum_ite_eq 0 (fcol lam α z 0 k))
  have h4 : fcol lam α z 0 k = ∫ x in (0 : ℝ)..1, ex (-(k * x)) * greenG (amoV lam) α x z := by
    unfold fcol
    simp only [greenCol_zero]
  rw [← h4, ← h3]
  simp only [dualSol_eq_greenCol h0 hz]
  rw [intervalIntegral.integral_const_mul]

end

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
