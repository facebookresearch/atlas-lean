/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.ZeroLyapunov
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.FourierDuality

/-!
# Duality of approximate eigenvalues

If `E` is an approximate eigenvalue of the almost Mathieu operators with coupling `λ > 0`, then
`E / λ` is an approximate eigenvalue of those with coupling `1 / λ`.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory
open scoped ComplexConjugate

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The trigonometric polynomial `∑ c n exp (2 π i n y)` over `n ∈ s`. -/
noncomputable def trigPoly (s : Finset ℤ) (c : ℤ → ℂ) (y : ℝ) : ℂ := ∑ n ∈ s, c n * ex (n * y)

private theorem continuous_trigPoly (s : Finset ℤ) (c : ℤ → ℂ) : Continuous (trigPoly s c) :=
  continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_ex.comp (by fun_prop))

/- **Parseval's identity** for trigonometric polynomials. -/
private theorem integral_norm_sq_trigPoly (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :
    ∫ y in (0 : ℝ)..1, ‖trigPoly s c (y + t)‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hpt : ∀ y : ℝ, ((‖trigPoly s c (y + t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, c n * conj (c m) * ex ((n - m : ℤ) * t) * ex ((n - m : ℤ) * y) := by
    intro y
    have h1 : ((‖trigPoly s c (y + t)‖ ^ 2 : ℝ) : ℂ) =
        trigPoly s c (y + t) * conj (trigPoly s c (y + t)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, trigPoly, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have h2 : conj (ex (m * (y + t))) = ex (-(m * (y + t))) := by
      rw [ex_neg, Complex.inv_eq_conj (norm_ex _)]
    have h3 : ex ((n - m : ℤ) * t) * ex ((n - m : ℤ) * y) =
        ex (n * (y + t)) * ex (-(m * (y + t))) := by
      rw [← ex_add, ← ex_add]; congr 1; push_cast; ring
    rw [map_mul, h2, mul_assoc (c n * conj (c m)), h3]
    ring
  have h1 : ((∫ y in (0 : ℝ)..1, ‖trigPoly s c (y + t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [hpt]
    have hc : ∀ (n m : ℤ), Continuous fun y : ℝ ↦
        c n * conj (c m) * ex ((n - m : ℤ) * t) * ex ((n - m : ℤ) * y) := fun n m ↦
      continuous_const.mul (continuous_ex.comp (by fun_prop))
    rw [intervalIntegral.integral_finsetSum fun n _ ↦
      (continuous_finsetSum _ fun m _ ↦ hc n m).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun m _ ↦ (hc n m).intervalIntegrable _ _]
    rw [Finset.sum_eq_single n]
    · rw [intervalIntegral.integral_const_mul, integral_ex_int, ite_eq_left (sub_self n), sub_self]
      rw [Int.cast_zero, zero_mul, ex_zero, mul_one, mul_one, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    · intro m _ hmn
      rw [intervalIntegral.integral_const_mul, integral_ex_int,
        ite_eq_right (sub_ne_zero.mpr hmn.symm), mul_zero]
    · intro h; exact absurd hn h
  exact_mod_cast h1

private theorem hasSum_trigPoly {s : Finset ℤ} {c : ℤ → ℂ} (hc : ∀ n ∉ s, c n = 0) (y : ℝ) :
    HasSum (fun n : ℤ ↦ c n * ex (n * y)) (trigPoly s c y) :=
  hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hc n hn, zero_mul]

/- The Fourier transform of the eigenvalue equation. -/
private theorem trigPoly_eq {lam α x E : ℝ} {s s' : Finset ℤ} {c g : ℤ → ℂ} (hc : ∀ n ∉ s, c n = 0)
    (hg : ∀ n ∉ s', g n = 0)
    (h : ∀ n : ℤ, g n = c (n + 1) + c (n - 1) + (amoV lam (x + n * α) : ℂ) * c n - E * c n)
    (y : ℝ) :
    trigPoly s' g y = ((ex y)⁻¹ + ex y - E) * trigPoly s c y +
      lam * (ex x * trigPoly s c (y + α) + (ex x)⁻¹ * trigPoly s c (y - α)) := by
  have h0 := hasSum_trigPoly hc y
  have h1 : HasSum (fun n : ℤ ↦ c (n + 1) * ex (n * y)) ((ex y)⁻¹ * trigPoly s c y) := by
    have h2 := ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h0).mul_left (ex y)⁻¹
    refine h2.congr_fun fun n ↦ ?_
    have h3 : ex (((n + 1 : ℤ) : ℝ) * y) = ex (n * y) * ex y := by
      rw [← ex_add]; congr 1; push_cast; ring
    simp only [Function.comp_apply, Equiv.coe_addRight]
    rw [h3]
    have := ex_ne_zero y
    field_simp
  have h2 : HasSum (fun n : ℤ ↦ c (n - 1) * ex (n * y)) (ex y * trigPoly s c y) := by
    have h2 := ((Equiv.subRight (1 : ℤ)).hasSum_iff.mpr h0).mul_left (ex y)
    refine h2.congr_fun fun n ↦ ?_
    have h3 : ex (((n - 1 : ℤ) : ℝ) * y) = ex (n * y) * (ex y)⁻¹ := by
      rw [← ex_neg, ← ex_add]; congr 1; push_cast; ring
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [h3]
    have := ex_ne_zero y
    field_simp
  have h3 := hasSum_trigPoly hc (y + α)
  have h4 := hasSum_trigPoly hc (y - α)
  have h5 := ((h1.add h2).add (((h3.mul_left (ex x)).add (h4.mul_left (ex x)⁻¹)).mul_left
    (lam : ℂ))).sub (h0.mul_left (E : ℂ))
  refine (hasSum_trigPoly hg y).unique ?_
  convert h5 using 1
  · funext n
    have h6 : ex (n * (y + α)) = ex (n * y) * ex (n * α) := by rw [← ex_add]; congr 1; ring
    have h7 : ex (n * (y - α)) = ex (n * y) * (ex (n * α))⁻¹ := by
      rw [← ex_neg, ← ex_add]; congr 1; ring
    rw [h, ofReal_amoV, ex_add, mul_inv, h6, h7]
    ring
  · ring

/- Approximate eigenvectors can be chosen with finite support. -/
private theorem exists_finite_support {V : ℤ → ℝ} {E τ τ' : ℝ} {ψ : L2Z} (hψ : ψ ≠ 0)
    (h : ‖schrOp V ψ - (E : ℂ) • ψ‖ ≤ τ * ‖ψ‖) (hτ : τ < τ') :
    ∃ (s : Finset ℤ) (φ : L2Z), φ ≠ 0 ∧ (∀ n ∉ s, φ n = 0) ∧
      ‖schrOp V φ - (E : ℂ) • φ‖ ≤ τ' * ‖φ‖ := by
  classical
  have h1 : Tendsto (fun s : Finset ℤ ↦ ∑ i ∈ s, lp.single (E := fun _ : ℤ ↦ ℂ) 2 i (ψ i)) atTop
      (𝓝 ψ) := lp.hasSum_single (by simp) ψ
  have hc : Continuous fun φ : L2Z ↦ τ' * ‖φ‖ - ‖schrOp V φ - (E : ℂ) • φ‖ := by fun_prop
  have h2 := (hc.tendsto ψ).comp h1
  have hpos : 0 < τ' * ‖ψ‖ - ‖schrOp V ψ - (E : ℂ) • ψ‖ := by
    have : 0 < (τ' - τ) * ‖ψ‖ := mul_pos (by linarith) (norm_pos_iff.mpr hψ)
    linarith
  obtain ⟨s, hs⟩ := (h2.eventually (lt_mem_nhds hpos)).exists
  simp only [Function.comp_apply] at hs
  refine ⟨s, ∑ i ∈ s, lp.single (E := fun _ : ℤ ↦ ℂ) 2 i (ψ i), ?_, fun n hn ↦ ?_, by linarith⟩
  · intro h0
    rw [h0] at hs
    simp at hs
  · rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : n ≠ i := fun h ↦ hn (h ▸ hi)
    simp [hne]

private theorem sum_norm_sq_eq {s : Finset ℤ} {φ : L2Z} (h : ∀ n ∉ s, φ n = 0) :
    ∑ n ∈ s, ‖φ n‖ ^ 2 = ‖φ‖ ^ 2 :=
  (hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [h n hn]; simp).unique (hasSum_norm_sq φ)

/-- The indicator function of the integers in `[0, N)`. -/
noncomputable def cut (N : ℕ) (k : ℤ) : ℂ := if 0 ≤ k ∧ k < N then 1 else 0

private theorem cut_of_mem {N : ℕ} {k : ℤ} (h : k ∈ Finset.Ico (0 : ℤ) N) : cut N k = 1 := by
  rw [Finset.mem_Ico] at h
  rw [cut, ite_eq_left h]

private theorem cut_of_notMem {N : ℕ} {k : ℤ} (h : k ∉ Finset.Ico (0 : ℤ) N) : cut N k = 0 := by
  rw [Finset.mem_Ico] at h
  rw [cut, ite_eq_right h]

/- The dual approximate eigenvector. -/
private theorem exists_dual_vector {lam α x E : ℝ} (h0 : 0 < lam) {s s' : Finset ℤ} {c g : ℤ → ℂ}
    (hc : ∀ n ∉ s, c n = 0) (hg : ∀ n ∉ s', g n = 0)
    (h : ∀ n : ℤ, g n = c (n + 1) + c (n - 1) + (amoV lam (x + n * α) : ℂ) * c n - E * c n)
    {N : ℕ} (hN : 0 < N) (η : ℝ) :
    ∃ φ : L2Z, ‖φ‖ ^ 2 = ∑ k ∈ Finset.Ico (0 : ℤ) N, ‖trigPoly s c (η + k * α)‖ ^ 2 ∧
      ‖schrOp (fun j : ℤ ↦ amoV (1 / lam) (η + j * α)) φ - ((E / lam : ℝ) : ℂ) • φ‖ ^ 2 ≤
        3 * (1 / lam ^ 2 * ∑ k ∈ Finset.Ico (0 : ℤ) N, ‖trigPoly s' g (η + k * α)‖ ^ 2 +
          ‖trigPoly s c (η + 0 * α)‖ ^ 2 + ‖trigPoly s c (η + N * α)‖ ^ 2 +
          ‖trigPoly s c (η + (-1) * α)‖ ^ 2 + ‖trigPoly s c (η + (N - 1) * α)‖ ^ 2) := by
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  set F := trigPoly s c with hF
  set P := trigPoly s' g with hP
  set u : ℤ → ℂ := fun k ↦ ex (k * x) * F (η + k * α) with hu
  have hun : ∀ k, ‖u k‖ = ‖F (η + k * α)‖ := fun k ↦ by rw [hu, norm_mul, norm_ex, one_mul]
  have hsupp : ∀ k ∉ Finset.Ico (0 : ℤ) N, ‖cut N k * u k‖ ^ 2 = 0 := fun k hk ↦ by
    rw [cut_of_notMem hk]; simp
  have hsum : HasSum (fun k : ℤ ↦ ‖cut N k * u k‖ ^ 2)
      (∑ k ∈ Finset.Ico (0 : ℤ) N, ‖cut N k * u k‖ ^ 2) := hasSum_sum_of_ne_finset_zero hsupp
  set φ : L2Z := mkL2Z (fun k ↦ cut N k * u k) hsum.summable with hφ
  have hφa : ∀ k, φ k = cut N k * u k := fun k ↦ mkL2Z_apply _ _ _
  refine ⟨φ, ?_, ?_⟩
  · have h1 := hasSum_norm_sq φ
    simp only [hφa] at h1
    rw [h1.unique hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [cut_of_mem hk, one_mul, hun]
  · -- the equation of `u`
    have hue : ∀ k : ℤ, u (k + 1) + u (k - 1) + (amoV (1 / lam) (η + k * α) : ℂ) * u k -
        ((E / lam : ℝ) : ℂ) * u k = 1 / lam * (ex (k * x) * P (η + k * α)) := by
      intro k
      have h1 := trigPoly_eq hc hg h (η + k * α)
      rw [← hP, ← hF] at h1
      have h2 : u (k + 1) = ex (k * x) * ex x * F (η + k * α + α) := by
        simp only [hu]
        rw [← ex_add]
        congr 2
        · push_cast; ring
        · push_cast; ring
      have h3 : u (k - 1) = ex (k * x) * (ex x)⁻¹ * F (η + k * α - α) := by
        simp only [hu]
        rw [← ex_neg, ← ex_add]
        congr 2
        · push_cast; ring
        · push_cast; ring
      rw [h2, h3, h1, ofReal_amoV]
      simp only [hu]
      push_cast
      field_simp
      ring
    set D : L2Z := schrOp (fun j : ℤ ↦ amoV (1 / lam) (η + j * α)) φ - ((E / lam : ℝ) : ℂ) • φ
      with hD
    have hDa : ∀ k, D k = cut N k * (1 / lam * (ex (k * x) * P (η + k * α))) +
        (cut N (k + 1) - cut N k) * u (k + 1) + (cut N (k - 1) - cut N k) * u (k - 1) := by
      intro k
      have h1 : D k = schrOp (fun j : ℤ ↦ amoV (1 / lam) (η + j * α)) φ k -
          ((E / lam : ℝ) : ℂ) * φ k := rfl
      rw [h1, schrOp_apply (B := 2 * |1 / lam|) (fun j ↦ abs_amoV_le _ _), hφa, hφa, hφa, ← hue k]
      ring
    have hb : ∀ k, ‖D k‖ ^ 2 ≤ 3 * ((if k ∈ Finset.Ico (0 : ℤ) N then
          1 / lam ^ 2 * ‖P (η + k * α)‖ ^ 2 else 0) +
        (if k = -1 then ‖F (η + 0 * α)‖ ^ 2 else 0) +
        (if k = N - 1 then ‖F (η + N * α)‖ ^ 2 else 0) +
        (if k = 0 then ‖F (η + (-1) * α)‖ ^ 2 else 0) +
        (if k = N then ‖F (η + (N - 1) * α)‖ ^ 2 else 0)) := by
      intro k
      have h3 : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
        intro a b c
        have h4 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
        calc ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := by gcongr
          _ ≤ _ := by
            nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
      rw [hDa]
      refine (h3 _ _ _).trans ?_
      have t1 : ‖cut N k * (1 / lam * (ex (k * x) * P (η + k * α)))‖ ^ 2 =
          if k ∈ Finset.Ico (0 : ℤ) N then 1 / lam ^ 2 * ‖P (η + k * α)‖ ^ 2 else 0 := by
        by_cases hk : k ∈ Finset.Ico (0 : ℤ) N
        · rw [cut_of_mem hk, ite_eq_left hk, one_mul, norm_mul, norm_mul, norm_ex, one_mul,
            norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, mul_pow,
            div_pow, one_pow]
        · rw [cut_of_notMem hk, ite_eq_right hk, zero_mul]; simp
      have t2 : ‖(cut N (k + 1) - cut N k) * u (k + 1)‖ ^ 2 ≤
          (if k = -1 then ‖F (η + 0 * α)‖ ^ 2 else 0) +
          (if k = N - 1 then ‖F (η + N * α)‖ ^ 2 else 0) := by
        rw [norm_mul, mul_pow, hun]
        by_cases h5 : k = -1
        · subst h5
          have e1 : cut N (-1 + 1) = 1 := by rw [cut, ite_eq_left (by omega)]
          have e2 : cut N (-1) = 0 := by rw [cut, ite_eq_right (by omega)]
          rw [e1, e2, ite_eq_left rfl]
          have : (0 : ℝ) ≤ if (-1 : ℤ) = N - 1 then ‖F (η + N * α)‖ ^ 2 else 0 := by
            split_ifs <;> positivity
          simpa using this
        · by_cases h6 : k = N - 1
          · have e1 : cut N (k + 1) = 0 := by rw [cut, ite_eq_right (by omega)]
            have e2 : cut N k = 1 := by rw [cut, ite_eq_left (by omega)]
            have e3 : ((k + 1 : ℤ) : ℝ) = N := by rw [h6]; push_cast; ring
            rw [e1, e2, ite_eq_right h5, ite_eq_left h6, e3]
            simp
          · have e1 : cut N (k + 1) = cut N k := by
              rw [cut, cut]
              by_cases h7 : 0 ≤ k ∧ k < N
              · rw [ite_eq_left h7, ite_eq_left (by omega)]
              · rw [ite_eq_right h7, ite_eq_right (by omega)]
            rw [e1, ite_eq_right h5, ite_eq_right h6]
            simp
      have t3 : ‖(cut N (k - 1) - cut N k) * u (k - 1)‖ ^ 2 ≤
          (if k = 0 then ‖F (η + (-1) * α)‖ ^ 2 else 0) +
          (if k = N then ‖F (η + (N - 1) * α)‖ ^ 2 else 0) := by
        rw [norm_mul, mul_pow, hun]
        by_cases h5 : k = 0
        · subst h5
          have e1 : cut N (0 - 1) = 0 := by rw [cut, ite_eq_right (by omega)]
          have e2 : cut N 0 = 1 := by rw [cut, ite_eq_left (by omega)]
          rw [e1, e2, ite_eq_left rfl]
          have : (0 : ℝ) ≤ if (0 : ℤ) = N then ‖F (η + (N - 1) * α)‖ ^ 2 else 0 := by
            split_ifs <;> positivity
          simpa using this
        · by_cases h6 : k = N
          · have e1 : cut N (k - 1) = 1 := by rw [cut, ite_eq_left (by omega)]
            have e2 : cut N k = 0 := by rw [cut, ite_eq_right (by omega)]
            have e3 : ((k - 1 : ℤ) : ℝ) = N - 1 := by rw [h6]; push_cast; ring
            rw [e1, e2, ite_eq_right h5, ite_eq_left h6, e3]
            simp
          · have e1 : cut N (k - 1) = cut N k := by
              rw [cut, cut]
              by_cases h7 : 0 ≤ k ∧ k < N
              · rw [ite_eq_left h7, ite_eq_left (by omega)]
              · rw [ite_eq_right h7, ite_eq_right (by omega)]
            rw [e1, ite_eq_right h5, ite_eq_right h6]
            simp
      rw [t1]
      linarith
    have hs1 : HasSum (fun k : ℤ ↦ if k ∈ Finset.Ico (0 : ℤ) N then
        1 / lam ^ 2 * ‖P (η + k * α)‖ ^ 2 else 0)
        (1 / lam ^ 2 * ∑ k ∈ Finset.Ico (0 : ℤ) N, ‖P (η + k * α)‖ ^ 2) := by
      have h4 : HasSum (fun k : ℤ ↦ if k ∈ Finset.Ico (0 : ℤ) N then
          1 / lam ^ 2 * ‖P (η + k * α)‖ ^ 2 else 0) (∑ k ∈ Finset.Ico (0 : ℤ) N,
          if k ∈ Finset.Ico (0 : ℤ) N then 1 / lam ^ 2 * ‖P (η + k * α)‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right hk
      rw [Finset.mul_sum]
      convert h4 using 1
      exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left hk).symm
    exact hasSum_le hb (hasSum_norm_sq D) (((((hs1.add (hasSum_ite_eq (-1 : ℤ) _)).add
      (hasSum_ite_eq ((N : ℤ) - 1) _)).add (hasSum_ite_eq (0 : ℤ) _)).add
      (hasSum_ite_eq (N : ℤ) _)).mul_left 3)

/-- **Duality of approximate eigenvalues.** Let `λ > 0`. If `E` is an approximate eigenvalue
(`IsApproxEnergy`) of the almost Mathieu operators with coupling `λ` and frequency `α`, then `E / λ`
is one of those with coupling `1 / λ` and the same frequency. -/
theorem IsApproxEnergy.dual {lam α E : ℝ} (h0 : 0 < lam) (h : IsApproxEnergy (amoV lam) α E) :
    IsApproxEnergy (amoV (1 / lam)) α (E / lam) := by
  intro τ hτ
  obtain ⟨x, ψ, hψ, h1⟩ := h (lam * τ / 8) (by positivity)
  obtain ⟨s, φ, hφ, hs, h2⟩ := exists_finite_support hψ h1
    (show lam * τ / 8 < lam * τ / 4 by nlinarith [mul_pos h0 hτ])
  set G : L2Z := schrOp (fun j : ℤ ↦ amoV lam (x + j * α)) φ - (E : ℂ) • φ with hG
  have hGa : ∀ n : ℤ, G n = φ (n + 1) + φ (n - 1) + (amoV lam (x + n * α) : ℂ) * φ n - E * φ n := by
    intro n
    have h3 : G n = schrOp (fun j : ℤ ↦ amoV lam (x + j * α)) φ n - E * φ n := rfl
    rw [h3, schrOp_apply (B := 2 * |lam|) (fun j ↦ abs_amoV_le _ _)]
  set s' : Finset ℤ := s ∪ s.image (· + 1) ∪ s.image (· - 1) with hs'
  have hGs : ∀ n ∉ s', G n = 0 := by
    intro n hn
    simp only [hs', Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hn
    obtain ⟨⟨a1, a2⟩, a3⟩ := hn
    have b1 : φ (n + 1) = 0 := hs _ fun h ↦ a3 (n + 1) h (by ring)
    have b2 : φ (n - 1) = 0 := hs _ fun h ↦ a2 (n - 1) h (by ring)
    rw [hGa, b1, b2, hs n a1]
    simp
  have hS : 0 < ‖φ‖ ^ 2 := by
    have := norm_pos_iff.mpr hφ
    positivity
  have hF2 : ∀ t : ℝ, ∫ y in (0 : ℝ)..1, ‖trigPoly s (fun n ↦ φ n) (y + t)‖ ^ 2 = ‖φ‖ ^ 2 := by
    intro t; rw [integral_norm_sq_trigPoly, sum_norm_sq_eq hs]
  have hP2 : ∀ t : ℝ, ∫ y in (0 : ℝ)..1, ‖trigPoly s' (fun n ↦ G n) (y + t)‖ ^ 2 = ‖G‖ ^ 2 := by
    intro t; rw [integral_norm_sq_trigPoly, sum_norm_sq_eq hGs]
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / τ ^ 2)
  have hNpos : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 16 / τ ^ 2).trans hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  by_contra hcon
  have hall : ∀ η : ℝ, τ ^ 2 * ∑ k ∈ Finset.Ico (0 : ℤ) N,
      ‖trigPoly s (fun n ↦ φ n) (η + k * α)‖ ^ 2 ≤
      3 * (1 / lam ^ 2 * ∑ k ∈ Finset.Ico (0 : ℤ) N, ‖trigPoly s' (fun n ↦ G n) (η + k * α)‖ ^ 2 +
          ‖trigPoly s (fun n ↦ φ n) (η + 0 * α)‖ ^ 2 + ‖trigPoly s (fun n ↦ φ n) (η + N * α)‖ ^ 2 +
          ‖trigPoly s (fun n ↦ φ n) (η + (-1) * α)‖ ^ 2 +
          ‖trigPoly s (fun n ↦ φ n) (η + (N - 1) * α)‖ ^ 2) := by
    intro η
    obtain ⟨w, hw1, hw2⟩ := exists_dual_vector h0 (c := fun n ↦ φ n) (g := fun n ↦ G n) hs hGs hGa
      hN0 η
    rw [← hw1]
    by_contra hlt
    push Not at hlt
    apply hcon
    have h3 := hw2.trans_lt hlt
    refine ⟨η, w, ?_, ?_⟩
    · rintro rfl
      simp at h3
    · rw [← mul_pow] at h3
      exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) h3).le
  have hcF : ∀ t : ℝ, Continuous fun y ↦ ‖trigPoly s (fun n ↦ φ n) (y + t)‖ ^ 2 := fun t ↦
    ((continuous_trigPoly s _).comp (by fun_prop : Continuous fun y : ℝ ↦ y + t)).norm.pow 2
  have hcP : ∀ t : ℝ, Continuous fun y ↦ ‖trigPoly s' (fun n ↦ G n) (y + t)‖ ^ 2 := fun t ↦
    ((continuous_trigPoly s' _).comp (by fun_prop : Continuous fun y : ℝ ↦ y + t)).norm.pow 2
  have iF : ∀ t : ℝ, IntervalIntegrable (fun y ↦ ‖trigPoly s (fun n ↦ φ n) (y + t)‖ ^ 2)
      volume 0 1 := fun t ↦ (hcF t).intervalIntegrable _ _
  have iFs : IntervalIntegrable (fun y ↦ ∑ k ∈ Finset.Ico (0 : ℤ) N,
      ‖trigPoly s (fun n ↦ φ n) (y + k * α)‖ ^ 2) volume 0 1 :=
    (continuous_finsetSum _ fun k _ ↦ hcF _).intervalIntegrable _ _
  have iPs : IntervalIntegrable (fun y ↦ ∑ k ∈ Finset.Ico (0 : ℤ) N,
      ‖trigPoly s' (fun n ↦ G n) (y + k * α)‖ ^ 2) volume 0 1 :=
    (continuous_finsetSum _ fun k _ ↦ hcP _).intervalIntegrable _ _
  have hcard : ((Finset.Ico (0 : ℤ) N).card : ℝ) = N := by simp
  have h3 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (iFs.const_mul (τ ^ 2))
    (((((iPs.const_mul (1 / lam ^ 2)).add (iF _)).add (iF _)).add (iF _)).add (iF _) |>.const_mul 3)
    fun η _ ↦ hall η
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((((iPs.const_mul (1 / lam ^ 2)).add (iF _)).add (iF _)).add (iF _)) (iF _),
    intervalIntegral.integral_add (((iPs.const_mul (1 / lam ^ 2)).add (iF _)).add (iF _)) (iF _),
    intervalIntegral.integral_add ((iPs.const_mul (1 / lam ^ 2)).add (iF _)) (iF _),
    intervalIntegral.integral_add (iPs.const_mul (1 / lam ^ 2)) (iF _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ ↦ (hcF _).intervalIntegrable _ _,
    intervalIntegral.integral_finsetSum fun k _ ↦ (hcP _).intervalIntegrable _ _] at h3
  simp only [hF2, hP2, Finset.sum_const, nsmul_eq_mul, hcard] at h3
  have h4 : ‖G‖ ^ 2 ≤ (lam * τ / 4) ^ 2 * ‖φ‖ ^ 2 := by
    rw [← mul_pow]; gcongr
  have h5 : 1 / lam ^ 2 * (N * ‖G‖ ^ 2) ≤ N * (τ ^ 2 / 16) * ‖φ‖ ^ 2 := by
    calc 1 / lam ^ 2 * (N * ‖G‖ ^ 2) ≤ 1 / lam ^ 2 * (N * ((lam * τ / 4) ^ 2 * ‖φ‖ ^ 2)) := by
          gcongr
      _ = _ := by field_simp; ring
  have h6 : 16 < N * τ ^ 2 := by rwa [div_lt_iff₀ (by positivity)] at hN
  have h7 : 16 * ‖φ‖ ^ 2 < N * τ ^ 2 * ‖φ‖ ^ 2 := by gcongr
  nlinarith

/-- If `E` is an approximate eigenvalue (`IsApproxEnergy`) of the almost Mathieu operators with
coupling `λ` and frequency `α`, then `E` is also one of those with coupling `-λ` and the same
frequency. -/
theorem IsApproxEnergy.neg {lam α E : ℝ} (h : IsApproxEnergy (amoV lam) α E) :
    IsApproxEnergy (amoV (-lam)) α E := by
  intro τ hτ
  obtain ⟨x, ψ, hψ, h1⟩ := h τ hτ
  refine ⟨x + 1 / 2, ψ, hψ, ?_⟩
  have h2 : ∀ y : ℝ, amoV (-lam) (y + 1 / 2) = amoV lam y := by
    intro y
    rw [amoV, amoV, show 2 * Real.pi * (y + 1 / 2) = 2 * Real.pi * y + Real.pi by ring,
      Real.cos_add_pi]
    ring
  have h3 : (fun j : ℤ ↦ amoV (-lam) (x + 1 / 2 + j * α)) = fun j : ℤ ↦ amoV lam (x + j * α) := by
    funext j
    rw [← h2]
    congr 1
    ring
  rw [h3]
  exact h1

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
