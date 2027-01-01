/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import MathlibExt.Analysis.Fourier.AddCircle.FourierUniqueness

/-! # Exact integration on translated uniform grids -/

public section

namespace AddCircle

open MeasureTheory Finset

variable {T : ℝ} [hT : Fact (0 < T)]

private lemma coeff_shift (f : C(AddCircle T, ℂ)) (k : ℤ) (u : AddCircle T) :
    fourierCoeff (fun x => f (x + u)) k = fourier k u * fourierCoeff f k := by
  have hchar (x : AddCircle T) : fourier (-k) (x + u) = fourier (-k) x * fourier (-k) u := by
    simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]
  have hmul : fourier k u * fourier (-k) u = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  simp only [fourierCoeff, smul_eq_mul, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun x => fourier k u * (fourier (-k) x * f x)) u]
  congr 1; funext x; rw [hchar]
  linear_combination -(fourier (-k) x * f (x + u)) * hmul

private lemma grid_character (N : ℕ) (hN : 0 < N) (k : ℤ) :
    let u : AddCircle T := ↑(T / N)
    (∑ j ∈ range N, fourier k (j • u)) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  intro u
  have ho : addOrderOf u = N := addOrderOf_period_div hN
  have hp (j : ℕ) : fourier k (j • u) = (fourier k u) ^ j := by
    rw [fourier_apply, smul_comm, toCircle_nsmul, Circle.coe_pow, fourier_apply]
  have hroot : fourier k u = 1 ↔ (N : ℤ) ∣ k := by
    rw [← ho, addOrderOf_dvd_iff_zsmul_eq_zero, fourier_apply,
      ← (injective_toCircle hT.out.ne').eq_iff, toCircle_zero, ← Circle.coe_one]
    exact Circle.coe_injective.eq_iff
  simp_rw [hp]; split_ifs with h
  · simp [hroot.mpr h]
  · have hpow : fourier k u ^ N = 1 := by
      rw [← hp, ← ho, addOrderOf_nsmul_eq_zero, fourier_eval_zero]
    have he := (geom_sum_mul (fourier k u) N).trans (by rw [hpow, sub_self])
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (hroot.not.mpr h))

private lemma grid_coeff (f : C(AddCircle T, ℂ)) (N : ℕ) (hN : 0 < N) (k : ℤ) :
    fourierCoeff (fun x => ∑ j ∈ range N, f (x + j • (↑(T / N) : AddCircle T))) k =
      if (N : ℤ) ∣ k then (N : ℂ) * fourierCoeff f k else 0 := by
  let u : AddCircle T := ↑(T / N)
  have hlin : fourierCoeff (fun x => ∑ j ∈ range N, f (x + j • u)) k =
      ∑ j ∈ range N, fourierCoeff (fun x => f (x + j • u)) k := by
    simp only [fourierCoeff, smul_eq_mul, mul_sum]
    apply integral_finsetSum; intro j _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  rw [hlin]; simp_rw [coeff_shift]; rw [← sum_mul, grid_character N hN]; split <;> simp_all

/-- **Exactness of every translate of a uniform quadrature grid.** Let $f$ be a continuous
complex-valued function on the circle of period $T>0$ and let $N$ be a positive integer.
The average of $f$ on $x+jT/N$ for $0\le j<N$ equals the circle mean $\widehat f(0)$ for every
shift $x$ if and only if $\widehat f(k)=0$ at every nonzero integer multiple $k$ of $N$.

Source: proved here. -/
theorem shifted_grid_exact_iff (f : C(AddCircle T, ℂ)) (N : ℕ) (hN : 0 < N) :
    (∀ x, (∑ j ∈ range N, f (x + j • (↑(T / N) : AddCircle T))) / N = fourierCoeff f 0) ↔
      ∀ k : ℤ, k ≠ 0 → (N : ℤ) ∣ k → fourierCoeff f k = 0 := by
  let F : C(AddCircle T, ℂ) := ⟨fun x => ∑ j ∈ range N, f (x + j • (↑(T / N) : AddCircle T)),
    by fun_prop⟩
  let m : ℂ := (N : ℂ) * fourierCoeff f 0
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (∀ x, F x / N = fourierCoeff f 0) ↔ F = ContinuousMap.const _ m := by
    simp only [ContinuousMap.ext_iff, ContinuousMap.const_apply, div_eq_iff hn, m, mul_comm]
  change (∀ x, F x / N = fourierCoeff f 0) ↔ _
  rw [he]
  have hc (k : ℤ) := grid_coeff f N hN k
  change ∀ k : ℤ, fourierCoeff F k = _ at hc
  constructor
  · intro h k hk hd
    have hh := hc k; rw [h] at hh
    change fourierCoeff (fun _ : AddCircle T => m) k = _ at hh
    simp only [fourierCoeff_const, Pi.single_eq_of_ne hk, hd, ↓reduceIte] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hn
  · intro h
    apply MathlibExt.Analysis.Fourier.AddCircle.FourierUniqueness.eq_of_fourierCoeff_eq
    intro k; change fourierCoeff F k = fourierCoeff (fun _ : AddCircle T => m) k
    rw [hc, fourierCoeff_const]; by_cases hk : k = 0
    · subst k; simp [m]
    · rw [Pi.single_eq_of_ne hk]; split_ifs with hd
      · rw [h k hk hd, mul_zero]
      · rfl

/-- **A frequency cutoff from exact quadrature on all sufficiently fine grids.** For a continuous
complex-valued function $f$ of period $T>0$ and a positive integer $M$, the sample mean on every
translated uniform $N$-point grid equals $\widehat f(0)$ for every $N\ge M$ if and only if
$\widehat f(k)=0$ for all integers $k$ with $|k|\ge M$.

Source: proved here. -/
theorem all_shifted_grids_exact_iff (f : C(AddCircle T, ℂ)) (M : ℕ) (hM : 0 < M) :
    (∀ N ≥ M, ∀ x, (∑ j ∈ range N, f (x + j • (↑(T / N) : AddCircle T))) / N =
      fourierCoeff f 0) ↔ ∀ k : ℤ, M ≤ k.natAbs → fourierCoeff f k = 0 := by
  constructor
  · intro h k hk
    have hp := hM.trans_le hk
    exact ((shifted_grid_exact_iff f _ hp).mp (h _ hk)) k (Int.natAbs_ne_zero.mp hp.ne')
      (Int.natAbs_dvd.mpr (dvd_refl _))
  · intro h N hN
    apply (shifted_grid_exact_iff f N (hM.trans_le hN)).mpr
    intro k hk hd
    exact h k (hN.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk))
      (Int.natAbs_dvd_natAbs.mpr hd)))

end AddCircle
